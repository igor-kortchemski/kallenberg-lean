/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.BridgeDefinitions
public import Kallenberg.RandomWalk.LadderDefinitions
import Kallenberg.Internal.Process.HewittSavage
import Kallenberg.Internal.RandomWalk.LadderTimes
import Kallenberg.Internal.RandomWalk.LowDimension
import Kallenberg.Internal.RandomWalk.Occupation
import Kallenberg.Internal.RandomWalk.Wald
import Kallenberg.Internal.RandomWalk.Walks

/-! # Auxiliary results ([kallenberg2021], 12.14 and 12.15)

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.Fluctuations`.

* Duality (12.13) on the whole line: the mean of a first descending ladder time is the mean number
  of finite ascending ladder times, strict for weak and weak for strict.
* If the walk tends to `-∞`, the number of finite weak ascending ladder times is geometric by the
  renewal property, so its mean is finite. If the upper limit is `∞`, all strict ascending ladder
  times are finite.
* The descending statements follow from the ascending ones for the walk `-X`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.RandomWalk

/-! ### Deterministic facts -/

section Deterministic

/-- If all ladder times are finite, then `x 0` is in relation with terms of arbitrarily large index.
-/
private theorem exists_rel_of_forall_ladderTime_lt_top {S : Type*} {r : S → S → Prop}
    (htrans : ∀ a b c, r a b → r b c → r a c) (hneg : ∀ a b c, ¬ r a b → r a c → r b c) {x : ℕ → S}
    (h : ∀ n, ladderTime r x n < ⊤) (N : ℕ) : ∃ k ≥ N, r (x 0) (x k) := by
  choose f hf using fun n ↦ ENat.ne_top_iff_exists.1 (h n).ne
  have hmono : StrictMono f := fun l n hln ↦ by
    obtain ⟨j, hj, hjk⟩ := exists_ladderTime_eq_lt_of_lt r x hln (hf n).symm
    rwa [Nat.cast_injective (R := ℕ∞) ((hf l).trans hj)]
  have hN : N + 1 ≤ f (N + 1) := hmono.le_apply
  exact ⟨f (N + 1), by omega, (exists_ladderTime_eq_coe_iff_forall htrans hneg x _).1 ⟨N + 1, (hf _).symm⟩ 0
    (by omega)⟩

/-- If the sequence is frequently above each level, then all strict ascending ladder times are
finite. -/
private theorem ladderTime_lt_top_of_frequently {x : ℕ → ℝ} (h : ∀ a, ∃ᶠ k in atTop, a < x k) (n : ℕ) :
    ladderTime (· < ·) x n < ⊤ := by
  induction n with
  | zero => exact ENat.natCast_lt_top 0
  | succ n ih =>
    obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 ih.ne
    obtain ⟨k, hk, hr⟩ := frequently_atTop.1 (h (x j)) (j + 1)
    refine lt_of_le_of_lt (iInf₂_le k ?_) (ENat.natCast_lt_top k)
    rw [← hj, ENat.toNat_natCast, Nat.cast_lt]
    exact ⟨by omega, hr⟩

/-- The number of integers before a time is this time. -/
private theorem encard_setOf_lt (T : ℕ∞) : {n : ℕ | (n : ℕ∞) < T}.encard = T := by
  obtain rfl | ⟨k, rfl⟩ := (eq_or_ne T ⊤).imp_right ENat.ne_top_iff_exists.1
  · simp
  · have e : {n : ℕ | (n : ℕ∞) < k} = (Finset.range k : Set ℕ) := by
      ext n
      simp
    rw [e, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

/-- A real sequence whose upper limit is `∞` is frequently above each level. -/
private theorem frequently_lt_of_limsup_eq_top {x : ℕ → ℝ} (h : limsup (fun n ↦ (x n : EReal)) atTop = ⊤)
    (a : ℝ) : ∃ᶠ k in atTop, a < x k :=
  (frequently_lt_of_lt_limsup (by isBoundedDefault) (h ▸ EReal.coe_lt_top a)).mono fun _ ↦
    EReal.coe_lt_coe_iff.1

/-- A real sequence whose upper limit is `-∞` tends to `-∞`. -/
private theorem tendsto_atBot_of_limsup_eq_bot {x : ℕ → ℝ} (h : limsup (fun n ↦ (x n : EReal)) atTop = ⊥) :
    Tendsto x atTop atBot :=
  tendsto_atBot.2 fun a ↦ (eventually_lt_of_limsup_lt (h ▸ EReal.bot_lt_coe a)).mono fun _ hk ↦
    (EReal.coe_lt_coe_iff.1 hk).le

/-- Exactly one of three propositions holds if one holds and no two hold together. -/
private theorem existsUnique_fin_three {A B C : Prop} (h : A ∨ B ∨ C) (hAB : A → ¬ B) (hAC : A → ¬ C)
    (hBC : B → ¬ C) : ∃! i : Fin 3, (![A, B, C] : Fin 3 → Prop) i := by
  rcases h with a | b | c
  · exact ⟨0, a, fun j hj ↦ match j, hj with
      | 0, _ => rfl
      | 1, hb => (hAB a hb).elim
      | 2, hc => (hAC a hc).elim⟩
  · exact ⟨1, b, fun j hj ↦ match j, hj with
      | 0, ha => (hAB ha b).elim
      | 1, _ => rfl
      | 2, hc => (hBC b hc).elim⟩
  · exact ⟨2, c, fun j hj ↦ match j, hj with
      | 0, ha => (hAC ha c).elim
      | 1, hb => (hBC hb c).elim
      | 2, _ => rfl⟩

/-- The value of a process at a finite time. -/
private theorem stoppedValue_of_eq_coe {Ω : Type*} (X : ℕ → Ω → ℝ) {τ : Ω → ℕ∞} {ω : Ω} {k : ℕ}
    (h : τ ω = k) : stoppedValue X τ ω = X k ω := by
  simp only [stoppedValue, h]
  rfl

end Deterministic

/-! ### Versions and the opposite walk -/

section Versions

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- A process almost surely equal to a random walk is a random walk. -/
private theorem isRandomWalk_congr {Y : ℕ → Ω → ℝ} (hX : IsRandomWalk X P)
    (h : ∀ᵐ ω ∂P, ∀ n, X n ω = Y n ω) : IsRandomWalk Y P := by
  have hs (n : ℕ) : (fun ω ↦ X (n + 1) ω - X n ω) =ᵐ[P] fun ω ↦ Y (n + 1) ω - Y n ω :=
    h.mono fun ω hω ↦ by simp only [hω]
  refine ⟨?_, hX.iIndepFun_step.congr hs, fun n ↦ identDistrib_congr_ae (hX.identDistrib_step n) (hs n) (hs 0)⟩
  filter_upwards [hX.zero_ae, h] with ω h0 hω
  rw [← hω, h0]

/-- A random walk is almost surely equal to a random walk with measurable variables. -/
private theorem exists_measurable_isRandomWalk (hX : IsRandomWalk X P) :
    ∃ Y : ℕ → Ω → ℝ, (∀ n, Measurable (Y n)) ∧ (∀ᵐ ω ∂P, ∀ n, X n ω = Y n ω) ∧ IsRandomWalk Y P := by
  have hm := fun n ↦ aemeasurable_of_isRandomWalk hX n
  have h : ∀ᵐ ω ∂P, ∀ n, X n ω = (hm n).mk (X n) ω := ae_all_iff.2 fun n ↦ (hm n).ae_eq_mk
  exact ⟨fun n ↦ (hm n).mk (X n), fun n ↦ (hm n).measurable_mk, h, isRandomWalk_congr hX h⟩

/-- The opposite of a random walk is a random walk. -/
private theorem isRandomWalk_neg (hX : IsRandomWalk X P) : IsRandomWalk (fun n ω ↦ -X n ω) P := by
  have e (n : ℕ) : (fun ω ↦ -X (n + 1) ω - -X n ω) = (fun x ↦ -x) ∘ fun ω ↦ X (n + 1) ω - X n ω := by
    funext ω
    simp only [Function.comp_apply]
    ring
  refine ⟨?_, ?_, fun n ↦ ?_⟩
  · filter_upwards [hX.zero_ae] with ω h
    rw [h, neg_zero]
  · rw [show (fun n ω ↦ -X (n + 1) ω - -X n ω) = _ from funext e]
    exact hX.iIndepFun_step.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg
  · rw [e n, show (fun ω ↦ -X 1 ω - -X 0 ω) = _ from e 0]
    exact (hX.identDistrib_step n).comp measurable_neg

end Versions

/-! ### Duality and the mean of the first ladder times -/

section Means

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

/-- Duality on the whole line: the mean of the first weak (strict) descending ladder time is the
mean number of finite strict (weak) ascending ladder times, the index `0` included. -/
private theorem lintegral_descTime_eq (hX : IsRandomWalk X P) :
    ∫⁻ ω, (weakDescTime X 1 ω : ℝ≥0∞) ∂P = ∫⁻ ω, ({n | strictAscTime X n ω < ⊤}.encard : ℝ≥0∞) ∂P ∧
      ∫⁻ ω, (strictDescTime X 1 ω : ℝ≥0∞) ∂P = ∫⁻ ω, ({n | weakAscTime X n ω < ⊤}.encard : ℝ≥0∞) ∂P := by
  have h := lintegral_ladderOccupation_eq hX MeasurableSet.univ
  simp only [fun (r : ℝ → ℝ → Prop) (x : ℕ → ℝ) ↦ (occupation_apply r x 0 MeasurableSet.univ).1,
    fun (x : ℕ → ℝ) (T : ℕ∞) ↦ (occupation_apply (· < ·) x T MeasurableSet.univ).2, Set.mem_univ, and_true,
    encard_setOf_lt] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- If the upper limit of the walk is `∞`, the first weak descending ladder time has an infinite
mean. -/
private theorem lintegral_weakDescTime_eq_top (hX : IsRandomWalk X P)
    (h : ∀ᵐ ω ∂P, limsup (fun n ↦ (X n ω : EReal)) atTop = ⊤) :
    ∫⁻ ω, (weakDescTime X 1 ω : ℝ≥0∞) ∂P = ∞ := by
  rw [(lintegral_descTime_eq hX).1]
  have e : ∀ᵐ ω ∂P, ({n | strictAscTime X n ω < ⊤}.encard : ℝ≥0∞) = ∞ := by
    filter_upwards [h] with ω hω
    have hu : {n | strictAscTime X n ω < ⊤} = Set.univ :=
      Set.eq_univ_of_forall (ladderTime_lt_top_of_frequently (frequently_lt_of_limsup_eq_top hω))
    simp [hu]
  rw [lintegral_congr_ae e]
  simp

/-- If a walk with measurable variables tends to `-∞`, the first strict descending ladder time has a
finite mean. -/
private theorem lintegral_strictDescTime_lt_top_aux (hXm : ∀ n, Measurable (X n)) (hX : IsRandomWalk X P)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop atBot) :
    ∫⁻ ω, (strictDescTime X 1 ω : ℝ≥0∞) ∂P < ∞ := by
  have hF := isRandomWalkFor_induced hXm hX
  have hT (n : ℕ) := (isStoppingTime_ladderTimes hF.adapted n).2.1
  let A : ℕ → Set Ω := fun n ↦ {ω | weakAscTime X n ω < ⊤}
  have hA (n : ℕ) : MeasurableSet (A n) := by
    have e : A n = ⋃ k : ℕ, {ω | weakAscTime X n ω = k} := by
      ext ω
      simp only [A, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ (ENat.ne_top_iff_exists.1 h.ne).imp fun _ h ↦ h.symm, fun ⟨k, hk⟩ ↦ hk ▸ ENat.natCast_lt_top k⟩
    rw [e]
    exact .iUnion fun k ↦ Filtration.le _ k _ ((hT n).measurableSet_eq k)
  -- the renewal property: the number of finite ladder times is geometric
  have hpow (n : ℕ) : P (A n) = P (A 1) ^ n := by
    induction n with
    | zero =>
      have e : A 0 = Set.univ := Set.eq_univ_of_forall fun ω ↦ ENat.natCast_lt_top 0
      rw [e, measure_univ, pow_zero]
    | succ n ih =>
      have h1 := measure_inter_ladder_step_mem hF (r := (· ≤ ·)) measurableSet_le'
        (fun _ _ _ ↦ add_le_add_iff_right _) n (T := weakAscTime X) (fun _ _ ↦ rfl) (hT n)
        (G := Set.univ) MeasurableSet.univ (A := Set.univ) MeasurableSet.univ
      simp only [Set.univ_inter, Set.mem_univ, and_true] at h1
      rw [pow_succ, ← ih]
      exact h1
  have hlt : P (A 1) < 1 := by
    refine lt_of_le_of_ne prob_le_one fun h1 ↦ ?_
    have hall : ∀ᵐ ω ∂P, ∀ n, ω ∈ A n := ae_all_iff.2 fun n ↦
      (mem_ae_iff_prob_eq_one (hA n)).2 (by rw [hpow, h1, one_pow])
    obtain ⟨ω, h2, h3⟩ := (hall.and h).exists
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h3.eventually_lt_atBot (X 0 ω))
    obtain ⟨k, hk, hr⟩ := exists_rel_of_forall_ladderTime_lt_top (r := (· ≤ ·)) (x := fun k ↦ X k ω)
      (fun _ _ _ ↦ le_trans) (fun _ _ _ h h' ↦ (not_le.1 h).le.trans h') h2 N
    exact absurd (hN k hk) (not_lt.2 hr)
  have e (ω : Ω) : ({n | weakAscTime X n ω < ⊤}.encard : ℝ≥0∞) = ∑' n, (A n).indicator 1 ω := by
    rw [← ENNReal.tsum_set_one, tsum_subtype {n | weakAscTime X n ω < ⊤} fun _ ↦ (1 : ℝ≥0∞)]
    rfl
  rw [(lintegral_descTime_eq hX).2]
  simp_rw [e]
  rw [lintegral_tsum fun n ↦ (measurable_one.indicator (hA n)).aemeasurable,
    tsum_congr fun n ↦ (lintegral_indicator_one (hA n)).trans (hpow n), ENNReal.tsum_geometric,
    ENNReal.inv_lt_top]
  exact tsub_pos_of_lt hlt

/-- If a random walk tends to `-∞`, the first strict descending ladder time has a finite mean. -/
private theorem lintegral_strictDescTime_lt_top (hX : IsRandomWalk X P)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop atBot) :
    ∫⁻ ω, (strictDescTime X 1 ω : ℝ≥0∞) ∂P < ∞ := by
  obtain ⟨Y, hYm, hXY, hY⟩ := exists_measurable_isRandomWalk hX
  have e : ∫⁻ ω, (strictDescTime X 1 ω : ℝ≥0∞) ∂P = ∫⁻ ω, (strictDescTime Y 1 ω : ℝ≥0∞) ∂P :=
    lintegral_congr_ae (hXY.mono fun ω hω ↦ by simp only [strictDescTime, hω])
  rw [e]
  refine lintegral_strictDescTime_lt_top_aux hYm hY ?_
  filter_upwards [h, hXY] with ω h1 h2
  simpa only [h2] using h1

omit [IsProbabilityMeasure P] m in
/-- The first descending ladder times of `-X` are the first ascending ones of `X`. -/
private theorem descTime_neg (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    strictDescTime (fun k ω ↦ -X k ω) n ω = strictAscTime X n ω ∧
      weakDescTime (fun k ω ↦ -X k ω) n ω = weakAscTime X n ω := by
  have h := descTime_eq_ascTime_neg (fun k ω ↦ -X k ω) n ω
  simpa only [neg_neg] using h

/-- If a random walk tends to `∞`, the first strict ascending ladder time has a finite mean. -/
private theorem lintegral_strictAscTime_lt_top (hX : IsRandomWalk X P)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop atTop) :
    ∫⁻ ω, (strictAscTime X 1 ω : ℝ≥0∞) ∂P < ∞ := by
  have h1 := lintegral_strictDescTime_lt_top (isRandomWalk_neg hX)
    (h.mono fun ω hω ↦ tendsto_neg_atTop_atBot.comp hω)
  simpa only [(descTime_neg X 1 _).1] using h1

/-- If the upper limit of `-X` is `∞`, the first weak ascending ladder time has an infinite mean. -/
private theorem lintegral_weakAscTime_eq_top (hX : IsRandomWalk X P)
    (h : ∀ᵐ ω ∂P, limsup (fun n ↦ ((-X n ω : ℝ) : EReal)) atTop = ⊤) :
    ∫⁻ ω, (weakAscTime X 1 ω : ℝ≥0∞) ∂P = ∞ := by
  have h1 := lintegral_weakDescTime_eq_top (isRandomWalk_neg hX) h
  simpa only [(descTime_neg X 1 _).2] using h1

end Means

/-! ### The three behaviours -/

section Behaviours

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

/-- [kallenberg2021], Corollary 4.17 (ii), for a random walk: if the steps are not almost surely
constant, the upper limit is almost surely `∞` or almost surely `-∞`. -/
private theorem limsup_eq_top_or_bot (hX : IsRandomWalk X P) (hnc : ¬ ∃ c : ℝ, X 1 =ᵐ[P] fun _ ↦ c) :
    (∀ᵐ ω ∂P, limsup (fun n ↦ (X n ω : EReal)) atTop = ⊤) ∨
      ∀ᵐ ω ∂P, limsup (fun n ↦ (X n ω : EReal)) atTop = ⊥ := by
  obtain ⟨Y, hYm, hXY, hY⟩ := exists_measurable_isRandomWalk hX
  have hY1 : (fun ω ↦ Y (0 + 1) ω - Y 0 ω) =ᵐ[P] X 1 := by
    filter_upwards [hXY, hY.zero_ae] with ω h1 h2
    rw [h2, sub_zero, h1]
  have hl (ω : Ω) (h1 : ∀ n, X n ω = Y n ω) (h2 : Y 0 ω = 0) :
      limsup (fun n ↦ ((∑ k ∈ Finset.range (n + 1), (Y (k + 1) ω - Y k ω) : ℝ) : EReal)) atTop =
        limsup (fun n ↦ (X n ω : EReal)) atTop := by
    rw [← limsup_nat_add (fun n ↦ (X n ω : EReal)) 1]
    congr 1
    funext n
    rw [Finset.sum_range_sub (fun k ↦ Y k ω), h2, sub_zero, h1]
  refine (Internal.Process.limsup_sum_range_eq_top_or_bot (ξ := fun n ω ↦ Y (n + 1) ω - Y n ω)
    (fun n ↦ (hYm (n + 1)).sub (hYm n)) hY.iIndepFun_step hY.identDistrib_step
    fun ⟨c, hc⟩ ↦ hnc ⟨c, hY1.symm.trans hc⟩).imp (fun h ↦ ?_) fun h ↦ ?_ <;>
  · filter_upwards [h, hXY, hY.zero_ae] with ω h0 h1 h2
    rw [← hl ω h1 h2, h0]

/-- [kallenberg2021], in Proposition 12.14: a random walk whose steps are not almost surely `0`
tends to `∞`, or it tends to `-∞`, or both upper limits are `∞`. -/
private theorem tendsto_or_limsup (hX : IsRandomWalk X P) (hnd : ¬ X 1 =ᵐ[P] 0) :
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop atTop) ∨ (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop atBot) ∨
      ∀ᵐ ω ∂P, limsup (fun n ↦ (X n ω : EReal)) atTop = ⊤ ∧
        limsup (fun n ↦ ((-X n ω : ℝ) : EReal)) atTop = ⊤ := by
  by_cases hc : ∃ c : ℝ, X 1 =ᵐ[P] fun _ ↦ c
  · obtain ⟨c, hc⟩ := hc
    have hs : ∀ᵐ ω ∂P, ∀ n, X (n + 1) ω - X n ω = c := ae_all_iff.2 fun n ↦
      (identDistrib_step_one hX n).symm.ae_snd (p := fun x ↦ x = c) (measurableSet_singleton c) hc
    have hn : ∀ᵐ ω ∂P, ∀ n : ℕ, X n ω = n * c := by
      filter_upwards [hs, ae_forall_eq_sum_steps hX] with ω h1 h2 n
      rw [h2, Finset.sum_congr rfl fun k _ ↦ h1 k]
      simp
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hnd hc
    rcases hc0.lt_or_gt with h0 | h0
    · refine Or.inr (Or.inl (hn.mono fun ω hω ↦ ?_))
      simp only [hω]
      exact tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg h0
    · refine Or.inl (hn.mono fun ω hω ↦ ?_)
      simp only [hω]
      exact tendsto_natCast_atTop_atTop.atTop_mul_const h0
  · have hc' : ¬ ∃ c : ℝ, (fun ω ↦ -X 1 ω) =ᵐ[P] fun _ ↦ c := fun ⟨c, h⟩ ↦
      hc ⟨-c, h.mono fun ω hω ↦ neg_eq_iff_eq_neg.1 hω⟩
    rcases limsup_eq_top_or_bot hX hc with h1 | h1
    · rcases limsup_eq_top_or_bot (isRandomWalk_neg hX) hc' with h2 | h2
      · exact Or.inr (Or.inr (h1.and h2))
      · exact Or.inl (h2.mono fun ω hω ↦ tendsto_neg_atBot_iff.1 (tendsto_atBot_of_limsup_eq_bot hω))
    · exact Or.inr (Or.inl (h1.mono fun ω hω ↦ tendsto_atBot_of_limsup_eq_bot hω))

/-- [kallenberg2021], Proposition 12.14: for a real random walk whose steps are not almost surely
`0`, exactly one of three cases occurs. (i) `X_n → ∞` a.s. and `E τ₁ < ∞`; (ii) `X_n → -∞` a.s. and
`E τ₁⁻ < ∞`; (iii) the upper limits of `X_n` and of `-X_n` are `∞` a.s., and `E σ₁ = E σ₁⁻ = ∞`.
Here `τ₁`, `τ₁⁻` are the first strict ascending and descending ladder times, and `σ₁`, `σ₁⁻` the
weak ones. The expectations are in `[0, ∞]`, and a time that is infinite with positive probability
has mean `∞`. -/
theorem existsUnique_fluctuation_case (hX : IsRandomWalk X P) (hnd : ¬ X 1 =ᵐ[P] 0) :
    ∃! i : Fin 3, (![
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop atTop) ∧ ∫⁻ ω, (strictAscTime X 1 ω : ℝ≥0∞) ∂P < ∞,
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop atBot) ∧ ∫⁻ ω, (strictDescTime X 1 ω : ℝ≥0∞) ∂P < ∞,
      (∀ᵐ ω ∂P, limsup (fun n ↦ (X n ω : EReal)) atTop = ⊤ ∧
          limsup (fun n ↦ ((-X n ω : ℝ) : EReal)) atTop = ⊤) ∧
        ∫⁻ ω, (weakAscTime X 1 ω : ℝ≥0∞) ∂P = ∞ ∧ ∫⁻ ω, (weakDescTime X 1 ω : ℝ≥0∞) ∂P = ∞] :
      Fin 3 → Prop) i := by
  refine existsUnique_fin_three ?_ (fun h1 h2 ↦ ?_) (fun h1 h2 ↦ ?_) fun h1 h2 ↦ ?_
  · rcases tendsto_or_limsup hX hnd with h | h | h
    · exact Or.inl ⟨h, lintegral_strictAscTime_lt_top hX h⟩
    · exact Or.inr (Or.inl ⟨h, lintegral_strictDescTime_lt_top hX h⟩)
    · exact Or.inr (Or.inr ⟨h, lintegral_weakAscTime_eq_top hX (h.mono fun _ h ↦ h.2),
        lintegral_weakDescTime_eq_top hX (h.mono fun _ h ↦ h.1)⟩)
  · obtain ⟨ω, h3, h4⟩ := (h1.1.and h2.1).exists
    exact h3.not_tendsto disjoint_atTop_atBot h4
  · obtain ⟨ω, h3, -, h4⟩ := (h1.1.and h2.1).exists
    obtain ⟨k, h5, h6⟩ := ((frequently_lt_of_limsup_eq_top h4 0).and_eventually (h3.eventually_gt_atTop 0)).exists
    linarith
  · obtain ⟨ω, h3, h4, -⟩ := (h1.1.and h2.1).exists
    obtain ⟨k, h5, h6⟩ := ((frequently_lt_of_limsup_eq_top h4 0).and_eventually (h3.eventually_lt_atBot 0)).exists
    linarith

/-- [kallenberg2021], Proposition 12.15 (i): for a real random walk whose steps are not almost
surely `0` and have mean `0`, the upper limits of `X_n` and of `-X_n` are almost surely `∞`. -/
theorem ae_limsup_eq_top_of_integral_eq_zero (hX : IsRandomWalk X P) (hnd : ¬ X 1 =ᵐ[P] 0)
    (hint : Integrable (X 1) P) (hmean : ∫ ω, X 1 ω ∂P = 0) :
    ∀ᵐ ω ∂P, limsup (fun n ↦ (X n ω : EReal)) atTop = ⊤ ∧
      limsup (fun n ↦ ((-X n ω : ℝ) : EReal)) atTop = ⊤ := by
  have hrec := (tendstoInMeasure_div_and_isRecurrentWalk_of_integral_eq_zero hX hint hmean).2
  have htr : ¬ IsTransientWalk X P := fun h ↦
    (isTransientWalk_iff_not_isRecurrentWalk_and_iff_isBoundedlyFinite hX).1.1 h hrec
  rcases tendsto_or_limsup hX hnd with h | h | h
  · exact (htr (h.mono fun ω hω ↦ tendsto_norm_atTop_atTop.comp hω)).elim
  · exact (htr (h.mono fun ω hω ↦ tendsto_abs_atBot_atTop.comp hω)).elim
  · exact h

end Behaviours

/-! ### The ladder heights -/

section Heights

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- The mean of the first strict ascending ladder height, on the event that it exists, is at least
`E X₁⁺`: on the event `X₁ > 0`, the first ladder time is `1`. -/
private theorem lintegral_pos_le_setLIntegral_height (hX : IsRandomWalk X P) :
    ∫⁻ ω, ENNReal.ofReal (X 1 ω) ∂P ≤
      ∫⁻ ω in {ω | strictAscTime X 1 ω < ⊤}, ENNReal.ofReal (stoppedValue X (strictAscTime X 1) ω) ∂P := by
  have h1 : ∀ᵐ ω ∂P, 0 < X 1 ω → strictAscTime X 1 ω = (1 : ℕ) := by
    filter_upwards [hX.zero_ae] with ω h0 hω
    exact (ladderTime_one_eq_coe_iff _ _ 1).2 ⟨one_pos, by simpa only [h0] using hω, fun i hi hi' ↦ by omega⟩
  have hs : NullMeasurableSet {ω | 0 < X 1 ω} P :=
    (aemeasurable_of_isRandomWalk hX 1).nullMeasurableSet_preimage measurableSet_Ioi
  have e : (Function.support fun ω ↦ ENNReal.ofReal (X 1 ω)) ⊆ {ω | 0 < X 1 ω} := fun ω hω ↦
    ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hω)
  rw [← setLIntegral_eq_of_support_subset e]
  calc ∫⁻ ω in {ω | 0 < X 1 ω}, ENNReal.ofReal (X 1 ω) ∂P
      = ∫⁻ ω in {ω | 0 < X 1 ω}, ENNReal.ofReal (stoppedValue X (strictAscTime X 1) ω) ∂P := by
        refine lintegral_congr_ae ((ae_restrict_iff'₀ hs).2 (h1.mono fun ω h hω ↦ ?_))
        simp only [stoppedValue_of_eq_coe X (h hω)]
    _ ≤ _ := lintegral_mono_set' (h1.mono fun ω h hω ↦ by
        change strictAscTime X 1 ω < ⊤
        rw [h hω]
        exact ENat.natCast_lt_top 1)

/-- Wald's equation for the first strict ascending ladder time of a walk with measurable variables
that tends to `∞` and has integrable steps. -/
private theorem lintegral_height_aux (hXm : ∀ n, Measurable (X n)) (hX : IsRandomWalk X P)
    (hint : Integrable (X 1) P) (h : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop atTop) :
    ∫⁻ ω, ENNReal.ofReal (stoppedValue X (strictAscTime X 1) ω) ∂P =
      (∫⁻ ω, (strictAscTime X 1 ω : ℝ≥0∞) ∂P) * ENNReal.ofReal (∫ ω, X 1 ω ∂P) := by
  have hF := isRandomWalkFor_induced hXm hX
  have hτ := lintegral_strictAscTime_lt_top hX h
  obtain ⟨h1, h2⟩ := integral_stoppedValue_eq_mul hF hint (isStoppingTime_ladderTimes hF.adapted 1).1 hτ
  have hpos : 0 ≤ᵐ[P] stoppedValue X (strictAscTime X 1) := by
    filter_upwards [h, hX.zero_ae] with ω hω h0
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1
      (ladderTime_lt_top_of_frequently (x := fun k ↦ X k ω) (fun a ↦ (hω.eventually_gt_atTop a).frequently) 1).ne
    have h3 : X 0 ω < X k ω := ((ladderTime_one_eq_coe_iff _ _ k).1 hk.symm).2.1
    rw [stoppedValue_of_eq_coe X (τ := strictAscTime X 1) hk.symm, Pi.zero_apply, ← h0]
    exact h3.le
  rw [← ofReal_integral_eq_lintegral_ofReal h1 hpos, h2, mul_comm, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hτ.ne]

/-- [kallenberg2021], Proposition 12.15 (ii): let `X` be a real random walk with `E X₁ ∈ (0, ∞]`,
that is `E X₁⁻ < ∞` and `E X₁⁻ < E X₁⁺`. Then `X_n → ∞` a.s., the first strict ascending ladder time
`τ₁` has a finite mean, and `E X_{τ₁} = E τ₁ · E X₁`, where both sides may be `∞`. The difference of
`E X₁⁺` and `E X₁⁻` in `[0, ∞]` is `E X₁`. The time `τ₁` is almost surely finite and `X_{τ₁} > 0`
a.s., so the left side is the expectation of `X_{τ₁}` in `[0, ∞]`. -/
theorem ae_tendsto_atTop_and_lintegral_ladderHeight (hX : IsRandomWalk X P)
    (hneg : ∫⁻ ω, ENNReal.ofReal (-X 1 ω) ∂P < ∞)
    (hpos : ∫⁻ ω, ENNReal.ofReal (-X 1 ω) ∂P < ∫⁻ ω, ENNReal.ofReal (X 1 ω) ∂P) :
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop atTop) ∧
      ∫⁻ ω, (strictAscTime X 1 ω : ℝ≥0∞) ∂P < ∞ ∧
      ∫⁻ ω, ENNReal.ofReal (stoppedValue X (strictAscTime X 1) ω) ∂P =
        (∫⁻ ω, (strictAscTime X 1 ω : ℝ≥0∞) ∂P) *
          (∫⁻ ω, ENNReal.ofReal (X 1 ω) ∂P - ∫⁻ ω, ENNReal.ofReal (-X 1 ω) ∂P) := by
  have h := (ae_tendsto_atTop_and_isTransientWalk_of_mean_pos hX hpos).1
  refine ⟨h, lintegral_strictAscTime_lt_top hX h, ?_⟩
  rcases (lintegral_neg_lt_lintegral_pos_iff (aemeasurable_of_isRandomWalk hX 1)).1 hpos with
    ⟨hint, -⟩ | ⟨-, htop⟩
  · -- finite mean: Wald's equation for a measurable version
    have hE : ∫⁻ ω, ENNReal.ofReal (X 1 ω) ∂P - ∫⁻ ω, ENNReal.ofReal (-X 1 ω) ∂P =
        ENNReal.ofReal (∫ ω, X 1 ω ∂P) := by
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hint.lintegral_lt_top.ne, ENNReal.ofReal_toReal hneg.ne]
    obtain ⟨Y, hYm, hXY, hY⟩ := exists_measurable_isRandomWalk hX
    have hτ : ∀ᵐ ω ∂P, strictAscTime X 1 ω = strictAscTime Y 1 ω :=
      hXY.mono fun ω hω ↦ by simp only [strictAscTime, hω]
    have h1 : X 1 =ᵐ[P] Y 1 := hXY.mono fun ω hω ↦ hω 1
    have h2 := lintegral_height_aux hYm hY (hint.congr h1) (by
      filter_upwards [h, hXY] with ω h1 h2
      simpa only [h2] using h1)
    have e1 : ∫⁻ ω, ENNReal.ofReal (stoppedValue X (strictAscTime X 1) ω) ∂P =
        ∫⁻ ω, ENNReal.ofReal (stoppedValue Y (strictAscTime Y 1) ω) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hXY, hτ] with ω h3 h4
      simp only [stoppedValue, h4, h3]
    have e2 : ∫⁻ ω, (strictAscTime X 1 ω : ℝ≥0∞) ∂P = ∫⁻ ω, (strictAscTime Y 1 ω : ℝ≥0∞) ∂P :=
      lintegral_congr_ae (hτ.mono fun ω hω ↦ by simp only [hω])
    rw [hE, e1, e2, h2, integral_congr_ae h1]
  · -- infinite mean: both sides are infinite
    have h1 : ∫⁻ ω, ENNReal.ofReal (stoppedValue X (strictAscTime X 1) ω) ∂P = ∞ :=
      top_le_iff.1 (htop.symm.le.trans
        ((lintegral_pos_le_setLIntegral_height hX).trans (setLIntegral_le_lintegral _ _)))
    have h2 : 1 ≤ ∫⁻ ω, (strictAscTime X 1 ω : ℝ≥0∞) ∂P := by
      calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂P := by simp
        _ ≤ _ := lintegral_mono fun ω ↦ by
          have h3 : ((0 : ℕ) : ℕ∞) < strictAscTime X 1 ω :=
            (lt_ladderTime_one_iff _ _ 0).2 fun k hk hk' ↦ by omega
          have h4 : (1 : ℕ∞) ≤ strictAscTime X 1 ω := Order.one_le_iff_ne_zero.2 h3.ne'
          rw [← ENat.toENNReal_one]
          exact ENat.toENNReal_le.2 h4
    rw [h1, htop, ENNReal.top_sub hneg.ne, ENNReal.mul_top (zero_lt_one.trans_le h2).ne']

-- The proof does not use that `P` has mass `1`; the main statement has this binder.
set_option linter.unusedSectionVars false in
/-- [kallenberg2021], Proposition 12.15 (iii): let `X` be a real random walk with
`E X₁⁺ = E X₁⁻ = ∞`. Then `E X_{τ₁} = ∞` and `E X_{τ₁⁻} = -∞`, for the first strict ascending and
descending ladder times. The expectations are over the events `τ₁ < ∞` and `τ₁⁻ < ∞` only, where the
heights are positive and negative, almost surely. This is stronger than any version with an infinite
height at an infinite time. -/
theorem setLIntegral_ladderHeight_eq_top (hX : IsRandomWalk X P)
    (hpos : ∫⁻ ω, ENNReal.ofReal (X 1 ω) ∂P = ∞) (hneg : ∫⁻ ω, ENNReal.ofReal (-X 1 ω) ∂P = ∞) :
    ∫⁻ ω in {ω | strictAscTime X 1 ω < ⊤}, ENNReal.ofReal (stoppedValue X (strictAscTime X 1) ω) ∂P = ∞ ∧
      ∫⁻ ω in {ω | strictDescTime X 1 ω < ⊤},
        ENNReal.ofReal (-stoppedValue X (strictDescTime X 1) ω) ∂P = ∞ := by
  refine ⟨top_le_iff.1 (hpos ▸ lintegral_pos_le_setLIntegral_height hX), ?_⟩
  have h := lintegral_pos_le_setLIntegral_height (isRandomWalk_neg hX)
  have e : strictAscTime (fun k ω ↦ -X k ω) 1 = strictDescTime X 1 :=
    funext fun ω ↦ (descTime_eq_ascTime_neg X 1 ω).1.symm
  rw [hneg, e] at h
  exact top_le_iff.1 h

end Heights

end Kallenberg.Internal.RandomWalk
