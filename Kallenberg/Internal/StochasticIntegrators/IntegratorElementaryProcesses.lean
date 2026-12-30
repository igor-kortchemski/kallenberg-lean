/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Exchangeability.BridgePartitions
public import Kallenberg.Internal.Semimartingales.ElementaryProcesses
public import Kallenberg.Internal.Semimartingales.ElementaryMeanSquareIntegrals

/-! # Step processes and elementary processes

The values of a step process in terms of its coefficients, and constructions of elementary processes
together with their elementary integrals: linear combinations, the indicator of `(0, τ]` for an
optional time `τ` with finitely many values, and sums over the intervals of a fixed partition. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticIntegrators

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-! ### Values and coefficients of a step process -/

/-- The coefficients of a step process are measurable for the σ-field of the whole space. -/
theorem measurable_stepProcess_coeff (V : StepProcess 𝓕) (k : Fin V.length) : Measurable (V.coeff k) :=
  (V.measurable_coeff k).mono (fun _ h ↦ h.1) le_rfl

/-- The values of a step process at a fixed time are measurable for the σ-field of the whole space.
-/
theorem measurable_toProcess_apply (V : StepProcess 𝓕) (t : ℝ≥0) : Measurable (V.toProcess t) := by
  change Measurable (fun ω ↦ ∑ k : Fin V.length,
    {ω | V.time k.castSucc ω < (t : WithTop ℝ≥0) ∧ (t : WithTop ℝ≥0) ≤ V.time k.succ ω}.indicator
      (V.coeff k) ω)
  refine Finset.measurable_sum _ fun k _ ↦ (measurable_stepProcess_coeff V k).indicator ?_
  exact 𝓕.le t _ (((V.isStoppingTime k.castSucc).measurableSet_lt t).inter
    ((V.isStoppingTime k.succ).measurableSet_ge t))

/-- On the interval `(τ_k, τ_{k+1}]`, a step process is equal to its coefficient of index `k`. -/
theorem toProcess_eq_coeff (V : StepProcess 𝓕) (k : Fin V.length) {t : ℝ≥0} {ω : Ω}
    (h₁ : V.time k.castSucc ω < t) (h₂ : t ≤ V.time k.succ ω) : V.toProcess t ω = V.coeff k ω := by
  rw [StepProcess.toProcess, Finset.sum_eq_single k]
  · exact Set.indicator_of_mem (show ω ∈ {ω | V.time k.castSucc ω < t ∧ t ≤ V.time k.succ ω} from ⟨h₁, h₂⟩) _
  · intro j _ hj
    refine Set.indicator_of_notMem (fun hω ↦ ?_) _
    obtain ⟨h₃, h₄⟩ : V.time j.castSucc ω < t ∧ t ≤ V.time j.succ ω := hω
    rcases lt_or_gt_of_ne hj with hj | hj
    · exact ((h₄.trans (V.mono ω (Fin.succ_le_castSucc_iff.2 hj))).trans_lt h₁).false
    · exact (h₃.trans_le (h₂.trans (V.mono ω (Fin.succ_le_castSucc_iff.2 hj)))).false
  · exact fun h ↦ absurd (Finset.mem_univ k) h

/-- The value of a step process at a time `t` is `0`, or it is the coefficient of the interval
`(τ_k, τ_{k+1}]` that contains `t`. -/
theorem toProcess_eq_zero_or_exists_eq_coeff (V : StepProcess 𝓕) (t : ℝ≥0) (ω : Ω) :
    V.toProcess t ω = 0 ∨
      ∃ k : Fin V.length, V.time k.castSucc ω < V.time k.succ ω ∧ V.toProcess t ω = V.coeff k ω := by
  by_cases h : ∃ k : Fin V.length, V.time k.castSucc ω < t ∧ t ≤ V.time k.succ ω
  · obtain ⟨k, h₁, h₂⟩ := h
    exact .inr ⟨k, h₁.trans_le h₂, toProcess_eq_coeff V k h₁ h₂⟩
  · refine .inl ?_
    rw [StepProcess.toProcess]
    exact Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem
      (s := {ω | V.time k.castSucc ω < (t : WithTop ℝ≥0) ∧ (t : WithTop ℝ≥0) ≤ V.time k.succ ω}) (fun hk ↦ h ⟨k, hk⟩) _

/-- A bound for all coefficients of a step process is a bound for its values. -/
theorem abs_toProcess_le_of_abs_coeff_le (V : StepProcess 𝓕) {c : ℝ} (hc : 0 ≤ c)
    (hcoef : ∀ k ω, |V.coeff k ω| ≤ c) (t : ℝ≥0) (ω : Ω) : |V.toProcess t ω| ≤ c := by
  obtain h | ⟨k, -, h⟩ := toProcess_eq_zero_or_exists_eq_coeff V t ω
  · rwa [h, abs_zero]
  · exact h ▸ hcoef k ω

/-- If the times of a step process are fixed numbers `a_k`, and `a_k < a_{k+1}`, then the
coefficient of index `k` is the value of the process at a fixed time. -/
theorem exists_forall_toProcess_eq_coeff {V : StepProcess 𝓕} {a : Fin (V.length + 1) → WithTop ℝ≥0}
    (ha : ∀ k ω, V.time k ω = a k) (k : Fin V.length) (hk : a k.castSucc < a k.succ) :
    ∃ t : ℝ≥0, ∀ ω, V.toProcess t ω = V.coeff k ω := by
  obtain ⟨t, h₁, h₂⟩ : ∃ t : ℝ≥0, a k.castSucc < t ∧ t ≤ a k.succ := by
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 hk.ne_top
    rw [← hu] at hk ⊢
    cases hb : a k.succ with
    | top => exact ⟨u + 1, WithTop.coe_lt_coe.2 (lt_add_one u), le_top⟩
    | coe v => exact ⟨v, hb ▸ hk, le_rfl⟩
  exact ⟨t, fun ω ↦ toProcess_eq_coeff V k (by rwa [ha]) (by rwa [ha])⟩

/-! ### Linear combinations -/

/-- A constant multiple of an elementary process is an elementary process, and its elementary
integral is the multiple of the integral. -/
theorem exists_isElementary_integral_eq_const_mul (V : StepProcess 𝓕) (hV : V.IsElementary) (r : ℝ) :
    ∃ U : StepProcess 𝓕, U.IsElementary ∧ (∀ (t : ℝ≥0) (ω : Ω), U.toProcess t ω = r * V.toProcess t ω) ∧
      ∀ (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω), U.integral X t ω = r * V.integral X t ω := by
  let U : StepProcess 𝓕 :=
    { V with
      coeff := fun k ω ↦ r * V.coeff k ω
      measurable_coeff := fun k ↦ (V.measurable_coeff k).const_mul r }
  have hproc (t : ℝ≥0) (ω : Ω) : U.toProcess t ω = r * V.toProcess t ω := by
    rw [toProcess_eq_sum_sub, toProcess_eq_sum_sub, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
  obtain ⟨C, hC⟩ := hV.bounded
  refine ⟨U, ⟨hV.exists_time_eq, |r| * C, fun t ω ↦ ?_⟩, hproc, fun X t ω ↦ ?_⟩
  · rw [hproc, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC t ω) (abs_nonneg r)
  · rw [StepProcess.integral, StepProcess.integral, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _

/-- A linear combination of two elementary processes is an elementary process, and its elementary
integral is the linear combination of the integrals. -/
theorem exists_isElementary_eq_const_mul_add_const_mul [Nonempty Ω] (V W : StepProcess 𝓕)
    (hV : V.IsElementary) (hW : W.IsElementary) (a b : ℝ) :
    ∃ U : StepProcess 𝓕, U.IsElementary ∧
      (∀ (t : ℝ≥0) (ω : Ω), U.toProcess t ω = a * V.toProcess t ω + b * W.toProcess t ω) ∧
      ∀ (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω),
        U.integral X t ω = a * V.integral X t ω + b * W.integral X t ω := by
  obtain ⟨V', hV', hVp, hVi⟩ := exists_isElementary_integral_eq_const_mul V hV a
  obtain ⟨W', hW', hWp, hWi⟩ := exists_isElementary_integral_eq_const_mul W hW b
  obtain ⟨U, hU, hUp⟩ := Kallenberg.Internal.Semimartingales.exists_isElementary_eq_add V' W' hV' hW'
  obtain ⟨D, -, hDp, hDi⟩ := Kallenberg.Internal.Semimartingales.exists_stepProcess_eq_sub_of_isElementary hU hW'
  refine ⟨U, hU, fun t ω ↦ by rw [hUp, hVp, hWp], fun X t ω ↦ ?_⟩
  have h := stepProcess_integral_congr D V' X (ω := ω) (fun s ↦ by rw [hDp, hUp, add_sub_cancel_right]) t
  rw [hDi, hVi, hWi] at h
  linarith

/-! ### Indicators of intervals -/

/-- For an optional time `τ` with finitely many values, the indicator of `(0, τ]` is an elementary
process, and its elementary integral with respect to `X` is `X_{t ∧ τ} - X_0`. -/
theorem exists_isElementary_eq_indicator_optionalTime {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) (hfin : (Set.range τ).Finite) :
    ∃ V : StepProcess 𝓕, V.IsElementary ∧ (∀ (t : ℝ≥0) (ω : Ω), |V.toProcess t ω| ≤ 1) ∧
      (∀ (t : ℝ≥0) (ω : Ω), V.toProcess t ω =
        if 0 < (t : WithTop ℝ≥0) ∧ (t : WithTop ℝ≥0) ≤ τ ω then 1 else 0) ∧
      ∀ (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω), V.integral X t ω = stoppedProcess X τ t ω - X 0 ω := by
  classical
  -- the times are `0` and the values of `τ`, in increasing order; the coefficient on `(e k, e (k + 1)]` is the indicator of `{e k < τ}`
  let s : Finset (WithTop ℝ≥0) := insert 0 hfin.toFinset
  obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero_of_mem (Finset.mem_insert_self _ _))
  let e : Fin (n + 1) ↪o WithTop ℝ≥0 := s.orderEmbOfFin hn
  have hmem {c : WithTop ℝ≥0} (hc : c ∈ s) : ∃ i, e i = c := by
    have h : c ∈ Set.range (s.orderEmbOfFin hn) := by rwa [Finset.range_orderEmbOfFin]
    exact h
  have h0 : e 0 = 0 := by
    obtain ⟨i, hi⟩ := hmem (Finset.mem_insert_self _ _)
    exact le_antisymm ((e.monotone (Fin.zero_le i)).trans_eq hi) bot_le
  have hτmem (ω : Ω) : ∃ i, e i = τ ω :=
    hmem (Finset.mem_insert_of_mem (hfin.mem_toFinset.2 (Set.mem_range_self ω)))
  have hlast (ω : Ω) : min (e (Fin.last n)) (τ ω) = τ ω := by
    obtain ⟨i, hi⟩ := hτmem ω
    exact min_eq_right (hi ▸ e.monotone (Fin.le_last i))
  have hle (k : Fin n) : e k.castSucc ≤ e k.succ := e.monotone k.castSucc_le_succ
  have hsucc (k : Fin n) {ω : Ω} (h : e k.castSucc < τ ω) : e k.succ ≤ τ ω := by
    obtain ⟨i, hi⟩ := hτmem ω
    rw [← hi] at h ⊢
    exact e.monotone (Fin.castSucc_lt_iff_succ_le.1 (e.lt_iff_lt.1 h))
  have he (i : Fin (n + 1)) : IsStoppingTime 𝓕 fun _ : Ω ↦ e i := fun _ ↦ MeasurableSet.const _
  have hamb {c : WithTop ℝ≥0} (hc : IsStoppingTime 𝓕 fun _ : Ω ↦ c) {u : ℝ≥0} (h : (u : WithTop ℝ≥0) = c) :
      hc.ambientSpace = 𝓕 u := by
    subst h
    exact ambientSpace_isStoppingTime_const _
  let V : StepProcess 𝓕 :=
    { length := n
      time := fun i _ ↦ e i
      coeff := fun k ↦ {ω | e k.castSucc < τ ω}.indicator fun _ ↦ 1
      isStoppingTime := he
      mono := fun _ ↦ e.monotone
      measurable_coeff := fun k ↦ by
        obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 (e.strictMono k.castSucc_lt_succ).ne_top
        rw [hamb (he k.castSucc) hu, ← hu]
        exact measurable_const.indicator (hτ.measurableSet_gt u) }
  have hval (t : ℝ≥0) (ω : Ω) : V.toProcess t ω =
      if 0 < (t : WithTop ℝ≥0) ∧ (t : WithTop ℝ≥0) ≤ τ ω then 1 else 0 := by
    let g : Fin (n + 1) → ℝ := fun i ↦ if (t : WithTop ℝ≥0) ≤ min (e i) (τ ω) then 1 else 0
    have hg : V.toProcess t ω = ∑ k : Fin n, (g k.succ - g k.castSucc) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [V, g, Set.indicator_apply, Set.mem_ofPred_eq]
      by_cases h : e k.castSucc < τ ω
      · rw [min_eq_left (hsucc k h), min_eq_left h.le, ite_eq_left h]
        by_cases h₁ : (t : WithTop ℝ≥0) ≤ e k.castSucc
        · rw [ite_eq_right fun h₂ ↦ (h₂.1.trans_le h₁).false, ite_eq_left (h₁.trans (hle k)), ite_eq_left h₁, sub_self]
        · simp only [not_le.1 h₁, h₁, true_and, ite_false, sub_zero]
      · rw [min_eq_right ((not_lt.1 h).trans (hle k)), min_eq_right (not_lt.1 h), ite_eq_right h, ite_self, sub_self]
    rw [hg, Kallenberg.Internal.Exchangeability.sum_succ_sub_castSucc]
    simp only [g, h0, hlast]
    rw [min_eq_left (show (0 : WithTop ℝ≥0) ≤ τ ω from bot_le)]
    by_cases ht : (t : WithTop ℝ≥0) ≤ 0
    · rw [ite_eq_left ht, ite_eq_left (ht.trans bot_le), ite_eq_right fun h ↦ (h.1.trans_le ht).false, sub_self]
    · simp only [not_le.1 ht, ht, true_and, ite_false, sub_zero]
  have hone (t : ℝ≥0) (ω : Ω) : |V.toProcess t ω| ≤ 1 := by
    rw [hval]
    split_ifs <;> norm_num
  refine ⟨V, ⟨fun i ↦ ⟨e i, fun _ ↦ rfl⟩, 1, hone⟩, hone, hval, fun X t ω ↦ ?_⟩
  let g : Fin (n + 1) → ℝ := fun i ↦ stoppedProcess X (fun _ ↦ min (e i) (τ ω)) t ω
  have hg : V.integral X t ω = ∑ k : Fin n, (g k.succ - g k.castSucc) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [V, g, Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases h : e k.castSucc < τ ω
    · rw [min_eq_left (hsucc k h), min_eq_left h.le, ite_eq_left h, one_mul]
    · rw [min_eq_right ((not_lt.1 h).trans (hle k)), min_eq_right (not_lt.1 h), ite_eq_right h, zero_mul, sub_self]
  rw [hg, Kallenberg.Internal.Exchangeability.sum_succ_sub_castSucc]
  simp only [g, h0, hlast]
  rw [min_eq_left (show (0 : WithTop ℝ≥0) ≤ τ ω from bot_le)]
  exact congrArg₂ (· - ·) (stoppedProcess_congr_time rfl t) (stoppedProcess_eq_of_ge (WithTop.coe_le_coe.2 zero_le))

/-- For fixed times `t_0 < ⋯ < t_n` and bounded variables `e_k`, measurable at time `t_k`, the
process `∑_k e_k 1_{(t_k, t_{k+1}]}` is elementary, and it has the same bound as the variables. The
last assertion gives its elementary integral. -/
theorem exists_isElementary_eq_sum_indicator_Ioc {n : ℕ} (t : Fin (n + 1) → ℝ≥0)
    (ht : StrictMono t) (e : Fin n → Ω → ℝ) (he : ∀ k, Measurable[𝓕 (t k.castSucc)] (e k)) {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ k ω, |e k ω| ≤ C) :
    ∃ V : StepProcess 𝓕, V.IsElementary ∧ (∀ (s : ℝ≥0) (ω : Ω), |V.toProcess s ω| ≤ C) ∧
      (∀ (s : ℝ≥0) (ω : Ω), V.toProcess s ω =
        ∑ k : Fin n, (Set.Ioc (t k.castSucc) (t k.succ)).indicator (fun _ ↦ e k ω) s) ∧
      ∀ (X : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω), V.integral X s ω =
        ∑ k : Fin n, e k ω *
          (stoppedProcess X (fun _ ↦ (t k.succ : WithTop ℝ≥0)) s ω -
            stoppedProcess X (fun _ ↦ (t k.castSucc : WithTop ℝ≥0)) s ω) := by
  let V : StepProcess 𝓕 :=
    { length := n
      time := fun k _ ↦ (t k : WithTop ℝ≥0)
      coeff := e
      isStoppingTime := fun k ↦ isStoppingTime_const 𝓕 (t k)
      mono := fun _ k l hkl ↦ WithTop.coe_le_coe.2 (ht.monotone hkl)
      measurable_coeff := fun k ↦ by
        rw [ambientSpace_isStoppingTime_const]
        exact he k }
  have hbound (s : ℝ≥0) (ω : Ω) : |V.toProcess s ω| ≤ C := abs_toProcess_le_of_abs_coeff_le V hC₀ hC s ω
  refine ⟨V, ⟨fun k ↦ ⟨t k, fun _ ↦ rfl⟩, C, hbound⟩, hbound, fun s ω ↦ ?_, fun X s ω ↦ rfl⟩
  simp only [StepProcess.toProcess, V, Set.indicator_apply, Set.mem_Ioc, Set.mem_ofPred_eq,
    WithTop.coe_lt_coe, WithTop.coe_le_coe]

end Kallenberg.Internal.StochasticIntegrators
