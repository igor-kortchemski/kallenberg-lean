/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions

/-! # Auxiliary results: Calculus of exponential rates, and the forms of the principle

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.LargeDeviationChecks`.

The first part is a calculus of the exponential rates `limsup ε log a` and `liminf ε log a`, for a
family `a : ι → ℝ≥0∞` and a speed `ε` that tends to `0` from the right along any filter `l`,
possibly `⊥`. The main tools are `limsup_mul_log_le_iff` and `le_liminf_mul_log_iff`, which
translate bounds on rates into inequalities in `ℝ≥0∞`. The second part gives the equivalent forms of
the large deviation principle. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Kallenberg.Internal.LargeDeviations

/-! ### Inequalities for a fixed speed -/

section FixedSpeed

variable {e r : ℝ} {a b : ℝ≥0∞}

private lemma coe_div_eq_log (e r : ℝ) : (r : EReal) / (e : EReal) = ENNReal.log (ENNReal.ofReal (Real.exp (r / e))) := by
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, EReal.coe_div]

/-- For `e > 0` and a real `r`, `e log a ≤ r` means that `a ≤ exp (r / e)`. -/
theorem mul_log_le_iff (he : 0 < e) : (e : EReal) * ENNReal.log a ≤ (r : EReal) ↔ a ≤ ENNReal.ofReal (Real.exp (r / e)) := by
  rw [mul_comm, ← EReal.le_div_iff_mul_le (by exact_mod_cast he) (EReal.coe_ne_top e), coe_div_eq_log, ENNReal.log_le_log_iff]

/-- For `e > 0` and a real `r`, `e log a < r` means that `a < exp (r / e)`. -/
theorem mul_log_lt_iff (he : 0 < e) : (e : EReal) * ENNReal.log a < (r : EReal) ↔ a < ENNReal.ofReal (Real.exp (r / e)) := by
  rw [mul_comm, ← EReal.lt_div_iff (by exact_mod_cast he) (EReal.coe_ne_top e), coe_div_eq_log, ENNReal.log_lt_log_iff]

/-- For `e > 0` and a real `r`, `r ≤ e log a` means that `exp (r / e) ≤ a`. -/
theorem le_mul_log_iff (he : 0 < e) : (r : EReal) ≤ (e : EReal) * ENNReal.log a ↔ ENNReal.ofReal (Real.exp (r / e)) ≤ a := by
  rw [← not_lt, mul_log_lt_iff he, not_lt]

/-- For `e > 0` and a real `r`, `r < e log a` means that `exp (r / e) < a`. -/
theorem lt_mul_log_iff (he : 0 < e) : (r : EReal) < (e : EReal) * ENNReal.log a ↔ ENNReal.ofReal (Real.exp (r / e)) < a := by
  rw [← not_le, mul_log_le_iff he, not_le]

/-- For a fixed `e ≥ 0`, the function `a ↦ e log a` is monotone. -/
theorem monotone_mul_log (he : 0 ≤ e) : Monotone fun a : ℝ≥0∞ ↦ (e : EReal) * ENNReal.log a :=
  fun _ _ h ↦ mul_le_mul_of_nonneg_left (ENNReal.log_monotone h) (by exact_mod_cast he)

/-- For `e ≥ 0` and `a ≤ b`, `e log a ≤ e log b`. -/
theorem mul_log_le_mul_log (he : 0 ≤ e) (h : a ≤ b) : (e : EReal) * ENNReal.log a ≤ (e : EReal) * ENNReal.log b :=
  monotone_mul_log he h

end FixedSpeed

/-! ### Exponential rates along a filter -/

section Rates

variable {ι : Type*} {l : Filter ι} {ε : ι → ℝ} {a b c : ι → ℝ≥0∞}

/-- A speed that tends to `0` from the right is eventually positive. -/
theorem eventually_speed_pos (hε : Tendsto ε l (𝓝[>] 0)) : ∀ᶠ i in l, 0 < ε i :=
  hε.eventually self_mem_nhdsWithin

/-- The inverse of a speed that tends to `0` from the right tends to `∞`. -/
theorem tendsto_inv_speed_atTop (hε : Tendsto ε l (𝓝[>] 0)) : Tendsto (fun i ↦ (ε i)⁻¹) l atTop :=
  tendsto_inv_nhdsGT_zero.comp hε

/-- The speed `1 / n` tends to `0` from the right. -/
theorem tendsto_inv_natCast_nhdsGT_zero : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝[>] 0) :=
  tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop

/-- The rate `limsup ε log a` is at most `r` if and only if, for every real `s > r`, eventually
`a ≤ exp (s / ε)`. -/
theorem limsup_mul_log_le_iff (hε : Tendsto ε l (𝓝[>] 0)) {r : EReal} :
    limsup (fun i ↦ (ε i : EReal) * ENNReal.log (a i)) l ≤ r ↔
      ∀ s : ℝ, r < (s : EReal) → ∀ᶠ i in l, a i ≤ ENNReal.ofReal (Real.exp (s / ε i)) := by
  rw [limsup_le_iff']
  constructor
  · intro h s hs
    filter_upwards [h s hs, eventually_speed_pos hε] with i hi hi'
    exact (mul_log_le_iff hi').1 hi
  · intro h y hy
    obtain ⟨s, hs, hsy⟩ := EReal.lt_iff_exists_real_btwn.1 hy
    filter_upwards [h s hs, eventually_speed_pos hε] with i hi hi'
    exact ((mul_log_le_iff hi').2 hi).trans hsy.le

/-- The rate `liminf ε log a` is at least `r` if and only if, for every real `s < r`, eventually
`exp (s / ε) ≤ a`. -/
theorem le_liminf_mul_log_iff (hε : Tendsto ε l (𝓝[>] 0)) {r : EReal} :
    r ≤ liminf (fun i ↦ (ε i : EReal) * ENNReal.log (a i)) l ↔
      ∀ s : ℝ, (s : EReal) < r → ∀ᶠ i in l, ENNReal.ofReal (Real.exp (s / ε i)) ≤ a i := by
  rw [le_liminf_iff']
  constructor
  · intro h s hs
    filter_upwards [h s hs, eventually_speed_pos hε] with i hi hi'
    exact (le_mul_log_iff hi').1 hi
  · intro h y hy
    obtain ⟨s, hys, hs⟩ := EReal.lt_iff_exists_real_btwn.1 hy
    filter_upwards [h s hs, eventually_speed_pos hε] with i hi hi'
    exact hys.le.trans ((le_mul_log_iff hi').2 hi)

/-- The rate `limsup ε log a` is monotone in the family `a`, which only matters eventually. -/
theorem limsup_mul_log_mono (hε : Tendsto ε l (𝓝[>] 0)) (h : ∀ᶠ i in l, a i ≤ b i) :
    limsup (fun i ↦ (ε i : EReal) * ENNReal.log (a i)) l ≤ limsup (fun i ↦ (ε i : EReal) * ENNReal.log (b i)) l := by
  refine limsup_le_limsup ?_
  filter_upwards [h, eventually_speed_pos hε] with i hi hi'
  exact mul_log_le_mul_log hi'.le hi

/-- The rate `liminf ε log a` is monotone in the family `a`, which only matters eventually. -/
theorem liminf_mul_log_mono (hε : Tendsto ε l (𝓝[>] 0)) (h : ∀ᶠ i in l, a i ≤ b i) :
    liminf (fun i ↦ (ε i : EReal) * ENNReal.log (a i)) l ≤ liminf (fun i ↦ (ε i : EReal) * ENNReal.log (b i)) l := by
  refine liminf_le_liminf ?_
  filter_upwards [h, eventually_speed_pos hε] with i hi hi'
  exact mul_log_le_mul_log hi'.le hi

/-- A constant factor is absorbed by any increase of the exponent: if `s < t` and `C < ∞`,
eventually `C exp (s / ε) ≤ exp (t / ε)`. -/
theorem eventually_const_mul_exp_le (hε : Tendsto ε l (𝓝[>] 0)) {C : ℝ≥0∞} (hC : C ≠ ∞) {s t : ℝ} (hst : s < t) :
    ∀ᶠ i in l, C * ENNReal.ofReal (Real.exp (s / ε i)) ≤ ENNReal.ofReal (Real.exp (t / ε i)) := by
  have h : Tendsto (fun i ↦ Real.exp ((t - s) * (ε i)⁻¹)) l atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_inv_speed_atTop hε).const_mul_atTop (sub_pos.2 hst))
  filter_upwards [h.eventually_ge_atTop C.toReal] with i hi
  rw [← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add]
  congr 1
  ring

/-- If eventually `a ≤ C exp (r / ε)`, for a finite constant `C`, then `limsup ε log a ≤ r`. -/
theorem limsup_mul_log_le_of_eventually_le (hε : Tendsto ε l (𝓝[>] 0)) {C : ℝ≥0∞} (hC : C ≠ ∞) {r : ℝ}
    (h : ∀ᶠ i in l, a i ≤ C * ENNReal.ofReal (Real.exp (r / ε i))) :
    limsup (fun i ↦ (ε i : EReal) * ENNReal.log (a i)) l ≤ (r : EReal) := by
  refine (limsup_mul_log_le_iff hε).2 fun s hs ↦ ?_
  filter_upwards [h, eventually_const_mul_exp_le hε hC (EReal.coe_lt_coe_iff.1 hs)] with i hi hi'
  exact hi.trans hi'

/-- If eventually `C exp (r / ε) ≤ a`, for a constant `C > 0`, then `r ≤ liminf ε log a`. -/
theorem le_liminf_mul_log_of_eventually_le (hε : Tendsto ε l (𝓝[>] 0)) {C : ℝ≥0∞} (hC : C ≠ 0) {r : ℝ}
    (h : ∀ᶠ i in l, C * ENNReal.ofReal (Real.exp (r / ε i)) ≤ a i) :
    (r : EReal) ≤ liminf (fun i ↦ (ε i : EReal) * ENNReal.log (a i)) l := by
  refine (le_liminf_mul_log_iff hε).2 fun s hs ↦ ?_
  filter_upwards [h, eventually_const_mul_exp_le hε (ENNReal.inv_ne_top.2 hC) (EReal.coe_lt_coe_iff.1 hs)] with i hi hi'
  refine le_trans ?_ hi
  rwa [mul_comm, ← div_eq_mul_inv, ENNReal.div_le_iff_le_mul (Or.inl hC) (Or.inr (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'), mul_comm] at hi'

/-- A finite constant factor does not increase the rate `limsup ε log a`. -/
theorem limsup_mul_log_const_mul_le (hε : Tendsto ε l (𝓝[>] 0)) {C : ℝ≥0∞} (hC : C ≠ ∞) :
    limsup (fun i ↦ (ε i : EReal) * ENNReal.log (C * a i)) l ≤ limsup (fun i ↦ (ε i : EReal) * ENNReal.log (a i)) l := by
  refine (limsup_mul_log_le_iff hε).2 fun s hs ↦ ?_
  obtain ⟨u, hu, hus⟩ := EReal.lt_iff_exists_real_btwn.1 hs
  filter_upwards [(limsup_mul_log_le_iff hε).1 le_rfl u hu, eventually_const_mul_exp_le hε hC (EReal.coe_lt_coe_iff.1 hus)] with i hi hi'
  exact (mul_le_mul_right hi C).trans hi'

/-- A nonzero constant factor does not decrease the rate `liminf ε log a`. -/
theorem le_liminf_mul_log_const_mul (hε : Tendsto ε l (𝓝[>] 0)) {C : ℝ≥0∞} (hC : C ≠ 0) :
    liminf (fun i ↦ (ε i : EReal) * ENNReal.log (a i)) l ≤ liminf (fun i ↦ (ε i : EReal) * ENNReal.log (C * a i)) l := by
  refine (le_liminf_mul_log_iff hε).2 fun s hs ↦ ?_
  obtain ⟨u, hsu, hu⟩ := EReal.lt_iff_exists_real_btwn.1 hs
  filter_upwards [(le_liminf_mul_log_iff hε).1 le_rfl u hu,
    eventually_const_mul_exp_le hε (ENNReal.inv_ne_top.2 hC) (EReal.coe_lt_coe_iff.1 hsu)] with i hi hi'
  refine le_trans ?_ (mul_le_mul_right hi C)
  rwa [mul_comm, ← div_eq_mul_inv, ENNReal.div_le_iff_le_mul (Or.inl hC) (Or.inr (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'), mul_comm] at hi'

/-- The rate `limsup ε log (a + b)` of a sum is at most the maximum of the two rates. -/
theorem limsup_mul_log_add_le (hε : Tendsto ε l (𝓝[>] 0)) :
    limsup (fun i ↦ (ε i : EReal) * ENNReal.log (a i + b i)) l ≤
      max (limsup (fun i ↦ (ε i : EReal) * ENNReal.log (a i)) l) (limsup (fun i ↦ (ε i : EReal) * ENNReal.log (b i)) l) := by
  refine (limsup_mul_log_le_iff hε).2 fun s hs ↦ ?_
  obtain ⟨u, hu, hus⟩ := EReal.lt_iff_exists_real_btwn.1 hs
  filter_upwards [(limsup_mul_log_le_iff hε).1 (le_max_left _ _) u hu, (limsup_mul_log_le_iff hε).1 (le_max_right _ _) u hu,
    eventually_const_mul_exp_le hε (C := 2) ENNReal.ofNat_ne_top (EReal.coe_lt_coe_iff.1 hus)] with i hi hi' hi''
  exact ((add_le_add hi hi').trans_eq (two_mul _).symm).trans hi''

/-- The rate `limsup ε log (a + b)` of a sum is the maximum of the two rates. -/
theorem limsup_mul_log_add (hε : Tendsto ε l (𝓝[>] 0)) :
    limsup (fun i ↦ (ε i : EReal) * ENNReal.log (a i + b i)) l =
      max (limsup (fun i ↦ (ε i : EReal) * ENNReal.log (a i)) l) (limsup (fun i ↦ (ε i : EReal) * ENNReal.log (b i)) l) :=
  le_antisymm (limsup_mul_log_add_le hε)
    (max_le (limsup_mul_log_mono hε (.of_forall fun _ ↦ le_self_add)) (limsup_mul_log_mono hε (.of_forall fun _ ↦ le_add_self)))

/-- The rate `limsup ε log 0` is `-∞`. -/
theorem limsup_mul_log_zero (hε : Tendsto ε l (𝓝[>] 0)) :
    limsup (fun i ↦ (ε i : EReal) * ENNReal.log 0) l = ⊥ :=
  le_bot_iff.1 ((limsup_mul_log_le_iff hε).2 fun _ _ ↦ .of_forall fun _ ↦ zero_le)

/-- The rate of a finite sum is at most `r` if the rate of each term is at most `r`. -/
theorem limsup_mul_log_sum_le {κ : Type*} (hε : Tendsto ε l (𝓝[>] 0)) {t : Finset κ} {f : κ → ι → ℝ≥0∞} {r : EReal}
    (h : ∀ k ∈ t, limsup (fun i ↦ (ε i : EReal) * ENNReal.log (f k i)) l ≤ r) :
    limsup (fun i ↦ (ε i : EReal) * ENNReal.log (∑ k ∈ t, f k i)) l ≤ r := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, limsup_mul_log_zero hε, bot_le]
  | insert k t hk ih =>
    simp only [Finset.sum_insert hk]
    exact (limsup_mul_log_add_le hε).trans
      (max_le (h k (Finset.mem_insert_self k t)) (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))

/-- If `a ≤ b + c` and the rate of `c` is strictly below a lower bound `r` of the rate of `a`, then
`r` is a lower bound of the rate of `b`. -/
theorem le_liminf_mul_log_of_le_add (hε : Tendsto ε l (𝓝[>] 0)) {r : EReal} (h : ∀ᶠ i in l, a i ≤ b i + c i)
    (hc : limsup (fun i ↦ (ε i : EReal) * ENNReal.log (c i)) l < r) (ha : r ≤ liminf (fun i ↦ (ε i : EReal) * ENNReal.log (a i)) l) :
    r ≤ liminf (fun i ↦ (ε i : EReal) * ENNReal.log (b i)) l := by
  refine (le_liminf_mul_log_iff hε).2 fun s hs ↦ ?_
  obtain ⟨t, ht, htr⟩ := EReal.lt_iff_exists_real_btwn.1 (max_lt hs hc)
  obtain ⟨u, hu, hut⟩ := EReal.lt_iff_exists_real_btwn.1 ht
  have hsu : s < u := EReal.coe_lt_coe_iff.1 ((le_max_left _ _).trans_lt hu)
  filter_upwards [h, eventually_speed_pos hε, (le_liminf_mul_log_iff hε).1 ha t htr,
    (limsup_mul_log_le_iff hε).1 (le_max_right _ _) u hu,
    eventually_const_mul_exp_le hε (C := 2) ENNReal.ofNat_ne_top (EReal.coe_lt_coe_iff.1 hut)] with i h1 h2 h3 h4 h5
  have h6 : ENNReal.ofReal (Real.exp (u / ε i)) + ENNReal.ofReal (Real.exp (u / ε i)) ≤ b i + ENNReal.ofReal (Real.exp (u / ε i)) := by
    rw [← two_mul]
    exact (h5.trans h3).trans (h1.trans (add_le_add le_rfl h4))
  refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h6)
  exact div_le_div_of_nonneg_right hsu.le h2.le

end Rates

/-! ### Exponential rates of measures -/

section Measures

variable {ι S : Type*} [MeasurableSpace S] {μ : ι → Measure S} {ε : ι → ℝ} {l : Filter ι}

/-- The rate `limsup ε log μ(A)` increases with the set `A`. -/
theorem limsup_mul_log_measure_mono (hε : Tendsto ε l (𝓝[>] 0)) {A B : Set S} (h : A ⊆ B) :
    limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i A)) l ≤ limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i B)) l :=
  limsup_mul_log_mono (a := fun i ↦ μ i A) (b := fun i ↦ μ i B) hε (.of_forall fun _ ↦ measure_mono h)

/-- The rate `liminf ε log μ(A)` increases with the set `A`. -/
theorem liminf_mul_log_measure_mono (hε : Tendsto ε l (𝓝[>] 0)) {A B : Set S} (h : A ⊆ B) :
    liminf (fun i ↦ (ε i : EReal) * ENNReal.log (μ i A)) l ≤ liminf (fun i ↦ (ε i : EReal) * ENNReal.log (μ i B)) l :=
  liminf_mul_log_mono (a := fun i ↦ μ i A) (b := fun i ↦ μ i B) hε (.of_forall fun _ ↦ measure_mono h)

/-- The rate of a union of two sets is at most the maximum of the two rates. -/
theorem limsup_mul_log_measure_union_le (hε : Tendsto ε l (𝓝[>] 0)) (A B : Set S) :
    limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i (A ∪ B))) l ≤
      max (limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i A)) l) (limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i B)) l) :=
  (limsup_mul_log_mono hε (.of_forall fun _ ↦ measure_union_le A B)).trans (limsup_mul_log_add_le hε)

/-- The rate of a finite union of sets is at most `r` if the rate of each set is at most `r`. -/
theorem limsup_mul_log_measure_biUnion_finset_le {κ : Type*} (hε : Tendsto ε l (𝓝[>] 0)) {t : Finset κ} {A : κ → Set S} {r : EReal}
    (h : ∀ k ∈ t, limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i (A k))) l ≤ r) :
    limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i (⋃ k ∈ t, A k))) l ≤ r :=
  (limsup_mul_log_mono hε (.of_forall fun _ ↦ measure_biUnion_finset_le t A)).trans (limsup_mul_log_sum_le hε h)

/-- If every point of a compact set `K` has a neighbourhood, within `K`, whose rate is at most `r`,
then the rate of `K` is at most `r`. -/
theorem limsup_mul_log_measure_le_of_isCompact_of_nhdsWithin [TopologicalSpace S] (hε : Tendsto ε l (𝓝[>] 0)) {K : Set S} (hK : IsCompact K)
    {r : EReal} (h : ∀ x ∈ K, ∃ U ∈ 𝓝[K] x, limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i U)) l ≤ r) :
    limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i K)) l ≤ r := by
  refine hK.induction_on (p := fun A ↦ limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i A)) l ≤ r) ?_ ?_ ?_ h
  · simp only [measure_empty, limsup_mul_log_zero hε, bot_le]
  · exact fun A B hAB hB ↦ (limsup_mul_log_measure_mono hε hAB).trans hB
  · exact fun A B hA hB ↦ (limsup_mul_log_measure_union_le hε A B).trans (max_le hA hB)

/-- If every point of a compact set `K` has a neighbourhood whose rate is at most `r`, then the rate
of `K` is at most `r`. -/
theorem limsup_mul_log_measure_le_of_isCompact [TopologicalSpace S] (hε : Tendsto ε l (𝓝[>] 0)) {K : Set S} (hK : IsCompact K)
    {r : EReal} (h : ∀ x ∈ K, ∃ U ∈ 𝓝 x, limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i U)) l ≤ r) :
    limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i K)) l ≤ r :=
  limsup_mul_log_measure_le_of_isCompact_of_nhdsWithin hε hK fun x hx ↦
    let ⟨U, hU, hUr⟩ := h x hx
    ⟨U, mem_nhdsWithin_of_mem_nhds hU, hUr⟩

end Measures

/-! ### Infima of rates -/

section Infima

variable {S : Type*} {I : S → ℝ≥0∞}

/-- The number `-inf_A I` is at most `c` if and only if `-I x ≤ c` for every `x ∈ A`. -/
theorem neg_iInf_mem_le_iff {A : Set S} {c : EReal} :
    -((⨅ x ∈ A, I x : ℝ≥0∞) : EReal) ≤ c ↔ ∀ x ∈ A, -(I x : EReal) ≤ c := by
  constructor
  · intro h x hx
    exact (EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 (iInf₂_le x hx))).trans h
  · intro h
    rw [EReal.neg_le]
    have hc : -c ≤ ((-c).toENNReal : EReal) := by
      rw [EReal.coe_toENNReal_eq_max]
      exact le_max_right _ _
    refine hc.trans (EReal.coe_ennreal_le_coe_ennreal_iff.2 (le_iInf₂ fun x hx ↦ ?_))
    exact (EReal.toENNReal_le_toENNReal (EReal.neg_le.1 (h x hx))).trans_eq (EReal.toENNReal_coe)

/-- The number `-inf_A I` increases with the set `A`. -/
theorem neg_iInf_mem_mono {A B : Set S} (h : A ⊆ B) :
    -((⨅ x ∈ A, I x : ℝ≥0∞) : EReal) ≤ -((⨅ x ∈ B, I x : ℝ≥0∞) : EReal) :=
  EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 (biInf_mono h))

end Infima

/-! ### Forms of the large deviation principle -/

section Principle

variable {ι S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : ι → Measure S} {ε : ι → ℝ} {l : Filter ι} {I : S → ℝ≥0∞}

omit [TopologicalSpace S] in
private lemma mul_log_measure_congr {ν : ι → Measure S} {δ : ι → ℝ} (hμ : μ =ᶠ[l] ν) (hε : ε =ᶠ[l] δ) (A : Set S) :
    ∀ᶠ i in l, (ε i : EReal) * ENNReal.log (μ i A) = (δ i : EReal) * ENNReal.log (ν i A) := by
  filter_upwards [hμ, hε] with i h h'
  rw [h, h']

/-- The large deviation principle only depends on the eventual values of the laws and of the speed.
-/
theorem hasLargeDeviationPrinciple_congr {ν : ι → Measure S} {δ : ι → ℝ} (hμ : μ =ᶠ[l] ν) (hε : ε =ᶠ[l] δ) :
    HasLargeDeviationPrinciple μ ε l I ↔ HasLargeDeviationPrinciple ν δ l I := by
  have key {μ ν : ι → Measure S} {ε δ : ι → ℝ} (hμ : μ =ᶠ[l] ν) (hε : ε =ᶠ[l] δ) (h : HasLargeDeviationPrinciple μ ε l I) :
      HasLargeDeviationPrinciple ν δ l I :=
    ⟨h.tendsto_speed.congr' hε,
      fun G hG ↦ (h.le_liminf_of_isOpen G hG).trans_eq (liminf_congr (mul_log_measure_congr hμ hε G)),
      fun F hF ↦ (limsup_congr (mul_log_measure_congr hμ hε F)).symm.trans_le (h.limsup_le_of_isClosed F hF)⟩
  exact ⟨key hμ hε, key hμ.symm hε.symm⟩

/-- The weak large deviation principle only depends on the eventual values of the laws and of the
speed. -/
theorem hasWeakLargeDeviationPrinciple_congr {ν : ι → Measure S} {δ : ι → ℝ} (hμ : μ =ᶠ[l] ν) (hε : ε =ᶠ[l] δ) :
    HasWeakLargeDeviationPrinciple μ ε l I ↔ HasWeakLargeDeviationPrinciple ν δ l I := by
  have key {μ ν : ι → Measure S} {ε δ : ι → ℝ} (hμ : μ =ᶠ[l] ν) (hε : ε =ᶠ[l] δ) (h : HasWeakLargeDeviationPrinciple μ ε l I) :
      HasWeakLargeDeviationPrinciple ν δ l I :=
    ⟨h.tendsto_speed.congr' hε,
      fun G hG ↦ (h.le_liminf_of_isOpen G hG).trans_eq (liminf_congr (mul_log_measure_congr hμ hε G)),
      fun K hK ↦ (limsup_congr (mul_log_measure_congr hμ hε K)).symm.trans_le (h.limsup_le_of_isCompact K hK)⟩
  exact ⟨key hμ hε, key hμ.symm hε.symm⟩

/-- Step for the checks of `HasLargeDeviationPrinciple`: for a speed that tends to `0` from the
right, the principle holds iff both bounds of [kallenberg2021], formula (15) of Chapter 24, hold for
every Borel set. -/
theorem hasLargeDeviationPrinciple_iff_forall_measurableSet [BorelSpace S] (hε : Tendsto ε l (𝓝[>] 0)) :
    HasLargeDeviationPrinciple μ ε l I ↔
      ∀ B : Set S, MeasurableSet B →
        -((⨅ x ∈ interior B, I x : ℝ≥0∞) : EReal) ≤ liminf (fun i ↦ (ε i : EReal) * ENNReal.log (μ i B)) l ∧
          limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i B)) l ≤ -((⨅ x ∈ closure B, I x : ℝ≥0∞) : EReal) := by
  refine ⟨fun h B _ ↦ ⟨?_, ?_⟩, fun h ↦ ⟨hε, fun G hG ↦ ?_, fun F hF ↦ ?_⟩⟩
  · exact (h.le_liminf_of_isOpen _ isOpen_interior).trans (liminf_mul_log_measure_mono hε interior_subset)
  · exact (limsup_mul_log_measure_mono hε subset_closure).trans (h.limsup_le_of_isClosed _ isClosed_closure)
  · simpa only [hG.interior_eq] using (h G hG.measurableSet).1
  · simpa only [hF.closure_eq] using (h F hF.measurableSet).2

/-- The large deviation principle for the laws of random elements `ξ i` that are eventually almost
everywhere measurable, with both bounds written for each Borel set. -/
theorem hasLargeDeviationPrinciple_map_iff_of_eventually [BorelSpace S] {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} {ξ : ∀ i, Ω i → S} (hξ : ∀ᶠ i in l, AEMeasurable (ξ i) (P i)) (hε : Tendsto ε l (𝓝[>] 0)) :
    HasLargeDeviationPrinciple (fun i ↦ (P i).map (ξ i)) ε l I ↔
      ∀ B : Set S, MeasurableSet B →
        -((⨅ x ∈ interior B, I x : ℝ≥0∞) : EReal) ≤ liminf (fun i ↦ (ε i : EReal) * ENNReal.log (P i {ω | ξ i ω ∈ B})) l ∧
          limsup (fun i ↦ (ε i : EReal) * ENNReal.log (P i {ω | ξ i ω ∈ B})) l ≤ -((⨅ x ∈ closure B, I x : ℝ≥0∞) : EReal) := by
  rw [hasLargeDeviationPrinciple_iff_forall_measurableSet hε]
  refine forall₂_congr fun B hB ↦ ?_
  have h : ∀ᶠ i in l, (ε i : EReal) * ENNReal.log ((P i).map (ξ i) B) = (ε i : EReal) * ENNReal.log (P i {ω | ξ i ω ∈ B}) := by
    filter_upwards [hξ] with i hi
    rw [Measure.map_apply_of_aemeasurable hi hB]
    rfl
  rw [liminf_congr h, limsup_congr h]

/-- Check of `HasLargeDeviationPrinciple`: for random elements `ξ i`, it is condition (15) of the
book, for all Borel sets `B`. -/
theorem hasLargeDeviationPrinciple_map_iff [BorelSpace S] {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
    {ξ : ∀ i, Ω i → S} (hξ : ∀ i, AEMeasurable (ξ i) (P i)) (hε : Tendsto ε l (𝓝[>] 0)) :
    HasLargeDeviationPrinciple (fun i ↦ (P i).map (ξ i)) ε l I ↔
      ∀ B : Set S, MeasurableSet B →
        -((⨅ x ∈ interior B, I x : ℝ≥0∞) : EReal) ≤ liminf (fun i ↦ (ε i : EReal) * ENNReal.log (P i {ω | ξ i ω ∈ B})) l ∧
          limsup (fun i ↦ (ε i : EReal) * ENNReal.log (P i {ω | ξ i ω ∈ B})) l ≤ -((⨅ x ∈ closure B, I x : ℝ≥0∞) : EReal) :=
  hasLargeDeviationPrinciple_map_iff_of_eventually (.of_forall hξ) hε

/-- Check of `HasLargeDeviationPrinciple`: the case of the book for a family with a parameter
`ε → 0`, `ε > 0`. -/
theorem hasLargeDeviationPrinciple_map_nhdsGT_zero_iff [BorelSpace S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℝ → Ω → S}
    (hξ : ∀ ε, 0 < ε → AEMeasurable (ξ ε) P) :
    HasLargeDeviationPrinciple (fun ε ↦ P.map (ξ ε)) (fun ε ↦ ε) (𝓝[>] 0) I ↔
      ∀ B : Set S, MeasurableSet B →
        -((⨅ x ∈ interior B, I x : ℝ≥0∞) : EReal) ≤ liminf (fun ε : ℝ ↦ (ε : EReal) * ENNReal.log (P {ω | ξ ε ω ∈ B})) (𝓝[>] 0) ∧
          limsup (fun ε : ℝ ↦ (ε : EReal) * ENNReal.log (P {ω | ξ ε ω ∈ B})) (𝓝[>] 0) ≤ -((⨅ x ∈ closure B, I x : ℝ≥0∞) : EReal) :=
  hasLargeDeviationPrinciple_map_iff_of_eventually (Ω := fun _ ↦ Ω) (m := fun _ ↦ m) (P := fun _ ↦ P)
    (eventually_mem_nhdsWithin.mono hξ) tendsto_id

/-- Check of `HasLargeDeviationPrinciple`: the case of the book for a sequence, with the factor
`1 / n`. -/
theorem hasLargeDeviationPrinciple_map_atTop_iff [BorelSpace S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → S}
    (hξ : ∀ n, AEMeasurable (ξ n) P) :
    HasLargeDeviationPrinciple (fun n ↦ P.map (ξ n)) (fun n ↦ (n : ℝ)⁻¹) atTop I ↔
      ∀ B : Set S, MeasurableSet B →
        -((⨅ x ∈ interior B, I x : ℝ≥0∞) : EReal) ≤
            liminf (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P {ω | ξ n ω ∈ B})) atTop ∧
          limsup (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P {ω | ξ n ω ∈ B})) atTop ≤
            -((⨅ x ∈ closure B, I x : ℝ≥0∞) : EReal) :=
  hasLargeDeviationPrinciple_map_iff (Ω := fun _ ↦ Ω) (m := fun _ ↦ m) (P := fun _ ↦ P) hξ tendsto_inv_natCast_nhdsGT_zero

/-- A large deviation principle is inherited by every family of indices that tends to `l`: by
sequences `ε_n → 0`, and after a change of the parameter such as `ε = δ²`. -/
theorem hasLargeDeviationPrinciple_comp {κ : Type*} {l' : Filter κ} {u : κ → ι} (h : HasLargeDeviationPrinciple μ ε l I) (hu : Tendsto u l' l) :
    HasLargeDeviationPrinciple (fun k ↦ μ (u k)) (fun k ↦ ε (u k)) l' I :=
  ⟨h.tendsto_speed.comp hu, fun G hG ↦ (h.le_liminf_of_isOpen G hG).trans (liminf_le_liminf_of_le hu),
    fun F hF ↦ (limsup_le_limsup_of_le hu).trans (h.limsup_le_of_isClosed F hF)⟩

/-- The large deviation principle implies the weak one, in a Hausdorff space. -/
theorem hasWeakLargeDeviationPrinciple_of_hasLargeDeviationPrinciple [T2Space S] (h : HasLargeDeviationPrinciple μ ε l I) :
    HasWeakLargeDeviationPrinciple μ ε l I :=
  ⟨h.tendsto_speed, h.le_liminf_of_isOpen, fun K hK ↦ h.limsup_le_of_isClosed K hK.isClosed⟩

end Principle

end Kallenberg.Internal.LargeDeviations
