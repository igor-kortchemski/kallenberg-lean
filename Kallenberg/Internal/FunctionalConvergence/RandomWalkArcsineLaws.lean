/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.Internal.FunctionalConvergence.DonskerInvariancePrinciple
public import Kallenberg.Internal.FunctionalConvergence.PathFunctionalMeasurability
public import Kallenberg.Internal.FunctionalConvergence.OccupationMaximumContinuity
public import Kallenberg.Internal.FunctionalConvergence.LastOppositeTimeContinuity
public import Kallenberg.Internal.Brownian.BrownianMotion
public import Kallenberg.Internal.Brownian.BrownianPathProperties
public import Kallenberg.Internal.Brownian.Suprema
public import Kallenberg.Internal.Brownian.ArcsineLaw
public import Kallenberg.Internal.Brownian.OccupationTime
public import Kallenberg.Internal.RandomWalk.FirstMaximum

/-! # Auxiliary results: three arcsine laws for random walks with finite variance

Lemmas for the proofs of the statements of
`Kallenberg.FunctionalConvergence.FunctionalLimitTheorems`.

* The three functionals of [kallenberg2021], Lemma 22.12, at a step path `t ↦ c * s ⌊n t⌋`: they are
  equal to the three discrete times of the sequence `s`, up to `1 / n`.
* The three functionals are almost surely continuous at a Brownian path, and have there the arcsine
  law.
* The three arcsine laws for random walks, by the functional central limit theorem. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.FunctionalConvergence

/-! ### The functionals at a step path -/

section StepPath

variable {n : ℕ} {c : ℝ} {s : ℕ → ℝ} {x : CadlagMap I ℝ}

private lemma floor_mul_le (n : ℕ) (t : I) : ⌊(n : ℝ) * (t : ℝ)⌋₊ ≤ n :=
  Nat.floor_le_of_le (mul_le_of_le_one_right n.cast_nonneg t.2.2)

private noncomputable def gridTime (n k : ℕ) (h : k ≤ n) : I :=
  ⟨(k : ℝ) / n, by positivity, div_le_one_of_le₀ (by exact_mod_cast h) n.cast_nonneg⟩

private lemma floor_mul_gridTime (hn : 0 < n) {k : ℕ} (h : k ≤ n) :
    ⌊(n : ℝ) * (gridTime n k h : ℝ)⌋₊ = k := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [gridTime, mul_div_cancel₀ _ hn', Nat.floor_natCast]

private lemma floor_mul_one (n : ℕ) : ⌊(n : ℝ) * ((1 : I) : ℝ)⌋₊ = n := by simp

private lemma measurableSet_floor_eq (n k : ℕ) : MeasurableSet {t : I | ⌊(n : ℝ) * (t : ℝ)⌋₊ = k} :=
  (Nat.measurable_floor.comp (measurable_subtype_coe.const_mul (n : ℝ))) (measurableSet_singleton k)

private lemma measureReal_floor_eq_of_lt {k : ℕ} (h : k < n) :
    volume.real {t : I | ⌊(n : ℝ) * (t : ℝ)⌋₊ = k} = (n : ℝ)⁻¹ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt h
  have e : {t : I | ⌊(n : ℝ) * (t : ℝ)⌋₊ = k} = Set.Ico (gridTime n k h.le) (gridTime n (k + 1) h) := by
    ext t
    change ⌊(n : ℝ) * (t : ℝ)⌋₊ = k ↔ (k : ℝ) / n ≤ t ∧ (t : ℝ) < ((k + 1 : ℕ) : ℝ) / n
    rw [Nat.floor_eq_iff (mul_nonneg hn.le t.2.1), div_le_iff₀ hn, lt_div_iff₀ hn, mul_comm (t : ℝ)]
    push_cast
    rfl
  rw [e, measureReal_def, unitInterval.volume_Ico]
  have h1 : ((gridTime n (k + 1) h : I) : ℝ) - (gridTime n k h.le : I) = (n : ℝ)⁻¹ := by
    simp only [gridTime]
    push_cast
    field_simp
    ring
  rw [h1, ENNReal.toReal_ofReal (inv_nonneg.2 hn.le)]

private lemma measureReal_floor_eq_self (hn : 0 < n) :
    volume.real {t : I | ⌊(n : ℝ) * (t : ℝ)⌋₊ = n} = 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : {t : I | ⌊(n : ℝ) * (t : ℝ)⌋₊ = n} ⊆ {1} := by
    intro t ht
    have h1 := (Nat.floor_eq_iff (mul_nonneg hn'.le t.2.1)).1 ht
    refine Set.mem_singleton_iff.2 (le_antisymm t.2.2 ?_)
    change (1 : ℝ) ≤ t
    exact le_of_mul_le_mul_left (by linarith [h1.1]) hn'
  rw [measureReal_def, measure_mono_null h (measure_singleton _), ENNReal.toReal_zero]

/-- The time spent in `(0, ∞)` by a step path `t ↦ c * s ⌊n t⌋`, `c > 0`, is the proportion of the
indices `k < n` with `s k > 0`. -/
theorem positiveTime_eq_of_step (hn : 0 < n) (hc : 0 < c) (hx : ∀ t : I, x t = c * s ⌊(n : ℝ) * (t : ℝ)⌋₊) :
    x.positiveTime = ∑ k ∈ Finset.range n, if 0 < s k then (n : ℝ)⁻¹ else 0 := by
  classical
  have e : {t : I | 0 < x t} =
      ⋃ k ∈ (Finset.range (n + 1)).filter fun k ↦ 0 < s k, {t : I | ⌊(n : ℝ) * (t : ℝ)⌋₊ = k} := by
    ext t
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_range, exists_prop]
    change 0 < x t ↔ _
    rw [hx, mul_pos_iff_of_pos_left hc]
    constructor
    · exact fun h ↦ ⟨_, ⟨Nat.lt_succ_of_le (floor_mul_le n t), h⟩, rfl⟩
    · rintro ⟨k, ⟨-, hk⟩, h⟩
      have h' : ⌊(n : ℝ) * (t : ℝ)⌋₊ = k := h
      rwa [h']
  rw [CadlagMap.positiveTime, e, measureReal_biUnion_finset ?_ fun k _ ↦ measurableSet_floor_eq n k,
    Finset.sum_filter, Finset.sum_range_succ, measureReal_floor_eq_self hn, ite_self, add_zero]
  · exact Finset.sum_congr rfl fun k hk ↦ by rw [measureReal_floor_eq_of_lt (Finset.mem_range.1 hk)]
  · intro i _ j _ hij
    exact Set.disjoint_left.2 fun t (hi : _ = i) (hj : _ = j) ↦ hij (hi.symm.trans hj)

private lemma inv_mul_card_eq_sum (s : ℕ → ℝ) (a : ℝ) (n : ℕ) :
    a * (((Finset.Icc 1 n).filter fun k ↦ 0 < s k).card : ℝ) =
      ∑ k ∈ Finset.range n, if 0 < s (k + 1) then a else 0 := by
  have h : ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, if 0 < s k then a else 0) =
      ∑ k ∈ Finset.range n, if 0 < s (k + 1) then a else 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), Finset.sum_range_succ, ih]
  rw [← h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The time spent in `(0, ∞)` by a step path `t ↦ c * s ⌊n t⌋`, `c > 0`, differs by at most `1 / n`
from the proportion of the indices `1 ≤ k ≤ n` with `s k > 0`. -/
theorem abs_card_sub_positiveTime_le (hn : 0 < n) (hc : 0 < c) (hx : ∀ t : I, x t = c * s ⌊(n : ℝ) * (t : ℝ)⌋₊) :
    |(n : ℝ)⁻¹ * (((Finset.Icc 1 n).filter fun k ↦ 0 < s k).card : ℝ) - x.positiveTime| ≤ (n : ℝ)⁻¹ := by
  rw [positiveTime_eq_of_step hn hc hx, inv_mul_card_eq_sum]
  have h := (Finset.sum_range_succ (fun k ↦ if 0 < s k then (n : ℝ)⁻¹ else 0) n).symm.trans
    (Finset.sum_range_succ' (fun k ↦ if 0 < s k then (n : ℝ)⁻¹ else 0) n)
  have hb (k : ℕ) : 0 ≤ (if 0 < s k then (n : ℝ)⁻¹ else 0) ∧ (if 0 < s k then (n : ℝ)⁻¹ else 0) ≤ (n : ℝ)⁻¹ := by
    have : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
    split_ifs
    exacts [⟨this, le_rfl⟩, ⟨le_rfl, this⟩]
  have h0 := hb 0
  have h1 := hb n
  rw [abs_le]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

/-- The first time of the maximum of a step path `t ↦ c * s ⌊n t⌋`, `c > 0`, is the first index of
the maximum of `s 0, …, s n`, divided by `n`. -/
theorem firstMaximumTime_eq_of_step (hn : 0 < n) (hc : 0 < c) (hx : ∀ t : I, x t = c * s ⌊(n : ℝ) * (t : ℝ)⌋₊) :
    x.firstMaximumTime = (n : ℝ)⁻¹ * firstMaxTime s n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hK, hmax, hlt⟩ := Kallenberg.Internal.RandomWalk.firstMaxTime_spec s n
  set K := firstMaxTime s n
  have hxK : x (gridTime n K hK) = c * s K := by rw [hx, floor_mul_gridTime hn]
  have hsup : ⨆ t, x t = c * s K := by
    refine le_antisymm (ciSup_le fun t ↦ ?_) ?_
    · rw [hx]
      exact mul_le_mul_of_nonneg_left (hmax _ (floor_mul_le n t)) hc.le
    · rw [← hxK]
      exact le_ciSup (isBounded_range_cadlagMap x).bddAbove _
  have hval : (n : ℝ)⁻¹ * (K : ℝ) = (gridTime n K hK : I) := (div_eq_inv_mul _ _).symm
  rw [hval]
  apply le_antisymm
  · refine firstMaximumTime_le x (le_antisymm (max_leftLim_le_iSup x _) ?_)
    rw [hsup, ← hxK]
    exact le_max_left _ _
  · obtain ⟨t, ht, hte⟩ := firstMaximumTime_mem x
    rw [← hte]
    by_contra! hlt'
    have ht' : max (x t) (Function.leftLim x t) = c * s K := ht.trans hsup
    have hfl (u : I) (hu : u ≤ t) : ⌊(n : ℝ) * (u : ℝ)⌋₊ < K := by
      rw [Nat.floor_lt (mul_nonneg hn'.le u.2.1)]
      have h1 : (u : ℝ) < (K : ℝ) / n := (show (u : ℝ) ≤ t from hu).trans_lt hlt'
      rwa [lt_div_iff₀ hn', mul_comm] at h1
    obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (Finset.range K) s
      ⟨_, Finset.mem_range.2 (hfl t le_rfl)⟩
    have hb (u : I) (hu : u ≤ t) : x u ≤ c * s j := by
      rw [hx]
      exact mul_le_mul_of_nonneg_left (hjmax _ (Finset.mem_range.2 (hfl u hu))) hc.le
    have h2 : c * s K ≤ c * s j := by
      rw [← ht']
      exact max_le (hb t le_rfl) (leftLim_le_of_forall_le x hb)
    exact absurd (le_of_mul_le_mul_left h2 hc) (not_le.2 (hlt j (Finset.mem_range.1 hj)))

/-- The last opposite time of a step path `t ↦ c * s ⌊n t⌋`, `c > 0`, `s 0 = 0`, differs by at most
`1 / n` from the last index `k ≤ n` with `s k * s n ≤ 0`, divided by `n`. -/
theorem abs_sSup_sub_lastOppositeTime_le (hn : 0 < n) (hc : 0 < c) (hs : s 0 = 0)
    (hx : ∀ t : I, x t = c * s ⌊(n : ℝ) * (t : ℝ)⌋₊) :
    |(n : ℝ)⁻¹ * ((sSup {k | k ≤ n ∧ s k * s n ≤ 0} : ℕ) : ℝ) - x.lastOppositeTime| ≤ (n : ℝ)⁻¹ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hbdd : BddAbove {k | k ≤ n ∧ s k * s n ≤ 0} := ⟨n, fun k hk ↦ hk.1⟩
  have hmem := Nat.sSup_mem (s := {k | k ≤ n ∧ s k * s n ≤ 0}) ⟨0, Nat.zero_le n, by simp [hs]⟩ hbdd
  have hlast (k : ℕ) (hk : k ≤ n) (hL : sSup {k | k ≤ n ∧ s k * s n ≤ 0} < k) : 0 < s k * s n := by
    by_contra! h
    exact absurd (le_csSup hbdd (show k ∈ {k | k ≤ n ∧ s k * s n ≤ 0} from ⟨hk, h⟩)) (not_le.2 hL)
  generalize sSup {k | k ≤ n ∧ s k * s n ≤ 0} = L at hmem hlast ⊢
  obtain ⟨hLn, hL⟩ := hmem
  have hx1 : x 1 = c * s n := by rw [hx, floor_mul_one]
  have hprod (t : I) : x t * x 1 = c ^ 2 * (s ⌊(n : ℝ) * (t : ℝ)⌋₊ * s n) := by rw [hx1, hx]; ring
  have h1 : (L : ℝ) / n ≤ x.lastOppositeTime := by
    refine le_csSup ⟨1, ?_⟩ ⟨gridTime n L hLn, Or.inl ?_, rfl⟩
    · rintro _ ⟨t, -, rfl⟩
      exact t.2.2
    · rw [hprod, floor_mul_gridTime hn]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hL
  have h2 : x.lastOppositeTime ≤ ((L : ℝ) + 1) / n := by
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨t, ht, rfl⟩
    by_contra! hlt
    have hfl (u : I) (hu : ((L : ℝ) + 1) / n < u) : L < ⌊(n : ℝ) * (u : ℝ)⌋₊ := by
      rw [div_lt_iff₀ hn', mul_comm] at hu
      exact Nat.lt_of_succ_le (Nat.le_floor (by push_cast; exact hu.le))
    obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image (Finset.Ioc L n) (fun k ↦ s k * s n)
      ⟨_, Finset.mem_Ioc.2 ⟨hfl t hlt, floor_mul_le n t⟩⟩
    have hjpos : 0 < c ^ 2 * (s j * s n) :=
      mul_pos (by positivity) (hlast j (Finset.mem_Ioc.1 hj).2 (Finset.mem_Ioc.1 hj).1)
    have hb (u : I) (hu : ((L : ℝ) + 1) / n < u) : c ^ 2 * (s j * s n) ≤ x u * x 1 := by
      rw [hprod]
      exact mul_le_mul_of_nonneg_left (hjmin _ (Finset.mem_Ioc.2 ⟨hfl u hu, floor_mul_le n u⟩)) (by positivity)
    have hleft : c ^ 2 * (s j * s n) ≤ Function.leftLim x t * x 1 := by
      rcases eq_or_neBot (𝓝[<] t) with h' | h'
      · rw [leftLim_eq_of_eq_bot _ h']
        exact hb t hlt
      · refine ge_of_tendsto ((x.isCadlag.tendsto_nhdsLT_leftLim t).mul_const (x 1)) ?_
        have hev : ∀ᶠ u : I in 𝓝 t, ((L : ℝ) + 1) / n < u :=
          continuous_subtype_val.continuousAt.eventually (lt_mem_nhds hlt)
        filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with u hu using hb u hu
    rcases ht with ht | ht
    · linarith [hb t hlt]
    · linarith
  have e1 : (n : ℝ)⁻¹ * (L : ℝ) = (L : ℝ) / n := (div_eq_inv_mul _ _).symm
  have e2 : ((L : ℝ) + 1) / n = (L : ℝ) / n + (n : ℝ)⁻¹ := by rw [add_div, one_div]
  rw [e1, abs_le]
  constructor
  · linarith
  · have : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
    linarith

/-- The last index `k ≤ n` with `x k * x n ≤ 0` is a measurable function of the sequence. -/
theorem measurable_sSup_mul_nonpos (n : ℕ) : Measurable fun x : ℕ → ℝ ↦ sSup {k | k ≤ n ∧ x k * x n ≤ 0} := by
  have h1 : Measurable fun (x : ℕ → ℝ) (i : Fin (n + 1)) ↦ x i * x n ≤ 0 :=
    Measurable.of_eval fun i ↦ by fun_prop
  have h2 : Measurable fun p : Fin (n + 1) → Prop ↦ sSup {k | ∃ h : k < n + 1, p ⟨k, h⟩} :=
    measurable_of_countable _
  have e : (fun x : ℕ → ℝ ↦ sSup {k | k ≤ n ∧ x k * x n ≤ 0}) =
      (fun p : Fin (n + 1) → Prop ↦ sSup {k | ∃ h : k < n + 1, p ⟨k, h⟩}) ∘
        fun (x : ℕ → ℝ) (i : Fin (n + 1)) ↦ x i * x n ≤ 0 := by
    funext x
    refine congrArg sSup (Set.ext fun k ↦ ?_)
    exact ⟨fun h ↦ ⟨Nat.lt_succ_of_le h.1, h.2⟩, fun ⟨h, h'⟩ ↦ ⟨Nat.lt_succ_iff.1 h, h'⟩⟩
  rw [e]
  exact h2.comp h1

/-- The proportion of the indices `1 ≤ k ≤ n` with `s k > 0` is a measurable function of the
sequence. -/
theorem measurable_inv_mul_card_pos (n : ℕ) :
    Measurable fun s : ℕ → ℝ ↦ (n : ℝ)⁻¹ * (((Finset.Icc 1 n).filter fun k ↦ 0 < s k).card : ℝ) := by
  simp only [inv_mul_card_eq_sum]
  exact Finset.measurable_fun_sum _ fun k _ ↦
    Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply _)) measurable_const measurable_const

end StepPath

/-! ### The functionals at a Brownian path -/

section BrownianPath

private lemma exists_toNNReal_eq {u : ℝ≥0} (hu : u ≤ 1) : ∃ t : I, unitInterval.toNNReal t = u :=
  ⟨⟨u, u.2, by exact_mod_cast hu⟩, by ext; simp⟩

private lemma toNNReal_le_one (t : I) : unitInterval.toNNReal t ≤ 1 := by
  rw [← NNReal.coe_le_coe]
  simpa using t.2.2

variable {w : ℝ≥0 → ℝ} {x : CadlagMap I ℝ}

private lemma continuous_of_eq (hw : Continuous w) (hx : ∀ t : I, x t = w (unitInterval.toNNReal t)) : Continuous x :=
  (hw.comp unitInterval.toNNReal_continuous).congr fun t ↦ (hx t).symm

private lemma leftLim_eq_self (hw : Continuous w) (hx : ∀ t : I, x t = w (unitInterval.toNNReal t)) :
    Function.leftLim x = x :=
  funext fun _ ↦ (continuous_of_eq hw hx).continuousWithinAt.leftLim_eq

private lemma existsUnique_and_sInf_eq (hw : Continuous w) (hx : ∀ t : I, x t = w (unitInterval.toNNReal t))
    (hu : ∀ s t : ℝ≥0, s < t → t ≤ 1 → (∀ u ≤ 1, w u ≤ w s) → w t ≠ w s) :
    (∃! t : I, ∀ s : I, max (x s) (Function.leftLim x s) ≤ max (x t) (Function.leftLim x t)) ∧
      ((sInf {t : ℝ≥0 | t ≤ 1 ∧ w t = ⨆ s : Set.Iic (1 : ℝ≥0), w s} : ℝ≥0) : ℝ) = x.firstMaximumTime := by
  obtain ⟨t₀, ht₀, hte⟩ := firstMaximumTime_mem x
  have ht₀' : max (x t₀) (Function.leftLim x t₀) = ⨆ s, x s := ht₀
  rw [leftLim_eq_self hw hx, max_self] at ht₀'
  have hmax (u : ℝ≥0) (hu1 : u ≤ 1) : w u ≤ w (unitInterval.toNNReal t₀) := by
    obtain ⟨t, rfl⟩ := exists_toNNReal_eq hu1
    rw [← hx, ← hx, ht₀']
    exact le_ciSup (isBounded_range_cadlagMap x).bddAbove t
  have huniq (u : ℝ≥0) (hu1 : u ≤ 1) (h : w u = w (unitInterval.toNNReal t₀)) : u = unitInterval.toNNReal t₀ := by
    rcases lt_trichotomy u (unitInterval.toNNReal t₀) with h' | h' | h'
    · exact absurd h.symm (hu _ _ h' (toNNReal_le_one t₀) fun v hv ↦ (hmax v hv).trans_eq h.symm)
    · exact h'
    · exact absurd h (hu _ _ h' hu1 hmax)
  constructor
  · simp only [leftLim_eq_self hw hx, max_self]
    refine ⟨t₀, fun s ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hx, hx]
      exact hmax _ (toNNReal_le_one s)
    · have h1 : x t = x t₀ := le_antisymm (by rw [hx, hx]; exact hmax _ (toNNReal_le_one t)) (ht t₀)
      rw [hx, hx] at h1
      have h2 := congrArg ((↑) : ℝ≥0 → ℝ) (huniq _ (toNNReal_le_one t) h1)
      ext
      simpa using h2
  · have hsup : ⨆ s : Set.Iic (1 : ℝ≥0), w s = w (unitInterval.toNNReal t₀) := by
      have : Nonempty (Set.Iic (1 : ℝ≥0)) := ⟨⟨1, le_rfl⟩⟩
      refine le_antisymm (ciSup_le fun s ↦ hmax s s.2) ?_
      exact le_ciSup (f := fun s : Set.Iic (1 : ℝ≥0) ↦ w s) ⟨_, by rintro _ ⟨s, rfl⟩; exact hmax s s.2⟩
        ⟨_, toNNReal_le_one t₀⟩
    have hset : {t : ℝ≥0 | t ≤ 1 ∧ w t = ⨆ s : Set.Iic (1 : ℝ≥0), w s} = {unitInterval.toNNReal t₀} := by
      ext u
      rw [hsup]
      exact ⟨fun h ↦ huniq u h.1 h.2, by rintro rfl; exact ⟨toNNReal_le_one t₀, rfl⟩⟩
    rw [hset, csInf_singleton, ← hte]
    simp

private lemma lastOppositeTime_eq_sSup_zero (hw : Continuous w) (hx : ∀ t : I, x t = w (unitInterval.toNNReal t))
    (h0 : w 0 = 0) (h1 : w 1 ≠ 0) :
    ((sSup {t : ℝ≥0 | t ≤ 1 ∧ w t = 0} : ℝ≥0) : ℝ) = x.lastOppositeTime := by
  have hxc := continuous_of_eq hw hx
  have hbdd : BddAbove {t : ℝ≥0 | t ≤ 1 ∧ w t = 0} := ⟨1, fun t ht ↦ ht.1⟩
  have hcl : IsClosed {t : ℝ≥0 | t ≤ 1 ∧ w t = 0} := isClosed_Iic.inter (isClosed_eq hw continuous_const)
  have hmem := hcl.csSup_mem ⟨0, zero_le_one, h0⟩ hbdd
  have hle (t : ℝ≥0) (ht : t ≤ 1 ∧ w t = 0) : t ≤ sSup {t : ℝ≥0 | t ≤ 1 ∧ w t = 0} := le_csSup hbdd ht
  generalize sSup {t : ℝ≥0 | t ≤ 1 ∧ w t = 0} = z at hmem hle ⊢
  obtain ⟨hz1, hz⟩ := hmem
  have e1 : unitInterval.toNNReal 1 = 1 := by ext; simp
  rw [(lastOppositeTime_eq_iInf_sSup_and_eq_of_continuous x).2 hxc]
  refine (IsGreatest.csSup_eq ⟨?_, ?_⟩).symm
  · obtain ⟨t, rfl⟩ := exists_toNNReal_eq hz1
    refine ⟨t, ?_, by simp⟩
    change x t * x 1 ≤ 0
    rw [hx t, hz, zero_mul]
  · rintro _ ⟨t, ht, rfl⟩
    have ht' : w (unitInterval.toNNReal t) * w 1 ≤ 0 := by rw [← e1, ← hx, ← hx]; exact ht
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (toNNReal_le_one t)
      (f := fun s ↦ w s * w 1) (by fun_prop) ⟨ht', mul_self_nonneg (w 1)⟩
    have hs0' : w s = 0 := (mul_eq_zero.1 hs0).resolve_right h1
    have h2 := hs.1.trans (hle s ⟨hs.2, hs0'⟩)
    rw [← NNReal.coe_le_coe] at h2
    simpa using h2

private lemma ne_zero_of_isLocalExtr (hx : ∀ t : I, x t = w (unitInterval.toNNReal t))
    (h1 : w 1 ≠ 0) (hloc : ∀ t : ℝ≥0, t ≠ 0 → IsLocalExtr w t → w t ≠ 0) {t : I} (ht : 0 < t)
    (h : IsLocalExtr x t) : x t ≠ 0 := by
  rcases eq_or_lt_of_le (show t ≤ 1 from t.2.2) with rfl | hlt
  · have e1 : unitInterval.toNNReal 1 = 1 := by ext; simp
    rwa [hx, e1]
  · let g : ℝ≥0 → I := fun s ↦ Set.projIcc 0 1 zero_le_one (s : ℝ)
    have hg : Continuous g := continuous_projIcc.comp NNReal.continuous_coe
    have hgt : g (unitInterval.toNNReal t) = t := by
      simp only [g, unitInterval.coe_toNNReal]
      exact Set.projIcc_val _ t
    have hlt' : unitInterval.toNNReal t < 1 := by
      rw [← NNReal.coe_lt_coe]
      simpa using hlt
    have hgw : ∀ᶠ s in 𝓝 (unitInterval.toNNReal t), x (g s) = w s := by
      filter_upwards [Iio_mem_nhds hlt'] with s hs
      rw [hx]
      congr 1
      ext
      have hs1 : (s : ℝ) ≤ 1 := by exact_mod_cast (le_of_lt hs)
      simp [g, Set.projIcc_of_mem zero_le_one (⟨s.2, hs1⟩ : (s : ℝ) ∈ Set.Icc (0 : ℝ) 1)]
    have htend : Tendsto g (𝓝 (unitInterval.toNNReal t)) (𝓝 t) := by
      have := hg.tendsto (unitInterval.toNNReal t)
      rwa [hgt] at this
    have ht0 : unitInterval.toNNReal t ≠ 0 := by
      intro h0
      have h2 := congrArg ((↑) : ℝ≥0 → ℝ) h0
      simp only [unitInterval.coe_toNNReal, NNReal.coe_zero] at h2
      exact ht.ne' (Subtype.ext h2)
    rw [hx]
    refine hloc _ ht0 ?_
    rcases h with h | h
    · refine Or.inl ?_
      filter_upwards [htend.eventually h, hgw] with s hs hs'
      rwa [← hs', ← hx]
    · refine Or.inr ?_
      filter_upwards [htend.eventually h, hgw] with s hs hs'
      rwa [← hs', ← hx]

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}

open Kallenberg.Internal.Brownian in
/-- Almost surely, a Brownian motion attains its maximum over `[0, 1]` at most once. -/
private theorem ae_forall_lt_ne_of_forall_le (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s < t → t ≤ 1 → (∀ u ≤ 1, W u ω ≤ W s ω) → W t ω ≠ W s ω := by
  let d := TopologicalSpace.denseSeq ℝ≥0
  have key : ∀ᵐ ω ∂P, ∀ i j : ℕ, d i < d j →
      supOn (d j) (1 - d j) (fun t ↦ W t ω) ≠ supOn 0 (d i - 0) fun t ↦ W t ω := by
    refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ?_
    by_cases h : d i < d j
    · filter_upwards [ae_supOn_ne_supOn hW 1 zero_le h] with ω hω _ using hω.1
    · exact ae_of_all _ fun _ h' ↦ absurd h' h
  filter_upwards [key, hW.cont] with ω hkey hc s t hst ht hs heq
  have hD := TopologicalSpace.denseRange_denseSeq ℝ≥0
  obtain ⟨_, ⟨j, rfl⟩, hsj, hjt⟩ := hD.exists_between hst
  obtain ⟨_, ⟨i, rfl⟩, hsi, hij⟩ := hD.exists_between hsj
  have e1 : d j + (1 - d j) = 1 := add_tsub_cancel_of_le (hjt.le.trans ht)
  have e2 : 0 + (d i - 0) = d i := by rw [tsub_zero, zero_add]
  refine hkey i j hij ?_
  rw [supOn_eq_of_isMaxOn hc (s := t) (by rw [e1]; exact ⟨hjt.le, ht⟩)
      (by rw [e1]; exact fun x hx ↦ (hs x hx.2).trans_eq heq.symm),
    supOn_eq_of_isMaxOn hc (s := s) (by rw [e2]; exact ⟨zero_le, hsi.le⟩)
      (by rw [e2]; exact fun x hx ↦ hs x (hx.2.trans (hij.le.trans (hjt.le.trans ht)))), heq]

open Kallenberg.Internal.Brownian in
private lemma ae_ne_zero_of_isLocalMax (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≠ 0 → IsLocalMax (fun u ↦ W u ω) t → W t ω ≠ 0 := by
  obtain ⟨D₀, hD₀c, hD₀⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  set D : Set ℝ≥0 := insert 0 D₀
  have hDc : D.Countable := hD₀c.insert 0
  have hD : Dense D := hD₀.mono (Set.subset_insert _ _)
  have h0 : (0 : ℝ≥0) ∈ D := Set.mem_insert _ _
  have key : ∀ᵐ ω ∂P, ∀ a ∈ D, ∀ b ∈ D, a ≠ 0 → supOn a (b - a) (fun t ↦ W t ω) ≠ 0 := by
    refine (ae_ball_iff hDc).2 fun a _ ↦ (ae_ball_iff hDc).2 fun b _ ↦ ?_
    by_cases ha : a = 0
    · exact ae_of_all _ fun _ h ↦ absurd ha h
    · have hna := noAtoms_map_supOn hW ha (b - a)
      have h := measure_singleton (μ := P.map fun ω ↦ supOn a (b - a) fun t ↦ W t ω) (0 : ℝ)
      rw [Measure.map_apply_of_aemeasurable (aemeasurable_supOn hW.aemeasurable a (b - a))
        (measurableSet_singleton _)] at h
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with ω hω _ using hω
  filter_upwards [hW.cont, key] with ω hc hkey t ht hmax heq
  obtain ⟨r, hr0, hrt⟩ := exists_between (pos_of_ne_zero ht)
  obtain ⟨a, haD, b, hbD, hat, htb, -, hab⟩ := exists_Icc_subset_of_dense hD h0 (lt_add_one t)
    (inter_mem hmax (Ioi_mem_nhds hrt))
  have ha0 : a ≠ 0 := (hr0.trans (hab ⟨le_rfl, hat.trans htb⟩).2).ne'
  have hab' : a + (b - a) = b := add_tsub_cancel_of_le (hat.trans htb)
  refine hkey a haD b hbD ha0 ?_
  rw [supOn_eq_of_isMaxOn hc (s := t) (by rw [hab']; exact ⟨hat, htb⟩)
    (by rw [hab']; exact fun x hx ↦ (hab hx).1)]
  exact heq

/-- Almost surely, the value of a Brownian motion at a time `t > 0` of local maximum or minimum is
not `0`. -/
theorem ae_ne_zero_of_isLocalExtr (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≠ 0 → IsLocalExtr (fun u ↦ W u ω) t → W t ω ≠ 0 := by
  filter_upwards [ae_ne_zero_of_isLocalMax hW, ae_ne_zero_of_isLocalMax hW.neg] with ω h1 h2 t ht h
  rcases h with h | h
  · exact fun h0 ↦ h2 t ht h.neg (by simp [h0])
  · exact h1 t ht h

omit [IsProbabilityMeasure P] in
private lemma ae_ne_zero_one (hW : IsBrownianReal W P) : ∀ᵐ ω ∂P, W 1 ω ≠ 0 := by
  have hna : NullSingletonClass (P.map (W 1)) := by
    rw [(hW.hasLaw_eval 1).map_eq]
    exact nullSingletonClass_gaussianReal one_ne_zero
  have h := measure_singleton (μ := P.map (W 1)) (0 : ℝ)
  rw [Measure.map_apply_of_aemeasurable (hW.aemeasurable 1) (measurableSet_singleton _)] at h
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with ω hω using hω

variable {B : Ω → CadlagMap I ℝ}

/-- The time spent in `(0, ∞)` is almost surely continuous at a Brownian path on `[0, 1]`, for the
uniform norm, and has the arcsine law. -/
theorem ae_continuousAt_positiveTime_and_hasLaw (hW : IsBrownianReal W P)
    (hB : ∀ᵐ ω ∂P, ∀ t : I, B ω t = W (unitInterval.toNNReal t) ω) :
    (∀ᵐ ω ∂P, @ContinuousAt _ _ (CadlagMap.locallyUniformTopology I ℝ) _ CadlagMap.positiveTime (B ω)) ∧
      HasLaw (fun ω ↦ (B ω).positiveTime) arcsineLaw P := by
  constructor
  · filter_upwards [hB, Kallenberg.Internal.Brownian.ae_volume_levelSet_eq_zero hW 0] with ω hω h
    rw [continuousAt_positiveTime_iff, unitInterval.volume_apply]
    refine measure_mono_null ?_ h
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨unitInterval.toNNReal t, (hω t).symm.trans ht, by simp⟩
  · refine (Kallenberg.Internal.Brownian.hasLaw_volume_pos_arcsineLaw hW).congr ?_
    filter_upwards [hB] with ω hω
    simp only [CadlagMap.positiveTime, hω]

/-- The first time of the maximum is almost surely continuous at a Brownian path on `[0, 1]`, for
the uniform norm, and has the arcsine law. -/
theorem ae_continuousAt_firstMaximumTime_and_hasLaw (hW : IsBrownianReal W P)
    (hB : ∀ᵐ ω ∂P, ∀ t : I, B ω t = W (unitInterval.toNNReal t) ω) :
    (∀ᵐ ω ∂P, @ContinuousAt _ _ (CadlagMap.locallyUniformTopology I ℝ) _ CadlagMap.firstMaximumTime (B ω)) ∧
      HasLaw (fun ω ↦ (B ω).firstMaximumTime) arcsineLaw P := by
  have key : ∀ᵐ ω ∂P, (∃! t : I, ∀ s : I, max (B ω s) (Function.leftLim (B ω) s) ≤
      max (B ω t) (Function.leftLim (B ω) t)) ∧
      ((sInf {t : ℝ≥0 | t ≤ 1 ∧ W t ω = maxProcess W 1 ω} : ℝ≥0) : ℝ) = (B ω).firstMaximumTime := by
    filter_upwards [hB, hW.cont, ae_forall_lt_ne_of_forall_le hW] with ω hω hc hu
    exact existsUnique_and_sInf_eq hc hω hu
  constructor
  · filter_upwards [key] with ω hω
    exact (continuousAt_firstMaximumTime_iff _).2 hω.1
  · refine (Kallenberg.Internal.Brownian.hasLaw_sInf_eq_maxProcess_arcsineLaw hW).congr ?_
    filter_upwards [key] with ω hω using hω.2.symm

/-- The last opposite time is almost surely continuous at a Brownian path on `[0, 1]`, for the
uniform norm, and has the arcsine law. -/
theorem ae_continuousAt_lastOppositeTime_and_hasLaw (hW : IsBrownianReal W P)
    (hB : ∀ᵐ ω ∂P, ∀ t : I, B ω t = W (unitInterval.toNNReal t) ω) :
    (∀ᵐ ω ∂P, @ContinuousAt _ _ (CadlagMap.locallyUniformTopology I ℝ) _ CadlagMap.lastOppositeTime (B ω)) ∧
      HasLaw (fun ω ↦ (B ω).lastOppositeTime) arcsineLaw P := by
  constructor
  · filter_upwards [hB, hW.cont, ae_ne_zero_of_isLocalExtr hW, ae_ne_zero_one hW] with ω hω hc hloc h1
    have h (t : I) (ht : 0 < t) (he : IsLocalExtr (B ω) t) : B ω t ≠ 0 :=
      ne_zero_of_isLocalExtr (w := fun t ↦ W t ω) hω h1 hloc ht he
    refine (continuousAt_lastOppositeTime h ?_).1
    rw [leftLim_eq_self (w := fun t ↦ W t ω) hc hω]
    exact h
  · refine (Kallenberg.Internal.Brownian.hasLaw_sSup_eq_zero_arcsineLaw hW).congr ?_
    filter_upwards [hB, hW.cont, ae_ne_zero_one hW, (Kallenberg.Internal.Brownian.isBrownianReal_iff.1 hW).1] with ω hω hc h1 h0
    exact (lastOppositeTime_eq_sSup_zero (w := fun t ↦ W t ω) hc hω h0 h1).symm

end BrownianPath

/-! ### The arcsine laws for random walks -/

section RandomWalk

variable {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P]
  {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- If `Z n → L` in distribution and `|Y n - Z n| ≤ 1 / n` for `n ≥ 1`, then `Y n → L` in
distribution. -/
theorem tendstoInDistribution_of_abs_sub_le_inv {Y Z : ℕ → Ω → ℝ} {L : Ω' → ℝ}
    (hZ : TendstoInDistribution Z atTop L (fun _ ↦ P) P') (hY : ∀ n, AEMeasurable (Y n) P)
    (h : ∀ n : ℕ, 0 < n → ∀ ω, |Y n ω - Z n ω| ≤ (n : ℝ)⁻¹) :
    TendstoInDistribution Y atTop L (fun _ ↦ P) P' := by
  refine tendstoInDistribution_of_tendstoInMeasure_sub Y L hZ (tendstoInMeasure_of_tendsto_ae
    (fun n ↦ ((hY n).sub (hZ.forall_aemeasurable n)).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)) hY
  refine squeeze_zero_norm' ?_ tendsto_inv_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop 0] with n hn using h n hn ω

/-- Convergence in distribution depends only on the law of the limit. -/
theorem tendstoInDistribution_of_hasLaw {Ω₁ : Type*} {m₁ : MeasurableSpace Ω₁} {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {Z : ℕ → Ω → ℝ} {L : Ω₁ → ℝ} {Y : Ω' → ℝ} {ν : Measure ℝ} (hZ : TendstoInDistribution Z atTop L (fun _ ↦ P) P₁)
    (hL : HasLaw L ν P₁) (hY : HasLaw Y ν P') : TendstoInDistribution Z atTop Y (fun _ ↦ P) P' := by
  refine ⟨hZ.forall_aemeasurable, hY.aemeasurable, ?_⟩
  have h := hZ.tendsto
  have e : (⟨P₁.map L, inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨P'.map Y, inferInstance⟩ := Subtype.ext (hL.map_eq.trans hY.map_eq.symm)
  rw [e] at h
  exact h

private lemma tendstoInDistribution_arcsineLaw_of_integral_sq_pos {ξ S : ℕ → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hident : ∀ k, IdentDistrib (ξ k) (ξ 0) P P) (hS : ∀ n ω, S n ω = ∑ k ∈ Finset.range n, ξ k ω)
    (hmean : ∫ ω, ξ 0 ω ∂P = 0) (hvar : 0 < ∫ ω, ξ 0 ω ^ 2 ∂P) {Y : Ω' → ℝ} (hY : HasLaw Y arcsineLaw P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ((Finset.Icc 1 n).filter fun k ↦ 0 < S k ω).card) atTop Y (fun _ ↦ P) P' ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * firstMaxTime (fun k ↦ S k ω) n) atTop Y (fun _ ↦ P) P' ∧
        TendstoInDistribution (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * (sSup {k | k ≤ n ∧ S k ω * S n ω ≤ 0} : ℕ)) atTop Y (fun _ ↦ P) P' := by
  obtain ⟨Ω₁, m₁, P₁, W, hP₁, -, hW0, hstat, hind, hlaw, hholder⟩ := Kallenberg.Internal.Brownian.exists_brownianMotion
  have hW : IsBrownianReal W P₁ :=
    Kallenberg.Internal.Brownian.isBrownianReal_iff.2 ⟨ae_of_all _ hW0, hstat, hind, hlaw, hholder⟩
  obtain ⟨B, -, hB⟩ := exists_cadlagMap_of_isBrownianReal hW
  set v := ∫ ω, ξ 0 ω ^ 2 ∂P
  have ha : 0 < (√v)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hvar)
  set a := (√v)⁻¹ with ha'
  let X : ℕ → Ω → CadlagMap I ℝ := fun n ω ↦ ⟨_, isCadlag_sum_range (fun k ↦ a * ξ k ω) n⟩
  have hdon {f : CadlagMap I ℝ → ℝ} (hf : Measurable f)
      (hfB : ∀ᵐ ω ∂P₁, @ContinuousAt _ _ (CadlagMap.locallyUniformTopology I ℝ) _ f (B ω)) :
      TendstoInDistribution (fun n ω ↦ f (X n ω)) atTop (fun ω ↦ f (B ω)) (fun _ ↦ P) P₁ := by
    refine tendstoInDistribution_comp_sum_range_of_isBrownianReal (ξ := fun k ω ↦ a * ξ k ω)
      (hindep.comp (fun _ y ↦ a * y) fun _ ↦ measurable_const_mul a)
      (fun k ↦ (hident k).comp (measurable_const_mul a)) ?_ ?_ (fun n ↦ ae_of_all _ fun ω t ↦ rfl) hW hB hf hfB
    · rw [integral_const_mul, hmean, mul_zero]
    · simp only [mul_pow]
      rw [integral_const_mul, ha', inv_pow, Real.sq_sqrt hvar.le]
      exact inv_mul_cancel₀ hvar.ne'
  have hX (n : ℕ) (ω : Ω) (t : I) : X n ω t = ((√(n : ℝ))⁻¹ * a) * S ⌊(n : ℝ) * (t : ℝ)⌋₊ ω := by
    change (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊, a * ξ k ω = _
    rw [hS, ← Finset.mul_sum, mul_assoc]
  have hc (n : ℕ) (hn : 0 < n) : 0 < (√(n : ℝ))⁻¹ * a :=
    mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hn))) ha
  have hSm : AEMeasurable (fun ω k ↦ S k ω) P := by
    refine aemeasurable_pi_iff.2 fun n ↦ ?_
    simp only [hS]
    exact Finset.aemeasurable_fun_sum _ fun k _ ↦ (hident k).aemeasurable_fst
  obtain ⟨hm1, hm2, hm3⟩ := measurable_positiveTime_and_firstMaximumTime_and_lastOppositeTime
  obtain ⟨hc1, hl1⟩ := ae_continuousAt_positiveTime_and_hasLaw hW hB
  obtain ⟨hc2, hl2⟩ := ae_continuousAt_firstMaximumTime_and_hasLaw hW hB
  obtain ⟨hc3, hl3⟩ := ae_continuousAt_lastOppositeTime_and_hasLaw hW hB
  refine ⟨?_, ?_, ?_⟩
  · refine tendstoInDistribution_of_abs_sub_le_inv (tendstoInDistribution_of_hasLaw (hdon hm1 hc1) hl1 hY)
      (fun n ↦ (measurable_inv_mul_card_pos n).comp_aemeasurable hSm) fun n hn ω ↦ ?_
    exact abs_card_sub_positiveTime_le (s := fun k ↦ S k ω) hn (hc n hn) (hX n ω)
  · refine tendstoInDistribution_of_abs_sub_le_inv (tendstoInDistribution_of_hasLaw (hdon hm2 hc2) hl2 hY)
      (fun n ↦ ((measurable_from_top (f := fun k : ℕ ↦ (n : ℝ)⁻¹ * (k : ℝ))).comp
        (Kallenberg.Internal.RandomWalk.measurable_firstMaxTime n)).comp_aemeasurable hSm) fun n hn ω ↦ ?_
    rw [firstMaximumTime_eq_of_step (s := fun k ↦ S k ω) hn (hc n hn) (hX n ω), sub_self, abs_zero]
    positivity
  · refine tendstoInDistribution_of_abs_sub_le_inv (tendstoInDistribution_of_hasLaw (hdon hm3 hc3) hl3 hY)
      (fun n ↦ ((measurable_from_top (f := fun k : ℕ ↦ (n : ℝ)⁻¹ * (k : ℝ))).comp
        (measurable_sSup_mul_nonpos n)).comp_aemeasurable hSm) fun n hn ω ↦ ?_
    exact abs_sSup_sub_lastOppositeTime_le (s := fun k ↦ S k ω) hn (hc n hn) (by simp [hS]) (hX n ω)

/-- [kallenberg2021], Theorem 22.11 (i) (Erdős and Kac): let `ξ 0, ξ 1, …` be independent random
variables with the same law, not almost surely constant, with mean `0` and finite variance, let
`S n = ξ 0 + ⋯ + ξ (n - 1)`, and let `Y` have the arcsine law. Then the following variables converge
to `Y` in distribution: the proportion of the times `1 ≤ k ≤ n` with `S k > 0`; the first time
`k ≤ n` at which the maximum of `S 0, …, S n` is attained, divided by `n`; and the last time `k ≤ n`
with `S k · S n ≤ 0`, divided by `n`. -/
theorem tendstoInDistribution_arcsineLaw_of_memLp {ξ S : ℕ → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hident : ∀ k, IdentDistrib (ξ k) (ξ 0) P P) (hξ : ¬ ∃ c, ξ 0 =ᵐ[P] fun _ ↦ c)
    (hS : ∀ n ω, S n ω = ∑ k ∈ Finset.range n, ξ k ω) (hmean : ∫ ω, ξ 0 ω ∂P = 0) (hvar : MemLp (ξ 0) 2 P) {Y : Ω' → ℝ}
    (hY : HasLaw Y arcsineLaw P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ((Finset.Icc 1 n).filter fun k ↦ 0 < S k ω).card) atTop Y (fun _ ↦ P) P' ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * firstMaxTime (fun k ↦ S k ω) n) atTop Y (fun _ ↦ P) P' ∧
        TendstoInDistribution (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * (sSup {k | k ≤ n ∧ S k ω * S n ω ≤ 0} : ℕ)) atTop Y (fun _ ↦ P) P' := by
  refine tendstoInDistribution_arcsineLaw_of_integral_sq_pos hindep hident hS hmean ?_ hY
  refine (integral_nonneg fun ω ↦ sq_nonneg (ξ 0 ω)).lt_of_ne fun h ↦ hξ ⟨0, ?_⟩
  have h' := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (ξ 0 ω)) hvar.integrable_sq).1 h.symm
  filter_upwards [h'] with ω hω
  exact pow_eq_zero_iff two_ne_zero |>.1 hω

/-- Step for [kallenberg2021], Theorem 22.11 (ii): for a random walk with standard Gaussian steps,
the three variables of part (i) converge to the arcsine law. -/
theorem tendstoInDistribution_arcsineLaw_of_hasLaw_gaussianReal {ξ S : ℕ → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hlaw : ∀ k, HasLaw (ξ k) (gaussianReal 0 1) P) (hS : ∀ n ω, S n ω = ∑ k ∈ Finset.range n, ξ k ω) {Y : Ω' → ℝ}
    (hY : HasLaw Y arcsineLaw P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ((Finset.Icc 1 n).filter fun k ↦ 0 < S k ω).card) atTop Y (fun _ ↦ P) P' ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * firstMaxTime (fun k ↦ S k ω) n) atTop Y (fun _ ↦ P) P' ∧
        TendstoInDistribution (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * (sSup {k | k ≤ n ∧ S k ω * S n ω ≤ 0} : ℕ)) atTop Y (fun _ ↦ P) P' := by
  have hmem : MemLp (ξ 0) 2 P := by
    have h : MemLp id 2 (P.map (ξ 0)) := by
      rw [(hlaw 0).map_eq]
      exact memLp_id_gaussianReal 2
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hlaw 0).aemeasurable).1 h
  refine tendstoInDistribution_arcsineLaw_of_memLp hindep
    (fun k ↦ ⟨(hlaw k).aemeasurable, (hlaw 0).aemeasurable, (hlaw k).map_eq.trans (hlaw 0).map_eq.symm⟩) ?_ hS ?_ hmem hY
  · rintro ⟨c, hc⟩
    have hna : NullSingletonClass (P.map (ξ 0)) := by
      rw [(hlaw 0).map_eq]
      exact nullSingletonClass_gaussianReal one_ne_zero
    have h := measure_singleton (μ := P.map (ξ 0)) c
    rw [Measure.map_apply_of_aemeasurable (hlaw 0).aemeasurable (measurableSet_singleton _)] at h
    obtain ⟨ω, h1, h2⟩ := (hc.and (measure_eq_zero_iff_ae_notMem.1 h)).exists
    exact h2 h1
  · rw [(hlaw 0).integral_eq, integral_id_gaussianReal]

end RandomWalk

end Kallenberg.Internal.FunctionalConvergence
