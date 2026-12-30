/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Markov.Definitions
public import Kallenberg.Markov.ChainDefinitions
public import Kallenberg.Internal.Markov.Coupling
public import Kallenberg.Internal.Markov.PathKernel
public import Kallenberg.Internal.Markov.Period
public import Kallenberg.Internal.Markov.Recurrence
public import Kallenberg.Internal.Markov.Visits
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.Topology.Ultrafilter

/-! # Auxiliary results ([kallenberg2021], 11.22, 11.25, 11.26)

Lemmas for the proofs of the statements of `Kallenberg.Markov.Ergodic`.

The limit in 11.26 is obtained from the renewal theorem for the return time of an aperiodic state,
proved here for sequences in `[0, ∞]`. Then 11.25 follows from 11.26 and Fatou's lemma, and 11.22
from 11.25 and the coupling of 11.24. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Kallenberg.Internal.Markov

/-! ### Sums in `[0, ∞]` -/

section Sums

/-- Dominated convergence for sums in `[0, ∞]`, along any filter. -/
theorem tendsto_tsum_ennreal_of_dominated {ι α : Type*} {l : Filter ι} {a : ι → α → ℝ≥0∞}
    {b c : α → ℝ≥0∞} (hb : ∑' k, b k ≠ ∞) (hab : ∀ n k, a n k ≤ b k)
    (ha : ∀ k, Tendsto (fun n ↦ a n k) l (𝓝 (c k))) :
    Tendsto (fun n ↦ ∑' k, a n k) l (𝓝 (∑' k, c k)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hbk (k : α) : b k ≠ ∞ := ENNReal.ne_top_of_tsum_ne_top hb k
  have hcb (k : α) : c k ≤ b k := le_of_tendsto' (ha k) fun n ↦ hab n k
  have hak (n : ι) (k : α) : a n k ≠ ∞ := ne_top_of_le_ne_top (hbk k) (hab n k)
  have hck (k : α) : c k ≠ ∞ := ne_top_of_le_ne_top (hbk k) (hcb k)
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := l) (f := fun n k ↦ (a n k).toReal)
    (g := fun k ↦ (c k).toReal) (bound := fun k ↦ (b k).toReal) (ENNReal.summable_toReal hb)
    (fun k ↦ (ENNReal.tendsto_toReal (hck k)).comp (ha k))
    (Eventually.of_forall fun n k ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono (hbk k) (hab n k))
  refine (ENNReal.tendsto_toReal_iff
    (fun n ↦ ne_top_of_le_ne_top hb (ENNReal.tsum_le_tsum (hab n)))
    (ne_top_of_le_ne_top hb (ENNReal.tsum_le_tsum hcb))).1 ?_
  simpa only [ENNReal.tsum_toReal_eq (hak _), ENNReal.tsum_toReal_eq hck] using h

/-- If `a ≤ b` termwise and the sum of `b` is at most the finite sum of `a`, then `a = b`. -/
theorem eq_of_le_of_tsum_le {α : Type*} {a b : α → ℝ≥0∞} (h : ∀ k, a k ≤ b k)
    (hs : ∑' k, b k ≤ ∑' k, a k) (hfin : ∑' k, a k ≠ ∞) (k : α) : a k = b k := by
  by_contra hne
  exact (ENNReal.tsum_lt_tsum hfin h (lt_of_le_of_ne (h k) hne)).not_ge hs

/-- Fatou's lemma for sums in `[0, ∞]`, along any proper filter: a bound of the finite sums passes
to the limit. -/
theorem tsum_le_of_tendsto {ι α : Type*} {l : Filter ι} [l.NeBot] {a : ι → α → ℝ≥0∞}
    {c : α → ℝ≥0∞} {B : ι → ℝ≥0∞} {C : ℝ≥0∞} (ha : ∀ k, Tendsto (fun n ↦ a n k) l (𝓝 (c k)))
    (hB : Tendsto B l (𝓝 C)) (h : ∀ s : Finset α, ∀ᶠ n in l, ∑ k ∈ s, a n k ≤ B n) :
    ∑' k, c k ≤ C := by
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le fun s ↦ le_of_tendsto_of_tendsto (tendsto_finsetSum s fun k _ ↦ ha k) hB (h s)

/-- A finite sum as a sum over all indices. -/
private theorem tsum_ite_lt (F : ℕ → ℝ≥0∞) (N : ℕ) :
    ∑' k, (if k < N then F k else 0) = ∑ k ∈ Finset.range N, F k := by
  rw [tsum_eq_sum (s := Finset.range N) fun k hk ↦ ite_eq_right fun h ↦ hk (Finset.mem_range.2 h)]
  exact Finset.sum_congr rfl fun k hk ↦ ite_eq_left (Finset.mem_range.1 hk)

/-- Convolution with a summable sequence: if `v n → c`, then `∑_{k ≤ n} f k v (n - k) → (∑ f) c`. -/
theorem tendsto_sum_range_mul {f v : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (hf : ∑' k, f k ≠ ∞)
    (hv1 : ∀ n, v n ≤ 1) (hv : Tendsto v atTop (𝓝 c)) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), f k * v (n - k)) atTop (𝓝 ((∑' k, f k) * c)) := by
  simp only [← tsum_ite_lt, ← ENNReal.tsum_mul_right]
  refine tendsto_tsum_ennreal_of_dominated hf (fun n k ↦ ?_) fun k ↦ ?_
  · split_ifs
    · exact mul_le_of_le_one_right' (hv1 _)
    · exact zero_le
  · have h := ENNReal.Tendsto.const_mul (a := f k) (hv.comp (tendsto_sub_atTop_nat k))
      (.inr (ENNReal.ne_top_of_tsum_ne_top hf k))
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [ite_eq_left (by omega)]
    rfl

end Sums

/-! ### The renewal theorem -/

section Renewal

/-- Along an ultrafilter, all the translates of a sequence in `[0, ∞]` converge, to cluster points
of the sequence. -/
private theorem exists_tendsto_translates (u : ℕ → ℝ≥0∞) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ v : ℕ → ℝ≥0∞, (∀ d, Tendsto (fun n ↦ u (n - d)) U (𝓝 (v d))) ∧
      ∀ d, MapClusterPt (v d) atTop u := by
  have h (d : ℕ) : Tendsto (fun n ↦ u (n - d)) U (𝓝 (U.map fun n ↦ u (n - d)).lim) :=
    (U.map fun n ↦ u (n - d)).le_nhds_lim
  exact ⟨_, h, fun d ↦ MapClusterPt.of_comp ((tendsto_sub_atTop_nat d).mono_left hU)
    (h d).mapClusterPt⟩

variable {g r u : ℕ → ℝ≥0∞}

/-- In a renewal sequence, `∑_{k ≤ n} r k u (n - k) = 1`, where `r` is the tail of the renewal law:
this is the decomposition by the last renewal before `n`. -/
private theorem sum_tail_mul_renewal (hr0 : r 0 = 1) (hr : ∀ k, r k = g k + r (k + 1)) (hu0 : u 0 = 1)
    (hu : ∀ n, u (n + 1) = ∑ k ∈ Finset.range (n + 1), g k * u (n - k)) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), r k * u (n - k) = 1 := by
  induction n with
  | zero => simp [hr0, hu0]
  | succ n ih =>
    rw [Finset.sum_range_succ', hr0, one_mul, Nat.sub_zero, hu, ← Finset.sum_add_distrib, ← ih]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_sub_add_right, ← add_mul, add_comm (r (k + 1)), ← hr]

/-- The limits of the translates of a renewal sequence satisfy `v d = ∑ g k v (d + 1 + k)`. -/
private theorem renewal_limit_eq (hg : ∑' k, g k = 1) (hu1 : ∀ n, u n ≤ 1)
    (hu : ∀ n, u (n + 1) = ∑ k ∈ Finset.range (n + 1), g k * u (n - k)) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) {v : ℕ → ℝ≥0∞}
    (hv : ∀ d, Tendsto (fun n ↦ u (n - d)) U (𝓝 (v d))) (d : ℕ) :
    v d = ∑' k, g k * v (d + 1 + k) := by
  have hg' : ∑' k, g k ≠ ∞ := hg ▸ ENNReal.one_ne_top
  have h := tendsto_tsum_ennreal_of_dominated (l := (U : Filter ℕ))
    (a := fun n k ↦ if k < n - (d + 1) + 1 then g k * u (n - (d + 1) - k) else 0)
    (c := fun k ↦ g k * v (d + 1 + k)) hg' (fun n k ↦ ?_) fun k ↦ ?_
  · refine tendsto_nhds_unique (hv d) (h.congr' ?_)
    filter_upwards [hU (eventually_ge_atTop (d + 1))] with n hn
    rw [tsum_ite_lt fun k ↦ g k * u (n - (d + 1) - k), ← hu]
    congr 1
    omega
  · split_ifs
    · exact mul_le_of_le_one_right' (hu1 _)
    · exact zero_le
  · refine (ENNReal.Tendsto.const_mul (hv (d + 1 + k))
      (.inr (ENNReal.ne_top_of_tsum_ne_top hg' k))).congr' ?_
    filter_upwards [hU (eventually_ge_atTop (d + 1 + k))] with n hn
    rw [ite_eq_left (by omega), Nat.sub_sub]

/-- The limits of the translates of a renewal sequence satisfy `∑ r k v (d + k) ≤ 1`, with equality
if the tail `r` is summable. -/
private theorem renewal_limit_tail (hr1 : ∀ k, r k ≠ ∞) (hu1 : ∀ n, u n ≤ 1)
    (hs : ∀ n, ∑ k ∈ Finset.range (n + 1), r k * u (n - k) = 1) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) {v : ℕ → ℝ≥0∞}
    (hv : ∀ d, Tendsto (fun n ↦ u (n - d)) U (𝓝 (v d))) (d : ℕ) :
    ∑' k, r k * v (d + k) ≤ 1 ∧ (∑' k, r k ≠ ∞ → ∑' k, r k * v (d + k) = 1) := by
  have ha (k : ℕ) : Tendsto (fun n ↦ if k < n - d + 1 then r k * u (n - d - k) else 0) U
      (𝓝 (r k * v (d + k))) := by
    refine (ENNReal.Tendsto.const_mul (hv (d + k)) (.inr (hr1 k))).congr' ?_
    filter_upwards [hU (eventually_ge_atTop (d + k))] with n hn
    rw [ite_eq_left (by omega), Nat.sub_sub]
  have hsum (n : ℕ) : ∑' k, (if k < n - d + 1 then r k * u (n - d - k) else 0) = 1 := by
    rw [tsum_ite_lt fun k ↦ r k * u (n - d - k), hs]
  refine ⟨tsum_le_of_tendsto ha tendsto_const_nhds fun s ↦ Eventually.of_forall fun n ↦
    (ENNReal.sum_le_tsum s).trans (hsum n).le, fun hfin ↦ ?_⟩
  have h := tendsto_tsum_ennreal_of_dominated hfin (fun n k ↦ ?_) ha
  · simp only [hsum] at h
    exact (tendsto_nhds_unique h tendsto_const_nhds)
  · split_ifs
    · exact mul_le_of_le_one_right' (hu1 _)
    · exact zero_le

/-- The renewal theorem of Erdős, Feller and Pollard, in `[0, ∞]`. Let `g k` be the probability that
a time `τ ≥ 1` equals `k + 1`, let `r k` be the probability that `τ ≥ k + 1`, and let `u` be the
renewal sequence. If the greatest common divisor of the possible values of `τ` is `1`, then
`u n → 1 / E τ`, where `E τ = ∑ r k` may be infinite. -/
theorem tendsto_renewal (hg : ∑' k, g k = 1) (hr0 : r 0 = 1) (hr : ∀ k, r k = g k + r (k + 1))
    (hu0 : u 0 = 1) (hu1 : ∀ n, u n ≤ 1)
    (hu : ∀ n, u (n + 1) = ∑ k ∈ Finset.range (n + 1), g k * u (n - k))
    (hgcd : Nat.setGcd {n | ∃ k, n = k + 1 ∧ g k ≠ 0} = 1) :
    Tendsto u atTop (𝓝 (∑' k, r k)⁻¹) := by
  have hr1 (k : ℕ) : r k ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    induction k with
    | zero => exact hr0.le
    | succ k ih => exact (le_add_self.trans (hr k).ge).trans ih
  have hs := sum_tail_mul_renewal hr0 hr hu0 hu
  -- the largest cluster point
  obtain ⟨c, hc, hcub⟩ : ∃ c, IsGreatest {x | MapClusterPt x atTop u} c :=
    (isClosed_setOfPred_clusterPt (f := map u atTop)).isCompact.exists_isGreatest
      (exists_clusterPt_of_compactSpace (map u atTop))
  -- it is at most the inverse of the mean
  have hcL : c ≤ (∑' k, r k)⁻¹ := by
    obtain ⟨U, hU, huU⟩ := mapClusterPt_iff_ultrafilter.1 hc
    obtain ⟨v, hv, hvc⟩ := exists_tendsto_translates u U hU
    have hv0 : v 0 = c := tendsto_nhds_unique (hv 0) huU
    have hc1 : c ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_of_tendsto' huU hu1)
    have hstep (d k : ℕ) (hd : v d = c) (hk : g k ≠ 0) : v (d + 1 + k) = c := by
      have hsum : ∑' k, g k * c = c := by rw [ENNReal.tsum_mul_right, hg, one_mul]
      have heq := renewal_limit_eq hg hu1 hu hU hv d
      rw [hd] at heq
      have h := eq_of_le_of_tsum_le (a := fun k ↦ g k * v (d + 1 + k)) (b := fun k ↦ g k * c)
        (fun k ↦ mul_le_mul_right (hcub (hvc _)) _) (hsum.trans heq).le (heq ▸ hc1) k
      exact (ENNReal.mul_right_inj hk
        (ENNReal.ne_top_of_tsum_ne_top (hg ▸ ENNReal.one_ne_top) k)).1 h
    have hcl : ∀ m ∈ AddSubmonoid.closure {n | ∃ k, n = k + 1 ∧ g k ≠ 0}, ∀ d, v d = c →
        v (d + m) = c := by
      intro m hm
      induction hm using AddSubmonoid.closure_induction with
      | mem m hm =>
        obtain ⟨k, rfl, hk⟩ := hm
        intro d hd
        have h := hstep d k hd hk
        rwa [add_assoc, add_comm 1 k] at h
      | zero => exact fun d hd ↦ hd
      | add m n _ _ hm hn =>
        intro d hd
        rw [← add_assoc]
        exact hn _ (hm d hd)
    obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge {n | ∃ k, n = k + 1 ∧ g k ≠ 0}
    have hvN (k : ℕ) : v (N + k) = c := by
      have h := hcl (N + k) (hN _ (by omega) (by rw [hgcd]; exact one_dvd _)) 0 hv0
      rwa [zero_add] at h
    have h := (renewal_limit_tail hr1 hu1 hs hU hv N).1
    simp only [hvN, ENNReal.tsum_mul_right] at h
    rw [ENNReal.le_inv_iff_mul_le, mul_comm]
    exact h
  -- every limit along an ultrafilter is the inverse of the mean
  refine (tendsto_iff_ultrafilter _ _ _).2 fun U hU ↦ ?_
  obtain ⟨v, hv, hvc⟩ := exists_tendsto_translates u U hU
  have hvL (d : ℕ) : v d ≤ (∑' k, r k)⁻¹ := (hcub (hvc d)).trans hcL
  suffices h : v 0 = (∑' k, r k)⁻¹ from h ▸ hv 0
  by_cases hfin : ∑' k, r k = ∞
  · have h0 := hvL 0
    rw [hfin, ENNReal.inv_top] at h0 ⊢
    exact le_antisymm h0 zero_le
  · have hne : ∑' k, r k ≠ 0 := by
      refine ((zero_lt_one.trans_eq hr0.symm).trans_le (ENNReal.le_tsum 0)).ne'
    have h1 := (renewal_limit_tail hr1 hu1 hs hU hv 0).2 hfin
    have h := eq_of_le_of_tsum_le (a := fun k ↦ r k * v (0 + k)) (b := fun k ↦ r k * (∑' k, r k)⁻¹)
      (fun k ↦ mul_le_mul_right (hvL _) _)
      (by rw [h1, ENNReal.tsum_mul_right, ENNReal.mul_inv_cancel hne hfin])
      (h1 ▸ ENNReal.one_ne_top) 0
    simpa only [hr0, one_mul, zero_add] using h

end Renewal

/-! ### The decomposition by the first visit -/

section FirstHit

variable {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]

/-- The probability `P_i(τ_j = k + 1)` that the first visit to `j` after time `0` occurs at time
`k + 1`. -/
noncomputable def firstHitProb (j : S) (k : ℕ) (i : S) : ℝ≥0∞ :=
  κ.pathKernel i {w | hitTime j w = ((k + 1 : ℕ) : ℕ∞)}

/-- The event `τ_j = n` is measurable. -/
private theorem measurableSet_hitTime_eq {j : S} (hj : MeasurableSet {j}) (n : ℕ) :
    MeasurableSet {w : ℕ → S | hitTime j w = (n : ℕ∞)} :=
  Filtration.piLE.le n _ ((isStoppingTime_hitTimeIter hj).1.measurableSet_eq n)

/-- The event `τ_j ≥ n + 1` is measurable. -/
private theorem measurableSet_le_hitTime {j : S} (hj : MeasurableSet {j}) (n : ℕ) :
    MeasurableSet {w : ℕ → S | ((n + 1 : ℕ) : ℕ∞) ≤ hitTime j w} := by
  have h : {w : ℕ → S | ((n + 1 : ℕ) : ℕ∞) ≤ hitTime j w} =
      {w : ℕ → S | hitTime j w ≤ (n : ℕ∞)}ᶜ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le, Nat.cast_add, Nat.cast_one]
    exact ENat.add_one_le_iff (ENat.natCast_ne_top n)
  rw [h]
  exact (Filtration.piLE.le n _ ((isStoppingTime_hitTimeIter hj).1 n)).compl

/-- The probabilities `P_i(τ_j = k + 1)` depend measurably on `i`. -/
theorem measurable_firstHitProb {j : S} (hj : MeasurableSet {j}) (k : ℕ) :
    Measurable (firstHitProb κ j k) :=
  κ.pathKernel.measurable_coe (measurableSet_hitTime_eq hj (k + 1))

/-- The sum over `k` of the `P_i(τ_j = k + 1)` is the hitting probability `P_i(τ_j < ∞)`. -/
theorem tsum_firstHitProb {j : S} (hj : MeasurableSet {j}) (i : S) :
    ∑' k, firstHitProb κ j k i = κ.hitProb i j := by
  have h : {w : ℕ → S | hitTime j w < ⊤} = ⋃ k : ℕ, {w | hitTime j w = ((k + 1 : ℕ) : ℕ∞)} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hw
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hw.ne
      have h1 := ((hitTime_eq_coe_iff j w n).1 hn.symm).1
      exact ⟨n - 1, by rw [Nat.sub_add_cancel h1, hn]⟩
    · rintro ⟨k, hk⟩
      rw [hk]
      exact ENat.natCast_lt_top _
  rw [Kernel.hitProb, h, measure_iUnion (fun k l hkl ↦ ?_) fun k ↦ measurableSet_hitTime_eq hj (k + 1)]
  · rfl
  · refine Set.disjoint_left.2 fun w hk hl ↦ hkl ?_
    have h1 : ((k + 1 : ℕ) : ℕ∞) = ((l + 1 : ℕ) : ℕ∞) :=
      (show hitTime j w = _ from hk).symm.trans hl
    have := Nat.cast_inj.1 h1
    omega

/-- `P_i(τ_j = 1) = p_{ij}`. -/
theorem firstHitProb_zero {j : S} (hj : MeasurableSet {j}) (i : S) :
    firstHitProb κ j 0 i = (κ ^ 1) i {j} := by
  rw [← map_eval_pathKernel κ 1 i, Measure.map_apply (measurable_pi_apply 1) hj, firstHitProb]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, hitTime_eq_coe_iff, Set.mem_preimage, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨le_rfl, h, fun j h1 h2 ↦ by omega⟩⟩

/-- The Markov property at time `1`: `P_i(τ_j = k + 2) = ∑_{l ≠ j} p_{il} P_l(τ_j = k + 1)`. -/
theorem firstHitProb_succ [MeasurableSingletonClass S] (j : S) (k : ℕ) (i : S) :
    firstHitProb κ j (k + 1) i = ∫⁻ l in {j}ᶜ, firstHitProb κ j k l ∂κ i := by
  have hj : MeasurableSet {j} := measurableSet_singleton j
  have hm : MeasurableSet {w : ℕ → S | w 0 ≠ j} :=
    (measurable_pi_apply 0 : Measurable fun w : ℕ → S ↦ w 0) hj.compl
  have hset : {w : ℕ → S | hitTime j w = ((k + 1 + 1 : ℕ) : ℕ∞)} =
      shiftPath 1 ⁻¹' ({w | hitTime j w = ((k + 1 : ℕ) : ℕ∞)} ∩ {w | w 0 ≠ j}) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, hitTime_eq_coe_iff, shiftPath]
    constructor
    · rintro ⟨-, h2, h3⟩
      exact ⟨⟨by omega, h2, fun l h4 h5 ↦ h3 _ (by omega) (by omega)⟩, h3 _ (by omega) (by omega)⟩
    · rintro ⟨⟨-, h2, h3⟩, h4⟩
      refine ⟨by omega, h2, fun l h5 h6 ↦ ?_⟩
      cases l with
      | zero => omega
      | succ l =>
        rcases Nat.eq_zero_or_pos l with rfl | hl
        · exact h4
        · exact h3 l hl (by omega)
  rw [firstHitProb, hset, pathKernel_shiftPath_preimage i 1
    ((measurableSet_hitTime_eq hj (k + 1)).inter hm), pow_one, ← lintegral_indicator hj.compl]
  refine lintegral_congr fun l ↦ ?_
  have h0 := ae_pathKernel_zero (κ := κ) (measurableSet_singleton l)
  by_cases hl : l = j
  · rw [Set.indicator_of_notMem (by simpa using hl)]
    refine measure_mono_null (fun w hw ↦ ?_) h0
    intro h
    exact hw.2 (h.trans hl)
  · rw [Set.indicator_of_mem (by simpa using hl), firstHitProb]
    refine measure_congr ?_
    filter_upwards [h0] with w hw
    refine propext ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    change w 0 ≠ j
    rwa [hw]

omit [IsMarkovKernel κ] in
/-- At time `0` the chain is in its initial state. -/
private theorem pow_zero_apply_self (j : S) : (κ ^ 0) j {j} = 1 := by
  have h0 : (κ ^ 0) j = Measure.dirac j := Kernel.id_apply j
  rw [h0, Measure.dirac_apply_of_mem (Set.mem_singleton j)]

/-- [kallenberg2021], in the proof of Theorem 11.26, the decomposition by the first visit to `j`:
`p^{n+1}_{ij} = ∑_{k ≤ n} P_i(τ_j = k + 1) p^{n-k}_{jj}`. -/
theorem pow_succ_apply_singleton_eq_sum [MeasurableSingletonClass S] (j : S) (n : ℕ) (i : S) :
    (κ ^ (n + 1)) i {j} =
      ∑ k ∈ Finset.range (n + 1), firstHitProb κ j k i * (κ ^ (n - k)) j {j} := by
  have hj : MeasurableSet {j} := measurableSet_singleton j
  induction n generalizing i with
  | zero =>
    rw [zero_add, Finset.sum_range_one, firstHitProb_zero κ hj, Nat.sub_self, pow_zero_apply_self,
      mul_one]
  | succ n ih =>
    have h1 : n + 1 + 1 = 1 + (n + 1) := by omega
    rw [h1, Kernel.pow_add_apply_eq_lintegral κ 1 (n + 1) i hj,
      ← lintegral_add_compl _ hj, lintegral_singleton' ((κ ^ (n + 1)).measurable_coe hj),
      ← firstHitProb_zero κ hj, add_comm 1 (n + 1), Finset.sum_range_succ', add_comm, mul_comm]
    congr 1
    simp only [ih, pow_one]
    rw [lintegral_finsetSum _ fun k _ ↦ (measurable_firstHitProb κ hj k).mul_const _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [lintegral_mul_const _ (measurable_firstHitProb κ hj k), ← firstHitProb_succ,
      Nat.add_sub_add_right]

/-- An extended natural number `m` is the number of the `k` with `k + 1 ≤ m`. -/
private theorem coe_eq_tsum_succ_le (m : ℕ∞) :
    (m : ℝ≥0∞) = ∑' k : ℕ, {k : ℕ | ((k + 1 : ℕ) : ℕ∞) ≤ m}.indicator 1 k := by
  rcases eq_or_ne m ⊤ with rfl | hm
  · simp
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.1 hm
    have h (k : ℕ) : {k : ℕ | ((k + 1 : ℕ) : ℕ∞) ≤ n}.indicator (1 : ℕ → ℝ≥0∞) k =
        if k < n then 1 else 0 := by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Nat.cast_le, Nat.succ_le_iff, Pi.one_apply]
    simp only [h, tsum_ite_lt fun _ ↦ 1]
    simp

/-- The mean recurrence time is `∑_k P_j(τ_j ≥ k + 1)`. -/
theorem meanReturnTime_eq_tsum {j : S} (hj : MeasurableSet {j}) :
    κ.meanReturnTime j = ∑' k : ℕ, κ.pathKernel j {w | ((k + 1 : ℕ) : ℕ∞) ≤ hitTime j w} := by
  calc κ.meanReturnTime j
      = ∫⁻ w, ∑' k : ℕ, {w : ℕ → S | ((k + 1 : ℕ) : ℕ∞) ≤ hitTime j w}.indicator 1 w
          ∂κ.pathKernel j := lintegral_congr fun w ↦ coe_eq_tsum_succ_le _
    _ = _ := by
      rw [lintegral_tsum fun k ↦
        (measurable_one.indicator (measurableSet_le_hitTime hj k)).aemeasurable]
      exact tsum_congr fun k ↦ lintegral_indicator_one (measurableSet_le_hitTime hj k)

/-- For an aperiodic state `j`, the greatest common divisor of the possible values of `τ_j` under
`P_j` is `1`. -/
private theorem setGcd_firstHitProb [MeasurableSingletonClass S] {j : S} (hj : κ.IsAperiodicState j) :
    Nat.setGcd {n | ∃ k, n = k + 1 ∧ firstHitProb κ j k j ≠ 0} = 1 := by
  have hj' : κ.period j = (1 : ℕ) := Eq.trans hj Nat.cast_one.symm
  refine Nat.dvd_one.1 (((((period_eq_iff κ j).1 1).1 hj').2 _).2 fun n hn hpos ↦ ?_)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ_apply_singleton_eq_sum] at hpos
    obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hk' := Finset.mem_range.1 hk
    have h1 : Nat.setGcd {n | ∃ k, n = k + 1 ∧ firstHitProb κ j k j ≠ 0} ∣ k + 1 :=
      Nat.setGcd_dvd_of_mem ⟨k, rfl, left_ne_zero_of_mul hne⟩
    have h2 : Nat.setGcd {n | ∃ k, n = k + 1 ∧ firstHitProb κ j k j ≠ 0} ∣ n - k := by
      rcases Nat.eq_zero_or_pos (n - k) with h0 | h0
      · rw [h0]
        exact dvd_zero _
      · exact ih _ (by omega) h0 (pos_iff_ne_zero.2 (right_ne_zero_of_mul hne))
    have h3 : n + 1 = k + 1 + (n - k) := by omega
    rw [h3]
    exact dvd_add h1 h2

end FirstHit

/-! ### 11.26 -/

section Limit

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] {κ : Kernel S S}
  [IsMarkovKernel κ]

omit [MeasurableSingletonClass S] in
/-- The transition probabilities are at most `1`. -/
private theorem pow_apply_le_one (κ : Kernel S S) [IsMarkovKernel κ] (n : ℕ) (i : S) (A : Set S) :
    (κ ^ n) i A ≤ 1 := by
  have := (isTransitionSemigroup_pow κ).isMarkovKernel n
  exact prob_le_one

/-- [kallenberg2021], Theorem 11.26, for `i = j`: `p^n_{jj} → 1 / E_j τ_j` for an aperiodic state
`j`. The space need not be countable. -/
theorem tendsto_pow_apply_self {j : S} (hj : κ.IsAperiodicState j) :
    Tendsto (fun n ↦ (κ ^ n) j {j}) atTop (𝓝 (κ.meanReturnTime j)⁻¹) := by
  have hm : MeasurableSet {j} := measurableSet_singleton j
  by_cases hrec : κ.IsRecurrentState j
  · rw [meanReturnTime_eq_tsum κ hm]
    refine tendsto_renewal (g := fun k ↦ firstHitProb κ j k j) ((tsum_firstHitProb κ hm j).trans hrec)
      ?_ (fun k ↦ ?_) ?_ (fun n ↦ pow_apply_le_one κ n j _)
      (fun n ↦ pow_succ_apply_singleton_eq_sum κ j n j) (setGcd_firstHitProb κ hj)
    · refine (congrArg _ (Set.eq_univ_of_forall fun w ↦ ?_)).trans measure_univ
      change ((0 + 1 : ℕ) : ℕ∞) ≤ hitTime j w
      simpa using one_le_hitTime j w
    · rw [firstHitProb, ← measure_union _ (measurableSet_le_hitTime hm (k + 1))]
      · congr 1
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_union]
        rw [le_iff_eq_or_lt, eq_comm (a := ((k + 1 : ℕ) : ℕ∞)), Nat.cast_add (k + 1) 1, Nat.cast_one,
          ENat.add_one_le_iff (ENat.natCast_ne_top _)]
      · refine Set.disjoint_left.2 fun w h1 h2 ↦ ?_
        have h3 : ((k + 1 + 1 : ℕ) : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) :=
          (show _ ≤ hitTime j w from h2).trans (show hitTime j w = _ from h1).le
        have := Nat.cast_le.1 h3
        omega
    · exact pow_zero_apply_self κ j
  · have htr := (not_isRecurrentState_iff κ j).1 hrec
    have hE := (isTransientState_iff_ae κ hm).2 htr
    have hfin : ∑' n : ℕ, (κ ^ (n + 1)) j {j} ≠ ∞ := by
      rw [← lintegral_occupation_eq_tsum_pow j hm]
      exact ne_top_of_le_ne_top (hE.1 ▸ hE.2.ne) le_self_add
    rw [(one_le_meanReturnTime κ hm).2 htr, ENNReal.inv_top]
    exact (tendsto_add_atTop_iff_nat 1).1 (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfin)

end Limit

section Countable

variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ]

set_option linter.unusedSectionVars false in -- the main statement assumes `[Countable S]`
/-- [kallenberg2021], Theorem 11.26 (Kolmogorov): for states `i`, `j` with `j` aperiodic,
`p^n_{ij} → P_i(τ_j < ∞) / E_j τ_j`. The chain need not be irreducible. The quotient is taken in
`[0, ∞]`, where `E_j τ_j ≥ 1`; if `E_j τ_j = ∞`, the limit is `0`. -/
theorem tendsto_pow_apply_singleton (i : S) {j : S} (hj : κ.IsAperiodicState j) :
    Tendsto (fun n ↦ (κ ^ n) i {j}) atTop (𝓝 (κ.hitProb i j / κ.meanReturnTime j)) := by
  have hm : MeasurableSet {j} := measurableSet_singleton j
  have hfin : ∑' k, firstHitProb κ j k i ≠ ∞ := by
    rw [tsum_firstHitProb κ hm i]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (hitProb_le_one i j)
  have h := tendsto_sum_range_mul (f := fun k ↦ firstHitProb κ j k i) (v := fun n ↦ (κ ^ n) j {j})
    hfin (fun n ↦ pow_apply_le_one κ n j _) (tendsto_pow_apply_self hj)
  rw [tsum_firstHitProb κ hm i, ← div_eq_mul_inv] at h
  exact (tendsto_add_atTop_iff_nat 1).1
    (h.congr fun n ↦ (pow_succ_apply_singleton_eq_sum κ j n i).symm)

/-! ### 11.25 -/

omit [IsMarkovKernel κ] in
/-- A nonzero finite family of weights `c` with `c = c p` gives an invariant distribution. -/
private theorem exists_isInvariantDistribution_of_tsum {c : S → ℝ≥0∞} (h0 : ∑' i, c i ≠ 0)
    (hfin : ∑' i, c i ≠ ∞) (hc : ∀ j, c j = ∑' i, c i * κ i {j}) :
    ∃ ν : Measure S, κ.IsInvariantDistribution ν := by
  let ν : Measure S := Measure.count.withDensity fun i ↦ (∑' i, c i)⁻¹ * c i
  have hν (i : S) : ν {i} = (∑' i, c i)⁻¹ * c i := by
    rw [withDensity_apply _ (measurableSet_singleton i), lintegral_singleton, Measure.count_singleton,
      mul_one]
  refine ⟨ν, ⟨?_⟩, (invariant_iff_tsum κ ν).2 fun j ↦ ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      ENNReal.tsum_mul_left, ENNReal.inv_mul_cancel h0 hfin]
  · simp only [hν, mul_assoc, ENNReal.tsum_mul_left]
    rw [← hc]

/-- [kallenberg2021], Lemma 11.25: for an irreducible and aperiodic chain, if the convergence
`p^n_{ij} → 0` fails for some `i`, `j`, then an invariant distribution exists. -/
theorem exists_isInvariantDistribution (hκ : κ.IsIrreducibleChain)
    (haper : ∀ i, κ.IsAperiodicState i)
    (h : ¬ ∀ i j, Tendsto (fun n ↦ (κ ^ n) i {j}) atTop (𝓝 0)) :
    ∃ ν : Measure S, κ.IsInvariantDistribution ν := by
  have hm (x : S) : MeasurableSet {x} := measurableSet_singleton x
  -- some mean recurrence time is finite, so that the chain is recurrent
  obtain ⟨j, hj⟩ : ∃ j, κ.meanReturnTime j ≠ ∞ := by
    by_contra! hall
    refine h fun i j ↦ ?_
    have h1 := tendsto_pow_apply_singleton i (haper j)
    rwa [hall j, ENNReal.div_top] at h1
  have hrec : κ.IsRecurrentState j := by
    by_contra hnot
    exact hj ((one_le_meanReturnTime κ (hm j)).2 ((not_isRecurrentState_iff κ j).1 hnot))
  -- the limits of the row of `j`
  let c : S → ℝ≥0∞ := fun k ↦ (κ.meanReturnTime k)⁻¹
  have hc (k : S) : Tendsto (fun n ↦ (κ ^ n) j {k}) atTop (𝓝 (c k)) := by
    have h1 := tendsto_pow_apply_singleton j (haper k)
    rwa [hitProb_eq_one_of_isRecurrentState hrec (hκ j j) (hκ j k), one_div] at h1
  have hc1 : ∑' k, c k ≤ 1 := by
    refine tsum_le_of_tendsto hc tendsto_const_nhds fun s ↦ Eventually.of_forall fun n ↦ ?_
    rw [sum_measure_singleton]
    exact pow_apply_le_one κ n j _
  have hc0 : ∑' k, c k ≠ 0 := fun h0 ↦ hj (ENNReal.inv_eq_zero.1 (ENNReal.tsum_eq_zero.1 h0 j))
  have hcfin : ∑' k, c k ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hc1
  -- `c p ≤ c`, by Fatou's lemma
  have hsub (k : S) : ∑' i, c i * κ i {k} ≤ c k := by
    refine tsum_le_of_tendsto (a := fun n i ↦ (κ ^ n) j {i} * κ i {k})
      (fun i ↦ ENNReal.Tendsto.mul_const (hc i) (.inr (measure_ne_top _ _)))
      ((tendsto_add_atTop_iff_nat 1).2 (hc k)) fun s ↦ Eventually.of_forall fun n ↦ ?_
    refine (ENNReal.sum_le_tsum s).trans ?_
    rw [Kernel.pow_add_apply_eq_lintegral κ n 1 j (hm k), pow_one, lintegral_countable']
    exact (tsum_congr fun i ↦ mul_comm _ _).le
  -- both sides have the same finite sum
  have hsum : ∑' k, ∑' i, c i * κ i {k} = ∑' i, c i := by
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun i ↦ ?_
    have h1 : ∑' k, κ i {k} = 1 := by
      have h2 := lintegral_countable' (μ := κ i) (fun _ ↦ 1)
      simpa using h2.symm
    rw [ENNReal.tsum_mul_left, h1, mul_one]
  exact exists_isInvariantDistribution_of_tsum hc0 hcfin fun k ↦
    (eq_of_le_of_tsum_le hsub hsum.ge (hsum ▸ hcfin) k).symm

/-! ### 11.22 -/

omit [Countable S] [MeasurableSingletonClass S] in
/-- For an invariant distribution `ν`, the law `P_ν` is invariant under the shifts. -/
theorem map_shiftPath_bind_pathKernel {ν : Measure S} (hν : κ.IsInvariantDistribution ν) (n : ℕ) :
    (ν.bind κ.pathKernel).map (shiftPath n) = ν.bind κ.pathKernel := by
  have hs : Measurable (shiftPath n : (ℕ → S) → ℕ → S) :=
    Measurable.of_eval fun s ↦ measurable_pi_apply (s + n)
  ext A hA
  rw [Measure.map_apply hs hA, Measure.bind_apply (hs hA) (Kernel.aemeasurable _),
    Measure.bind_apply hA (Kernel.aemeasurable _)]
  simp only [pathKernel_shiftPath_preimage _ n hA]
  rw [← Measure.lintegral_bind (κ ^ n).aemeasurable (κ.pathKernel.measurable_coe hA).aemeasurable,
    ((isInvariantDistribution_iff_pow κ ν).1 hν).2 n]

omit [Countable S] [MeasurableSingletonClass S] in
/-- The law `P_ν` determines the initial distribution `ν`. -/
theorem map_eval_zero_bind_pathKernel (κ : Kernel S S) [IsMarkovKernel κ] (ν : Measure S) :
    (ν.bind κ.pathKernel).map (fun w ↦ w 0) = ν := by
  have h0 : Measurable fun w : ℕ → S ↦ w 0 := measurable_pi_apply 0
  ext A hA
  rw [Measure.map_apply h0 hA, Measure.bind_apply (h0 hA) (Kernel.aemeasurable _)]
  have h (x : S) : κ.pathKernel x ((fun w ↦ w 0) ⁻¹' A) = A.indicator 1 x := by
    have h1 : (κ ^ 0) x = Measure.dirac x := Kernel.id_apply x
    rw [← Measure.map_apply h0 hA, map_eval_pathKernel, h1, Measure.dirac_apply' _ hA]
  simp only [h, lintegral_indicator_one hA]

/-- [kallenberg2021], Theorem 11.22 (Markov, Kolmogorov, Orey): for an irreducible and aperiodic
chain, exactly one of two cases occurs. (i) There is a unique invariant distribution `ν`; it
satisfies `ν {i} > 0` for every `i`, and for every initial distribution `μ` the law `P_μ ∘ θ_n⁻¹` of
the shifted path converges to `P_ν` in total variation, on the path space. (ii) There is no
invariant distribution, and `p^n_{ij} → 0` for all `i`, `j`. -/
theorem convergence_dichotomy (hκ : κ.IsIrreducibleChain) (haper : ∀ i, κ.IsAperiodicState i) :
    Xor
      (∃ ν : Measure S, κ.IsInvariantDistribution ν ∧
        (∀ ν', κ.IsInvariantDistribution ν' → ν' = ν) ∧ (∀ i, 0 < ν {i}) ∧
        ∀ μ : Measure S, IsProbabilityMeasure μ →
          Tendsto (fun n ↦ etvDist ((μ.bind κ.pathKernel).map (shiftPath n)) (ν.bind κ.pathKernel))
            atTop (𝓝 0))
      ((∀ ν : Measure S, ¬ κ.IsInvariantDistribution ν) ∧
        ∀ i j, Tendsto (fun n ↦ (κ ^ n) i {j}) atTop (𝓝 0)) := by
  by_cases hex : ∃ ν : Measure S, κ.IsInvariantDistribution ν
  · obtain ⟨ν, hν⟩ := hex
    have := hν.isProbabilityMeasure
    have hlim (μ : Measure S) (_ : IsProbabilityMeasure μ) :
        Tendsto (fun n ↦ etvDist ((μ.bind κ.pathKernel).map (shiftPath n)) (ν.bind κ.pathKernel))
          atTop (𝓝 0) := by
      have h := tendsto_etvDist_shift_of_recurrent_prod
        (isIrreducibleChain_parallelComp hκ haper hκ haper).1
        (isRecurrentState_parallelComp hκ haper hκ haper hν hν) μ ν
      simpa only [map_shiftPath_bind_pathKernel hν] using h
    refine .inl ⟨⟨ν, hν, fun ν' hν' ↦ ?_, invariant_singleton_pos hκ hν.invariant, hlim⟩,
      fun h ↦ h.1 ν hν⟩
    have := hν'.isProbabilityMeasure
    have h := hlim ν' this
    simp only [map_shiftPath_bind_pathKernel hν'] at h
    have heq := etvDist_eq_zero_iff.1 (tendsto_nhds_unique tendsto_const_nhds h)
    rw [← map_eval_zero_bind_pathKernel κ ν', heq, map_eval_zero_bind_pathKernel]
  · refine .inr ⟨⟨not_exists.1 hex, ?_⟩, fun ⟨ν, hν, _⟩ ↦ hex ⟨ν, hν⟩⟩
    by_contra h
    exact hex (exists_isInvariantDistribution hκ haper h)

end Countable

end Kallenberg.Internal.Markov
