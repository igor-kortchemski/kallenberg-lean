/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsExchangeableLimits
public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.LimitTheorems.StrongLaws
public import Kallenberg.Internal.Exchangeability.BridgePartitions
public import Kallenberg.Internal.Exchangeability.BridgePaths
public import Kallenberg.Internal.Exchangeability.UniformJumpConvergence
-- `import all` for the private `tendsto_indicator_Iic_nhdsGT`, `tendsto_indicator_Iic_nhdsLT`
import all Kallenberg.Internal.Exchangeability.UniformJumpConvergence
public import Kallenberg.Internal.FunctionalConvergence.CadlagPathSpaceChecks
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Probability.CDF
public import Mathlib.Topology.Order.IntermediateValue

/-! # Auxiliary results: Grid paths and interpolation between knots

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.DirectingPairs`.
* The partial sums of finitely many numbers along the grid `j / m` are càdlàg paths on `[0, 1]` that
  depend measurably on the numbers.
* `GridPaths.align`: the increasing bijection of `[0, 1]` that is affine between given knots and
  moves them to the points of the grid. It is close to the identity when the knots are close to the
  grid.
* `GridPaths.ranks`: the order statistics of `m` independent uniform times are uniformly close to
  the grid in probability, as `m → ∞`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

/-! ### Grid paths -/

section Paths

/-- The time `(j + 1) / m` of the grid, for `j < m`. -/
private noncomputable def gridTime {m : ℕ} (j : Fin m) : I :=
  ⟨((j : ℝ) + 1) / m, by positivity, div_le_one_of_le₀ (by exact_mod_cast j.isLt) (Nat.cast_nonneg m)⟩

private lemma gridPartialSum_eq_sum_indicator {m : ℕ} (x : Fin m → ℝ) (t : I) :
    gridPartialSum x t = ∑ j, x j * (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (gridTime j) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hm : (0 : ℝ) < m := by exact_mod_cast j.pos
  have hiff : gridTime j ∈ Set.Iic t ↔ ((j : ℕ) : ℝ) + 1 ≤ m * (t : ℝ) := by
    rw [Set.mem_Iic, ← Subtype.coe_le_coe, gridTime, div_le_iff₀' hm]
  by_cases h : ((j : ℕ) : ℝ) + 1 ≤ m * (t : ℝ)
  · rw [ite_eq_left h, Set.indicator_of_mem (hiff.2 h), mul_one]
  · rw [ite_eq_right h, Set.indicator_of_notMem (fun h' ↦ h (hiff.1 h')), mul_zero]

private lemma isCadlag_gridPartialSum {m : ℕ} (x : Fin m → ℝ) : IsCadlag (gridPartialSum x) := by
  have h : gridPartialSum x = fun t ↦ ∑ j, x j * (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (gridTime j) :=
    funext (gridPartialSum_eq_sum_indicator x)
  rw [h]
  exact ⟨fun t ↦ tendsto_finsetSum _ fun j _ ↦ (tendsto_indicator_Iic_nhdsGT (gridTime j) t).const_mul (x j),
    fun t ↦ ⟨_, tendsto_finsetSum _ fun j _ ↦ (tendsto_indicator_Iic_nhdsLT (gridTime j) t).const_mul (x j)⟩⟩

/-- Check of `gridPartialSum`: its paths are right-continuous with left limits, and depend
measurably on the numbers `x_j`; the value at time `1` is the sum of all the `x_j`. So the processes
`X n` of the theorems on sampling processes exist. -/
theorem exists_measurable_cadlagMap_eq_gridPartialSum (m : ℕ) :
    (∃ F : (Fin m → ℝ) → CadlagMap I ℝ, Measurable F ∧ ∀ x t, F x t = gridPartialSum x t) ∧
      ∀ x : Fin m → ℝ, gridPartialSum x 1 = ∑ j, x j := by
  refine ⟨⟨fun x ↦ ⟨gridPartialSum x, isCadlag_gridPartialSum x⟩, ?_, fun _ _ ↦ rfl⟩, fun x ↦ ?_⟩
  · refine Internal.FunctionalConvergence.measurable_cadlagMap_iff.2 fun t ↦ ?_
    change Measurable fun x : Fin m → ℝ ↦ gridPartialSum x t
    simp_rw [gridPartialSum_eq_sum_indicator]
    fun_prop
  · refine Finset.sum_congr rfl fun j _ ↦ ite_eq_left ?_
    rw [Set.Icc.coe_one, mul_one]
    exact_mod_cast j.isLt

end Paths

/-! ### Interpolation between knots -/

section Align

/-- A point between the first and the last term of a finite sequence is between two consecutive
terms. -/
private lemma exists_castSucc_le_lt_succ {α : Type*} [LinearOrder α] {m : ℕ} (a : Fin (m + 1) → α) {x : α} (h0 : a 0 ≤ x)
    (h1 : x < a (Fin.last m)) : ∃ j : Fin m, a j.castSucc ≤ x ∧ x < a j.succ := by
  by_contra! h
  exact h1.not_ge (Fin.induction h0 h (Fin.last m))

/-- The continuous function that is `0` before `p`, `1` after `q` and affine between `p` and `q`. -/
private noncomputable def ramp (p q t : ℝ) : ℝ := min 1 (max 0 ((t - p) / (q - p)))

private lemma continuous_ramp (p q : ℝ) : Continuous (ramp p q) := by
  unfold ramp
  fun_prop

private lemma monotone_ramp {p q : ℝ} (h : p < q) : Monotone (ramp p q) := fun s t hst ↦ by
  have := sub_pos.2 h
  unfold ramp
  gcongr

private lemma ramp_of_le {p q t : ℝ} (h : p < q) (ht : t ≤ p) : ramp p q t = 0 := by
  rw [ramp, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sub_pos.2 h).le), min_eq_right zero_le_one]

private lemma ramp_of_ge {p q t : ℝ} (h : p < q) (ht : q ≤ t) : ramp p q t = 1 :=
  min_eq_left (le_max_of_le_right ((one_le_div (sub_pos.2 h)).2 (sub_le_sub_right ht p)))

private lemma ramp_lt_ramp {p q s t : ℝ} (hs : p ≤ s) (hq : s < q) (hst : s < t) : ramp p q s < ramp p q t := by
  have h : 0 < q - p := sub_pos.2 (hs.trans_lt hq)
  have h1 : (s - p) / (q - p) < 1 := (div_lt_one h).2 (sub_lt_sub_right hq p)
  have h2 : (s - p) / (q - p) < (t - p) / (q - p) := (div_lt_div_iff_of_pos_right h).2 (sub_lt_sub_right hst p)
  rw [ramp, max_eq_right (div_nonneg (sub_nonneg.2 hs) h.le), min_eq_right h1.le]
  exact lt_min h1 (lt_max_of_lt_right h2)

/-- The function that is affine between the consecutive knots `a i` and has the value `i / m` at
`a i`. -/
private noncomputable def interp {m : ℕ} (a : Fin (m + 1) → I) (t : I) : ℝ :=
  ∑ j : Fin m, ramp (a j.castSucc) (a j.succ) t / m

variable {m : ℕ} {a : Fin (m + 1) → I}

private lemma continuous_interp : Continuous (interp a) :=
  continuous_finsetSum _ fun _ _ ↦ ((continuous_ramp _ _).comp continuous_subtype_val).div_const _

private lemma strictMono_interp (ha : StrictMono a) (hz : a 0 = 0) (ho : a (Fin.last m) = 1) : StrictMono (interp a) := by
  intro s t hst
  obtain ⟨j, h1, h2⟩ := exists_castSucc_le_lt_succ a (x := s) (hz ▸ unitInterval.nonneg') (ho ▸ hst.trans_le unitInterval.le_one')
  have hm : (0 : ℝ) < m := by exact_mod_cast j.pos
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · exact div_le_div_of_nonneg_right (monotone_ramp (ha i.castSucc_lt_succ) hst.le) hm.le
  · exact div_lt_div_of_pos_right (ramp_lt_ramp h1 h2 hst) hm

private lemma interp_knot (ha : StrictMono a) (i : Fin (m + 1)) : interp a (a i) = (i.val : ℝ) / m := by
  have h := sum_ite_succ_le (fun k : Fin (m + 1) ↦ (k.val : ℝ)) i
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, add_sub_cancel_left] at h
  rw [interp, ← Finset.sum_div, ← h]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : ((a j.castSucc : I) : ℝ) < a j.succ := ha j.castSucc_lt_succ
  split_ifs with hi
  · exact ramp_of_ge hj (ha.monotone hi)
  · exact ramp_of_le hj (ha.monotone (Fin.le_castSucc_iff.2 (not_le.1 hi)))

/-- Knots `0 = a 0 < ⋯ < a m = 1` at distance at most `δ` from the points `i / m` of the grid are
moved to the grid by an increasing bijection of `[0, 1]` at uniform distance at most `δ + 1 / m`
from the identity. -/
theorem GridPaths.align {m : ℕ} (a : Fin (m + 1) → I) (ha : StrictMono a) (hz : a 0 = 0) (ho : a (Fin.last m) = 1) {δ : ℝ}
    (hd : ∀ i, |(a i : ℝ) - (i.val : ℝ) / m| ≤ δ) :
    ∃ φ : I ≃o I, (∀ i, (φ (a i) : ℝ) = (i.val : ℝ) / m) ∧ ∀ t, dist (φ t) t ≤ δ + 1 / m := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact zero_ne_one (hz.symm.trans ho)
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have hmono := strictMono_interp ha hz ho
  have h0 : interp a 0 = 0 := by simpa [hz] using interp_knot ha 0
  have h1 : interp a 1 = 1 := by simpa [ho, hm.ne'] using interp_knot ha (Fin.last m)
  have hmem (t : I) : interp a t ∈ I :=
    ⟨h0 ▸ hmono.monotone unitInterval.nonneg', h1 ▸ hmono.monotone unitInterval.le_one'⟩
  let f : I → I := fun t ↦ ⟨interp a t, hmem t⟩
  have hf : StrictMono f := fun s t hst ↦ hmono hst
  have hsurj : Function.Surjective f := fun y ↦ by
    have hy : (y : ℝ) ∈ Set.Icc (interp a 0) (interp a 1) := by rw [h0, h1]; exact y.2
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one : (0 : I) ≤ 1) continuous_interp.continuousOn hy
    exact ⟨t, Subtype.ext ht⟩
  refine ⟨hf.orderIsoOfSurjective f hsurj, fun i ↦ interp_knot ha i, fun t ↦ ?_⟩
  change |interp a t - (t : ℝ)| ≤ δ + 1 / m
  rcases eq_or_lt_of_le (unitInterval.le_one' (t := t)) with rfl | ht
  · rw [h1, Set.Icc.coe_one, sub_self, abs_zero]
    exact add_nonneg ((abs_nonneg _).trans (hd 0)) (by positivity)
  · obtain ⟨j, hj1, hj2⟩ := exists_castSucc_le_lt_succ a (x := t) (hz ▸ unitInterval.nonneg') (ho ▸ ht)
    have h2 := hmono.monotone hj1
    have h3 := hmono.monotone hj2.le
    have h4 := abs_le.1 (hd j.castSucc)
    have h5 := abs_le.1 (hd j.succ)
    have h6 : ((a j.castSucc : I) : ℝ) ≤ t := hj1
    have h7 : (t : ℝ) ≤ a j.succ := hj2.le
    rw [interp_knot ha] at h2 h3
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, add_div] at h2 h3 h4 h5
    rw [abs_le]
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

end Align

/-! ### Order statistics of uniform times -/

section Ranks

/-- The empirical distribution function of `m` distinct numbers has the value `(j + 1) / m` at the
number of rank `j`. -/
private lemma empiricalCDF_sort {u : ℕ → I} (hu : Function.Injective u) {m : ℕ} (j : Fin m) :
    empiricalCDF (fun k ↦ (u k : ℝ)) m (u (Tuple.sort (fun i : Fin m ↦ u i.val) j).val) = ((j.val : ℝ) + 1) / m := by
  set s := Tuple.sort fun i : Fin m ↦ u i.val with hs
  have hmono : StrictMono fun i : Fin m ↦ u (s i).val :=
    (Tuple.monotone_sort fun i : Fin m ↦ u i.val).strictMono_of_injective
      (hu.comp (Fin.val_injective.comp s.injective))
  have hle (i : Fin m) : (u (s i).val : ℝ) ≤ u (s j).val ↔ i ≤ j := hmono.le_iff_le
  rw [empiricalCDF, Finset.sum_range (fun k ↦ if (u k : ℝ) ≤ u (s j).val then (1 : ℝ) else 0),
    ← Equiv.sum_comp s fun i : Fin m ↦ if (u i.val : ℝ) ≤ u (s j).val then (1 : ℝ) else 0]
  simp only [hle]
  rw [Finset.sum_boole, Finset.filter_ge_eq_Iic, Fin.card_Iic, Nat.cast_add, Nat.cast_one, inv_mul_eq_div]

private lemma bddAbove_abs_empiricalCDF_sub_cdf (u : ℕ → ℝ) (n : ℕ) (μ : Measure ℝ) :
    BddAbove (Set.range fun x : ℝ ↦ |empiricalCDF u n x - cdf μ x|) := by
  refine ⟨1 + 1, ?_⟩
  rintro _ ⟨x, rfl⟩
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [empiricalCDF, Finset.sum_boole, abs_of_nonneg (by positivity), inv_mul_eq_div]
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg n)
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)
  · rw [abs_of_nonneg (cdf_nonneg _ _)]
    exact cdf_le_one _ _

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {τ : ℕ → Ω → I}

private lemma cdf_map_of_isUniformFamily [IsProbabilityMeasure P] (h : IsUniformFamily τ P) (t : I) :
    cdf (P.map fun w ↦ (τ 0 w : ℝ)) t = t := by
  have hm : Measurable fun w ↦ (τ 0 w : ℝ) := measurable_subtype_coe.comp (h.measurable 0)
  have : IsProbabilityMeasure (P.map fun w ↦ (τ 0 w : ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hset : (fun w ↦ (τ 0 w : ℝ)) ⁻¹' Set.Iic (t : ℝ) = τ 0 ⁻¹' Set.Iic t := rfl
  rw [cdf_eq_real, map_measureReal_apply hm measurableSet_Iic, hset, ← map_measureReal_apply (h.measurable 0) measurableSet_Iic,
    (h.hasLaw 0).map_eq, Measure.real_def, unitInterval.volume_Iic, ENNReal.toReal_ofReal t.2.1]

/-- The permutation that sorts finitely many random variables has measurable level sets. -/
private lemma measurableSet_sort_eq (hτ : ∀ i, Measurable (τ i)) {m : ℕ} (π : Equiv.Perm (Fin m)) :
    MeasurableSet {w | π = Tuple.sort fun i : Fin m ↦ τ i.val w} := by
  have hset : {w | π = Tuple.sort fun i : Fin m ↦ τ i.val w} =
      (⋂ (i) (l) (_ : i ≤ l), {w | τ (π i).val w ≤ τ (π l).val w}) ∩
        ⋂ (i) (l) (_ : i < l) (_ : ¬ π i < π l), {w | τ (π i).val w = τ (π l).val w}ᶜ := by
    ext w
    rw [Set.mem_ofPred_eq, Tuple.eq_sort_iff]
    simp only [Monotone, Function.comp_apply, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_compl_iff]
    exact and_congr Iff.rfl ⟨fun h i l hil hn he ↦ hn (h i l hil he), fun h i l hil he ↦ by_contra fun hn ↦ h i l hil hn he⟩
  rw [hset]
  refine MeasurableSet.inter ?_ ?_
  · exact .iInter fun i ↦ .iInter fun l ↦ .iInter fun _ ↦ measurableSet_le (hτ _) (hτ _)
  · exact .iInter fun i ↦ .iInter fun l ↦ .iInter fun _ ↦ .iInter fun _ ↦ (measurableSet_eq_fun (hτ _) (hτ _)).compl

private lemma measurableSet_exists_lt_abs_sort_sub (hτ : ∀ i, Measurable (τ i)) (δ : ℝ) (m : ℕ) :
    MeasurableSet {w | ∃ j : Fin m, δ < |(τ ((Tuple.sort (fun i : Fin m ↦ τ i.val w) j).val) w : ℝ) - ((j.val : ℝ) + 1) / m|} := by
  have hset : {w | ∃ j : Fin m, δ < |(τ ((Tuple.sort (fun i : Fin m ↦ τ i.val w) j).val) w : ℝ) - ((j.val : ℝ) + 1) / m|} =
      ⋃ π : Equiv.Perm (Fin m), {w | π = Tuple.sort fun i : Fin m ↦ τ i.val w} ∩
        ⋃ j : Fin m, {w | δ < |(τ (π j).val w : ℝ) - ((j.val : ℝ) + 1) / m|} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_eq_left]
  rw [hset]
  refine .iUnion fun π ↦ (measurableSet_sort_eq hτ π).inter (.iUnion fun j ↦ measurableSet_lt measurable_const ?_)
  exact continuous_abs.measurable.comp ((measurable_subtype_coe.comp (hτ _)).sub_const _)

/-- The order statistics of `m` independent uniform times are uniformly close to the points
`(j + 1) / m` of the grid, with probability tending to `1` as `m → ∞`. -/
theorem GridPaths.ranks {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℕ → Ω → I} (h : IsUniformFamily τ P)
    (δ : ℝ) (hd : 0 < δ) :
    Tendsto (fun m : ℕ ↦ P {w | ∃ j : Fin m, δ < |(τ ((Tuple.sort (fun i : Fin m ↦ τ i.val w) j).val) w : ℝ) - ((j.val : ℝ) + 1) / m|})
      atTop (𝓝 0) := by
  have hm (k : ℕ) : Measurable fun w ↦ (τ k w : ℝ) := measurable_subtype_coe.comp (h.measurable k)
  have hind : iIndepFun (fun k w ↦ (τ k w : ℝ)) P := h.iIndepFun.comp (fun _ x ↦ (x : ℝ)) fun _ ↦ measurable_subtype_coe
  have hid (k : ℕ) : IdentDistrib (fun w ↦ (τ k w : ℝ)) (fun w ↦ (τ 0 w : ℝ)) P P :=
    ((h.hasLaw k).identDistrib (h.hasLaw 0)).comp measurable_subtype_coe
  rw [← measure_empty (μ := P)]
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty
    (measurableSet_exists_lt_abs_sort_sub h.measurable δ) ?_
  filter_upwards [Kallenberg.glivenkoCantelli (fun k w ↦ (τ k w : ℝ)) hm hind hid, ae_injective_of_isUniformFamily h] with w hw hinj
  filter_upwards [hw.eventually_lt_const hd] with m hlt
  simp only [Set.mem_empty_iff_false, iff_false, not_exists, not_lt]
  intro j
  have hle := le_ciSup (bddAbove_abs_empiricalCDF_sub_cdf (fun k ↦ (τ k w : ℝ)) m (P.map fun w ↦ (τ 0 w : ℝ)))
    (τ ((Tuple.sort (fun i : Fin m ↦ τ i.val w) j).val) w : ℝ)
  simp only [empiricalCDF_sort hinj j, cdf_map_of_isUniformFamily h] at hle
  rw [abs_sub_comm]
  exact hle.trans hlt.le

end Ranks

end Kallenberg.Internal.Exchangeability
