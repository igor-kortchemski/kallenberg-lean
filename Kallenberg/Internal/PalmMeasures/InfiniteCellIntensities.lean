/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Mathlib.Logic.Equiv.Nat

/-! # A counterexample with infinite intensity of all the cells

Proof of the counterexample to Theorem 31.9 (i) without a finiteness condition, stated in
`Kallenberg.PalmMeasures.LocalPalmApproximation`.

* `dyadicSystem` is the dissection system of the half-open dyadic intervals of `ℝ`, see
  `isDissectionSystem_dyadicSystem` and `exists_mem_dyadicSystem_subset`.
* The counterexample puts masses at the first `N` dyadic numbers of `(0, 1)`, where
  `P{N ≥ i} = 1 / i`. Each level of dyadic numbers that is fine enough adds to the intensity of a
  dyadic interval a mass bounded below, so the intensity of the interval is infinite. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-! ### The dyadic dissection system of the real line -/

/-- The dyadic dissection system of `ℝ`: the sets of level `n` are the intervals
`[a / 2^n, (a + 1) / 2^n)`, for `a ∈ ℤ`, indexed by `ℕ`. -/
noncomputable def dyadicSystem (n j : ℕ) : Set ℝ :=
  Set.Ico ((Equiv.intEquivNat.symm j : ℝ) / 2 ^ n) (((Equiv.intEquivNat.symm j : ℝ) + 1) / 2 ^ n)

/-- A point `x` is in the dyadic interval with left end `a / 2^n` if and only if `a` is the integer
part of `x 2^n`. -/
theorem mem_dyadicSystem_iff {n j : ℕ} {x : ℝ} : x ∈ dyadicSystem n j ↔ ⌊x * 2 ^ n⌋ = Equiv.intEquivNat.symm j := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [dyadicSystem, Set.mem_Ico, div_le_iff₀ h2, lt_div_iff₀ h2, Int.floor_eq_iff]

/-- Every point is in the dyadic interval of level `n` given by its integer part. -/
theorem mem_dyadicSystem_floor (n : ℕ) (x : ℝ) : x ∈ dyadicSystem n (Equiv.intEquivNat ⌊x * 2 ^ n⌋) := by
  rw [mem_dyadicSystem_iff, Equiv.symm_apply_apply]

/-- The dyadic intervals contain arbitrarily small neighbourhoods, half-open on the right, of each
point: in each open set `U ∋ s` there is a dyadic interval that contains `s`. -/
theorem exists_mem_dyadicSystem_subset (s : ℝ) (U : Set ℝ) (hU : IsOpen U) (hs : s ∈ U) : ∃ n j, s ∈ dyadicSystem n j ∧ dyadicSystem n j ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU s hs
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n, _, mem_dyadicSystem_floor n s, fun y hy ↦ hball ?_⟩
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hn' : 1 < ε * 2 ^ n := by
    rw [one_div, inv_pow] at hn
    exact (inv_lt_iff_one_lt_mul₀ h2).1 hn
  have hs' := mem_dyadicSystem_floor n s
  rw [mem_dyadicSystem_iff, Int.floor_eq_iff] at hy hs'
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
  constructor <;> refine lt_of_mul_lt_mul_right ?_ h2.le <;> linarith [hy.1, hy.2, hs'.1, hs'.2]

/-- The dyadic intervals form a dissection system of `ℝ`. -/
theorem isDissectionSystem_dyadicSystem : IsDissectionSystem dyadicSystem where
  measurableSet _ _ := measurableSet_Ico
  isBounded _ _ := Metric.isBounded_Ico _ _
  pairwise_disjoint n i j hij := by
    refine Set.disjoint_left.2 fun x hi hj ↦ hij ?_
    rw [mem_dyadicSystem_iff] at hi hj
    exact Equiv.intEquivNat.symm.injective (hi.symm.trans hj)
  iUnion_eq_univ n := Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨_, mem_dyadicSystem_floor n x⟩
  nested n j := by
    refine ⟨Equiv.intEquivNat (Equiv.intEquivNat.symm j / 2), fun x hx ↦ ?_⟩
    rw [mem_dyadicSystem_iff] at hx ⊢
    rw [Equiv.symm_apply_apply, ← hx]
    have h : x * 2 ^ n = x * 2 ^ (n + 1) / (2 : ℕ) := by rw [pow_succ]; push_cast; ring
    rw [h, Int.floor_div_natCast]
    rfl
  generateFrom_eq := by
    refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
    · rintro _ ⟨n, j, rfl⟩
      exact measurableSet_Ico
    · rw [BorelSpace.measurable_eq (α := ℝ), borel]
      refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
      have hUn : U = ⋃ (p : ℕ × ℕ) (_ : dyadicSystem p.1 p.2 ⊆ U), dyadicSystem p.1 p.2 := by
        refine Set.Subset.antisymm (fun s hs ↦ ?_) (Set.iUnion₂_subset fun _ h ↦ h)
        obtain ⟨n, j, h1, h2⟩ := exists_mem_dyadicSystem_subset s U hU hs
        exact Set.mem_iUnion₂.2 ⟨(n, j), h2, h1⟩
      rw [hUn]
      exact MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSpace.measurableSet_generateFrom ⟨p.1, p.2, rfl⟩
  exists_finset_cover n B hB := by
    obtain ⟨M, hM⟩ := hB.subset_closedBall 0
    refine ⟨(Finset.Icc ⌊-M * 2 ^ n⌋ ⌊M * 2 ^ n⌋).image Equiv.intEquivNat, fun x hx ↦ ?_⟩
    have hx' := hM hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hx'
    refine Set.mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨?_, ?_⟩), mem_dyadicSystem_floor n x⟩
    · exact Int.floor_le_floor (mul_le_mul_of_nonneg_right hx'.1 (by positivity))
    · exact Int.floor_le_floor (mul_le_mul_of_nonneg_right hx'.2 (by positivity))

/-! ### The enumeration of the dyadic numbers -/

/-- The dyadic number `(2 k + 1) / 2^(m + 1)`, where `i = 2^m + k` with `0 ≤ k < 2^m`. -/
private noncomputable def dyadicPoint (i : ℕ) : ℝ := (2 * i + 1) / 2 ^ (Nat.log 2 i + 1) - 1

private theorem dyadicPoint_mem {i : ℕ} (hi : i ≠ 0) : dyadicPoint i ∈ Set.Ico (0 : ℝ) 1 := by
  have h2 : (0 : ℝ) < 2 ^ (Nat.log 2 i + 1) := by positivity
  have h1 : ((2 ^ Nat.log 2 i : ℕ) : ℝ) ≤ i := Nat.cast_le.2 (Nat.pow_log_le_self 2 hi)
  have h3 : ((i + 1 : ℕ) : ℝ) ≤ (2 ^ (Nat.log 2 i + 1) : ℕ) := Nat.cast_le.2 (Nat.lt_pow_succ_log_self one_lt_two i)
  push_cast at h1 h3
  rw [dyadicPoint, Set.mem_Ico, sub_nonneg, one_le_div h2, sub_lt_iff_lt_add, div_lt_iff₀ h2]
  constructor
  · rw [pow_succ]; linarith
  · linarith

private theorem log_le_of_dyadicPoint_eq {i j : ℕ} (h : dyadicPoint i = dyadicPoint j) : Nat.log 2 i ≤ Nat.log 2 j := by
  by_contra! hlt
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
  rw [dyadicPoint, dyadicPoint, sub_left_inj, div_eq_div_iff (by positivity) (by positivity), hd] at h
  have h' : (2 * i + 1) * 2 ^ (Nat.log 2 j + 1) = (2 * j + 1) * 2 ^ (Nat.log 2 j + d + 1 + 1) := by exact_mod_cast h
  have h'' : (2 * i + 1) * 2 ^ (Nat.log 2 j + 1) = ((2 * j + 1) * 2 ^ d * 2) * 2 ^ (Nat.log 2 j + 1) := by rw [h']; ring
  have := Nat.eq_of_mul_eq_mul_right (by positivity) h''
  omega

private theorem dyadicPoint_injective : Function.Injective dyadicPoint := by
  intro i j h
  have hlog := le_antisymm (log_le_of_dyadicPoint_eq h) (log_le_of_dyadicPoint_eq h.symm)
  rw [dyadicPoint, dyadicPoint, hlog, sub_left_inj, div_left_inj' (by positivity)] at h
  exact_mod_cast (by linarith : (i : ℝ) = j)

/-- The dyadic numbers of level `n + M` in the interval `[a / 2^n, (a + 1) / 2^n)`. -/
private theorem dyadicPoint_level_mem {n a M r : ℕ} (ha : a < 2 ^ n) (hr : r < 2 ^ M) :
    Nat.log 2 (2 ^ (n + M) + a * 2 ^ M + r) = n + M ∧ ⌊dyadicPoint (2 ^ (n + M) + a * 2 ^ M + r) * 2 ^ n⌋ = a := by
  have h1 : (a + 1) * 2 ^ M ≤ 2 ^ n * 2 ^ M := Nat.mul_le_mul_right _ ha
  have hlog : Nat.log 2 (2 ^ (n + M) + a * 2 ^ M + r) = n + M := by
    refine Nat.log_eq_of_pow_le_of_lt_pow (by omega) ?_
    rw [pow_succ, pow_add]
    linarith
  refine ⟨hlog, ?_⟩
  have h2 : (0 : ℝ) < 2 ^ M := by positivity
  have hr' : ((r + 1 : ℕ) : ℝ) ≤ (2 ^ M : ℕ) := Nat.cast_le.2 hr
  push_cast at hr'
  have hq : dyadicPoint (2 ^ (n + M) + a * 2 ^ M + r) * 2 ^ n = a + (2 * r + 1) / (2 * 2 ^ M) := by
    rw [dyadicPoint, hlog]
    push_cast
    field_simp
    ring
  rw [hq, Int.floor_eq_iff]
  constructor
  · push_cast
    have : (0 : ℝ) ≤ (2 * r + 1) / (2 * 2 ^ M) := by positivity
    linarith
  · push_cast
    have : ((2 : ℝ) * r + 1) / (2 * 2 ^ M) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith

/-! ### The point process and its intensity -/

/-- The indices `i ≥ 1` with `i ≤ 1 / ω`; there are finitely many of them, and none if `ω ≤ 0`. -/
private def activeIndices (ω : ℝ) : Set ℕ := {i | ω ∈ Set.Ioc (0 : ℝ) (1 / i)}

private theorem finite_activeIndices (ω : ℝ) : (activeIndices ω).Finite := by
  refine (Set.finite_Iic ⌊1 / ω⌋₊).subset fun i hi ↦ ?_
  obtain ⟨h0, h1⟩ : 0 < ω ∧ ω ≤ 1 / i := hi
  have hi0 : (0 : ℝ) < i := by
    by_contra! h
    have : (i : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg i)
    rw [this, div_zero] at h1
    linarith
  exact Nat.le_floor ((le_div_comm₀ h0 hi0).1 h1)

/-- The point process with unit masses at the dyadic numbers of index `1 ≤ i ≤ 1 / ω`. -/
private noncomputable def dyadicProcess (ω : ℝ) : Measure ℝ := (Measure.count.restrict (activeIndices ω)).map dyadicPoint

private theorem dyadicProcess_apply (ω : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    dyadicProcess ω B = Measure.count (dyadicPoint ⁻¹' B ∩ activeIndices ω) := by
  rw [dyadicProcess, Measure.map_apply (measurable_of_countable _) hB, Measure.restrict_apply (MeasurableSet.of_discrete)]

private theorem dyadicProcess_apply_eq_tsum (ω : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    dyadicProcess ω B = ∑' i : ℕ, (Set.Ioc (0 : ℝ) (1 / i)).indicator (fun _ ↦ (dyadicPoint ⁻¹' B).indicator 1 i) ω := by
  rw [dyadicProcess_apply ω hB, Measure.count_apply MeasurableSet.of_discrete, ← ENNReal.tsum_set_one,
    tsum_subtype (dyadicPoint ⁻¹' B ∩ activeIndices ω) (fun _ ↦ (1 : ℝ≥0∞))]
  refine tsum_congr fun i ↦ ?_
  by_cases h1 : i ∈ dyadicPoint ⁻¹' B <;> by_cases h2 : ω ∈ Set.Ioc (0 : ℝ) (1 / i)
  · rw [Set.indicator_of_mem (show i ∈ dyadicPoint ⁻¹' B ∩ activeIndices ω from ⟨h1, h2⟩), Set.indicator_of_mem h2, Set.indicator_of_mem h1, Pi.one_apply]
  · rw [Set.indicator_of_notMem fun h ↦ h2 h.2, Set.indicator_of_notMem h2]
  · rw [Set.indicator_of_notMem fun h ↦ h1 h.1, Set.indicator_of_mem h2, Set.indicator_of_notMem h1]
  · rw [Set.indicator_of_notMem fun h ↦ h2 h.2, Set.indicator_of_notMem h2]

private theorem measurable_dyadicProcess : Measurable dyadicProcess := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  simp_rw [dyadicProcess_apply_eq_tsum _ hB]
  exact Measurable.tsum fun i ↦ measurable_const.indicator measurableSet_Ioc

private theorem isFiniteMeasure_dyadicProcess (ω : ℝ) : IsFiniteMeasure (dyadicProcess ω) := by
  refine ⟨?_⟩
  rw [dyadicProcess_apply ω MeasurableSet.univ]
  exact Measure.count_apply_lt_top.2 ((finite_activeIndices ω).subset Set.inter_subset_right)

private theorem isSimplePointMeasure_dyadicProcess (ω : ℝ) : (dyadicProcess ω).IsSimplePointMeasure := by
  constructor
  · intro B hB _
    have hfin : (dyadicPoint ⁻¹' B ∩ activeIndices ω).Finite := (finite_activeIndices ω).subset Set.inter_subset_right
    exact ⟨hfin.toFinset.card, by rw [dyadicProcess_apply ω hB, Measure.count_apply_finite _ hfin]⟩
  · intro s
    rw [dyadicProcess_apply ω (measurableSet_singleton s)]
    have hsub : (dyadicPoint ⁻¹' {s} ∩ activeIndices ω).Subsingleton :=
      fun i hi j hj ↦ dyadicPoint_injective (Eq.trans hi.1 (Eq.symm hj.1))
    rcases hsub.eq_empty_or_singleton with h | ⟨i, h⟩
    · left; rw [h, measure_empty]
    · right; rw [h, Measure.count_singleton]

private theorem isPointProcess_dyadicProcess (P : Measure ℝ) : IsPointProcess dyadicProcess P where
  measurable := measurable_dyadicProcess
  ae_isBoundedlyFinite := ae_of_all _ fun ω ↦ by
    have := isFiniteMeasure_dyadicProcess ω
    infer_instance
  ae_isPointMeasure := ae_of_all _ fun ω ↦ (isSimplePointMeasure_dyadicProcess ω).1

/-- The intensity gives the mass `1 / i` to the dyadic number of index `i`. -/
private theorem intensity_apply {B : Set ℝ} (hB : MeasurableSet B) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).bind dyadicProcess B = ∑' i : ℕ, (dyadicPoint ⁻¹' B).indicator 1 i * ENNReal.ofReal (1 / i) := by
  rw [Measure.bind_apply hB measurable_dyadicProcess.aemeasurable]
  simp_rw [dyadicProcess_apply_eq_tsum _ hB]
  rw [lintegral_tsum fun i ↦ (measurable_const.indicator measurableSet_Ioc).aemeasurable]
  refine tsum_congr fun i ↦ ?_
  rw [lintegral_indicator_const measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc]
  have h1 : (1 : ℝ) / i ≤ 1 := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · exact (div_le_one (Nat.cast_pos.2 hi)).2 (Nat.one_le_cast.2 hi)
  have hsub : Set.Ioc (0 : ℝ) (1 / i) ⊆ Set.Icc 0 1 := fun x hx ↦ ⟨hx.1.le, hx.2.trans h1⟩
  rw [Set.inter_eq_left.2 hsub, Real.volume_Ioc, sub_zero]

private theorem intensity_singleton (i : ℕ) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).bind dyadicProcess {dyadicPoint i} = ENNReal.ofReal (1 / i) := by
  rw [intensity_apply (measurableSet_singleton _), tsum_eq_single i]
  · rw [Set.indicator_of_mem (by exact rfl), Pi.one_apply, one_mul]
  · intro j hj
    have hj' : j ∉ dyadicPoint ⁻¹' {dyadicPoint i} := fun h ↦ hj (dyadicPoint_injective h)
    rw [Set.indicator_of_notMem hj', zero_mul]

/-- The intensity is carried by the dyadic numbers of `[0, 1)`. -/
private theorem intensity_compl :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).bind dyadicProcess (dyadicPoint '' {i | i ≠ 0})ᶜ = 0 := by
  rw [intensity_apply ((Set.to_countable _).image _).measurableSet.compl, ENNReal.tsum_eq_zero]
  intro i
  by_cases hi : i = 0
  · rw [hi, Nat.cast_zero, div_zero, ENNReal.ofReal_zero, mul_zero]
  · have hi' : i ∉ dyadicPoint ⁻¹' (dyadicPoint '' {i | i ≠ 0})ᶜ := fun h ↦ h (Set.mem_image_of_mem _ hi)
    rw [Set.indicator_of_notMem hi', zero_mul]

private theorem sigmaFinite_intensity : SigmaFinite ((volume.restrict (Set.Icc (0 : ℝ) 1)).bind dyadicProcess) := by
  refine Measure.sigmaFinite_of_countable (S := insert (dyadicPoint '' {i | i ≠ 0})ᶜ (Set.range fun i ↦ {dyadicPoint i}))
    ((Set.countable_range _).insert _) ?_ ?_
  · rintro _ (rfl | ⟨i, rfl⟩)
    · rw [intensity_compl]; exact ENNReal.zero_lt_top
    · rw [intensity_singleton]; exact ENNReal.ofReal_lt_top
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    by_cases hx : x ∈ dyadicPoint '' {i | i ≠ 0}
    · obtain ⟨i, _, rfl⟩ := hx
      exact ⟨_, Set.mem_insert_of_mem _ ⟨i, rfl⟩, rfl⟩
    · exact ⟨_, Set.mem_insert _ _, hx⟩

/-- Each dyadic interval in `[0, 1)` has infinite intensity: each level of dyadic numbers that is
fine enough adds at least `2^(-n - 1)`. -/
private theorem intensity_cell_eq_top {n a : ℕ} (ha : a < 2 ^ n) {B : Set ℝ} (hB : MeasurableSet B) (haB : ∀ x : ℝ, ⌊x * 2 ^ n⌋ = a → x ∈ B) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).bind dyadicProcess B = ∞ := by
  rw [intensity_apply hB]
  let φ : (Σ M : ℕ, Fin (2 ^ M)) → ℕ := fun p ↦ 2 ^ (n + p.1) + a * 2 ^ p.1 + p.2
  have hφ : Function.Injective φ := by
    rintro ⟨M, r⟩ ⟨M', r'⟩ h
    have h' : 2 ^ (n + M) + a * 2 ^ M + (r : ℕ) = 2 ^ (n + M') + a * 2 ^ M' + r' := h
    have hM : M = M' := by
      have h1 := (dyadicPoint_level_mem ha r.2).1
      rw [h', (dyadicPoint_level_mem ha r'.2).1] at h1
      omega
    subst hM
    have : r = r' := Fin.ext (by omega)
    rw [this]
  have hterm (M : ℕ) (r : Fin (2 ^ M)) :
      ENNReal.ofReal (1 / 2 ^ (n + M + 1)) ≤ (dyadicPoint ⁻¹' B).indicator 1 (φ ⟨M, r⟩) * ENNReal.ofReal (1 / (φ ⟨M, r⟩ : ℕ)) := by
    obtain ⟨hlog, hfl⟩ := dyadicPoint_level_mem ha r.2
    have hmem : φ ⟨M, r⟩ ∈ dyadicPoint ⁻¹' B := haB _ hfl
    rw [Set.indicator_of_mem hmem, Pi.one_apply, one_mul]
    have hpos : 0 < φ ⟨M, r⟩ := by
      have : 0 < 2 ^ (n + M) := by positivity
      change 0 < 2 ^ (n + M) + a * 2 ^ M + (r : ℕ)
      omega
    have hlt : φ ⟨M, r⟩ < 2 ^ (n + M + 1) := by
      have := Nat.lt_pow_succ_log_self one_lt_two (2 ^ (n + M) + a * 2 ^ M + (r : ℕ))
      rwa [hlog] at this
    refine ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (Nat.cast_pos.2 hpos) ?_)
    exact_mod_cast hlt.le
  refine top_le_iff.1 (le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective hφ _))
  rw [ENNReal.tsum_sigma']
  have hc : ENNReal.ofReal (1 / 2 ^ (n + 1)) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hc]
  refine ENNReal.tsum_le_tsum fun M ↦ ?_
  calc ENNReal.ofReal (1 / 2 ^ (n + 1)) = ∑' _ : Fin (2 ^ M), ENNReal.ofReal (1 / 2 ^ (n + M + 1)) := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul]
        congr 1
        rw [nsmul_eq_mul]
        push_cast
        field_simp
        ring
    _ ≤ _ := ENNReal.tsum_le_tsum (hterm M)

/-- [kallenberg2021], Theorem 31.9 (i) does not hold without a finiteness condition on the sets of
the dissection system: there are a simple point process on `ℝ` with σ-finite intensity `E ξ ≠ 0` and
a dissection system such that, for almost every `s`, `P{ξ B > 0} / E ξ B = 0` for all the sets `B`
of the system that contain `s`. The points of `ξ` are the first `N` dyadic numbers of `[0, 1)`,
where `P{N ≥ i} = 1 / i`, and the system is `dyadicSystem`. -/
theorem exists_measure_apply_pos_div_intensity_eq_zero :
    ∃ (ξ : ℝ → Measure ℝ) (I : ℕ → ℕ → Set ℝ), IsPointProcess ξ (volume.restrict (Set.Icc 0 1)) ∧
      (∀ ω, (ξ ω).IsSimplePointMeasure) ∧ IsDissectionSystem I ∧
        (∀ s : ℝ, ∀ U : Set ℝ, IsOpen U → s ∈ U → ∃ n j, s ∈ I n j ∧ I n j ⊆ U) ∧ SigmaFinite ((volume.restrict (Set.Icc 0 1)).bind ξ) ∧
      (volume.restrict (Set.Icc 0 1)).bind ξ ≠ 0 ∧
      ∀ᵐ s ∂((volume.restrict (Set.Icc 0 1)).bind ξ), ∀ n j, s ∈ I n j →
        volume.restrict (Set.Icc 0 1) {ω | 0 < ξ ω (I n j)} / (volume.restrict (Set.Icc 0 1)).bind ξ (I n j) = 0 := by
  refine ⟨dyadicProcess, dyadicSystem, isPointProcess_dyadicProcess _, isSimplePointMeasure_dyadicProcess, isDissectionSystem_dyadicSystem,
    exists_mem_dyadicSystem_subset, sigmaFinite_intensity, fun h ↦ ?_, ?_⟩
  · have h1 := intensity_singleton 1
    rw [h, Nat.cast_one, div_one, ENNReal.ofReal_one] at h1
    exact zero_ne_one h1
  · filter_upwards [mem_ae_iff.2 intensity_compl] with s hs n j hsj
    obtain ⟨i, hi, rfl⟩ := hs
    have hmem := dyadicPoint_mem hi
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    rw [mem_dyadicSystem_iff] at hsj
    have h0 : 0 ≤ ⌊dyadicPoint i * 2 ^ n⌋ := Int.floor_nonneg.2 (mul_nonneg hmem.1 h2.le)
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le h0
    have hlt : a < 2 ^ n := by
      have h3 : ⌊dyadicPoint i * 2 ^ n⌋ < ((2 ^ n : ℕ) : ℤ) := by
        rw [Int.floor_lt]
        push_cast
        exact mul_lt_of_lt_one_left h2 hmem.2
      rw [ha] at h3
      exact_mod_cast h3
    have htop := intensity_cell_eq_top hlt (isDissectionSystem_dyadicSystem.measurableSet n j)
      fun x hx ↦ mem_dyadicSystem_iff.2 (hx.trans (ha.symm.trans hsj))
    rw [htop, ENNReal.div_top]

end Kallenberg.Internal.PalmMeasures
