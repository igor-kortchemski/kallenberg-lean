/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.ConvergenceInMeasure
public import Kallenberg.Internal.LevyProcesses.RationalTimes
import Kallenberg.Internal.Brownian.FutureIncrements

/-! # Regularization of processes with independent increments

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.IndependentIncrements`.

* `measure_iUnion_norm_sub_gt_le`: a maximal inequality along a finite set of times.
* `exists_isCadlag_version_of_hasIndepIncrements`: the regular version of a process with independent
  increments.
* `isCadlagInProbability_of_isVersion`: the converse, for any process.
* `isCadlagInProbability_tfae`: [kallenberg2021], Proposition 16.6. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-! ### Oscillations of a path along a set of times -/

section Oscillations

variable {E : Type*} [NormedAddCommGroup E] {f : ℝ≥0 → E} {δ : ℝ} {S : Set ℝ≥0}

/-- From the time `j` on, the path `f` has at least `k` successive oscillations larger than `δ`
along the times of `S`. -/
private def Osc (f : ℝ≥0 → E) (δ : ℝ) (S : Set ℝ≥0) : ℕ → ℝ≥0 → Prop
  | 0, _ => True
  | k + 1, j => ∃ u ∈ S, ∃ v ∈ S, j ≤ u ∧ u < v ∧ δ < ‖f v - f u‖ ∧ Osc f δ S k v

private theorem Osc.mono_start {k : ℕ} {i j : ℝ≥0} (h : Osc f δ S k j) (hij : i ≤ j) : Osc f δ S k i := by
  cases k with
  | zero => trivial
  | succ k =>
    obtain ⟨u, hu, v, hv, h1, h2⟩ := h
    exact ⟨u, hu, v, hv, hij.trans h1, h2⟩

private theorem Osc.mono_set {T : Set ℝ≥0} (hST : S ⊆ T) {k : ℕ} : ∀ {j : ℝ≥0}, Osc f δ S k j → Osc f δ T k j := by
  induction k with
  | zero => exact fun _ ↦ trivial
  | succ k ih =>
    rintro j ⟨u, hu, v, hv, h1, h2, h3, h4⟩
    exact ⟨u, hST hu, v, hST hv, h1, h2, h3, ih h4⟩

private theorem Osc.exists_finset {k : ℕ} : ∀ {j : ℝ≥0}, Osc f δ S k j →
    ∃ G : Finset S, Osc f δ (Subtype.val '' (G : Set S)) k j := by
  classical
  induction k with
  | zero => exact fun _ ↦ ⟨∅, trivial⟩
  | succ k ih =>
    rintro j ⟨u, hu, v, hv, h1, h2, h3, h4⟩
    obtain ⟨G, hG⟩ := ih h4
    refine ⟨insert ⟨u, hu⟩ (insert ⟨v, hv⟩ G), u, ⟨⟨u, hu⟩, by simp, rfl⟩, v, ⟨⟨v, hv⟩, by simp, rfl⟩, h1, h2, h3,
      hG.mono_set (Set.image_mono fun x hx ↦ ?_)⟩
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)

private theorem exists_osc_right {s : ℝ≥0}
    (h : ∀ w, s < w → ∃ u ∈ S, ∃ v ∈ S, s < u ∧ u < v ∧ v < w ∧ δ < ‖f v - f u‖) (k : ℕ) :
    ∃ j, s < j ∧ Osc f δ S k j := by
  induction k with
  | zero => exact ⟨s + 1, lt_add_one s, trivial⟩
  | succ k ih =>
    obtain ⟨j, hj, hk⟩ := ih
    obtain ⟨u, hu, v, hv, h1, h2, h3, h4⟩ := h j hj
    exact ⟨u, h1, u, hu, v, hv, le_rfl, h2, h4, hk.mono_start h3.le⟩

private theorem osc_left {s : ℝ≥0}
    (h : ∀ w, w < s → ∃ u ∈ S, ∃ v ∈ S, w < u ∧ u < v ∧ v < s ∧ δ < ‖f v - f u‖) (k : ℕ) :
    ∀ j < s, Osc f δ S k j := by
  induction k with
  | zero => exact fun _ _ ↦ trivial
  | succ k ih =>
    intro j hj
    obtain ⟨u, hu, v, hv, h1, h2, h3, h4⟩ := h j hj
    exact ⟨u, hu, v, hv, h1.le, h2, h4, ih v h3⟩

/-- A path with finitely many oscillations is almost constant on the right of `s`. -/
private theorem exists_right_window {D V : Set ℝ≥0} {s : ℝ≥0} (hV : V ∈ 𝓝[>] s) {k : ℕ} (hk : ¬ Osc f δ (D ∩ V) k 0) :
    ∃ w, s < w ∧ ∀ u ∈ D, ∀ v ∈ D, s < u → u < v → v < w → ‖f v - f u‖ ≤ δ := by
  by_contra! hc
  obtain ⟨w₀, hw₀, hV⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hV
  obtain ⟨j, -, hj⟩ := exists_osc_right (S := D ∩ V) (fun w hw ↦ by
    obtain ⟨u, hu, v, hv, h1, h2, h3, h4⟩ := hc (min w w₀) (lt_min hw hw₀)
    have h5 := h3.trans_le (min_le_right _ _)
    exact ⟨u, ⟨hu, hV ⟨h1, h2.trans h5⟩⟩, v, ⟨hv, hV ⟨h1.trans h2, h5⟩⟩, h1, h2, h3.trans_le (min_le_left _ _), h4⟩) k
  exact hk (hj.mono_start zero_le)

/-- A path with finitely many oscillations is almost constant on the left of `s`. -/
private theorem exists_left_window {D V : Set ℝ≥0} {s : ℝ≥0} (hs : 0 < s) (hV : V ∈ 𝓝[<] s) {k : ℕ}
    (hk : ¬ Osc f δ (D ∩ V) k 0) :
    ∃ w, w < s ∧ ∀ u ∈ D, ∀ v ∈ D, w < u → u < v → v < s → ‖f v - f u‖ ≤ δ := by
  by_contra! hc
  obtain ⟨w₀, hw₀, hV⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hs).1 hV
  refine hk (osc_left (S := D ∩ V) (fun w hw ↦ ?_) k 0 hs)
  obtain ⟨u, hu, v, hv, h1, h2, h3, h4⟩ := hc (max w w₀) (max_lt hw hw₀)
  have h5 := (le_max_right _ _).trans_lt h1
  exact ⟨u, ⟨hu, hV ⟨h5, h2.trans h3⟩⟩, v, ⟨hv, hV ⟨h5.trans h2, h3⟩⟩, (le_max_left _ _).trans_lt h1, h2, h3, h4⟩

private theorem measurableSet_lt_norm [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [𝓖 : MeasurableSpace Ω] {g : Ω → E}
    (hg : Measurable g) (c : ℝ) : MeasurableSet {ω | c < ‖g ω‖} :=
  measurableSet_lt measurable_const hg.norm

private theorem measurableSet_norm_le [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [𝓖 : MeasurableSpace Ω] {g : Ω → E}
    (hg : Measurable g) (c : ℝ) : MeasurableSet {ω | ‖g ω‖ ≤ c} :=
  measurableSet_le hg.norm measurable_const

private theorem measurableSet_osc [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {Ω : Type*}
    [𝓖 : MeasurableSpace Ω] {X : ℝ≥0 → Ω → E} {s : ℝ≥0} (h : ∀ t, s ≤ t → Measurable fun ω ↦ X t ω - X s ω)
    (hS : S.Countable) (k : ℕ) : ∀ j, s ≤ j → MeasurableSet {ω | Osc (fun t ↦ X t ω) δ S k j} := by
  induction k with
  | zero => exact fun _ _ ↦ MeasurableSet.univ
  | succ k ih =>
    intro j hj
    have e : {ω | Osc (fun t ↦ X t ω) δ S (k + 1) j} =
        ⋃ u ∈ S, ⋃ v ∈ S, {ω | j ≤ u ∧ u < v ∧ δ < ‖X v ω - X u ω‖ ∧ Osc (fun t ↦ X t ω) δ S k v} := by
      ext ω
      simp only [Set.mem_iUnion, exists_prop]
      rfl
    rw [e]
    refine .biUnion hS fun u _ ↦ .biUnion hS fun v _ ↦ ?_
    by_cases h1 : j ≤ u
    · by_cases h2 : u < v
      · simp only [h1, h2, true_and]
        have h3 : Measurable fun ω ↦ X v ω - X u ω := by
          have := (h v (hj.trans (h1.trans h2.le))).sub (h u (hj.trans h1))
          simpa only [Pi.sub_def, sub_sub_sub_cancel_right] using this
        exact (measurableSet_lt measurable_const h3.norm).inter (ih v (hj.trans (h1.trans h2.le)))
      · simp [h2]
    · simp [h1]

end Oscillations

/-! ### Decomposition at a first time -/

section Estimates

variable {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {X : ℝ≥0 → Ω → E} {𝓕 : Filtration ℝ≥0 m}

omit [IsProbabilityMeasure P] in
/-- Decomposition of a finite union of events `A r` over the first `r` for which `A r` occurs, with
events `B r` independent of the past of `r`. -/
private theorem exists_first (F : Finset ℝ≥0) {A B : ℝ≥0 → Set Ω} (hA : ∀ r, MeasurableSet[𝓕 r] (A r))
    (hB : ∀ r, MeasurableSet (B r)) (hAB : ∀ r D, MeasurableSet[𝓕 r] D → P (D ∩ B r) = P D * P (B r)) :
    ∃ D : ℝ≥0 → Set Ω, (∀ r, D r ⊆ A r) ∧ (∀ ω, ∀ r ∈ F, ω ∈ A r → ∃ s ∈ F, s ≤ r ∧ ω ∈ D s) ∧
      ∑ r ∈ F, P (D r) ≤ P (⋃ r ∈ F, A r) ∧ P (⋃ r ∈ F, A r) ≤ ∑ r ∈ F, P (D r) ∧
        P (⋃ r ∈ F, D r ∩ B r) = ∑ r ∈ F, P (D r) * P (B r) := by
  classical
  let D (r : ℝ≥0) : Set Ω := A r \ ⋃ s ∈ F.filter (· < r), A s
  have hDA (r : ℝ≥0) : D r ⊆ A r := Set.sdiff_subset
  have hD (r : ℝ≥0) : MeasurableSet[𝓕 r] (D r) :=
    (hA r).diff (Finset.measurableSet_biUnion _ fun s hs ↦ 𝓕.mono (Finset.mem_filter.1 hs).2.le _ (hA s))
  have hDm (r : ℝ≥0) : MeasurableSet (D r) := 𝓕.le r _ (hD r)
  have hdisj : (F : Set ℝ≥0).PairwiseDisjoint D := by
    have key (r s : ℝ≥0) (hr : r ∈ F) (hrs : r < s) : Disjoint (D r) (D s) :=
      Set.disjoint_left.2 fun ω h1 h2 ↦ h2.2 (Set.mem_biUnion (Finset.mem_filter.2 ⟨hr, hrs⟩) (hDA r h1))
    intro r hr s hs hrs
    rcases lt_or_gt_of_ne hrs with h | h
    · exact key r s hr h
    · exact (key s r hs h).symm
  have hfirst (ω : Ω) (r : ℝ≥0) (hr : r ∈ F) (hω : ω ∈ A r) : ∃ s ∈ F, s ≤ r ∧ ω ∈ D s := by
    have hne : (F.filter fun s ↦ ω ∈ A s).Nonempty := ⟨r, Finset.mem_filter.2 ⟨hr, hω⟩⟩
    have hmin := Finset.mem_filter.1 (Finset.min'_mem _ hne)
    refine ⟨_, hmin.1, Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hr, hω⟩), hmin.2, fun h ↦ ?_⟩
    obtain ⟨s, hs, hωs⟩ := Set.mem_iUnion₂.1 h
    have hs' := Finset.mem_filter.1 hs
    exact (Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hs'.1, hωs⟩)).not_gt hs'.2
  refine ⟨D, hDA, hfirst, ?_, ?_, ?_⟩
  · rw [← measure_biUnion_finset hdisj fun r _ ↦ hDm r]
    exact measure_mono (Set.iUnion₂_mono fun r _ ↦ hDA r)
  · refine (measure_mono fun ω hω ↦ ?_).trans (measure_biUnion_finset_le _ _)
    obtain ⟨r, hr, hωr⟩ := Set.mem_iUnion₂.1 hω
    obtain ⟨s, hs, -, h⟩ := hfirst ω r hr hωr
    exact Set.mem_biUnion hs h
  · rw [measure_biUnion_finset (fun r hr s hs hrs ↦ (hdisj hr hs hrs).mono Set.inter_subset_left Set.inter_subset_left)
      fun r _ ↦ (hDm r).inter (hB r)]
    exact Finset.sum_congr rfl fun r _ ↦ hAB r _ (hD r)

omit [IsProbabilityMeasure P] [BorelSpace E] [SecondCountableTopology E] in
/-- The increment over `[s, t]` belongs to the future of `s`. -/
private theorem measurable_future (s t : ℝ≥0) (hst : s ≤ t) :
    Measurable[MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X (s + t) ω - X s ω) inferInstance] fun ω ↦ X t ω - X s ω := by
  have h := (measurable_pi_apply (t - s)).comp (comap_measurable fun ω (t : ℝ≥0) ↦ X (s + t) ω - X s ω)
  simpa only [Function.comp_def, add_tsub_cancel_of_le hst] using h

/-- A maximal inequality along a finite set `F` of times, for a process whose increments after `s`
are independent of `𝓕 s`: if each increment between two times of `F` is larger than `δ` with
probability at most `1 / 8`, then the path moves by more than `2 δ` from its value at the first time
of `F` with probability at most `1 / 4`. -/
theorem measure_iUnion_norm_sub_gt_le (h : HasIndepFutureIncrements X 𝓕 P) {δ : ℝ} (F : Finset ℝ≥0)
    (hF : ∀ r ∈ F, ∀ s ∈ F, P {ω | δ < ‖X r ω - X s ω‖} ≤ 8⁻¹) {a : ℝ≥0} (ha : a ∈ F) (haF : ∀ r ∈ F, a ≤ r) :
    P (⋃ r ∈ F, {ω | 2 * δ < ‖X r ω - X a ω‖}) ≤ 4⁻¹ := by
  have hXm (t : ℝ≥0) : Measurable (X t) := (h.adapted t).mono (𝓕.le t) le_rfl
  have hne : F.Nonempty := ⟨a, ha⟩
  let T := F.max' hne
  have hT : T ∈ F := F.max'_mem hne
  let A (r : ℝ≥0) : Set Ω := {ω | a ≤ r ∧ 2 * δ < ‖X r ω - X a ω‖}
  let B (r : ℝ≥0) : Set Ω := {ω | r ≤ T → ‖X T ω - X r ω‖ ≤ δ}
  have hA (r : ℝ≥0) : MeasurableSet[𝓕 r] (A r) := by
    by_cases har : a ≤ r
    · simp only [A, har, true_and]
      exact measurableSet_lt_norm (𝓖 := 𝓕 r) (g := fun ω ↦ X r ω - X a ω)
        ((h.adapted r).sub ((h.adapted a).mono (𝓕.mono har) le_rfl)) _
    · simp only [A, har, false_and]
      exact @MeasurableSet.empty _ (𝓕 r)
  have hB (r : ℝ≥0) :
      MeasurableSet[MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X (r + t) ω - X r ω) inferInstance] (B r) := by
    by_cases hr : r ≤ T
    · simp only [B, hr, true_imp_iff]
      exact measurableSet_norm_le (𝓖 := MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X (r + t) ω - X r ω) inferInstance)
        (measurable_future r T hr) _
    · simp only [B, hr, false_imp_iff]
      exact @MeasurableSet.univ _ (MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X (r + t) ω - X r ω) inferInstance)
  have hBm (r : ℝ≥0) : MeasurableSet (B r) := by
    refine (Measurable.comap_le ?_) _ (hB r)
    exact measurable_pi_iff.2 fun t ↦ (hXm _).sub (hXm _)
  obtain ⟨D, hDA, -, -, hle, hDB⟩ := exists_first (P := P) (𝓕 := 𝓕) F hA hBm fun r D hD ↦ by
    rw [Set.inter_comm, mul_comm]
    exact (Indep_iff _ _ _).1 (h.indep r) _ _ (hB r) hD
  have hhalf (r : ℝ≥0) (hr : r ∈ F) : (2⁻¹ : ℝ≥0∞) ≤ P (B r) := by
    have e : B r = {ω | δ < ‖X T ω - X r ω‖}ᶜ := by
      ext ω
      have : r ≤ T := F.le_max' r hr
      simp [B, this]
    rw [e, prob_compl_eq_one_sub (measurableSet_lt_norm (g := fun ω ↦ X T ω - X r ω) ((hXm _).sub (hXm _)) _)]
    calc (2⁻¹ : ℝ≥0∞) = 1 - 2⁻¹ := ENNReal.one_sub_inv_two.symm
      _ ≤ _ := tsub_le_tsub_left ((hF T hT r hr).trans (ENNReal.inv_le_inv.2 (by norm_num))) _
  have h1 : 2⁻¹ * ∑ r ∈ F, P (D r) ≤ 8⁻¹ :=
    calc 2⁻¹ * ∑ r ∈ F, P (D r) = ∑ r ∈ F, P (D r) * 2⁻¹ := by rw [mul_comm, Finset.sum_mul]
      _ ≤ ∑ r ∈ F, P (D r) * P (B r) := Finset.sum_le_sum fun r hr ↦ mul_le_mul_right (hhalf r hr) _
      _ = P (⋃ r ∈ F, D r ∩ B r) := hDB.symm
      _ ≤ P {ω | δ < ‖X T ω - X a ω‖} := by
        refine measure_mono fun ω hω ↦ ?_
        obtain ⟨r, hr, h1, h2⟩ := Set.mem_iUnion₂.1 hω
        have h3 : 2 * δ < ‖X r ω - X a ω‖ := (hDA r h1).2
        have h4 : ‖X T ω - X r ω‖ ≤ δ := h2 (F.le_max' r hr)
        have h5 := norm_sub_le (X T ω - X a ω) (X T ω - X r ω)
        rw [sub_sub_sub_cancel_left] at h5
        change δ < ‖X T ω - X a ω‖
        linarith
      _ ≤ 8⁻¹ := hF T hT a ha
  have h2 : (⋃ r ∈ F, {ω | 2 * δ < ‖X r ω - X a ω‖}) ⊆ ⋃ r ∈ F, A r :=
    Set.iUnion₂_mono fun r hr ω hω ↦ ⟨haF r hr, hω⟩
  refine (measure_mono h2).trans (hle.trans ?_)
  rw [ENNReal.inv_mul_le_iff two_ne_zero ENNReal.ofNat_ne_top] at h1
  refine h1.trans (le_of_eq ?_)
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  norm_num

/-- The probability of `k` successive oscillations decreases geometrically in `k`, uniformly in the
finite set of times. -/
private theorem measure_osc_finset_le (h : HasIndepFutureIncrements X 𝓕 P) {δ : ℝ} (F : Finset ℝ≥0)
    (hF : ∀ r ∈ F, ∀ s ∈ F, P {ω | δ < ‖X r ω - X s ω‖} ≤ 8⁻¹) (k : ℕ) :
    ∀ j, P {ω | Osc (fun t ↦ X t ω) (4 * δ) F k j} ≤ 4⁻¹ ^ k := by
  classical
  have hXm (t : ℝ≥0) : Measurable (X t) := (h.adapted t).mono (𝓕.le t) le_rfl
  induction k with
  | zero => exact fun j ↦ by simpa using prob_le_one
  | succ k ih =>
    intro j
    let A (v : ℝ≥0) : Set Ω := {ω | ∃ u ∈ F, j ≤ u ∧ u < v ∧ 4 * δ < ‖X v ω - X u ω‖}
    let B (v : ℝ≥0) : Set Ω := {ω | Osc (fun t ↦ X t ω) (4 * δ) F k v}
    have hA (v : ℝ≥0) : MeasurableSet[𝓕 v] (A v) := by
      have e : A v = ⋃ u ∈ F, {ω | j ≤ u ∧ u < v ∧ 4 * δ < ‖X v ω - X u ω‖} := by
        ext ω
        simp only [Set.mem_iUnion, exists_prop]
        rfl
      rw [e]
      refine Finset.measurableSet_biUnion _ fun u _ ↦ ?_
      by_cases h1 : j ≤ u
      · by_cases h2 : u < v
        · simp only [h1, h2, true_and]
          exact measurableSet_lt_norm (𝓖 := 𝓕 v) (g := fun ω ↦ X v ω - X u ω)
            ((h.adapted v).sub ((h.adapted u).mono (𝓕.mono h2.le) le_rfl)) _
        · simp [h2]
      · simp [h1]
    have hB (v : ℝ≥0) :
        MeasurableSet[MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X (v + t) ω - X v ω) inferInstance] (B v) :=
      measurableSet_osc (𝓖 := MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X (v + t) ω - X v ω) inferInstance)
        (fun t ht ↦ measurable_future v t ht) F.countable_toSet k v le_rfl
    have hBm (v : ℝ≥0) : MeasurableSet (B v) := by
      refine (Measurable.comap_le ?_) _ (hB v)
      exact measurable_pi_iff.2 fun t ↦ (hXm _).sub (hXm _)
    obtain ⟨D, hDA, hfirst, hle, -, hDB⟩ := exists_first (P := P) (𝓕 := 𝓕) F hA hBm fun r D hD ↦ by
      rw [Set.inter_comm, mul_comm]
      exact (Indep_iff _ _ _).1 (h.indep r) _ _ (hB r) hD
    have hunion : P (⋃ v ∈ F, A v) ≤ 4⁻¹ := by
      rcases (F.filter (j ≤ ·)).eq_empty_or_nonempty with h0 | hne
      · refine le_of_eq_of_le ?_ zero_le
        rw [measure_eq_zero_iff_ae_notMem]
        refine .of_forall fun ω hω ↦ ?_
        obtain ⟨v, -, u, hu, hju, -⟩ := Set.mem_iUnion₂.1 hω
        have : u ∈ F.filter (j ≤ ·) := Finset.mem_filter.2 ⟨hu, hju⟩
        simp [h0] at this
      · have hsub (r : ℝ≥0) (hr : r ∈ F.filter (j ≤ ·)) : r ∈ F := (Finset.mem_filter.1 hr).1
        refine (measure_mono fun ω hω ↦ ?_).trans (measure_iUnion_norm_sub_gt_le h (F.filter (j ≤ ·))
          (fun r hr s hs ↦ hF r (hsub r hr) s (hsub s hs)) (Finset.min'_mem _ hne) fun r hr ↦ Finset.min'_le _ r hr)
        obtain ⟨v, hv, u, hu, hju, huv, hd⟩ := Set.mem_iUnion₂.1 hω
        set a := (F.filter (j ≤ ·)).min' hne
        have h3 := norm_sub_le (X v ω - X a ω) (X u ω - X a ω)
        rw [sub_sub_sub_cancel_right] at h3
        by_cases h4 : 2 * δ < ‖X v ω - X a ω‖
        · exact Set.mem_biUnion (Finset.mem_filter.2 ⟨hv, hju.trans huv.le⟩) h4
        · refine Set.mem_biUnion (Finset.mem_filter.2 ⟨hu, hju⟩) ?_
          change 2 * δ < ‖X u ω - X a ω‖
          linarith
    calc P {ω | Osc (fun t ↦ X t ω) (4 * δ) F (k + 1) j} ≤ P (⋃ v ∈ F, D v ∩ B v) := by
          refine measure_mono ?_
          rintro ω ⟨u, hu, v, hv, h1, h2, h3, h4⟩
          obtain ⟨s, hs, hsv, hω⟩ := hfirst ω v hv ⟨u, hu, h1, h2, h3⟩
          exact Set.mem_biUnion hs ⟨hω, h4.mono_start hsv⟩
      _ = ∑ v ∈ F, P (D v) * P (B v) := hDB
      _ ≤ ∑ v ∈ F, P (D v) * 4⁻¹ ^ k := Finset.sum_le_sum fun v _ ↦ mul_le_mul_right (ih v) _
      _ = (∑ v ∈ F, P (D v)) * 4⁻¹ ^ k := (Finset.sum_mul _ _ _).symm
      _ ≤ 4⁻¹ * 4⁻¹ ^ k := mul_le_mul_left (hle.trans hunion) _
      _ = 4⁻¹ ^ (k + 1) := (pow_succ' _ _).symm

/-- Along a countable set of times with small increments in probability, almost surely the
oscillations are finite in number. -/
private theorem ae_exists_not_osc (h : HasIndepFutureIncrements X 𝓕 P) {δ : ℝ} {S : Set ℝ≥0} (hS : S.Countable)
    (hF : ∀ r ∈ S, ∀ s ∈ S, P {ω | δ < ‖X r ω - X s ω‖} ≤ 8⁻¹) :
    ∀ᵐ ω ∂P, ∃ k, ¬ Osc (fun t ↦ X t ω) (4 * δ) S k 0 := by
  classical
  have : Countable S := hS.to_subtype
  have hk (k : ℕ) : P {ω | Osc (fun t ↦ X t ω) (4 * δ) S k 0} ≤ 4⁻¹ ^ k := by
    have hmono : Monotone fun G : Finset S ↦
        {ω | Osc (fun t ↦ X t ω) (4 * δ) (Subtype.val '' (G : Set S)) k 0} :=
      fun G G' hG ω hω ↦ Osc.mono_set (Set.image_mono (Finset.coe_subset.2 hG)) hω
    calc P {ω | Osc (fun t ↦ X t ω) (4 * δ) S k 0}
        ≤ P (⋃ G : Finset S, {ω | Osc (fun t ↦ X t ω) (4 * δ) (Subtype.val '' (G : Set S)) k 0}) :=
          measure_mono fun ω hω ↦ Set.mem_iUnion.2 (Osc.exists_finset hω)
      _ ≤ 4⁻¹ ^ k := by
          rw [hmono.directed_le.measure_iUnion]
          refine iSup_le fun G ↦ ?_
          have := measure_osc_finset_le h (δ := δ) (G.image Subtype.val) (fun r hr s hs ↦ ?_) k 0
          · rwa [Finset.coe_image] at this
          · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hr
            obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hs
            exact hF r r.2 s s.2
  rw [ae_iff, ← nonpos_iff_eq_zero]
  have hlim : Tendsto (fun k : ℕ ↦ (4⁻¹ : ℝ≥0∞) ^ k) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.2 (by norm_num))
  refine ge_of_tendsto' hlim fun k ↦ (measure_mono fun ω hω ↦ ?_).trans (hk k)
  exact not_not.1 (not_exists.1 hω k)

omit [IsProbabilityMeasure P] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Convergence in probability makes the increments small in probability. -/
private theorem exists_mem_forall_measure_le {Z : Ω → E} {l : Filter ℝ≥0} (h : TendstoInMeasure P X l Z) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V ∈ l, ∀ r ∈ V, ∀ s ∈ V, P {ω | δ < ‖X r ω - X s ω‖} ≤ 8⁻¹ := by
  have h1 := (tendstoInMeasure_iff_norm.1 h (δ / 2) (half_pos hδ)).eventually
    (ge_mem_nhds (ENNReal.half_pos (a := 8⁻¹) (by simp)))
  refine ⟨_, h1, fun r hr s hs ↦ ?_⟩
  calc P {ω | δ < ‖X r ω - X s ω‖} ≤ P ({ω | δ / 2 ≤ ‖X r ω - Z ω‖} ∪ {ω | δ / 2 ≤ ‖X s ω - Z ω‖}) := by
        refine measure_mono fun ω hω ↦ ?_
        by_contra hc
        have h2 : ¬ δ / 2 ≤ ‖X r ω - Z ω‖ := fun h ↦ hc (.inl h)
        have h3 : ¬ δ / 2 ≤ ‖X s ω - Z ω‖ := fun h ↦ hc (.inr h)
        have h4 := norm_sub_le (X r ω - Z ω) (X s ω - Z ω)
        rw [sub_sub_sub_cancel_right] at h4
        have h5 : δ < ‖X r ω - X s ω‖ := hω
        linarith
    _ ≤ 8⁻¹ / 2 + 8⁻¹ / 2 := (measure_union_le _ _).trans (add_le_add hr hs)
    _ = 8⁻¹ := ENNReal.add_halves _

/-- Almost surely, along a countable set `D` of times, the path is almost constant on both sides of
each time. -/
private theorem ae_forall_window (h : HasIndepFutureIncrements X 𝓕 P)
    (hright : ∀ t, ∃ Z, TendstoInMeasure P X (𝓝[>] t) Z) (hleft : ∀ t, ∃ Z, TendstoInMeasure P X (𝓝[<] t) Z)
    {D : Set ℝ≥0} (hD : D.Countable) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ s,
      (∃ w, s < w ∧ ∀ u ∈ D, ∀ v ∈ D, s < u → u < v → v < w → ‖X v ω - X u ω‖ ≤ 4 * δ) ∧
      (0 < s → ∃ w, w < s ∧ ∀ u ∈ D, ∀ v ∈ D, w < u → u < v → v < s → ‖X v ω - X u ω‖ ≤ 4 * δ) := by
  have hwin (t : ℝ≥0) : ∃ U : Set ℝ≥0, IsOpen U ∧ t ∈ U ∧
      (∀ r ∈ U ∩ Set.Ioi t, ∀ s ∈ U ∩ Set.Ioi t, P {ω | δ < ‖X r ω - X s ω‖} ≤ 8⁻¹) ∧
      ∀ r ∈ U ∩ Set.Iio t, ∀ s ∈ U ∩ Set.Iio t, P {ω | δ < ‖X r ω - X s ω‖} ≤ 8⁻¹ := by
    obtain ⟨_, hZ⟩ := hright t
    obtain ⟨_, hZ'⟩ := hleft t
    obtain ⟨V, hV, h1⟩ := exists_mem_forall_measure_le hZ hδ
    obtain ⟨V', hV', h2⟩ := exists_mem_forall_measure_le hZ' hδ
    obtain ⟨U, hU, htU, hUV⟩ := mem_nhdsWithin.1 hV
    obtain ⟨U', hU', htU', hUV'⟩ := mem_nhdsWithin.1 hV'
    exact ⟨U ∩ U', hU.inter hU', ⟨htU, htU'⟩,
      fun r hr s hs ↦ h1 r (hUV ⟨hr.1.1, hr.2⟩) s (hUV ⟨hs.1.1, hs.2⟩),
      fun r hr s hs ↦ h2 r (hUV' ⟨hr.1.2, hr.2⟩) s (hUV' ⟨hs.1.2, hs.2⟩)⟩
  choose U hU htU hUr hUl using hwin
  obtain ⟨C, hC, hCU⟩ := TopologicalSpace.countable_cover_nhds fun t ↦ (hU t).mem_nhds (htU t)
  have hae1 : ∀ᵐ ω ∂P, ∀ t ∈ C, ∃ k, ¬ Osc (fun t ↦ X t ω) (4 * δ) (D ∩ (U t ∩ Set.Ioi t)) k 0 :=
    (ae_ball_iff hC).2 fun t _ ↦ ae_exists_not_osc h (hD.mono Set.inter_subset_left)
      fun r hr s hs ↦ hUr t r hr.2 s hs.2
  have hae2 : ∀ᵐ ω ∂P, ∀ t ∈ C, ∃ k, ¬ Osc (fun t ↦ X t ω) (4 * δ) (D ∩ (U t ∩ Set.Iio t)) k 0 :=
    (ae_ball_iff hC).2 fun t _ ↦ ae_exists_not_osc h (hD.mono Set.inter_subset_left)
      fun r hr s hs ↦ hUl t r hr.2 s hs.2
  filter_upwards [hae1, hae2] with ω h1 h2 s
  obtain ⟨t, htC, hst⟩ : ∃ t ∈ C, s ∈ U t := by
    have : s ∈ ⋃ t ∈ C, U t := hCU ▸ Set.mem_univ s
    simpa using this
  obtain ⟨k, hk⟩ := h1 t htC
  obtain ⟨k', hk'⟩ := h2 t htC
  have hUs : U t ∈ 𝓝 s := (hU t).mem_nhds hst
  constructor
  · rcases le_or_gt t s with hts | hts
    · exact exists_right_window (f := fun t ↦ X t ω) (inter_mem (mem_nhdsWithin_of_mem_nhds hUs)
        (mem_of_superset self_mem_nhdsWithin (Set.Ioi_subset_Ioi hts))) hk
    · exact exists_right_window (f := fun t ↦ X t ω)
        (mem_nhdsWithin_of_mem_nhds (inter_mem hUs (Iio_mem_nhds hts))) hk'
  · intro hs
    rcases lt_or_ge t s with hts | hts
    · exact exists_left_window (f := fun t ↦ X t ω) hs
        (mem_nhdsWithin_of_mem_nhds (inter_mem hUs (Ioi_mem_nhds hts))) hk
    · exact exists_left_window (f := fun t ↦ X t ω) hs (inter_mem (mem_nhdsWithin_of_mem_nhds hUs)
        (mem_of_superset self_mem_nhdsWithin (Set.Iio_subset_Iio hts))) hk'

end Estimates

/-! ### One-sided limits along the rational times -/

section Deterministic

private theorem neBot_comap_nnratCast_nhdsLT {t : ℝ≥0} (ht : 0 < t) :
    NeBot (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[<] t)) := by
  refine comap_neBot_iff.2 fun O hO ↦ ?_
  obtain ⟨v, hv, hvO⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht).1 hO
  obtain ⟨q, h1, h2⟩ := exists_nnrat_btwn hv
  exact ⟨q, hvO ⟨h1, h2⟩⟩

variable {E : Type*} [NormedAddCommGroup E]

/-- A function which is almost constant along a filter, at each level, converges. -/
private theorem exists_tendsto_of_forall_norm_sub_le [CompleteSpace E] {k : Filter ℚ≥0} [k.NeBot] {f : ℝ≥0 → E}
    (h : ∀ ε > 0, ∃ W : Set ℝ≥0, W ∈ map (fun q : ℚ≥0 ↦ (q : ℝ≥0)) k ∧
      ∀ u ∈ Set.range (fun q : ℚ≥0 ↦ (q : ℝ≥0)), ∀ v ∈ Set.range (fun q : ℚ≥0 ↦ (q : ℝ≥0)), u ∈ W → v ∈ W → u < v →
        ‖f v - f u‖ < ε) :
    ∃ a, Tendsto (fun q : ℚ≥0 ↦ f q) k (𝓝 a) := by
  rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε ↦ ?_⟩
  obtain ⟨W, hW, hWε⟩ := h ε hε
  refine ⟨(fun q : ℚ≥0 ↦ f q) '' {q | (q : ℝ≥0) ∈ W}, image_mem_map hW, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rcases lt_trichotomy (x : ℝ≥0) y with hxy | hxy | hxy
  · rw [dist_comm, dist_eq_norm_sub]
    exact hWε _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hx hy hxy
  · simpa [hxy] using hε
  · rw [dist_eq_norm_sub]
    exact hWε _ ⟨y, rfl⟩ _ ⟨x, rfl⟩ hy hx hxy

private theorem tendsto_of_rational {f : ℚ≥0 → E} {g : ℝ≥0 → E}
    (hg : ∀ s, Tendsto f (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] s)) (𝓝 (g s))) {U : Set ℝ≥0}
    (hU : IsOpen U) {t : ℝ≥0} {l : E}
    (h : Tendsto f (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[U] t)) (𝓝 l)) :
    Tendsto g (𝓝[U] t) (𝓝 l) := by
  refine (closed_nhds_basis l).tendsto_right_iff.2 fun V hV ↦ ?_
  obtain ⟨O, hO, hOV⟩ := mem_comap.1 (h hV.1)
  have h1 : ∀ᶠ s in 𝓝[U] t, ∀ᶠ r in 𝓝[U] s, r ∈ O := eventually_eventually_nhdsWithin.2 hO
  filter_upwards [h1, self_mem_nhdsWithin] with s hs hsU
  rw [hU.nhdsWithin_eq hsU] at hs
  have := neBot_comap_nnratCast_nhdsGT s
  refine hV.2.mem_of_tendsto (hg s) ?_
  filter_upwards [preimage_mem_comap (mem_nhdsWithin_of_mem_nhds hs)] with q hq using hOV hq

/-- The path `f` has one-sided limits everywhere along the rational times. -/
private def HasRationalLimits (f : ℚ≥0 → E) : Prop :=
  ∀ t : ℝ≥0, (∃ l, Tendsto f (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] t)) (𝓝 l)) ∧
    ∃ l, Tendsto f (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[<] t)) (𝓝 l)

private theorem HasRationalLimits.isCadlag {f : ℚ≥0 → E} (hf : HasRationalLimits f) {g : ℝ≥0 → E}
    (hg : ∀ s, Tendsto f (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] s)) (𝓝 (g s))) : IsCadlag g where
  isRightContinuous t := tendsto_of_rational hg isOpen_Ioi (hg t)
  tendsto_nhdsLT t := (hf t).2.imp fun _ h ↦ tendsto_of_rational hg isOpen_Iio h

end Deterministic

/-! ### The regular version -/

section Regularization

variable {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {X : ℝ≥0 → Ω → E}

/-- Almost surely, the path along the rational times has one-sided limits everywhere. The process
need not start at `0`, and its initial value need not be independent of the increments: only the
increments are used. -/
private theorem ae_hasRationalLimits [CompleteSpace E] (hXm : ∀ t, Measurable (X t)) (hindep : HasIndepIncrements X P)
    (hX : IsCadlagInProbability X P) : ∀ᵐ ω ∂P, HasRationalLimits fun q : ℚ≥0 ↦ X q ω := by
  let Z : ℝ≥0 → Ω → E := fun t ω ↦ X t ω - X 0 ω
  have hZX (s t : ℝ≥0) (ω : Ω) : Z t ω - Z s ω = X t ω - X s ω := sub_sub_sub_cancel_right _ _ _
  have hZm (t : ℝ≥0) : Measurable (Z t) := (hXm t).sub (hXm 0)
  have hZindep : HasIndepIncrements Z P := fun n t ht ↦ by
    simp only [hZX]
    exact hindep n t ht
  have hZ := Kallenberg.Internal.Brownian.hasIndepFutureIncrements_induced_of_hasIndepIncrements hZm
    (.of_forall fun ω ↦ sub_self (X 0 ω)) hZindep
  have hconv {l : Filter ℝ≥0} {Y : Ω → E} (h : TendstoInMeasure P X l Y) :
      TendstoInMeasure P Z l fun ω ↦ Y ω - X 0 ω := by
    rw [tendstoInMeasure_iff_norm] at h ⊢
    intro ε hε
    simpa only [Z, sub_sub_sub_cancel_right] using h ε hε
  have hwin (n : ℕ) := ae_forall_window hZ (fun t ↦ ⟨_, hconv (hX.tendsto_right t)⟩)
    (fun t ↦ (hX.exists_tendsto_left t).elim fun _ h ↦ ⟨_, hconv h.2⟩)
    (Set.countable_range fun q : ℚ≥0 ↦ (q : ℝ≥0)) (δ := 1 / ((n : ℝ) + 1)) (by positivity)
  filter_upwards [ae_all_iff.2 hwin] with ω hω t
  simp only [hZX] at hω
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∃ n : ℕ, 4 * (1 / ((n : ℝ) + 1)) < ε := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
    exact ⟨n, by linarith⟩
  constructor
  · have := neBot_comap_nnratCast_nhdsGT t
    refine exists_tendsto_of_forall_norm_sub_le (f := fun t ↦ X t ω) fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := hsmall ε hε
    obtain ⟨w, hw, h⟩ := (hω n t).1
    exact ⟨Set.Ioo t w, preimage_mem_comap (Ioo_mem_nhdsGT hw),
      fun u hu v hv h1 h2 h3 ↦ (h u hu v hv h1.1 h3 h2.2).trans_lt hn⟩
  · rcases eq_or_ne t 0 with rfl | ht
    · exact ⟨0, by simp⟩
    replace ht : 0 < t := pos_iff_ne_zero.2 ht
    have := neBot_comap_nnratCast_nhdsLT ht
    refine exists_tendsto_of_forall_norm_sub_le (f := fun t ↦ X t ω) fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := hsmall ε hε
    obtain ⟨w, hw, h⟩ := (hω n t).2 ht
    exact ⟨Set.Ioo w t, preimage_mem_comap (Ioo_mem_nhdsLT hw),
      fun u hu v hv h1 h2 h3 ↦ (h u hu v hv h1.1 h3 h2.2).trans_lt hn⟩

private theorem exists_version_of_measurable [CompleteSpace E] (hXm : ∀ t, Measurable (X t))
    (hindep : HasIndepIncrements X P) (hX : IsCadlagInProbability X P) :
    ∃ Y : ℝ≥0 → Ω → E, (∀ t, Measurable (Y t)) ∧ IsVersion P X Y ∧ ∀ ω, IsCadlag fun t ↦ Y t ω := by
  classical
  set A : Set Ω := toMeasurable P {ω | ¬ HasRationalLimits fun q : ℚ≥0 ↦ X q ω} with hAdef
  have hAm : MeasurableSet A := measurableSet_toMeasurable _ _
  have hA0 : P A = 0 := by
    rw [hAdef, measure_toMeasurable]
    exact ae_iff.1 (ae_hasRationalLimits hXm hindep hX)
  have hA (ω : Ω) (hω : ω ∉ A) : HasRationalLimits fun q : ℚ≥0 ↦ X q ω :=
    by_contra fun h ↦ hω (subset_toMeasurable _ _ h)
  have hex (t : ℝ≥0) (ω : Ω) : ∃ l : E, (ω ∉ A → Tendsto (fun q : ℚ≥0 ↦ X q ω)
      (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] t)) (𝓝 l)) ∧ (ω ∈ A → l = 0) := by
    by_cases hω : ω ∈ A
    · exact ⟨0, fun h ↦ absurd hω h, fun _ ↦ rfl⟩
    · obtain ⟨l, hl⟩ := (hA ω hω t).1
      exact ⟨l, fun _ ↦ hl, fun h ↦ absurd h hω⟩
  choose Y hY hY0 using hex
  have hseq (t : ℝ≥0) : ∃ u : ℕ → ℚ≥0, Tendsto u atTop (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] t)) := by
    have := neBot_comap_nnratCast_nhdsGT t
    exact exists_seq_tendsto _
  refine ⟨Y, fun t ↦ ?_, fun t ↦ ?_, fun ω ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hseq t
    refine measurable_of_tendsto_metrizable (f := fun n ↦ Aᶜ.indicator (X (u n)))
      (fun n ↦ (hXm _).indicator hAm.compl) (tendsto_pi_nhds.2 fun ω ↦ ?_)
    by_cases hω : ω ∈ A
    · simp [hω, hY0 t ω hω]
    · simpa [hω, Function.comp_def] using (hY t ω hω).comp hu
  · obtain ⟨u, hu⟩ := hseq t
    have h1 : TendstoInMeasure P (fun n ↦ X (u n)) atTop (X t) :=
      (hX.tendsto_right t).comp (tendsto_comap_iff.1 hu)
    have h2 : TendstoInMeasure P (fun n ↦ X (u n)) atTop (Y t) :=
      tendstoInMeasure_of_tendsto_ae (fun n ↦ (hXm _).aestronglyMeasurable)
        ((measure_eq_zero_iff_ae_notMem.1 hA0).mono fun ω hω ↦ (hY t ω hω).comp hu)
    exact tendstoInMeasure_ae_unique h1 h2
  · by_cases hω : ω ∈ A
    · simp only [hY0 _ ω hω]
      exact IsCadlag.const
    · exact (hA ω hω).isCadlag fun t ↦ hY t ω hω

/-- [kallenberg2021], Proposition 16.6, the main implication: a process with independent increments,
right-continuous with left limits in probability, has a version with measurable variables whose
paths are all right-continuous with left limits. Nothing is assumed on the initial value. -/
theorem exists_isCadlag_version_of_hasIndepIncrements [CompleteSpace E] (hXm : ∀ t, AEMeasurable (X t) P)
    (hindep : HasIndepIncrements X P) (hX : IsCadlagInProbability X P) :
    ∃ Y : ℝ≥0 → Ω → E, (∀ t, Measurable (Y t)) ∧ IsVersion P X Y ∧ ∀ ω, IsCadlag fun t ↦ Y t ω := by
  have hae (t : ℝ≥0) : X t =ᵐ[P] (hXm t).mk (X t) := (hXm t).ae_eq_mk
  obtain ⟨Y, hYm, hXY, hY⟩ := exists_version_of_measurable (X := fun t ↦ (hXm t).mk (X t)) (P := P)
    (fun t ↦ (hXm t).measurable_mk) (fun n t ht ↦ (hindep n t ht).congr fun i ↦ (hae _).sub (hae _))
    ⟨fun t ↦ (hX.tendsto_right t).congr hae (hae t), fun t ↦
      (hX.exists_tendsto_left t).imp fun _ h ↦ ⟨h.1, h.2.congr_left hae⟩⟩
  exact ⟨Y, hYm, fun t ↦ (hae t).trans (hXY t), hY⟩

/-- A process with a version whose paths are almost surely right-continuous with left limits is
right-continuous with left limits in probability. The increments need not be independent. -/
theorem isCadlagInProbability_of_isVersion {Y : ℝ≥0 → Ω → E} (hXm : ∀ t, AEMeasurable (X t) P) (hXY : IsVersion P X Y)
    (hY : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω) : IsCadlagInProbability X P := by
  have hYm (t : ℝ≥0) : AEMeasurable (Y t) P := (hXm t).congr (hXY t)
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · exact (tendstoInMeasure_of_ae_tendsto hYm (hY.mono fun ω h ↦ h.isRightContinuous t)).congr
      (fun s ↦ (hXY s).symm) (hXY t).symm
  · rcases eq_or_ne t 0 with rfl | ht
    · refine ⟨fun _ ↦ 0, aemeasurable_const, fun ε _ ↦ ?_⟩
      simp
    have : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 ht⟩
    have hex (ω : Ω) : ∃ l : E, IsCadlag (fun t ↦ Y t ω) → Tendsto (fun t ↦ Y t ω) (𝓝[<] t) (𝓝 l) := by
      by_cases h : IsCadlag fun t ↦ Y t ω
      · exact (h.tendsto_nhdsLT t).imp fun _ hl _ ↦ hl
      · exact ⟨0, fun h' ↦ absurd h' h⟩
    choose Z hZ using hex
    have h1 := tendstoInMeasure_of_ae_tendsto hYm (hY.mono hZ)
    exact ⟨Z, h1.aemeasurable hYm, h1.congr_left fun s ↦ (hXY s).symm⟩

end Regularization

/-! ### 16.6 -/

section Statement

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- [kallenberg2021], Proposition 16.6: a process `X` in `ℝᵈ` with independent increments is
right-continuous with left limits in probability iff it has a version whose paths are all
right-continuous with left limits, iff it has a version whose paths are almost surely so. Nothing is
assumed on `X_0`, which need not be independent of the increments. -/
theorem isCadlagInProbability_tfae {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXm : ∀ t, AEMeasurable (X t) P)
    (hindep : HasIndepIncrements X P) :
    [IsCadlagInProbability X P,
      ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), (∀ t, Measurable (Y t)) ∧ IsVersion P X Y ∧ ∀ ω, IsCadlag fun t ↦ Y t ω,
      ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), IsVersion P X Y ∧ ∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω].TFAE := by
  tfae_have 1 → 2 := exists_isCadlag_version_of_hasIndepIncrements hXm hindep
  tfae_have 2 → 3 := fun ⟨Y, _, hXY, hY⟩ ↦ ⟨Y, hXY, .of_forall hY⟩
  tfae_have 3 → 1 := fun ⟨_, hXY, hY⟩ ↦ isCadlagInProbability_of_isVersion hXm hXY hY
  tfae_finish

end Statement

end Kallenberg.Internal.LevyProcesses
