/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Measure.LocallyFinite
public import Kallenberg.Internal.Process.Independence
public import Kallenberg.Internal.InfinitelyDivisible.LevyIto
public import Kallenberg.PointProcesses.IndependentIncrements
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Topology.Order.Cadlag
public import Kallenberg.Internal.LevyProcesses.CadlagPaths
public import Kallenberg.Internal.LevyProcesses.RationalTimes
public import Kallenberg.Internal.LevyProcesses.SigmaFields
public import Kallenberg.Internal.LevyProcesses.IndependentIncrements
public import Kallenberg.Internal.LevyProcesses.JumpSets

/-! # The jump point process of a regular process: measurability, independence, identification

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.DefinitionChecks`.

The jump point measure of a path that is right-continuous with left limits is a point measure with
at most one point at each time. It is determined by the boxes `(a, b] × U` that it charges, where
`a`, `b` are in a countable dense set of times and `U` is in a countable basis. Whether a box is
charged can be read from the increments of the path between times of the dense set. A measurable
injective map on a standard Borel space has a measurable inverse, so the jump point measure is a
measurable function of the path. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-! ### Jumps of a path -/

section Paths

variable {E : Type*} [NormedAddCommGroup E] {x : ℝ≥0 → E}

/-- The jumps near a time `a`, except the one at `a`, are small. -/
theorem tendsto_pathJump_nhdsNE (hx : IsCadlag x) (a : ℝ≥0) : Tendsto (pathJump x) (𝓝[≠] a) (𝓝 0) := by
  have key : ∀ (l : E) (ε : ℝ), 0 < ε → ∀ b c : ℝ≥0, (∀ s ∈ Set.Ioo b c, dist (x s) l < ε / 2) →
      ∀ s ∈ Set.Ioo b c, dist (pathJump x s) 0 ≤ ε := by
    intro l ε hε b c h s hs
    have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨b, hs.1⟩
    have h1 : dist (Function.leftLim x s) l ≤ ε / 2 := by
      refine le_of_tendsto ((hx.tendsto_nhdsLT_leftLim s).dist tendsto_const_nhds) ?_
      filter_upwards [Ioo_mem_nhdsLT hs.1] with r hr
      exact (h r ⟨hr.1, hr.2.trans hs.2⟩).le
    have h2 := h s hs
    rw [dist_zero_right, pathJump, ← dist_eq_norm]
    calc dist (x s) (Function.leftLim x s) ≤ dist (x s) l + dist (Function.leftLim x s) l := dist_triangle_right _ _ _
      _ ≤ ε := by linarith
  rw [← nhdsLT_sup_nhdsGT, tendsto_sup]
  constructor
  · rcases eq_or_ne a 0 with rfl | ha
    · simp
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h := (hx.tendsto_nhdsLT_leftLim a).eventually (Metric.ball_mem_nhds _ (show 0 < ε / 2 / 2 by positivity))
    obtain ⟨b, hb, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (pos_iff_ne_zero.2 ha)).1 h
    filter_upwards [Ioo_mem_nhdsLT hb] with s hs
    exact (key _ (ε / 2) (by positivity) b a (fun r hr ↦ hsub hr) s hs).trans_lt (by linarith)
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have h := (hx.isRightContinuous a).tendsto.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 2 / 2 by positivity))
    obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
    filter_upwards [Ioo_mem_nhdsGT hb] with s hs
    exact (key _ (ε / 2) (by positivity) a b (fun r hr ↦ hsub hr) s hs).trans_lt (by linarith)

/-- A path that is right-continuous with left limits has only finitely many jumps of norm at least
`ε` on `[0, t]`. -/
theorem finite_setOf_le_norm_pathJump (hx : IsCadlag x) (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    {s : ℝ≥0 | s ≤ t ∧ ε ≤ ‖pathJump x s‖}.Finite := by
  by_contra hfin
  obtain ⟨a, -, ha⟩ := Set.Infinite.exists_accPt_of_subset_isCompact (K := Set.Icc 0 t) hfin isCompact_Icc
    fun s hs ↦ ⟨bot_le, hs.1⟩
  rw [accPt_iff_frequently_nhdsNE] at ha
  have h := (tendsto_pathJump_nhdsNE hx a).norm.eventually (eventually_lt_nhds (by simpa using hε))
  obtain ⟨s, hs, hs'⟩ := (ha.and_eventually h).exists
  exact absurd hs' (not_lt.2 hs.2)

/-- The set of the jump times is countable. -/
theorem countable_setOf_pathJump_ne_zero (hx : IsCadlag x) : {s : ℝ≥0 | pathJump x s ≠ 0}.Countable := by
  have h : {s : ℝ≥0 | pathJump x s ≠ 0} ⊆ ⋃ n : ℕ, {s : ℝ≥0 | s ≤ (n : ℝ≥0) ∧ 1 / ((n : ℝ) + 1) ≤ ‖pathJump x s‖} := by
    intro s hs
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hs)
    obtain ⟨k, hk⟩ := exists_nat_ge s
    refine Set.mem_iUnion.2 ⟨max n k, hk.trans (by exact_mod_cast le_max_right n k), ?_⟩
    refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hn.le
    have : (n : ℝ) ≤ (max n k : ℕ) := by exact_mod_cast le_max_left n k
    linarith
  exact (Set.countable_iUnion fun n ↦ (finite_setOf_le_norm_pathJump hx _ (by positivity)).countable).mono h

private lemma monotone_clamp (s t : ℝ≥0) : Monotone fun u : ℝ≥0 ↦ min (max u s) t :=
  fun _ _ h ↦ min_le_min_right t (max_le_max_right s h)

/-- The path after the time `s`, started at `0`, is right-continuous with left limits. -/
theorem isCadlag_shift_sub (hx : IsCadlag x) (s : ℝ≥0) : IsCadlag fun u ↦ x (s + u) - x s :=
  (isCadlag_comp_sub_const_and_pathJump hx (c := fun u ↦ s + u) (by fun_prop) (add_right_mono (a := s)) _).1

/-- The jumps of the path after the time `s`. -/
theorem pathJump_shift_sub (hx : IsCadlag x) (s : ℝ≥0) {u : ℝ≥0} (hu : 0 < u) :
    pathJump (fun u ↦ x (s + u) - x s) u = pathJump x (s + u) :=
  ((isCadlag_comp_sub_const_and_pathJump hx (c := fun u ↦ s + u) (by fun_prop) (add_right_mono (a := s)) (x s)).2 u hu).1
    fun w hw ↦ by gcongr

/-- The path on the interval `[s, t]`, started at `0` and constant outside, is right-continuous with
left limits. -/
theorem isCadlag_clamp_sub (hx : IsCadlag x) (s t : ℝ≥0) : IsCadlag fun u ↦ x (min (max u s) t) - x s :=
  (isCadlag_comp_sub_const_and_pathJump hx (c := fun u ↦ min (max u s) t) (by fun_prop) (monotone_clamp s t) _).1

open Classical in
/-- The jumps of the path on the interval `[s, t]`. -/
theorem pathJump_clamp_sub (hx : IsCadlag x) (s t u : ℝ≥0) :
    pathJump (fun u ↦ x (min (max u s) t) - x s) u = if u ∈ Set.Ioc s t then pathJump x u else 0 := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [pathJump_zero_eq, pathJump_zero_eq, ite_self]
  have hu := pos_iff_ne_zero.2 hu
  have h := (isCadlag_comp_sub_const_and_pathJump hx (c := fun u ↦ min (max u s) t) (by fun_prop) (monotone_clamp s t) (x s)).2 u hu
  split_ifs with hus
  · have hcu : min (max u s) t = u := by rw [max_eq_left hus.1.le, min_eq_left hus.2]
    have := h.1 fun w hw ↦ by
      simp only [hcu]
      exact (min_le_left _ _).trans_lt (max_lt hw hus.1)
    simpa only [hcu] using this
  · apply h.2
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hus
    rcases hus with hus | hus
    · exact ⟨0, hu, by simp [hus]⟩
    · refine ⟨t, hus, ?_⟩
      rw [min_eq_right (le_max_left t s), min_eq_right (hus.le.trans (le_max_left u s))]

end Paths

/-! ### The jump point measure of a path -/

section JumpPointMeasure

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {x : ℝ≥0 → E}

omit [MeasurableSpace E] in
private lemma countable_index (hx : IsCadlag x) : Countable {t : ℝ≥0 // 0 < t ∧ pathJump x t ≠ 0} :=
  ((countable_setOf_pathJump_ne_zero hx).mono fun _ ht ↦ ht.2).to_subtype

/-- The mass of a set for the jump point measure is the number of the jumps in this set. -/
theorem jumpPointMeasure_apply (hx : IsCadlag x) {B : Set (ℝ≥0 × JumpVector E)} (hB : MeasurableSet B) :
    jumpPointMeasure x B = ({t : {t : ℝ≥0 // 0 < t ∧ pathJump x t ≠ 0} |
      ((t : ℝ≥0), (⟨pathJump x t, t.2.2⟩ : JumpVector E)) ∈ B}).encard := by
  have := countable_index hx
  exact Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard _ hB

/-- The jump point measure charges a set iff there is a jump in this set. -/
theorem jumpPointMeasure_ne_zero_iff (hx : IsCadlag x) {B : Set (ℝ≥0 × JumpVector E)} (hB : MeasurableSet B) :
    jumpPointMeasure x B ≠ 0 ↔ ∃ (s : ℝ≥0) (v : JumpVector E), 0 < s ∧ pathJump x s = v.val ∧ (s, v) ∈ B := by
  rw [jumpPointMeasure_apply hx hB, ne_eq, ENat.toENNReal_eq_zero, Set.encard_eq_zero, ← ne_eq, ← Set.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, _, t.2.1, rfl, ht⟩
  · rintro ⟨s, v, hs, hv, hB⟩
    have hne : pathJump x s ≠ 0 := by rw [hv]; exact v.2
    refine ⟨⟨s, hs, hne⟩, ?_⟩
    have : (⟨pathJump x s, hne⟩ : JumpVector E) = v := Subtype.ext hv
    exact (congrArg (fun w : JumpVector E ↦ (s, w) ∈ B) this).mpr hB

open Classical in
/-- The mass of a point for the jump point measure. -/
theorem jumpPointMeasure_singleton [MeasurableSingletonClass (JumpVector E)] (hx : IsCadlag x) (p : ℝ≥0 × JumpVector E) :
    jumpPointMeasure x {p} = if 0 < p.1 ∧ pathJump x p.1 = p.2.val then 1 else 0 := by
  split_ifs with h
  · rw [jumpPointMeasure_apply hx (measurableSet_singleton p)]
    have hne : pathJump x p.1 ≠ 0 := by rw [h.2]; exact p.2.2
    have : {t : {t : ℝ≥0 // 0 < t ∧ pathJump x t ≠ 0} |
        ((t : ℝ≥0), (⟨pathJump x t, t.2.2⟩ : JumpVector E)) ∈ ({p} : Set (ℝ≥0 × JumpVector E))} = {⟨p.1, h.1, hne⟩} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro ht
        exact Subtype.ext (congrArg Prod.fst ht)
      · rintro rfl
        exact Prod.ext rfl (Subtype.ext h.2)
    rw [this]
    simp
  · by_contra h0
    obtain ⟨s, v, hs, hv, hp⟩ := (jumpPointMeasure_ne_zero_iff hx (measurableSet_singleton p)).1 h0
    obtain rfl : (s, v) = p := hp
    exact h ⟨hs, hv⟩

/-- The jump point measure has no mass at time `0`. -/
theorem jumpPointMeasure_zero_prod (hx : IsCadlag x) : jumpPointMeasure x ({0} ×ˢ Set.univ) = 0 := by
  by_contra h0
  obtain ⟨s, v, hs, -, hp⟩ :=
    (jumpPointMeasure_ne_zero_iff hx ((measurableSet_singleton _).prod MeasurableSet.univ)).1 h0
  exact hs.ne' hp.1

/-- The jump point measure has at most one point at each time. -/
theorem jumpPointMeasure_singleton_prod_le_one (hx : IsCadlag x) (s : ℝ≥0) : jumpPointMeasure x ({s} ×ˢ Set.univ) ≤ 1 := by
  rw [jumpPointMeasure_apply hx ((measurableSet_singleton _).prod MeasurableSet.univ), ← ENat.toENNReal_one,
    ENat.toENNReal_le, Set.encard_le_one_iff]
  intro a b ha hb
  exact Subtype.ext ((show (a : ℝ≥0) = s from ha.1).trans (show (b : ℝ≥0) = s from hb.1).symm)

omit [MeasurableSpace E] in
private lemma exists_bounds {B : Set (ℝ≥0 × JumpVector E)} (hB : Bornology.IsBounded B) :
    ∃ (t : ℝ≥0) (ε : ℝ), 0 < ε ∧ ∀ p ∈ B, p.1 ≤ t ∧ ε ≤ ‖p.2.val‖ := by
  obtain ⟨t, ht⟩ := hB.image_fst.bddAbove
  have h2 := hB.image_snd
  rw [Bornology.isBounded_induced] at h2
  obtain ⟨r, hr⟩ := h2.bddAbove
  refine ⟨t, ((r + 1 : ℝ≥0) : ℝ)⁻¹, by positivity, fun p hp ↦ ⟨ht ⟨p, hp, rfl⟩, ?_⟩⟩
  have h3 : ‖p.2.val‖₊⁻¹ ≤ r + 1 := (hr ⟨p.2, ⟨p, hp, rfl⟩, rfl⟩).trans (by simp)
  have h4 : 0 < ‖p.2.val‖₊ := nnnorm_pos.2 p.2.2
  have h5 : (r + 1)⁻¹ ≤ ‖p.2.val‖₊ := by
    rw [inv_le_comm₀ (by positivity) h4]
    exact h3
  exact_mod_cast h5

/-- The jump point measure is finite on bounded sets. -/
theorem isBoundedlyFinite_jumpPointMeasure [OpensMeasurableSpace E] (hx : IsCadlag x) :
    (jumpPointMeasure x).IsBoundedlyFinite := by
  rw [Measure.isBoundedlyFinite_iff_measurable]
  intro B hB hb
  obtain ⟨t, ε, hε, h⟩ := exists_bounds hb
  rw [jumpPointMeasure_apply hx hB, ← ENat.toENNReal_top, ENat.toENNReal_lt, Set.encard_lt_top_iff]
  refine ((finite_setOf_le_norm_pathJump hx t hε).preimage Subtype.val_injective.injOn).subset fun s hs ↦ ?_
  exact h _ hs

/-- The jump point measure is a point measure. -/
theorem isPointMeasure_jumpPointMeasure [OpensMeasurableSpace E] (hx : IsCadlag x) : (jumpPointMeasure x).IsPointMeasure := by
  have := countable_index hx
  exact Kallenberg.Internal.PointProcesses.isPointMeasure_sum_dirac _ (isBoundedlyFinite_jumpPointMeasure hx)

/-- Two point measures with the same masses of points are equal. -/
theorem eq_of_isPointMeasure_of_singleton {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {μ ν : Measure S} (hμ : μ.IsPointMeasure) (hν : ν.IsPointMeasure) (h : ∀ p, μ {p} = ν {p}) : μ = ν := by
  have key : ∀ ρ : Measure S, ρ.IsPointMeasure → ∃ A : Set S, A.Countable ∧ ρ Aᶜ = 0 := by
    intro ρ hρ
    obtain ⟨ι, _, s, rfl⟩ := Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure
      (Kallenberg.Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure hρ) hρ
    refine ⟨Set.range s, Set.countable_range s, ?_⟩
    rw [Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard s (Set.countable_range s).measurableSet.compl]
    simp
  obtain ⟨A, hA, hA0⟩ := key μ hμ
  obtain ⟨B, hB, hB0⟩ := key ν hν
  exact Kallenberg.Internal.Measure.measure_ext_of_countable (hA.union hB)
    (measure_mono_null (Set.compl_subset_compl.2 Set.subset_union_left) hA0)
    (measure_mono_null (Set.compl_subset_compl.2 Set.subset_union_right) hB0) fun s _ ↦ h s

/-- The restriction of a point measure to a measurable set is a point measure. -/
theorem isPointMeasure_restrict {S : Type*} [MeasurableSpace S] [Bornology S] {μ : Measure S} (hμ : μ.IsPointMeasure)
    {A : Set S} (hA : MeasurableSet A) : (μ.restrict A).IsPointMeasure := by
  intro B hB hb
  rw [Measure.restrict_apply hB]
  exact hμ _ (hB.inter hA) (hb.subset Set.inter_subset_left)

variable [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

/-- Step for [kallenberg2021], Theorem 16.3: a point measure `m` with no mass at time `0` and at
most one point at each time is the jump point measure of a path `z` that is right-continuous with
left limits, if for `s > 0` the point measure `m` has the point `(s, v)` iff `z` has the jump `v` at
`s`. -/
theorem eq_jumpPointMeasure_of_forall_singleton {m : Measure (ℝ≥0 × JumpVector E)} (hm : m.IsPointMeasure) {z : ℝ≥0 → E}
    (hz : IsCadlag z) (h0 : m ({0} ×ˢ Set.univ) = 0) (hle : ∀ s, m ({s} ×ˢ Set.univ) ≤ 1)
    (hjump : ∀ s, 0 < s → ∀ v : JumpVector E, m {(s, v)} ≠ 0 ↔ pathJump z s = v.val) : m = jumpPointMeasure z := by
  classical
  refine eq_of_isPointMeasure_of_singleton hm (isPointMeasure_jumpPointMeasure hz) fun p ↦ ?_
  rw [jumpPointMeasure_singleton hz]
  have hsub : ({p} : Set (ℝ≥0 × JumpVector E)) ⊆ {p.1} ×ˢ Set.univ := by
    rintro _ rfl
    exact ⟨rfl, trivial⟩
  split_ifs with h
  · obtain ⟨n, hn⟩ := hm {p} (measurableSet_singleton p) Bornology.isBounded_singleton
    have h1 := (measure_mono hsub).trans (hle p.1)
    have h2 := (hjump p.1 h.1 p.2).2 h.2
    change m {p} ≠ 0 at h2
    rw [hn] at h1 h2 ⊢
    have h3 : n ≤ 1 := by exact_mod_cast h1
    have h4 : n ≠ 0 := by exact_mod_cast h2
    obtain rfl : n = 1 := by omega
    simp
  · rcases eq_or_ne p.1 0 with hp | hp
    · exact measure_mono_null (hp ▸ hsub) h0
    · by_contra h2
      exact h ⟨pos_iff_ne_zero.2 hp, (hjump p.1 (pos_iff_ne_zero.2 hp) p.2).1 h2⟩

/-- Step for [kallenberg2021], Theorem 16.3: identification of a jump point measure. Let `m` be a
point measure, finite on bounded sets, with no mass at time `0` and at most one point at each time,
and `z` a path that is right-continuous with left limits. If for every `s > 0` the jump of `z` at
`s` is the mark of `m` at `s`, or `0` if `m` has no point at `s`, then `m` is the jump point measure
of `z`. -/
theorem eq_jumpPointMeasure_of_forall_pathJump {m : Measure (ℝ≥0 × JumpVector E)} (hm : m.IsPointMeasure)
    (hbf : m.IsBoundedlyFinite) (h0 : m ({0} ×ˢ Set.univ) = 0) (hle : ∀ s, m ({s} ×ˢ Set.univ) ≤ 1) {z : ℝ≥0 → E}
    (hz : IsCadlag z) (hmark : ∀ s, 0 < s → ∀ v : JumpVector E, m {(s, v)} ≠ 0 → pathJump z s = v.val)
    (hnone : ∀ s, 0 < s → m ({s} ×ˢ Set.univ) = 0 → pathJump z s = 0) : m = jumpPointMeasure z := by
  refine eq_jumpPointMeasure_of_forall_singleton hm hz h0 hle fun s hs v ↦ ⟨hmark s hs v, fun h ↦ ?_⟩
  have hne : m ({s} ×ˢ Set.univ) ≠ 0 := fun h' ↦ v.2 (h.symm.trans (hnone s hs h'))
  obtain ⟨ι, _, q, hq⟩ := Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hbf hm
  rw [← hq, Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard q ((measurableSet_singleton _).prod MeasurableSet.univ), ne_eq,
    ENat.toENNReal_eq_zero, Set.encard_eq_zero, ← ne_eq, ← Set.nonempty_iff_ne_empty] at hne
  obtain ⟨i, hi⟩ := hne
  have hi1 : (q i).1 = s := hi.1
  have hqi : m {q i} ≠ 0 := by
    rw [← hq, Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard q (measurableSet_singleton _), ne_eq,
      ENat.toENNReal_eq_zero, Set.encard_eq_zero, ← ne_eq, ← Set.nonempty_iff_ne_empty]
    exact ⟨i, rfl⟩
  have hqi' : q i = (s, (q i).2) := Prod.ext hi1 rfl
  rw [hqi'] at hqi
  have h1 := hmark s hs _ hqi
  have h2 : (q i).2 = v := Subtype.ext (h1.symm.trans h)
  rwa [h2] at hqi

/-- The restriction of the jump point measure to `(s, t]` is the jump point measure of the path on
`[s, t]`. -/
theorem jumpPointMeasure_restrict_Ioc (hx : IsCadlag x) (s t : ℝ≥0) :
    (jumpPointMeasure x).restrict (Set.Ioc s t ×ˢ Set.univ) = jumpPointMeasure fun u ↦ x (min (max u s) t) - x s := by
  classical
  have hI : MeasurableSet (Set.Ioc s t ×ˢ (Set.univ : Set (JumpVector E))) := measurableSet_Ioc.prod MeasurableSet.univ
  refine eq_of_isPointMeasure_of_singleton (isPointMeasure_restrict (isPointMeasure_jumpPointMeasure hx) hI)
    (isPointMeasure_jumpPointMeasure (isCadlag_clamp_sub hx s t)) fun p ↦ ?_
  rw [Measure.restrict_apply (measurableSet_singleton p), jumpPointMeasure_singleton (isCadlag_clamp_sub hx s t),
    pathJump_clamp_sub hx]
  by_cases hp : p.1 ∈ Set.Ioc s t
  · have hmem : p ∈ Set.Ioc s t ×ˢ (Set.univ : Set (JumpVector E)) := ⟨hp, trivial⟩
    rw [Set.inter_eq_left.2 (Set.singleton_subset_iff.2 hmem), jumpPointMeasure_singleton hx]
    simp only [hp, ite_true]
  · rw [Set.singleton_inter_eq_empty.2 fun h ↦ hp h.1, measure_empty]
    have h0 : ¬ (0 = p.2.val) := fun h ↦ p.2.2 h.symm
    simp only [hp, ite_false, h0, and_false]

/-- The jumps of a path after the time `s` are the jumps of the path `u ↦ x (s + u) - x s`,
translated by `s`. -/
theorem jumpPointMeasure_restrict_Ioi (hx : IsCadlag x) (s : ℝ≥0) :
    (jumpPointMeasure x).restrict (Set.Ioi s ×ˢ Set.univ) =
      (jumpPointMeasure fun u ↦ x (s + u) - x s).map fun p ↦ (s + p.1, p.2) := by
  classical
  have hI : MeasurableSet (Set.Ioi s ×ˢ (Set.univ : Set (JumpVector E))) := measurableSet_Ioi.prod MeasurableSet.univ
  have hg : Measurable fun p : ℝ≥0 × JumpVector E ↦ (s + p.1, p.2) :=
    (measurable_const.add measurable_fst).prodMk measurable_snd
  have hy := isCadlag_shift_sub hx s
  refine eq_of_isPointMeasure_of_singleton (isPointMeasure_restrict (isPointMeasure_jumpPointMeasure hx) hI) ?_ fun p ↦ ?_
  · intro B hB hb
    rw [Measure.map_apply hg hB]
    refine isPointMeasure_jumpPointMeasure hy _ (hg hB) ?_
    obtain ⟨t, ht⟩ := hb.image_fst.bddAbove
    refine ((Metric.isBounded_Icc (0 : ℝ≥0) t).prod hb.image_snd).subset fun p hp ↦ ⟨⟨bot_le, ?_⟩, ⟨_, hp, rfl⟩⟩
    exact le_add_self.trans (ht ⟨_, hp, rfl⟩)
  rw [Measure.restrict_apply (measurableSet_singleton p), Measure.map_apply hg (measurableSet_singleton p)]
  by_cases hp : s < p.1
  · have hpre : (fun p : ℝ≥0 × JumpVector E ↦ (s + p.1, p.2)) ⁻¹' {p} = {(p.1 - s, p.2)} := by
      ext q
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro rfl
        simp
      · rintro rfl
        simp [add_tsub_cancel_of_le hp.le]
    have hpos : 0 < p.1 - s := tsub_pos_of_lt hp
    have hmem : p ∈ Set.Ioi s ×ˢ (Set.univ : Set (JumpVector E)) := ⟨hp, trivial⟩
    rw [Set.inter_eq_left.2 (Set.singleton_subset_iff.2 hmem), hpre, jumpPointMeasure_singleton hx,
      jumpPointMeasure_singleton hy]
    have hpos' : 0 < p.1 := bot_le.trans_lt hp
    simp only [pathJump_shift_sub hx s hpos, add_tsub_cancel_of_le hp.le, hpos, hpos']
  · rw [Set.singleton_inter_eq_empty.2 fun h ↦ hp h.1, measure_empty]
    symm
    by_contra h0
    obtain ⟨u, v, hu, -, huv⟩ := (jumpPointMeasure_ne_zero_iff hy (hg (measurableSet_singleton p))).1 h0
    have huv : (s + u, v) = p := huv
    exact hp (huv ▸ lt_add_of_pos_right s hu)

/-- Step for [kallenberg2021], Theorem 16.3: the jumps of the path `u ↦ x (s + u) - x s` are those
of `x` after the time `s`, translated. -/
theorem jumpPointMeasure_shift (hx : IsCadlag x) (s : ℝ≥0) :
    jumpPointMeasure (fun u ↦ x (s + u) - x s) =
      ((jumpPointMeasure x).restrict (Set.Ioi s ×ˢ Set.univ)).map fun p ↦ (p.1 - s, p.2) := by
  have hg : Measurable fun p : ℝ≥0 × JumpVector E ↦ (s + p.1, p.2) :=
    (measurable_const.add measurable_fst).prodMk measurable_snd
  have hh : Measurable fun p : ℝ≥0 × JumpVector E ↦ (p.1 - s, p.2) :=
    (measurable_fst.sub measurable_const).prodMk measurable_snd
  rw [jumpPointMeasure_restrict_Ioi hx s, Measure.map_map hh hg]
  simp [Function.comp_def]

end JumpPointMeasure

/-! ### Boxes with a jump, from the values of the path on a countable dense set -/

section Boxes

variable {E : Type*} [NormedAddCommGroup E] {x : ℝ≥0 → E}

/-- A closed subset of `U \ {0}`; these sets increase to `U \ {0}` if `U` is open. -/
private def innerSet (U : Set E) (j : ℕ) : Set E := {u | 1 / ((j : ℝ) + 1) ≤ Metric.infDist u (U \ {0})ᶜ}

private lemma isClosed_innerSet (U : Set E) (j : ℕ) : IsClosed (innerSet U j) :=
  isClosed_le continuous_const (Metric.continuous_infDist_pt _)

private lemma innerSet_subset (U : Set E) (j : ℕ) : innerSet U j ⊆ U \ {0} := by
  intro u hu
  by_contra h
  have h1 : 1 / ((j : ℝ) + 1) ≤ Metric.infDist u (U \ {0})ᶜ := hu
  rw [Metric.infDist_zero_of_mem h] at h1
  exact absurd h1 (not_le.2 (by positivity))

/-- The path has a jump in `U \ {0}` at a time in `(a, b]`, expressed by its increments between
times of `Q`. -/
private def HasJumpIn (Q : Set ℝ≥0) (a b : ℝ≥0) (U : Set E) (x : ℝ≥0 → E) : Prop :=
  ∃ j : ℕ, ∀ n : ℕ, ∃ p q : Q, (a ≤ p ∧ (p : ℝ≥0) < q ∧ (q : ℝ≥0) ≤ b ∧ (q : ℝ≥0) < p + 1 / ((n : ℝ≥0) + 1)) ∧
    x q - x p ∈ innerSet U j

private lemma hasJumpIn_of_exists (hx : IsCadlag x) {Q : Set ℝ≥0} (hQ : Dense Q) {a b : ℝ≥0} (hb : b ∈ Q) {U : Set E}
    (hU : IsOpen U) (h : ∃ s ∈ Set.Ioc a b, pathJump x s ∈ U \ {0}) : HasJumpIn Q a b U x := by
  obtain ⟨s, hs, hsU⟩ := h
  have hV : IsClosed (U \ {0})ᶜ := (hU.sdiff isClosed_singleton).isClosed_compl
  have hne : ((U \ {0})ᶜ : Set E).Nonempty := ⟨0, fun h ↦ h.2 rfl⟩
  have hpos : 0 < Metric.infDist (pathJump x s) (U \ {0})ᶜ :=
    (hV.notMem_iff_infDist_pos hne).1 fun h ↦ h hsU
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hpos
  refine ⟨j, fun n ↦ ?_⟩
  have hlim : Tendsto (fun r : ℝ≥0 × ℝ≥0 ↦ x r.2 - x r.1) (𝓝[<] s ×ˢ 𝓝[≥] s) (𝓝 (pathJump x s)) :=
    ((tendsto_nhdsGE_of_isCadlag hx s).comp tendsto_snd).sub ((hx.tendsto_nhdsLT_leftLim s).comp tendsto_fst)
  have hev : ∀ᶠ r in 𝓝[<] s ×ˢ 𝓝[≥] s, x r.2 - x r.1 ∈ innerSet U j := by
    filter_upwards [hlim.eventually ((isOpen_lt continuous_const
      (Metric.continuous_infDist_pt (U \ {0})ᶜ)).mem_nhds hj)] with r hr
    exact le_of_lt hr
  have hclose : ∀ᶠ r : ℝ≥0 × ℝ≥0 in 𝓝[<] s ×ˢ 𝓝[≥] s, r.2 < r.1 + 1 / ((n : ℝ≥0) + 1) := by
    have h1 : Tendsto (fun r : ℝ≥0 × ℝ≥0 ↦ r.2) (𝓝[<] s ×ˢ 𝓝[≥] s) (𝓝 s) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).comp tendsto_snd
    have h2 : Tendsto (fun r : ℝ≥0 × ℝ≥0 ↦ r.1 + 1 / ((n : ℝ≥0) + 1)) (𝓝[<] s ×ˢ 𝓝[≥] s) (𝓝 (s + 1 / ((n : ℝ≥0) + 1))) :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).comp tendsto_fst).add_const _
    exact h1.eventually_lt h2 (lt_add_of_pos_right s (by positivity))
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 (hev.and hclose)
  obtain ⟨l, hl, hlsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hs.1).1 hpa
  obtain ⟨p, hpQ, hp1, hp2⟩ := hQ.exists_between (max_lt hl hs.1)
  have hp : pa p := hlsub ⟨(le_max_left _ _).trans_lt hp1, hp2⟩
  have hap : a ≤ p := ((le_max_right _ _).trans_lt hp1).le
  obtain ⟨q, hqQ, hsq, hqb, hq⟩ : ∃ q ∈ Q, s ≤ q ∧ q ≤ b ∧ pb q := by
    rcases hs.2.eq_or_lt with hsb | hsb
    · exact ⟨b, hb, hs.2, le_rfl, hsb ▸ hpb.self_of_nhdsWithin (Set.mem_Ici.2 le_rfl)⟩
    · obtain ⟨u, hu, husub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (nhdsWithin_mono s Set.Ioi_subset_Ici_self hpb)
      obtain ⟨q, hqQ, hq1, hq2⟩ := hQ.exists_between (lt_min hu hsb)
      exact ⟨q, hqQ, hq1.le, (hq2.trans_le (min_le_right _ _)).le, husub ⟨hq1, hq2.trans_le (min_le_left _ _)⟩⟩
  have := hab hp hq
  exact ⟨⟨p, hpQ⟩, ⟨q, hqQ⟩, ⟨hap, hp2.trans_le hsq, hqb, this.2⟩, this.1⟩

private lemma exists_of_hasJumpIn (hx : IsCadlag x) {Q : Set ℝ≥0} {a b : ℝ≥0} {U : Set E} (h : HasJumpIn Q a b U x) :
    ∃ s ∈ Set.Ioc a b, pathJump x s ∈ U \ {0} := by
  obtain ⟨j, h⟩ := h
  choose p q h hmem using h
  obtain ⟨s, hs, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq (x := fun n ↦ (p n : ℝ≥0))
    (fun n ↦ (⟨(h n).1, (h n).2.1.le.trans (h n).2.2.1⟩ : (p n : ℝ≥0) ∈ Set.Icc a b))
  have hqlim : Tendsto (fun n ↦ (q (φ n) : ℝ≥0)) atTop (𝓝 s) := by
    have h1 := hlim.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).comp hφ.tendsto_atTop)
    rw [add_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim h1 (fun n ↦ (h (φ n)).2.1.le) (fun n ↦ (h (φ n)).2.2.2.le)
  have h0 : ∀ (l : E) (F : Filter ℕ) [F.NeBot], Tendsto (fun n ↦ x (p (φ n))) F (𝓝 l) →
      Tendsto (fun n ↦ x (q (φ n))) F (𝓝 l) → False := by
    intro l F _ h1 h2
    have h3 := (isClosed_innerSet U j).mem_of_tendsto (h2.sub h1) (Eventually.of_forall fun n ↦ hmem (φ n))
    rw [sub_self] at h3
    exact (innerSet_subset U j h3).2 rfl
  have h1 : ∀ᶠ n in atTop, (p (φ n) : ℝ≥0) < s := by
    by_contra hc
    rw [not_eventually] at hc
    have := frequently_iff_neBot.1 hc
    have hge : ∀ᶠ n in atTop ⊓ 𝓟 {n | ¬ (p (φ n) : ℝ≥0) < s}, s ≤ (p (φ n) : ℝ≥0) :=
      (eventually_principal.2 fun n hn ↦ not_lt.1 hn).filter_mono inf_le_right
    refine h0 (x s) (atTop ⊓ 𝓟 {n | ¬ (p (φ n) : ℝ≥0) < s}) ?_ ?_
    · exact (tendsto_nhdsGE_of_isCadlag hx s).comp (tendsto_nhdsWithin_iff.2 ⟨hlim.mono_left inf_le_left, hge⟩)
    · exact (tendsto_nhdsGE_of_isCadlag hx s).comp (tendsto_nhdsWithin_iff.2 ⟨hqlim.mono_left inf_le_left,
        hge.mono fun n hn ↦ hn.trans (h (φ n)).2.1.le⟩)
  have h2 : ∀ᶠ n in atTop, s ≤ (q (φ n) : ℝ≥0) := by
    by_contra hc
    rw [not_eventually] at hc
    have := frequently_iff_neBot.1 hc
    have hlt : ∀ᶠ n in atTop ⊓ 𝓟 {n | ¬ s ≤ (q (φ n) : ℝ≥0)}, (q (φ n) : ℝ≥0) < s :=
      (eventually_principal.2 fun n hn ↦ not_le.1 hn).filter_mono inf_le_right
    refine h0 (Function.leftLim x s) (atTop ⊓ 𝓟 {n | ¬ s ≤ (q (φ n) : ℝ≥0)}) ?_ ?_
    · exact (hx.tendsto_nhdsLT_leftLim s).comp (tendsto_nhdsWithin_iff.2 ⟨hlim.mono_left inf_le_left,
        hlt.mono fun n hn ↦ (h (φ n)).2.1.trans hn⟩)
    · exact (hx.tendsto_nhdsLT_leftLim s).comp (tendsto_nhdsWithin_iff.2 ⟨hqlim.mono_left inf_le_left, hlt⟩)
  have hdiff : Tendsto (fun n ↦ x (q (φ n)) - x (p (φ n))) atTop (𝓝 (pathJump x s)) :=
    ((tendsto_nhdsGE_of_isCadlag hx s).comp (tendsto_nhdsWithin_iff.2 ⟨hqlim, h2⟩)).sub
      ((hx.tendsto_nhdsLT_leftLim s).comp (tendsto_nhdsWithin_iff.2 ⟨hlim, h1⟩))
  obtain ⟨n, hn⟩ := h1.exists
  exact ⟨s, ⟨(h (φ n)).1.trans_lt hn, hs.2⟩, innerSet_subset U j
    ((isClosed_innerSet U j).mem_of_tendsto hdiff (Eventually.of_forall fun n ↦ hmem (φ n)))⟩

private lemma measurable_hasJumpIn [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {Q : Set ℝ≥0}
    (hQ : Q.Countable) (a b : ℝ≥0) (U : Set E) : Measurable (HasJumpIn Q a b U) := by
  have := hQ.to_subtype
  refine Measurable.exists fun j ↦ Measurable.forall fun n ↦ Measurable.exists fun p ↦ Measurable.exists fun q ↦ ?_
  refine measurable_const.and ?_
  have h : Measurable fun x : ℝ≥0 → E ↦ x q - x p := (measurable_pi_apply (q : ℝ≥0)).sub (measurable_pi_apply (p : ℝ≥0))
  exact measurableSet_setOfPred.1 (h (isClosed_innerSet U j).measurableSet)

private lemma hasJumpIn_congr {Q : Set ℝ≥0} {y : ℝ≥0 → E} (h : ∀ q ∈ Q, x q = y q) (a b : ℝ≥0) (U : Set E) :
    HasJumpIn Q a b U x = HasJumpIn Q a b U y := by
  simp only [HasJumpIn, h _ (Subtype.coe_prop _)]

end Boxes

/-! ### Measurable inverses on sets of point measures -/

section Inverse

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]

/-- A point measure is carried by a countable set. -/
private lemma exists_countable_compl {ρ : Measure S} (hρ : ρ.IsPointMeasure) : ∃ A : Set S, A.Countable ∧ ρ Aᶜ = 0 := by
  obtain ⟨ι, _, s, rfl⟩ := Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure
    (Kallenberg.Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure hρ) hρ
  refine ⟨Set.range s, Set.countable_range s, ?_⟩
  rw [Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard s (Set.countable_range s).measurableSet.compl]
  simp

/-- The point measures are the images under a measurable map of parameters in a standard Borel
space, and the parameters can be chosen measurably. -/
private lemma exists_measurable_parameters [Nonempty S] :
    ∃ (A : Measure S → (ℕ → S) × (ℕ → ℝ≥0)) (B : (ℕ → S) × (ℕ → ℝ≥0) → Measure S), Measurable A ∧ Measurable B ∧
      ∀ m : Measure S, m.IsPointMeasure → B (A m) = m := by
  classical
  obtain ⟨D, -, -, hmass, hpos⟩ := Kallenberg.exists_measurable_atomicDecomposition (S := S)
  let s₀ : S := Classical.arbitrary S
  let N : Set (Measure S) := {μ | μ.IsBoundedlyFinite}
  have hN : MeasurableSet N := BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite
  let t : Measure S → BoundedlyFiniteMeasure S := fun m ↦ if h : m ∈ N then ⟨m, h⟩ else ⟨0, inferInstance⟩
  have ht : Measurable t := by
    refine BoundedlyFiniteMeasure.measurableEmbedding_val.measurable_comp_iff.1 ?_
    have : (fun μ : BoundedlyFiniteMeasure S ↦ μ.1) ∘ t = fun m ↦ if m ∈ N then m else 0 := by
      funext m
      by_cases h : m ∈ N <;> simp [t, h]
    rw [this]
    exact Measurable.ite hN measurable_id measurable_const
  let g : Unit ⊕ S → S := Sum.elim (fun _ ↦ s₀) id
  have hg : Measurable g := Measurable.sumElim measurable_const measurable_id
  let B : (ℕ → S) × (ℕ → ℝ≥0) → Measure S := fun y ↦ Measure.sum fun k ↦ (y.2 k : ℝ≥0∞) • Measure.dirac (y.1 k)
  refine ⟨fun m ↦ (fun k ↦ g ((D (t m)).position k), (D (t m)).mass), B, ?_, ?_, fun m hm ↦ ?_⟩
  · refine Measurable.prodMk (measurable_pi_iff.2 fun k ↦ ?_) (hmass.comp ht)
    exact hg.comp ((measurable_pi_apply k).comp (hpos.comp ht))
  · refine Measure.measurable_of_measurable_coe _ fun C hC ↦ ?_
    simp only [B, Measure.sum_apply _ hC, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hC]
    refine Measurable.tsum fun k ↦ Measurable.mul ?_ ?_
    · exact measurable_coe_nnreal_ennreal.comp ((measurable_pi_apply k).comp measurable_snd)
    · exact (measurable_const.indicator hC).comp ((measurable_pi_apply k).comp measurable_fst)
  · have hbf : m ∈ N := Kallenberg.Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure hm
    let μ : BoundedlyFiniteMeasure S := ⟨m, hbf⟩
    have htm : t m = μ := dite_eq_left hbf
    have h1 : m = (D μ).diffuse.1 + (D μ).atomic.1 := (D μ).decompose
    obtain ⟨A, hA, hA0⟩ := exists_countable_compl hm
    have h2 : (D μ).diffuse.1 = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← Set.union_compl_self A]
      refine measure_union_null ?_ ?_
      · rw [← Set.biUnion_of_singleton A]
        exact (measure_biUnion_null_iff hA).2 fun s _ ↦ (D μ).diffuse_null s
      · have h3 := congrArg (fun ρ : Measure S ↦ ρ Aᶜ) h1
        simp only [Measure.add_apply, hA0] at h3
        exact (add_eq_zero.1 h3.symm).1
    rw [h2, zero_add, (D μ).atomic_eq_sum] at h1
    refine Eq.trans ?_ h1.symm
    simp only [B]
    rw [htm]
    congr 1
    funext k
    rcases hp : (D μ).position k with u | s
    · have h4 : ¬ (k : ℕ∞) < (D μ).card := fun hk ↦ by
        obtain ⟨s, hs⟩ := ((D μ).position_active k).2 hk
        rw [hp] at hs
        exact absurd hs (by simp)
      simp [(D μ).mass_zero k h4]
    · simp [g]

/-- A measurable map that is injective on a measurable set of point measures has a measurable
inverse. -/
private lemma exists_measurable_inverse [Nonempty S] {C : Set (Measure S)} (hC : MeasurableSet C)
    (hCP : ∀ m ∈ C, m.IsPointMeasure) {T : Type*} [MeasurableSpace T] [MeasurableSpace.CountablySeparated T]
    {Ψ : Measure S → T} (hΨ : Measurable Ψ) (hinj : Set.InjOn Ψ C) :
    ∃ g : T → Measure S, Measurable g ∧ ∀ m ∈ C, g (Ψ m) = m := by
  obtain ⟨A, B, hA, hB, hBA⟩ := exists_measurable_parameters (S := S)
  let Y : Set ((ℕ → S) × (ℕ → ℝ≥0)) := {y | B y ∈ C ∧ A (B y) = y}
  have hY : MeasurableSet Y := (hB hC).inter (measurableSet_eq_fun (hA.comp hB) measurable_id)
  have := hY.standardBorel
  let f : Y → T := fun y ↦ Ψ (B y)
  have hf : Measurable f := hΨ.comp (hB.comp measurable_subtype_coe)
  have hfi : Function.Injective f := by
    intro y y' h
    have h1 := hinj y.2.1 y'.2.1 h
    exact Subtype.ext (y.2.2.symm.trans ((congrArg A h1).trans y'.2.2))
  obtain ⟨g, hg, hgf⟩ := (hf.measurableEmbedding hfi).exists_measurable_extend (g := fun y : Y ↦ B y)
    (hB.comp measurable_subtype_coe) fun _ ↦ ⟨0⟩
  refine ⟨g, hg, fun m hm ↦ ?_⟩
  have h1 : B (A m) = m := hBA m (hCP m hm)
  have hmem : A m ∈ Y := ⟨by rwa [h1], by rw [h1]⟩
  have h2 := congrFun hgf ⟨A m, hmem⟩
  simp only [f, Function.comp, h1] at h2
  exact h2

end Inverse

/-! ### The jump functional -/

section Functional

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The point measures with no mass at time `0` and at most one point at each time. -/
private def markedConfigurations (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] : Set (Measure (ℝ≥0 × JumpVector E)) :=
  {m | m.IsPointMeasure ∧ m ({0} ×ˢ Set.univ) = 0 ∧ ∀ s, m ({s} ×ˢ Set.univ) ≤ 1}

variable [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

private lemma measurableSet_markedConfigurations : MeasurableSet (markedConfigurations E) := by
  let K : ℕ → Set (JumpVector E) := LocalizedSpace.seq (JumpVector E)
  have hK : ∀ n, MeasurableSet (K n) := LocalizedSpace.measurableSet_seq
  have hKm : ∀ n, MeasurableSet ((Set.univ : Set ℝ≥0) ×ˢ K n) := fun n ↦ MeasurableSet.univ.prod (hK n)
  let T : ℕ → Measure (ℝ≥0 × JumpVector E) → Measure ℝ≥0 := fun n m ↦ (m.restrict (Set.univ ×ˢ K n)).map Prod.fst
  have hT : ∀ n, Measurable (T n) := fun n ↦
    (Measure.measurable_map _ measurable_fst).comp (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (hKm n))
  have hTapp : ∀ n m (B : Set ℝ≥0), MeasurableSet B → T n m B = m (B ×ˢ K n) := by
    intro n m B hB
    simp only [T]
    rw [Measure.map_apply measurable_fst hB, Measure.restrict_apply (measurable_fst hB)]
    congr 1
    ext p
    simp
  have hEq : markedConfigurations E = {m | m.IsPointMeasure} ∩
      ({m | m ({0} ×ˢ Set.univ) = 0} ∩ ⋂ n, T n ⁻¹' {μ | μ.IsSimplePointMeasure}) := by
    ext m
    simp only [markedConfigurations, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    refine and_congr_right fun hm ↦ and_congr_right fun _ ↦ ⟨fun h n ↦ ?_, fun h s ↦ ?_⟩
    · have hP : (T n m).IsPointMeasure := by
        intro B hB hb
        rw [hTapp n m B hB]
        exact hm _ (hB.prod (hK n)) (hb.prod (LocalizedSpace.isBounded_seq n))
      refine ⟨hP, fun s ↦ ?_⟩
      obtain ⟨k, hk⟩ := hP {s} (measurableSet_singleton s) Bornology.isBounded_singleton
      have h1 : T n m {s} ≤ 1 := by
        rw [hTapp n m _ (measurableSet_singleton s)]
        exact (measure_mono (Set.prod_mono_right (Set.subset_univ _))).trans (h s)
      rw [hk] at h1 ⊢
      have h2 : k ≤ 1 := by exact_mod_cast h1
      interval_cases k
      · left; simp
      · right; simp
    · have hU : ({s} ×ˢ Set.univ : Set (ℝ≥0 × JumpVector E)) = ⋃ n, {s} ×ˢ K n := by
        rw [← Set.prod_iUnion, LocalizedSpace.iUnion_seq]
      have hmono : Monotone fun n ↦ ({s} ×ˢ K n : Set (ℝ≥0 × JumpVector E)) := fun a b hab ↦
        Set.prod_mono_right (LocalizedSpace.monotone_seq hab)
      rw [hU, hmono.measure_iUnion]
      refine iSup_le fun n ↦ ?_
      rw [← hTapp n m _ (measurableSet_singleton s)]
      rcases (h n).2 s with h1 | h1 <;> simp [h1]
  rw [hEq]
  refine Kallenberg.Internal.PointProcesses.measurableSet_isPointMeasure.inter (MeasurableSet.inter ?_ (MeasurableSet.iInter fun n ↦ ?_))
  · exact (Measure.measurable_coe ((measurableSet_singleton _).prod MeasurableSet.univ)) (measurableSet_singleton 0)
  · exact hT n Kallenberg.Internal.PointProcesses.measurableSet_isSimplePointMeasure

omit [CompleteSpace E] in
/-- A point measure has a point at `(s, v)`, with `s > 0`, iff it charges all the boxes that contain
this point. -/
private lemma singleton_ne_zero_iff {m : Measure (ℝ≥0 × JumpVector E)} (hm : m.IsPointMeasure) {Q : Set ℝ≥0} (hQ : Dense Q)
    {p : ℝ≥0 × JumpVector E} (hp : 0 < p.1) : m {p} ≠ 0 ↔ ∀ a ∈ Q, ∀ b ∈ Q, ∀ U ∈ TopologicalSpace.countableBasis E,
      p.1 ∈ Set.Ioc a b → p.2.val ∈ U → m (Set.Ioc a b ×ˢ (JumpVector.val ⁻¹' U)) ≠ 0 := by
  constructor
  · intro h a _ b _ U _ hab hU h0
    refine h (measure_mono_null ?_ h0)
    rintro _ rfl
    exact ⟨hab, hU⟩
  intro h h0
  let r : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hr : ∀ n, 0 < r n := fun n ↦ by positivity
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hranti : Antitone r := fun a b hab ↦ one_div_le_one_div_of_le (by positivity) (by gcongr)
  let C : ℕ → Set (ℝ≥0 × JumpVector E) := fun n ↦ Metric.ball p.1 (r n) ×ˢ (JumpVector.val ⁻¹' Metric.ball p.2.val (r n))
  have hCm : ∀ n, MeasurableSet (C n) := fun n ↦
    measurableSet_ball.prod (JumpVector.measurable_val measurableSet_ball)
  have hCanti : Antitone C := fun a b hab ↦ Set.prod_mono (Metric.ball_subset_ball (hranti hab))
    (Set.preimage_mono (Metric.ball_subset_ball (hranti hab)))
  have hCI : ⋂ n, C n = {p} := by
    ext q
    simp only [Set.mem_iInter, Set.mem_singleton_iff]
    constructor
    · intro hq
      have h1 : dist q.1 p.1 ≤ 0 := ge_of_tendsto' hr0 fun n ↦ (Metric.mem_ball.1 (hq n).1).le
      have h2 : dist q.2.val p.2.val ≤ 0 := ge_of_tendsto' hr0 fun n ↦ (Metric.mem_ball.1 (hq n).2).le
      exact Prod.ext (dist_le_zero.1 h1) (Subtype.ext (dist_le_zero.1 h2))
    · rintro rfl n
      exact ⟨Metric.mem_ball_self (hr n), Metric.mem_ball_self (hr n)⟩
  have hv : 0 < ‖p.2.val‖ / 2 := half_pos (norm_pos_iff.2 p.2.2)
  obtain ⟨N, hN⟩ := (hr0.eventually (eventually_lt_nhds hv)).exists
  have hCb : ∀ n, N ≤ n → Bornology.IsBounded (C n) := by
    intro n hn
    refine Metric.isBounded_ball.prod ((isBounded_setOf_le_norm hv).subset fun u hu ↦ ?_)
    change ‖p.2.val‖ / 2 ≤ ‖u.val‖
    have h1 : dist u.val p.2.val < r n := hu
    have h2 : r n ≤ r N := hranti hn
    have h3 : ‖p.2.val‖ - ‖u.val‖ ≤ ‖p.2.val - u.val‖ := norm_sub_norm_le _ _
    rw [dist_comm, dist_eq_norm] at h1
    linarith
  have hfin : m (C N) ≠ ∞ :=
    ((Kallenberg.Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure hm).measure_lt_top_of_isBounded (hCb N le_rfl)).ne
  have hlim : Tendsto (fun n ↦ m (C n)) atTop (𝓝 (m (⋂ n, C n))) :=
    tendsto_measure_iInter_atTop (fun n ↦ (hCm n).nullMeasurableSet) hCanti ⟨N, hfin⟩
  rw [hCI, h0] at hlim
  obtain ⟨n, hn1, hnN⟩ := ((hlim.eventually (eventually_lt_nhds (zero_lt_one' ℝ≥0∞))).and (eventually_ge_atTop N)).exists
  have hn0 : m (C n) = 0 := by
    obtain ⟨k, hk⟩ := hm (C n) (hCm n) (hCb n hnN)
    rw [hk] at hn1 ⊢
    have : k < 1 := by exact_mod_cast hn1
    obtain rfl : k = 0 := by omega
    simp
  obtain ⟨a₁, b₁, hab₁, hsub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, hp⟩ (exists_gt p.1)).1 (Metric.ball_mem_nhds p.1 (hr n))
  obtain ⟨a, haQ, ha1, ha2⟩ := hQ.exists_between hab₁.1
  obtain ⟨b, hbQ, hb1, hb2⟩ := hQ.exists_between hab₁.2
  obtain ⟨U, hU, hUv, hUsub⟩ := (TopologicalSpace.isBasis_countableBasis E).exists_subset_of_mem_open
    (Metric.mem_ball_self (hr n)) (Metric.isOpen_ball (x := p.2.val))
  refine h a haQ b hbQ U hU ⟨ha2, hb1.le⟩ hUv (measure_mono_null ?_ hn0)
  exact Set.prod_mono (fun t ht ↦ hsub ⟨ha1.trans ht.1, ht.2.trans_lt hb2⟩) (Set.preimage_mono hUsub)

private lemma singleton_eq_ite {m : Measure (ℝ≥0 × JumpVector E)} (hm : m ∈ markedConfigurations E)
    (p : ℝ≥0 × JumpVector E) : m {p} = 0 ∨ m {p} = 1 := by
  obtain ⟨k, hk⟩ := hm.1 {p} (measurableSet_singleton p) Bornology.isBounded_singleton
  have h1 : m {p} ≤ 1 := by
    refine (measure_mono ?_).trans (hm.2.2 p.1)
    rintro _ rfl
    exact ⟨rfl, trivial⟩
  rw [hk] at h1 ⊢
  have h2 : k ≤ 1 := by exact_mod_cast h1
  interval_cases k
  · left; simp
  · right; simp

/-- The indices of the boxes `(a, b] × U`, for `a`, `b` in `Q` and `U` in a countable basis. -/
private abbrev BoxIndex (E : Type*) [TopologicalSpace E] [SecondCountableTopology E] (Q : Set ℝ≥0) : Type _ :=
  Q × Q × TopologicalSpace.countableBasis E

/-- The boxes charged by a measure. -/
private def charges (Q : Set ℝ≥0) (m : Measure (ℝ≥0 × JumpVector E)) (i : BoxIndex E Q) : Prop :=
  m (Set.Ioc (i.1 : ℝ≥0) i.2.1 ×ˢ (JumpVector.val ⁻¹' (i.2.2 : Set E))) ≠ 0

omit [CompleteSpace E] in
private lemma measurableSet_box {Q : Set ℝ≥0} (i : BoxIndex E Q) :
    MeasurableSet (Set.Ioc (i.1 : ℝ≥0) i.2.1 ×ˢ (JumpVector.val ⁻¹' (i.2.2 : Set E))) :=
  measurableSet_Ioc.prod (JumpVector.measurable_val
    (TopologicalSpace.isOpen_of_mem_countableBasis i.2.2.2).measurableSet)

omit [CompleteSpace E] in
private lemma measurable_charges (Q : Set ℝ≥0) : Measurable (charges (E := E) Q) :=
  measurable_pi_iff.2 fun i ↦
    measurableSet_setOfPred.1 ((Measure.measurable_coe (measurableSet_box i)) (measurableSet_singleton 0).compl)

private lemma injOn_charges {Q : Set ℝ≥0} (hQ : Dense Q) : Set.InjOn (charges Q) (markedConfigurations E) := by
  intro m₁ h₁ m₂ h₂ h
  refine eq_of_isPointMeasure_of_singleton h₁.1 h₂.1 fun p ↦ ?_
  have hiff : m₁ {p} ≠ 0 ↔ m₂ {p} ≠ 0 := by
    rcases eq_or_ne p.1 0 with hp | hp
    · have hsub : ({p} : Set (ℝ≥0 × JumpVector E)) ⊆ {0} ×ˢ Set.univ := by
        rintro _ rfl
        exact ⟨hp, trivial⟩
      rw [measure_mono_null hsub h₁.2.1, measure_mono_null hsub h₂.2.1]
    · rw [singleton_ne_zero_iff h₁.1 hQ (pos_iff_ne_zero.2 hp), singleton_ne_zero_iff h₂.1 hQ (pos_iff_ne_zero.2 hp)]
      have h' : ∀ a (ha : a ∈ Q) b (hb : b ∈ Q) U (hU : U ∈ TopologicalSpace.countableBasis E),
          (m₁ (Set.Ioc a b ×ˢ (JumpVector.val ⁻¹' U)) ≠ 0) = (m₂ (Set.Ioc a b ×ˢ (JumpVector.val ⁻¹' U)) ≠ 0) :=
        fun a ha b hb U hU ↦ congrFun h (⟨a, ha⟩, ⟨b, hb⟩, ⟨U, hU⟩)
      constructor
      · intro H a ha b hb U hU h1 h2
        exact (h' a ha b hb U hU).mp (H a ha b hb U hU h1 h2)
      · intro H a ha b hb U hU h1 h2
        exact (h' a ha b hb U hU).mpr (H a ha b hb U hU h1 h2)
  rcases singleton_eq_ite h₁ p with h3 | h3 <;> rcases singleton_eq_ite h₂ p with h4 | h4 <;>
    rw [h3, h4] at hiff ⊢ <;> simp at hiff

omit [CompleteSpace E] in
private lemma charges_jumpPointMeasure {Q : Set ℝ≥0} (hQ : Dense Q) {x : ℝ≥0 → E} (hx : IsCadlag x) :
    charges Q (jumpPointMeasure x) = fun i ↦ HasJumpIn Q i.1 i.2.1 i.2.2 x := by
  funext i
  refine propext ((jumpPointMeasure_ne_zero_iff hx (measurableSet_box i)).trans ⟨?_, fun h ↦ ?_⟩)
  · rintro ⟨s, v, -, hv, hs, hU⟩
    refine hasJumpIn_of_exists hx hQ i.2.1.2 (TopologicalSpace.isOpen_of_mem_countableBasis i.2.2.2) ⟨s, hs, ?_, ?_⟩
    · rw [hv]; exact hU
    · rw [hv]; exact v.2
  · obtain ⟨s, hs, hsU⟩ := exists_of_hasJumpIn hx h
    exact ⟨s, ⟨pathJump x s, hsU.2⟩, bot_le.trans_lt hs.1, rfl, hs, hsU.1⟩

/-- Step for [kallenberg2021], Theorem 16.3: the jump point measure is a measurable function of the
path. For a countable dense set `Q` of times, there is a measurable function `J` on all paths, which
depends only on the values at the times of `Q`, such that `J x` is the jump point measure of `x` if
`x` is right-continuous with left limits. For every `x`, `J x` is a point measure, finite on bounded
sets, with no mass at time `0` and at most one point at each time. -/
theorem exists_measurable_jumpFunctional_of_dense {Q : Set ℝ≥0} (hQc : Q.Countable) (hQ : Dense Q) :
    ∃ J : (ℝ≥0 → E) → Measure (ℝ≥0 × JumpVector E), Measurable J ∧ (∀ x y, (∀ q ∈ Q, x q = y q) → J x = J y) ∧
      (∀ x, IsCadlag x → J x = jumpPointMeasure x) ∧
      ∀ x, (J x).IsPointMeasure ∧ (J x).IsBoundedlyFinite ∧ J x ({0} ×ˢ Set.univ) = 0 ∧ ∀ s, J x ({s} ×ˢ Set.univ) ≤ 1 := by
  classical
  cases isEmpty_or_nonempty (JumpVector E) with
  | inl hE =>
    have h0 : ∀ m : Measure (ℝ≥0 × JumpVector E), m = 0 := fun m ↦ Subsingleton.elim _ _
    exact ⟨fun _ ↦ 0, measurable_const, fun _ _ _ ↦ rfl, fun x _ ↦ (h0 _).symm,
      fun x ↦ ⟨fun B _ _ ↦ ⟨0, by simp⟩, inferInstance, by simp, by simp⟩⟩
  | inr hE =>
  have := hQc.to_subtype
  have := (TopologicalSpace.countable_countableBasis E).to_subtype
  have : MeasurableSpace.CountablySeparated (BoxIndex E Q → Prop) :=
    have : StandardBorelSpace (BoxIndex E Q → Prop) := StandardBorelSpace.pi_countable
    inferInstance
  obtain ⟨g, hg, hgΨ⟩ := exists_measurable_inverse measurableSet_markedConfigurations (fun m hm ↦ hm.1)
    (measurable_charges (E := E) Q) (injOn_charges hQ)
  let R : (ℝ≥0 → E) → BoxIndex E Q → Prop := fun x i ↦ HasJumpIn Q i.1 i.2.1 i.2.2 x
  have hR : Measurable R := measurable_pi_iff.2 fun i ↦ measurable_hasJumpIn hQc _ _ _
  have hRΨ : ∀ x, IsCadlag x → R x = charges Q (jumpPointMeasure x) := fun x hx ↦
    (charges_jumpPointMeasure hQ hx).symm
  let J : (ℝ≥0 → E) → Measure (ℝ≥0 × JumpVector E) := fun x ↦
    if g (R x) ∈ markedConfigurations E then g (R x) else 0
  have hJ : ∀ x, J x ∈ markedConfigurations E := by
    intro x
    by_cases h : g (R x) ∈ markedConfigurations E
    · simp only [J, h, ite_true]
    · simp only [J, h, ite_false]
      exact ⟨fun B _ _ ↦ ⟨0, by simp⟩, by simp, by simp⟩
  refine ⟨J, ?_, fun x y h ↦ ?_, fun x hx ↦ ?_, fun x ↦ ⟨(hJ x).1,
    Kallenberg.Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure (hJ x).1, (hJ x).2.1, (hJ x).2.2⟩⟩
  · exact Measurable.ite ((hg.comp hR) measurableSet_markedConfigurations) (hg.comp hR) measurable_const
  · have : R x = R y := funext fun i ↦ hasJumpIn_congr h _ _ _
    simp only [J, this]
  · have hmem : jumpPointMeasure x ∈ markedConfigurations E :=
      ⟨isPointMeasure_jumpPointMeasure hx, jumpPointMeasure_zero_prod hx, jumpPointMeasure_singleton_prod_le_one hx⟩
    have h1 : g (R x) = jumpPointMeasure x := by rw [hRΨ x hx, hgΨ _ hmem]
    simp only [J, h1, hmem, ite_true]

/-- Step for [kallenberg2021], Theorem 16.3: the jump point measure is a measurable function of the
path. There is a measurable function `J` on all paths, which depends only on the values at rational
times, such that `J x` is the jump point measure of `x` if `x` is right-continuous with left limits.
For every `x`, `J x` is a point measure, finite on bounded sets, with no mass at time `0` and at
most one point at each time. -/
theorem exists_measurable_jumpFunctional (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] :
    ∃ J : (ℝ≥0 → E) → Measure (ℝ≥0 × JumpVector E), Measurable J ∧ (∀ x y, (∀ q : ℚ≥0, x q = y q) → J x = J y) ∧
      (∀ x, IsCadlag x → J x = jumpPointMeasure x) ∧
      ∀ x, (J x).IsPointMeasure ∧ (J x).IsBoundedlyFinite ∧ J x ({0} ×ˢ Set.univ) = 0 ∧ ∀ s, J x ({s} ×ˢ Set.univ) ≤ 1 := by
  obtain ⟨J, h1, h2, h3, h4⟩ := exists_measurable_jumpFunctional_of_dense (E := E) (Set.countable_range _) denseRange_nnratCast
  exact ⟨J, h1, fun x y h ↦ h2 x y (Set.forall_mem_range.2 h), h3, h4⟩

end Functional

/-! ### The jump point process -/

section Process

variable {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Check of `jumpMeasure`: for a process with almost surely right-continuous paths with left
limits, the jump point process is, up to a null set, a measurable marked point process on
`(0, ∞) × (E \ {0})`. -/
theorem exists_isMarkedPointProcess_ae_eq_jumpMeasure [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] {X : ℝ≥0 → Ω → E} (hX : ∀ t, AEMeasurable (X t) P) (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) :
    ∃ η : Ω → Measure (ℝ≥0 × JumpVector E), IsMarkedPointProcess η P ∧ (∀ ω, η ω ({0} ×ˢ Set.univ) = 0) ∧
      ∀ᵐ ω ∂P, η ω = jumpMeasure X ω := by
  obtain ⟨J, hJm, hJq, hJc, hJ⟩ := exists_measurable_jumpFunctional E
  refine ⟨fun ω ↦ J fun t ↦ (hX t).mk (X t) ω, ?_, fun ω ↦ (hJ _).2.2.1, ?_⟩
  · exact
      { measurable := hJm.comp (measurable_pi_iff.2 fun t ↦ (hX t).measurable_mk)
        ae_isBoundedlyFinite := ae_of_all _ fun ω ↦ (hJ _).2.1
        ae_isPointMeasure := ae_of_all _ fun ω ↦ (hJ _).1
        ae_le_one := ae_of_all _ fun ω ↦ (hJ _).2.2.2 }
  · filter_upwards [hcadlag, ae_all_iff.2 fun q : ℚ≥0 ↦ (hX q).ae_eq_mk] with ω hω hq
    rw [jumpMeasure, ← hJc _ hω]
    exact hJq _ _ fun q ↦ (hq q).symm

end Process

/-! ### From dyadic cells to measurable sets of times -/

section Cells

/-- The index `k` of the dyadic interval `(k 2⁻ⁿ, (k + 1) 2⁻ⁿ]` that contains a time `t > 0`; it is
`0` at time `0`. -/
private noncomputable def cellIndex (n : ℕ) (t : ℝ≥0) : ℕ := ⌈t * 2 ^ n⌉₊ - 1

private lemma measurable_cellIndex (n : ℕ) : Measurable (cellIndex n) :=
  (Measurable.of_discrete (f := fun k : ℕ ↦ k - 1)).comp (Nat.measurable_ceil.comp (measurable_id.mul_const _))

private lemma cellIndex_bounds (n : ℕ) (t : ℝ≥0) : (cellIndex n t : ℝ) ≤ t * 2 ^ n ∧ (t : ℝ) * 2 ^ n ≤ cellIndex n t + 1 := by
  have h1 : (t * 2 ^ n : ℝ≥0) ≤ ⌈t * 2 ^ n⌉₊ := Nat.le_ceil _
  have h2 : (⌈t * 2 ^ n⌉₊ : ℝ≥0) < t * 2 ^ n + 1 := Nat.ceil_lt_add_one bot_le
  have h1' : (t : ℝ) * 2 ^ n ≤ (⌈t * 2 ^ n⌉₊ : ℝ) := by exact_mod_cast h1
  have h2' : (⌈t * 2 ^ n⌉₊ : ℝ) < t * 2 ^ n + 1 := by exact_mod_cast h2
  unfold cellIndex
  rcases Nat.eq_zero_or_pos ⌈t * 2 ^ n⌉₊ with h | h
  · rw [h] at h1' ⊢
    have h3 : (0 : ℝ) ≤ t * 2 ^ n := by positivity
    simp only [Nat.zero_sub, Nat.cast_zero] at h1' ⊢
    exact ⟨h3, by linarith⟩
  · rw [Nat.cast_pred h]
    exact ⟨by linarith, by linarith⟩

private lemma dist_le_of_cellIndex_eq {n : ℕ} {s t : ℝ≥0} (h : cellIndex n s = cellIndex n t) : dist s t ≤ (1 / 2) ^ n := by
  have hs := cellIndex_bounds n s
  have ht := cellIndex_bounds n t
  rw [h] at hs
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : (s : ℝ) - t ≤ 1 / 2 ^ n := (le_div_iff₀ hpos).2 (by linarith [hs.2, ht.1])
  have h2 : (t : ℝ) - s ≤ 1 / 2 ^ n := (le_div_iff₀ hpos).2 (by linarith [ht.2, hs.1])
  rw [NNReal.dist_eq, one_div_pow, abs_le]
  constructor <;> linarith

private lemma cellIndex_eq_iff {n k : ℕ} {t : ℝ≥0} (ht : 0 < t) :
    cellIndex n t = k ↔ t ∈ Set.Ioc ((k : ℝ≥0) / 2 ^ n) (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) := by
  have hpos : (0 : ℝ≥0) < 2 ^ n := by positivity
  have hc : 0 < ⌈t * 2 ^ n⌉₊ := Nat.ceil_pos.2 (by positivity)
  rw [Set.mem_Ioc, div_lt_iff₀ hpos, le_div_iff₀ hpos]
  have h1 : cellIndex n t = k ↔ ⌈t * 2 ^ n⌉₊ = k + 1 := by unfold cellIndex; omega
  rw [h1, Nat.ceil_eq_iff (Nat.succ_ne_zero k)]
  simp

variable {Ω T ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace T]
  {η : Ω → Measure (ℝ≥0 × T)}

private lemma measurable_restrict_times (hη : Measurable η) {A : Set ℝ≥0} (hA : MeasurableSet A) :
    Measurable fun ω ↦ (η ω).restrict (A ×ˢ Set.univ) :=
  (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (hA.prod MeasurableSet.univ)).comp hη

/-- Independence on the unions of disjoint sets of dyadic cells. -/
private lemma iIndepFun_restrict_cells (hη : Measurable η) {n : ℕ}
    (h : iIndepFun (fun (k : ℕ) ω ↦ (η ω).restrict ((cellIndex n ⁻¹' {k}) ×ˢ Set.univ)) P) {S : ι → Set ℕ}
    (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    iIndepFun (fun i ω ↦ (η ω).restrict ((cellIndex n ⁻¹' S i) ×ˢ Set.univ)) P := by
  have hcell : ∀ A : Set ℕ, MeasurableSet (cellIndex n ⁻¹' A) := fun A ↦ measurable_cellIndex n A.to_countable.measurableSet
  rw [iIndepFun_iff_iIndep] at h ⊢
  have h1 := iIndep.biSup_of_pairwiseDisjoint h
    (fun k ↦ (measurable_restrict_times hη (hcell {k})).comap_le) S hS
  refine iIndep_of_iIndep_of_le h1 fun i ↦ ?_
  rw [← measurable_iff_comap_le]
  refine @Measure.measurable_of_measurable_coe _ _ _ (_) _ fun C hC ↦ ?_
  have h2 : (fun ω ↦ (η ω).restrict ((cellIndex n ⁻¹' S i) ×ˢ Set.univ) C) =
      fun ω ↦ ∑' k : S i, (η ω).restrict ((cellIndex n ⁻¹' {(k : ℕ)}) ×ˢ Set.univ) C := by
    funext ω
    simp only [Measure.restrict_apply hC]
    rw [← measure_iUnion]
    · congr 1
      ext p
      simp
    · intro k l hkl
      refine Set.disjoint_left.2 fun p hp hq ↦ hkl (Subtype.ext ?_)
      exact (show cellIndex n p.1 = k from hp.2.1).symm.trans (show cellIndex n p.1 = l from hq.2.1)
    · exact fun k ↦ hC.inter ((hcell _).prod MeasurableSet.univ)
  rw [h2]
  refine @Measurable.tsum _ _ _ (_) _ _ _ _ _ _ _ _ _ _ _ _ fun k ↦ (Measure.measurable_coe hC).comp ?_
  rw [measurable_iff_comap_le]
  exact le_iSup₂_of_le (f := fun (k : ℕ) (_ : k ∈ S i) ↦ MeasurableSpace.comap
    (fun ω ↦ (η ω).restrict ((cellIndex n ⁻¹' {k}) ×ˢ Set.univ)) inferInstance) (k : ℕ) k.2 le_rfl

/-- Independence on disjoint compact sets of times. -/
private lemma iIndepFun_restrict_isCompact [Finite ι] (hη : Measurable η)
    (h : ∀ n, iIndepFun (fun (k : ℕ) ω ↦ (η ω).restrict ((cellIndex n ⁻¹' {k}) ×ˢ Set.univ)) P) {K : ι → Set ℝ≥0}
    (hK : ∀ i, IsCompact (K i)) (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) :
    iIndepFun (fun i ω ↦ (η ω).restrict (K i ×ˢ Set.univ)) P := by
  have h1 : ∀ᶠ n in atTop, ∀ i j, i ≠ j → Disjoint (cellIndex n '' K i) (cellIndex n '' K j) := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun n h ↦ absurd hij h
    obtain ⟨r, hr, hrK⟩ := Metric.exists_pos_forall_lt_edist (hK i) (hK j).isClosed (hd i j hij)
    have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    filter_upwards [hlim.eventually (eventually_lt_nhds (show (0 : ℝ) < r from hr))] with n hn _
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    have h2 := hrK s hs t ht
    have h3 := dist_le_of_cellIndex_eq hst.symm
    rw [edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nndist] at h2
    linarith
  obtain ⟨n, hn⟩ := h1.exists
  have h2 := (iIndepFun_restrict_cells hη (h n) hn).comp (fun i (ρ : Measure (ℝ≥0 × T)) ↦ ρ.restrict (K i ×ˢ Set.univ))
    fun i ↦ Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure ((hK i).measurableSet.prod MeasurableSet.univ)
  convert h2 using 3 with i ω
  exact (Measure.restrict_restrict_of_subset (Set.prod_mono_left (Set.subset_preimage_image _ _))).symm

/-- Independence on disjoint increasing unions of compact sets of times. -/
private lemma iIndepFun_restrict_iUnion [Finite ι] (hη : Measurable η)
    (h : ∀ n, iIndepFun (fun (k : ℕ) ω ↦ (η ω).restrict ((cellIndex n ⁻¹' {k}) ×ˢ Set.univ)) P) {K : ι → ℕ → Set ℝ≥0}
    (hK : ∀ i k, IsCompact (K i k)) (hm : ∀ i, Monotone (K i)) (hd : ∀ i j, i ≠ j → ∀ k, Disjoint (K i k) (K j k)) :
    iIndepFun (fun i ω ↦ (η ω).restrict ((⋃ k, K i k) ×ˢ Set.univ)) P := by
  have hKm : ∀ i k, MeasurableSet (K i k) := fun i k ↦ (hK i k).measurableSet
  let G : ι → ℕ → MeasurableSpace Ω := fun i k ↦
    MeasurableSpace.comap (fun ω ↦ (η ω).restrict (K i k ×ˢ Set.univ)) inferInstance
  have hG : ∀ i k, Measurable[G i k] fun ω ↦ (η ω).restrict (K i k ×ˢ Set.univ) := fun i k ↦ comap_measurable _
  have hGmono : ∀ i, Monotone (G i) := by
    intro i a b hab
    have h1 : (fun ω ↦ (η ω).restrict (K i a ×ˢ Set.univ)) =
        (fun ρ : Measure (ℝ≥0 × T) ↦ ρ.restrict (K i a ×ˢ Set.univ)) ∘ fun ω ↦ (η ω).restrict (K i b ×ˢ Set.univ) := by
      funext ω
      exact (Measure.restrict_restrict_of_subset (Set.prod_mono_left (hm i hab))).symm
    have h2 : Measurable[G i b] fun ω ↦ (η ω).restrict (K i a ×ˢ Set.univ) := by
      rw [h1]
      exact (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure ((hKm i a).prod MeasurableSet.univ)).comp (hG i b)
    exact h2.comap_le
  have h1 : iIndep (fun i ↦ ⨆ k, G i k) P := by
    refine iIndep_iSup_of_monotone hGmono (fun i k ↦ (measurable_restrict_times hη (hKm i k)).comap_le) fun k ↦ ?_
    have h2 := iIndepFun_restrict_isCompact hη h (fun i ↦ hK i k) fun i j hij ↦ hd i j hij k
    rwa [iIndepFun_iff_iIndep] at h2
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le h1 fun i ↦ ?_
  rw [← measurable_iff_comap_le]
  refine @Measure.measurable_of_measurable_coe _ _ _ (_) _ fun C hC ↦ ?_
  have h2 : (fun ω ↦ (η ω).restrict ((⋃ k, K i k) ×ˢ Set.univ) C) =
      fun ω ↦ ⨆ k, (η ω).restrict (K i k ×ˢ Set.univ) C := by
    funext ω
    simp only [Measure.restrict_apply hC]
    rw [← Monotone.measure_iUnion]
    · rw [Set.iUnion_prod_const, Set.inter_iUnion]
    · exact fun a b hab ↦ Set.inter_subset_inter_right _ (Set.prod_mono_left (hm i hab))
  rw [h2]
  refine Measurable.iSup fun k ↦ (Measure.measurable_coe hC).comp ?_
  exact (hG i k).mono (le_iSup (G i) k) le_rfl

variable [Bornology T] [LocalizedSpace T]

/-- If the restrictions of a random measure to the dyadic cells of each level are independent, then
so are its restrictions to disjoint measurable sets of times. -/
private lemma iIndepFun_restrict_of_cells [Finite ι] (hη : Measurable η) (hbf : ∀ ω, (η ω).IsBoundedlyFinite)
    (h : ∀ n, iIndepFun (fun (k : ℕ) ω ↦ (η ω).restrict ((cellIndex n ⁻¹' {k}) ×ˢ Set.univ)) P) {B : ι → Set ℝ≥0}
    (hB : ∀ i, MeasurableSet (B i)) (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    iIndepFun (fun i ω ↦ (η ω).restrict (B i ×ˢ Set.univ)) P := by
  let κ : Kernel Ω (ℝ≥0 × T) := ⟨η, hη⟩
  have : IsSFiniteKernel κ := Kernel.isSFiniteKernel_of_isBoundedlyFinite κ hbf
  have : SFinite (P.bind η) := inferInstanceAs (SFinite (P.bind κ))
  let μ : Measure ℝ≥0 := ((P.bind η).map Prod.fst).toFinite
  have hμ : ∀ N : Set ℝ≥0, MeasurableSet N → μ N = 0 → ∀ᵐ ω ∂P, η ω (N ×ˢ Set.univ) = 0 := by
    intro N hN h0
    have h1 := absolutelyContinuous_toFinite ((P.bind η).map Prod.fst) h0
    have h2 : Measurable fun ω ↦ η ω (N ×ˢ Set.univ) := (Measure.measurable_coe (hN.prod MeasurableSet.univ)).comp hη
    rw [Measure.map_apply measurable_fst hN, ← Set.prod_univ,
      Measure.bind_apply (hN.prod MeasurableSet.univ) hη.aemeasurable, lintegral_eq_zero_iff h2] at h1
    exact h1
  have hc : ∀ i (k : ℕ), ∃ K, K ⊆ B i ∧ IsCompact K ∧ μ (B i \ K) < ((k : ℝ≥0∞) + 1)⁻¹ := fun i k ↦
    (hB i).exists_isCompact_sdiff_lt (measure_ne_top _ _) (by simp)
  choose K hKB hK hKμ using hc
  let K' : ι → ℕ → Set ℝ≥0 := fun i ↦ Set.accumulate (K i)
  have hK'B : ∀ i k, K' i k ⊆ B i := fun i k ↦ Set.iUnion₂_subset fun l _ ↦ hKB i l
  have hU : ∀ i, ⋃ k, K' i k = ⋃ k, K i k := fun i ↦ Set.iUnion_accumulate
  have h1 := iIndepFun_restrict_iUnion hη h (K := K')
    (fun i k ↦ (Set.finite_le_nat k).isCompact_biUnion fun l _ ↦ hK i l) (fun i ↦ Set.monotone_accumulate)
    fun i j hij k ↦ (hd i j hij).mono (hK'B i k) (hK'B j k)
  refine (iIndepFun_congr fun i ↦ ?_).1 h1
  have hUm : MeasurableSet (⋃ k, K i k) := MeasurableSet.iUnion fun k ↦ (hK i k).measurableSet
  have h0 : μ (B i \ ⋃ k, K i k) = 0 := by
    refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)) fun k ↦ ?_) bot_le
    refine (measure_mono (Set.sdiff_subset_sdiff_right (Set.subset_iUnion _ k))).trans ((hKμ i k).le.trans ?_)
    simp
  filter_upwards [hμ _ ((hB i).diff hUm) h0] with ω hω
  rw [hU i]
  refine Measure.restrict_congr_set ?_
  have hsub : (⋃ k, K i k) ×ˢ (Set.univ : Set T) ⊆ B i ×ˢ Set.univ := Set.prod_mono_left (Set.iUnion_subset fun k ↦ hKB i k)
  refine EventuallyLE.antisymm (Eventually.of_forall hsub) (ae_le_set.2 ?_)
  refine measure_mono_null ?_ hω
  rintro p ⟨hp1, hp2⟩
  exact ⟨⟨hp1.1, fun hp ↦ hp2 ⟨hp, trivial⟩⟩, trivial⟩

end Cells

/-! ### Independence of the jumps of a process with independent increments -/

section Increments

variable {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- The dyadic time `j 2⁻ⁿ`. -/
private noncomputable def dyadic (n j : ℕ) : ℝ≥0 := (j : ℝ≥0) / 2 ^ n

private lemma monotone_dyadic (n : ℕ) : Monotone (dyadic n) := fun a b hab ↦ by
  unfold dyadic
  gcongr

private lemma dyadic_add (n M j : ℕ) : dyadic (n + M) (j * 2 ^ M) = dyadic n j := by
  unfold dyadic
  rw [pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

private lemma dyadic_succ (n j : ℕ) : dyadic (n + 1) (2 * j) = dyadic n j := by
  rw [mul_comm]
  simpa using dyadic_add n 1 j

/-- The set of the dyadic times. -/
private def dyadicTimes : Set ℝ≥0 := Set.range fun p : ℕ × ℕ ↦ dyadic p.1 p.2

private lemma dense_dyadicTimes : Dense dyadicTimes := by
  refine dense_of_exists_between fun a b hab ↦ ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < b - a from sub_pos.2 (by exact_mod_cast hab))
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hpos : (0 : ℝ≥0) < 2 ^ n := by positivity
  have h1 : a * 2 ^ n < (⌊a * 2 ^ n⌋₊ + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one (a * 2 ^ n)
  have h2 : (⌊a * 2 ^ n⌋₊ : ℝ≥0) ≤ a * 2 ^ n := Nat.floor_le bot_le
  refine ⟨_, ⟨(n, ⌊a * 2 ^ n⌋₊ + 1), rfl⟩, (lt_div_iff₀ hpos).2 h1, (div_lt_iff₀ hpos).2 ?_⟩
  have h2' : (⌊a * 2 ^ n⌋₊ : ℝ) ≤ a * 2 ^ n := by exact_mod_cast h2
  have h3 : (1 : ℝ) < (b - a) * 2 ^ n := by
    rw [one_div_pow] at hn
    exact (div_lt_iff₀ (by positivity)).1 hn
  have h4 : ((⌊a * 2 ^ n⌋₊ + 1 : ℕ) : ℝ) < b * 2 ^ n := by
    push_cast
    linarith
  exact_mod_cast h4

private lemma countable_dyadicTimes : dyadicTimes.Countable := Set.countable_range _

variable {X : ℝ≥0 → Ω → E}

/-- The σ-field generated by the increments of the process between times of level `n + M` in the
`k`-th cell of level `n`. -/
@[instance_reducible]
private noncomputable def cellField (X : ℝ≥0 → Ω → E) (n k M : ℕ) : MeasurableSpace Ω :=
  ⨆ j ∈ {j : ℕ | j / 2 ^ M = k}, MeasurableSpace.comap
    (fun ω ↦ X (dyadic (n + M) (j + 1)) ω - X (dyadic (n + M) j) ω) inferInstance

omit [IsProbabilityMeasure P] [BorelSpace E] [SecondCountableTopology E] in
private lemma measurable_increment (X : ℝ≥0 → Ω → E) {n k M j : ℕ} (hj : j / 2 ^ M = k) :
    Measurable[cellField X n k M] fun ω ↦ X (dyadic (n + M) (j + 1)) ω - X (dyadic (n + M) j) ω := by
  rw [measurable_iff_comap_le]
  exact le_iSup₂_of_le (f := fun (j : ℕ) (_ : j ∈ {j : ℕ | j / 2 ^ M = k}) ↦ MeasurableSpace.comap
    (fun ω ↦ X (dyadic (n + M) (j + 1)) ω - X (dyadic (n + M) j) ω) inferInstance) j hj le_rfl

private lemma monotone_cellField (X : ℝ≥0 → Ω → E) (n k : ℕ) : Monotone (cellField X n k) := by
  refine monotone_nat_of_le_succ fun M ↦ iSup₂_le fun j hj ↦ ?_
  have hj : j / 2 ^ M = k := hj
  rw [← measurable_iff_comap_le]
  have h1 : (2 * j) / 2 ^ (M + 1) = k := by rw [pow_succ', Nat.mul_div_mul_left _ _ two_pos, hj]
  have h2 : (2 * j + 1) / 2 ^ (M + 1) = k := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul, show (2 * j + 1) / 2 = j by omega, hj]
  have h3 := Measurable.fun_add (measurable_increment X (n := n) h2) (measurable_increment X (n := n) h1)
  have e1 : dyadic (n + (M + 1)) (2 * j) = dyadic (n + M) j := dyadic_succ (n + M) j
  have e2 : dyadic (n + (M + 1)) (2 * j + 1 + 1) = dyadic (n + M) (j + 1) := dyadic_succ (n + M) (j + 1)
  rw [e1, e2] at h3
  convert h3 using 2 with ω
  abel

private lemma iIndep_iSup_cellField (hX : ∀ t, Measurable (X t)) (hind : HasIndepIncrements X P) (n : ℕ) :
    iIndep (fun k ↦ ⨆ M, cellField X n k M) P := by
  have hle : ∀ N j, MeasurableSpace.comap (fun ω ↦ X (dyadic N (j + 1)) ω - X (dyadic N j) ω) inferInstance ≤ m :=
    fun N j ↦ ((hX _).sub (hX _)).comap_le
  refine iIndep_iSup_of_monotone (monotone_cellField X n) (fun k M ↦ iSup₂_le fun j _ ↦ hle _ j) fun M ↦ ?_
  have h := hind.nat (monotone_dyadic (n + M))
  rw [iIndepFun_iff_iIndep] at h
  exact iIndep.biSup_of_pairwiseDisjoint h (hle (n + M)) (fun k ↦ {j : ℕ | j / 2 ^ M = k})
    fun k l hkl ↦ Set.disjoint_left.2 fun j hj hj' ↦ hkl ((show j / 2 ^ M = k from hj).symm.trans hj')

/-- The path on a dyadic cell, at a dyadic time, is a function of the increments in this cell. -/
private lemma measurable_clamp (X : ℝ≥0 → Ω → E) (n k : ℕ) {u : ℝ≥0} (hu : u ∈ dyadicTimes) :
    Measurable[⨆ M, cellField X n k M]
      fun ω ↦ X (min (max u (dyadic n k)) (dyadic n (k + 1))) ω - X (dyadic n k) ω := by
  obtain ⟨⟨M, i⟩, rfl⟩ := hu
  have h1 : ∀ i, k * 2 ^ M ≤ i → i ≤ (k + 1) * 2 ^ M →
      Measurable[cellField X n k M] fun ω ↦ X (dyadic (n + M) i) ω - X (dyadic (n + M) (k * 2 ^ M)) ω := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro _
      simp only [sub_self]
      exact measurable_const
    | succ i hi ih =>
      intro hi'
      have hik : i / 2 ^ M = k := Nat.div_eq_of_lt_le hi (by omega)
      have h2 := Measurable.fun_add (measurable_increment X (n := n) hik) (ih (by omega))
      convert h2 using 2 with ω
      abel
  have hpow : 0 < 2 ^ M := by positivity
  have hk : k * 2 ^ M ≤ (k + 1) * 2 ^ M := Nat.mul_le_mul_right _ (Nat.le_succ k)
  have h2 := h1 (min (max (i * 2 ^ n) (k * 2 ^ M)) ((k + 1) * 2 ^ M)) (le_min (le_max_right _ _) hk) (min_le_right _ _)
  have h3 : dyadic (n + M) (i * 2 ^ n) = dyadic M i := by rw [add_comm, dyadic_add]
  rw [(monotone_dyadic (n + M)).map_min, (monotone_dyadic (n + M)).map_max, h3, dyadic_add, dyadic_add] at h2
  exact h2.mono (le_iSup (cellField X n k) M) le_rfl

/-- Functions of the path that depend only on the values at dyadic times, applied to the path on the
cells, are independent. -/
private lemma iIndepFun_clamp {γ : Type*} [MeasurableSpace γ] {J : (ℝ≥0 → E) → γ} (hJm : Measurable J)
    (hJq : ∀ x y, (∀ q ∈ dyadicTimes, x q = y q) → J x = J y) (hX : ∀ t, Measurable (X t)) (hind : HasIndepIncrements X P)
    (n : ℕ) : iIndepFun (fun k ω ↦
      J fun u ↦ X (min (max u (dyadic n k)) (dyadic n (k + 1))) ω - X (dyadic n k) ω) P := by
  classical
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le (iIndep_iSup_cellField hX hind n) fun k ↦ ?_
  rw [← measurable_iff_comap_le]
  let V : Ω → ℝ≥0 → E := fun ω u ↦
    if u ∈ dyadicTimes then X (min (max u (dyadic n k)) (dyadic n (k + 1))) ω - X (dyadic n k) ω else 0
  have hV : Measurable[⨆ M, cellField X n k M] V := by
    refine @Measurable.of_eval _ _ _ (_) _ _ fun u ↦ ?_
    by_cases hu : u ∈ dyadicTimes
    · simp only [V, hu, ite_true]
      exact measurable_clamp X n k hu
    · simp only [V, hu, ite_false]
      exact measurable_const
  have h1 : (fun ω ↦ J fun u ↦ X (min (max u (dyadic n k)) (dyadic n (k + 1))) ω - X (dyadic n k) ω) = J ∘ V := by
    funext ω
    exact hJq _ _ fun q hq ↦ by simp only [V, hq, ite_true]
  rw [h1]
  exact hJm.comp hV

private lemma clamp_mem_dyadicTimes {u : ℝ≥0} (hu : u ∈ dyadicTimes) (n k : ℕ) :
    min (max u (dyadic n k)) (dyadic n (k + 1)) ∈ dyadicTimes := by
  have hmem : ∀ N j, dyadic N j ∈ dyadicTimes := fun N j ↦ ⟨(N, j), rfl⟩
  rcases min_choice (max u (dyadic n k)) (dyadic n (k + 1)) with h | h <;> rw [h]
  · rcases max_choice u (dyadic n k) with h | h <;> rw [h]
    · exact hu
    · exact hmem _ _
  · exact hmem _ _

variable [CompleteSpace E]

omit [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
private lemma restrict_cellIndex_eq {ρ : Measure (ℝ≥0 × JumpVector E)} (h0 : ρ ({0} ×ˢ Set.univ) = 0) (n k : ℕ) :
    ρ.restrict ((cellIndex n ⁻¹' {k}) ×ˢ Set.univ) = ρ.restrict (Set.Ioc (dyadic n k) (dyadic n (k + 1)) ×ˢ Set.univ) := by
  refine Measure.restrict_congr_set ?_
  have h1 : ∀ᵐ p ∂ρ, p ∉ ({0} ×ˢ Set.univ : Set (ℝ≥0 × JumpVector E)) := measure_eq_zero_iff_ae_notMem.1 h0
  filter_upwards [h1] with p hp
  have hp0 : 0 < p.1 := pos_iff_ne_zero.2 fun h ↦ hp ⟨h, trivial⟩
  have h2 : cellIndex n p.1 = k ↔ p.1 ∈ Set.Ioc (dyadic n k) (dyadic n (k + 1)) := by
    unfold dyadic
    exact cellIndex_eq_iff hp0
  exact propext ⟨fun h ↦ ⟨h2.1 h.1, trivial⟩, fun h ↦ ⟨h2.2 h.1, trivial⟩⟩

/-- The jumps of a process with independent increments in the dyadic cells are independent. -/
private lemma iIndepFun_jump_cells {Y : ℝ≥0 → Ω → E} (hY : ∀ t, Measurable (Y t)) (hYind : HasIndepIncrements Y P)
    (hYX : ∀ᵐ ω ∂P, ∀ q ∈ dyadicTimes, Y q ω = X q ω) (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    {ζ : Ω → Measure (ℝ≥0 × JumpVector E)} (hζX : ∀ᵐ ω ∂P, ζ ω = jumpMeasure X ω) (n : ℕ) :
    iIndepFun (fun (k : ℕ) ω ↦ (ζ ω).restrict ((cellIndex n ⁻¹' {k}) ×ˢ Set.univ)) P := by
  obtain ⟨J, hJm, hJq, hJc, -⟩ := exists_measurable_jumpFunctional_of_dense (E := E) countable_dyadicTimes dense_dyadicTimes
  have h := iIndepFun_clamp hJm hJq hY hYind n
  refine (iIndepFun_congr fun k ↦ ?_).1 h
  filter_upwards [hcadlag, hYX, hζX] with ω hω hq hζω
  have h1 := hJc _ (isCadlag_clamp_sub hω (dyadic n k) (dyadic n (k + 1)))
  have h2 := jumpPointMeasure_restrict_Ioc hω (dyadic n k) (dyadic n (k + 1))
  have h3 := restrict_cellIndex_eq (jumpPointMeasure_zero_prod hω) n k
  have h4 : ∀ q ∈ dyadicTimes, Y (min (max q (dyadic n k)) (dyadic n (k + 1))) ω - Y (dyadic n k) ω =
      X (min (max q (dyadic n k)) (dyadic n (k + 1))) ω - X (dyadic n k) ω := by
    intro q hq'
    rw [hq _ (clamp_mem_dyadicTimes hq' n k), hq (dyadic n k) (Set.mem_range_self (n, k))]
  rw [hζω]
  exact (hJq _ _ h4).trans (h1.trans (h2.symm.trans h3.symm))

/-- Step for [kallenberg2021], Theorem 16.3: if a process has independent increments and almost
surely right-continuous paths with left limits, then its jump point process is an extended Poisson
process. -/
theorem isExtendedPoissonProcess_jumpMeasure (hX : ∀ t, AEMeasurable (X t) P) (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hind : HasIndepIncrements X P) {η : Ω → Measure (ℝ≥0 × JumpVector E)} (hη : IsMarkedPointProcess η P)
    (hηX : ∀ᵐ ω ∂P, η ω = jumpMeasure X ω) : IsExtendedPoissonProcess η P := by
  rw [← Kallenberg.hasIndepMarkedMasses_iff_isExtendedPoissonProcess hη]
  obtain ⟨J, hJm, hJq, hJc, hJ⟩ := exists_measurable_jumpFunctional E
  let ζ : Ω → Measure (ℝ≥0 × JumpVector E) := fun ω ↦ J fun t ↦ (hX t).mk (X t) ω
  have hζ : Measurable ζ := hJm.comp (measurable_pi_iff.2 fun t ↦ (hX t).measurable_mk)
  have hζX : ∀ᵐ ω ∂P, ζ ω = jumpMeasure X ω := by
    filter_upwards [hcadlag, ae_all_iff.2 fun q : ℚ≥0 ↦ (hX q).ae_eq_mk] with ω hω hq
    rw [jumpMeasure, ← hJc _ hω]
    exact hJq _ _ fun q ↦ (hq q).symm
  intro n B hB _ hd
  have hcells := iIndepFun_jump_cells (fun t ↦ (hX t).measurable_mk) (hasIndepIncrements_of_isVersion hind fun t ↦ (hX t).ae_eq_mk)
    ((ae_ball_iff countable_dyadicTimes).2 fun q _ ↦ (hX q).ae_eq_mk.symm) hcadlag hζX
  have h1 := iIndepFun_restrict_of_cells hζ (fun ω ↦ (hJ _).2.1) hcells hB fun i j hij ↦ hd hij
  have h2 := h1.comp (fun _ (ρ : Measure (ℝ≥0 × JumpVector E)) ↦ ρ.snd) fun _ ↦ Measure.measurable_map _ measurable_snd
  refine (iIndepFun_congr fun i ↦ ?_).1 h2
  filter_upwards [hζX, hηX] with ω h3 h4
  simp only [Function.comp, Measure.marksOver, h3, h4]

/-- Step for [kallenberg2021], Theorem 16.3: a process with independent increments and almost surely
right-continuous paths with left limits has a jump point process that is, up to a null set, an
extended Poisson process, with no mass at time `0`. -/
theorem exists_isExtendedPoissonProcess_ae_eq_jumpMeasure (hX : ∀ t, AEMeasurable (X t) P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) (hind : HasIndepIncrements X P) :
    ∃ η : Ω → Measure (ℝ≥0 × JumpVector E), IsExtendedPoissonProcess η P ∧ (∀ ω, η ω ({0} ×ˢ Set.univ) = 0) ∧
      ∀ᵐ ω ∂P, η ω = jumpMeasure X ω := by
  obtain ⟨η, h1, h2, h3⟩ := exists_isMarkedPointProcess_ae_eq_jumpMeasure hX hcadlag
  exact ⟨η, isExtendedPoissonProcess_jumpMeasure hX hcadlag hind h1 h3, h2, h3⟩

end Increments

end Kallenberg.Internal.LevyProcesses
