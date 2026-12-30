/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions

/-! # Sets of small and large jumps

Measurability and boundedness of the sets of jumps used in the compensated sums, and the pull-back
of measures to the space `JumpVector E` of nonzero vectors. Integrals for the jump point measure of
a path. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-- The inclusion of the nonzero vectors is injective. -/
lemma jumpVector_val_injective {E : Type*} [Zero E] :
    Function.Injective (JumpVector.val : JumpVector E → E) :=
  fun _ _ h => Subtype.ext h

/-- The inclusion of the nonzero vectors is a measurable embedding. -/
lemma measurableEmbedding_jumpVector_val {E : Type*} [Zero E] [MeasurableSpace E] [MeasurableSingletonClass E] :
    MeasurableEmbedding (JumpVector.val : JumpVector E → E) :=
  MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E)).compl

/-- The value map of `JumpVector` sends measurable sets to measurable sets. -/
lemma measurableSet_image_jumpVector_val {E : Type*} [Zero E] [MeasurableSpace E]
    [MeasurableSingletonClass E] {s : Set (JumpVector E)} (hs : MeasurableSet s) :
    MeasurableSet ((JumpVector.val : JumpVector E → E) '' s) :=
  measurableEmbedding_jumpVector_val.measurableSet_image.2 hs

/-- The pullback of an s-finite measure along `JumpVector.val` is s-finite. -/
lemma sfinite_comap_jumpVector_val {E : Type*} [Zero E] [MeasurableSpace E]
    [MeasurableSingletonClass E] {ν : Measure E} [SFinite ν] :
    SFinite (ν.comap (JumpVector.val : JumpVector E → E)) := by
  obtain ⟨m, _hm_fin, hm_sum⟩ := SFinite.out' (μ := ν)
  have hval_img : ∀ s : Set (JumpVector E), MeasurableSet s →
      MeasurableSet ((JumpVector.val : JumpVector E → E) '' s) :=
    fun _ hs => measurableSet_image_jumpVector_val hs
  have hcomap_sum : Measure.comap (JumpVector.val : JumpVector E → E) (Measure.sum m)
      = Measure.sum (fun n => Measure.comap (JumpVector.val : JumpVector E → E) (m n)) := by
    ext s hs
    calc (Measure.comap (JumpVector.val : JumpVector E → E) (Measure.sum m)) s
        = (Measure.sum m) ((JumpVector.val : JumpVector E → E) '' s) :=
          Measure.comap_apply _ jumpVector_val_injective hval_img _ hs
      _ = ∑' n, m n ((JumpVector.val : JumpVector E → E) '' s) :=
          Measure.sum_apply _ (hval_img s hs)
      _ = ∑' n, (Measure.comap (JumpVector.val : JumpVector E → E) (m n)) s := by
          simp_rw [Measure.comap_apply _ jumpVector_val_injective hval_img _ hs]
      _ = (Measure.sum (fun n => Measure.comap (JumpVector.val : JumpVector E → E) (m n))) s :=
          (Measure.sum_apply _ hs).symm
  refine ⟨fun n => Measure.comap (JumpVector.val : JumpVector E → E) (m n), fun n => inferInstance, ?_⟩
  rw [hm_sum, hcomap_sum]

/-- The pullback of a σ-finite measure along `JumpVector.val` is σ-finite. -/
lemma sigmaFinite_comap_jumpVector_val {E : Type*} [Zero E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (ν : Measure E) [SigmaFinite ν] : SigmaFinite (ν.comap (JumpVector.val : JumpVector E → E)) := by
  refine SigmaFinite.of_map (f := JumpVector.val) _ JumpVector.measurable_val.aemeasurable ?_
  rw [measurableEmbedding_jumpVector_val.map_comap]
  infer_instance

/-- Integrating a function of the jump along `JumpVector.val` against the pull-back measure gives
the integral against the restriction to nonzero vectors. -/
lemma lintegral_comap_jumpVector_val {E : Type*} [Zero E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {ν : Measure E} {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : JumpVector E, f x.val ∂(ν.comap JumpVector.val) =
      ∫⁻ x in {x : E | x ≠ 0}, f x ∂ν := by
  have hs : MeasurableSet {x : E | x ≠ 0} :=
    (measurableSet_singleton (0 : E)).compl
  have hmap := map_comap_subtype_coe (s := {x : E | x ≠ 0}) hs ν
  change Measure.map JumpVector.val (Measure.comap JumpVector.val ν) = ν.restrict {x | x ≠ 0} at hmap
  let g : E → ℝ≥0∞ := {x | x ≠ 0}.indicator f
  have hg : Measurable g := hf.indicator hs
  calc ∫⁻ x : JumpVector E, f x.val ∂(ν.comap JumpVector.val)
      = ∫⁻ x : JumpVector E, g x.val ∂(ν.comap JumpVector.val) := by
        refine lintegral_congr fun x ↦ ?_
        simp [g, Set.indicator_of_mem (show x.val ∈ {x : E | x ≠ 0} from x.2)]
    _ = ∫⁻ y : E, g y ∂((ν.comap JumpVector.val).map JumpVector.val) :=
        (lintegral_map hg JumpVector.measurable_val).symm
    _ = ∫⁻ y : E, g y ∂(ν.restrict {x : E | x ≠ 0}) := by
        rw [hmap]
    _ = ∫⁻ y in {x : E | x ≠ 0}, f y ∂ν := by
        rw [← lintegral_indicator hs g, ← lintegral_indicator hs f]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ {x : E | x ≠ 0}
        · simp [g, hy]
        · simp [g, hy]

/-- The jump of a pair (time, jump) is a measurable function of the pair. -/
lemma measurable_jump_val {E : Type*} [Zero E] [MeasurableSpace E] :
    Measurable fun p : ℝ≥0 × JumpVector E ↦ p.2.val :=
  JumpVector.measurable_val.comp measurable_snd

/-- The set of large jumps up to time `t` is a product set. -/
lemma largeJumps_eq_prod (E : Type*) [NormedAddCommGroup E] (t : ℝ≥0) :
    largeJumps E t = Set.Ioc 0 t ×ˢ {x : JumpVector E | 1 < ‖x.val‖} := by
  ext p
  simp [largeJumps]

/-- The set of jumps above a level `r` is measurable. -/
lemma measurableSet_jumpsAbove (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (r : ℝ) : MeasurableSet (jumpsAbove E r) := by
  have hnorm : Measurable fun p : ℝ≥0 × JumpVector E ↦ ‖p.2.val‖ :=
    (measurable_jump_val (E := E)).norm
  exact measurableSet_lt measurable_const hnorm

/-- The set of large jumps up to time `t` is measurable. -/
lemma measurableSet_largeJumps (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (t : ℝ≥0) : MeasurableSet (largeJumps E t) :=
  (measurable_fst measurableSet_Ioc).inter (measurableSet_jumpsAbove E 1)

/-- The set of small jumps up to time `t` is measurable. -/
lemma measurableSet_smallJumps (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (t : ℝ≥0) : MeasurableSet (smallJumps E t) :=
  (measurable_fst measurableSet_Ioc).inter
    (measurableSet_le (measurable_jump_val (E := E)).norm measurable_const)

/-- The shell `{r < |x| ≤ 1}` of small jumps up to time `t`. -/
def jumpShell (E : Type*) [NormedAddCommGroup E] (r : ℝ) (t : ℝ≥0) :
    Set (ℝ≥0 × JumpVector E) :=
  {p | p.1 ∈ Set.Ioc 0 t ∧ r < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ 1}

/-- The set of jump sizes `{r < |x| ≤ 1}` is measurable. -/
lemma measurableSet_setOf_lt_norm_and_norm_le_one (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (r : ℝ) :
    MeasurableSet {x : JumpVector E | r < ‖x.val‖ ∧ ‖x.val‖ ≤ 1} := by
  have hnorm : Measurable fun x : JumpVector E ↦ ‖x.val‖ :=
    continuous_norm.measurable.comp JumpVector.measurable_val
  exact (measurableSet_lt measurable_const hnorm).inter (measurableSet_le hnorm measurable_const)

/-- The shell of small jumps up to time `t` is measurable. -/
lemma measurableSet_jumpShell (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (r : ℝ) (t : ℝ≥0) : MeasurableSet (jumpShell E r t) := by
  have hEq : jumpShell E r t = Set.Ioc 0 t ×ˢ {x : JumpVector E | r < ‖x.val‖ ∧ ‖x.val‖ ≤ 1} := by
    ext p; simp [jumpShell]
  rw [hEq]
  exact measurableSet_Ioc.prod (measurableSet_setOf_lt_norm_and_norm_le_one E r)

/-- The small jumps above `r` up to time `t` form the shell `jumpShell E r t`. -/
lemma jumpsAbove_inter_smallJumps (E : Type*) [NormedAddCommGroup E]
    (r : ℝ) (t : ℝ≥0) :
    jumpsAbove E r ∩ smallJumps E t = jumpShell E r t := by
  ext p
  simp only [jumpsAbove, smallJumps, jumpShell, Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto

/-- For `r ≤ 1`, the shell and the large jumps together are the jumps above `r` up to time `t`. -/
lemma jumpShell_union_largeJumps (E : Type*) [NormedAddCommGroup E]
    {r : ℝ} (hr1 : r ≤ 1) (t : ℝ≥0) :
    jumpShell E r t ∪ largeJumps E t =
      {p : ℝ≥0 × JumpVector E | p.1 ∈ Set.Ioc 0 t ∧ r < ‖p.2.val‖} := by
  ext p
  simp only [jumpShell, largeJumps, Set.mem_union, Set.mem_Ioc, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨hs, hrx, _⟩ | ⟨hs, hx1⟩)
    · exact ⟨hs, hrx⟩
    · exact ⟨hs, lt_of_le_of_lt hr1 hx1⟩
  · rintro ⟨hs, hrx⟩
    by_cases hx1 : ‖p.2.val‖ ≤ 1
    · exact Or.inl ⟨hs, hrx, hx1⟩
    · exact Or.inr ⟨hs, lt_of_not_ge hx1⟩

/-- For `r > 0`, the nonzero vectors of norm at least `r` form a bounded set. -/
lemma isBounded_setOf_le_norm {E : Type*} [NormedAddCommGroup E]
    {r : ℝ} (hr : 0 < r) :
    Bornology.IsBounded {x : JumpVector E | r ≤ ‖x.val‖} := by
  rw [Bornology.isBounded_induced]
  refine (Metric.isBounded_Icc (0 : ℝ≥0) (⟨r, hr.le⟩ : ℝ≥0)⁻¹).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨zero_le, ?_⟩
  have hnn : (⟨r, hr.le⟩ : ℝ≥0) ≤ ‖x.val‖₊ := by
    exact_mod_cast hx
  exact inv_anti₀ hr hnn

/-- For `r > 0`, the nonzero vectors of norm larger than `r` form a bounded set. -/
lemma isBounded_setOf_lt_norm {E : Type*} [NormedAddCommGroup E] {r : ℝ} (hr : 0 < r) :
    Bornology.IsBounded {x : JumpVector E | r < ‖x.val‖} :=
  (isBounded_setOf_le_norm hr).subset fun _ (hx : _ < _) ↦ hx.le

/-- The jumps above `r > 0` up to time `t` form a bounded set. -/
lemma isBounded_jumpsAbove_inter_Ioc {E : Type*} [NormedAddCommGroup E] {r : ℝ} (hr : 0 < r)
    (t : ℝ≥0) :
    Bornology.IsBounded (jumpsAbove E r ∩ {p : ℝ≥0 × JumpVector E | p.1 ∈ Set.Ioc 0 t}) := by
  have hsub : jumpsAbove E r ∩ {p : ℝ≥0 × JumpVector E | p.1 ∈ Set.Ioc 0 t} ⊆
      Set.Ioc 0 t ×ˢ {x : JumpVector E | r < ‖x.val‖} := by
    intro p hp
    exact ⟨hp.2, hp.1⟩
  exact ((Metric.isBounded_Ioc (0 : ℝ≥0) t).prod (isBounded_setOf_lt_norm hr)).subset hsub

/-- For `r > 0`, the shell `jumpShell E r t` is bounded. -/
lemma isBounded_jumpShell (E : Type*) [NormedAddCommGroup E] {r : ℝ} (hr : 0 < r)
    (t : ℝ≥0) : Bornology.IsBounded (jumpShell E r t) :=
  (isBounded_jumpsAbove_inter_Ioc hr t).subset fun _ hp ↦ ⟨hp.2.1, hp.1⟩

/-- The set of large jumps up to time `t` is bounded. -/
lemma isBounded_largeJumps (E : Type*) [NormedAddCommGroup E] (t : ℝ≥0) :
    Bornology.IsBounded (largeJumps E t) := by
  rw [largeJumps_eq_prod]
  exact (Metric.isBounded_Ioc (0 : ℝ≥0) t).prod (isBounded_setOf_lt_norm one_pos)

/-- For `r > 0`, the union of the shell `jumpShell E r t` and of the large jumps is bounded. -/
lemma isBounded_jumpShell_union_largeJumps (E : Type*) [NormedAddCommGroup E] {r : ℝ} (hr : 0 < r)
    (t : ℝ≥0) : Bornology.IsBounded (jumpShell E r t ∪ largeJumps E t) :=
  (isBounded_jumpShell E hr t).union (isBounded_largeJumps E t)

section

variable {d : ℕ}

/-- The approximating set of jumps is measurable. -/
lemma measurableSet_approximatingJumps {D : Set ℝ≥0} (hD : MeasurableSet D)
    (F : Finset ℝ≥0) (r : ℝ) :
    MeasurableSet (approximatingJumps (EuclideanSpace ℝ (Fin d)) D F r) := by
  have hFmeas : MeasurableSet (F : Set ℝ≥0) := F.finite_toSet.countable.measurableSet
  have hnorm : Measurable fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ ‖p.2.val‖ :=
    measurable_norm.comp (JumpVector.measurable_val.comp measurable_snd)
  have h1 : MeasurableSet {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) |
      p.1 ∈ D ∧ p.1 ∈ (F : Set ℝ≥0)} :=
    (hD.inter hFmeas).preimage measurable_fst
  have h2 : MeasurableSet {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) |
      p.1 ∈ Dᶜ ∧ r < ‖p.2.val‖} :=
    (hD.compl.preimage measurable_fst).inter (measurableSet_lt measurable_const hnorm)
  have hset : approximatingJumps (EuclideanSpace ℝ (Fin d)) D F r =
      {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) | p.1 ∈ D ∧ p.1 ∈ (F : Set ℝ≥0)} ∪
      {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) | p.1 ∈ Dᶜ ∧ r < ‖p.2.val‖} := by
    ext p
    simp [approximatingJumps]
  rw [hset]
  exact h1.union h2

/-- The radius `1 / (n + 1)` used at stage `n` of the approximation of a compensated sum. -/
noncomputable def approxRadius (n : ℕ) : ℝ := (1 : ℝ) / (n + 1)

/-- The radii `approxRadius n` are positive. -/
lemma approxRadius_pos (n : ℕ) : 0 < approxRadius n := by
  unfold approxRadius
  positivity

/-- The radii `approxRadius n` tend to zero. -/
lemma tendsto_approxRadius : Tendsto approxRadius atTop (𝓝 (0 : ℝ)) := by
  have h : approxRadius = fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) := by
    funext n
    simp [approxRadius]
  rw [h]
  exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- The radii `approxRadius n` are at most `1`. -/
lemma approxRadius_le_one (n : ℕ) : approxRadius n ≤ 1 := by
  unfold approxRadius
  have h : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  simpa using one_div_le_one_div_of_le zero_lt_one h

/-- The radii `approxRadius n` decrease with `n`. -/
lemma antitone_approxRadius : Antitone approxRadius := by
  intro m n hmn
  unfold approxRadius
  have hm : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ hmn
  exact one_div_le_one_div_of_le (by positivity) hm

/-- The radii `approxRadius n` tend to zero from the right. -/
lemma tendsto_approxRadius_nhdsGT : Tendsto approxRadius atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_approxRadius, .of_forall approxRadius_pos⟩

/-- If the points of `F0` which belong to `D` are in `F`, adding `F0` to `F` does not change
`approximatingJumps E D F r`. -/
lemma approximatingJumps_union_eq {D : Set ℝ≥0} {F0 F : Finset ℝ≥0}
    (h : ∀ s ∈ F0, s ∈ D → s ∈ F) {r : ℝ} :
    approximatingJumps (EuclideanSpace ℝ (Fin d)) D F r =
      approximatingJumps (EuclideanSpace ℝ (Fin d)) D (F0 ∪ F) r := by
  classical
  ext p
  simp only [approximatingJumps, Finset.mem_union]
  by_cases hpD : p.1 ∈ D
  · have hiff : p.1 ∈ F0 ∨ p.1 ∈ F ↔ p.1 ∈ F := by
      constructor
      · rintro (h0 | hF)
        · exact h p.1 h0 hpD
        · exact hF
      · intro hF; exact Or.inr hF
    simp [hpD, hiff]
  · simp [hpD]

end

/-- An integral for the jump point measure is a sum over the jumps. -/
lemma lintegral_jumpPointMeasure {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {x : ℝ≥0 → E}
    {f : ℝ≥0 × JumpVector E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂jumpPointMeasure x = ∑' t : {t : ℝ≥0 // 0 < t ∧ pathJump x t ≠ 0}, f ((t : ℝ≥0), ⟨pathJump x t, t.2.2⟩) := by
  rw [jumpPointMeasure, lintegral_sum_measure]
  exact tsum_congr fun t ↦ lintegral_dirac' _ hf

end Kallenberg.Internal.LevyProcesses
