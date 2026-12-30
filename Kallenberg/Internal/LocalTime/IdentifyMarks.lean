/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.Internal.LocalTime.ClockSupport
public import Kallenberg.Internal.LocalTime.CriticalLength
public import Kallenberg.Internal.LocalTime.LastReturn
public import Kallenberg.Internal.LocalTime.MarkTests
public import Kallenberg.Internal.LocalTime.PoissonRows
public import Kallenberg.PointProcesses.PoissonIntegralChecks
public import Kallenberg.PointProcesses.DoublePoissonIntegrals
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-! # Auxiliary results: Recover intensity from the first observed mark

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ExcursionClocks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LocalTime

/-! ### One path with its clock and its points -/

/-- A path, a clock with its support on the visits, and a point measure whose restriction to the
levels of the clock is given by the excursions. -/
private structure Clocked {S : Type*} [TopologicalSpace S] [MeasurableSpace S] (a : S) (x : CadlagPath S) (l : ℝ≥0 → ℝ)
    (μ : Measure (ℝ≥0 × CadlagPath S)) : Prop where
  start : x.1 0 = a
  zero : l 0 = 0
  mono : Monotone l
  cont : Continuous l
  supp : (pathMeasure l).support = closure (x.timesAt a)
  restr : μ.restrict ({s : ℝ≥0 | (s : ℝ≥0∞) ≤ ⨆ r, ENNReal.ofReal (l r)} ×ˢ Set.univ) = x.excursionPointMeasure a l

/-- The excursion on a gap is longer than `h` if and only if the gap is longer than `h`. -/
theorem IdentifyMarks.excursionFrom_mem_longExcursions_iff {S : Type*} [TopologicalSpace S] {a : S} {x : CadlagPath S} {h s : ℝ≥0}
    (hs : s ∈ gapStarts (x.timesAt a)) :
    x.excursionFrom a s ∈ longExcursions a h ↔ s ∈ longGapStarts (x.timesAt a) h := by
  obtain ⟨hp, he⟩ := excursionFrom_mem_excursionPaths hs
  have hiff : (h : ℝ≥0∞) < (x.excursionFrom a s).excursionLength a ↔ (s + h : ℝ≥0∞) < gapEnd (x.timesAt a) s := by
    rw [← he]
    exact (ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top).symm
  exact ⟨fun hm ↦ ⟨hs, hiff.1 hm.2⟩, fun hm ↦ ⟨hp, hiff.2 hm.2⟩⟩

section Deterministic

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [MeasurableSingletonClass (CadlagPath S)] {a : S} {x : CadlagPath S}
  {l : ℝ≥0 → ℝ} {μ : Measure (ℝ≥0 × CadlagPath S)}

/-- The excursion of a gap, with its level, is a point of the measure. -/
private lemma Clocked.pos_of_gap (hc : Clocked a x l μ) {s : ℝ≥0} (hs : s ∈ gapStarts (x.timesAt a)) {J : Set ℝ≥0}
    (hJ : (l s).toNNReal ∈ J) {A : Set (CadlagPath S)} (hA : x.excursionFrom a s ∈ A) : 0 < μ (J ×ˢ A) := by
  have h1 : 0 < x.excursionPointMeasure a l (J ×ˢ A) := by
    rw [MarkMeasure.excursionPointMeasure_apply, ← ENat.toENNReal_zero, ENat.toENNReal_lt, Set.encard_pos]
    exact ⟨s, hs, hJ, hA⟩
  rw [← hc.restr] at h1
  exact h1.trans_le (Measure.restrict_le_self _)

/-- A point at a level of the clock comes from a gap. -/
private lemma Clocked.exists_gap (hc : Clocked a x l μ) {J : Set ℝ≥0} (hJ : ∀ y ∈ J, (y : ℝ≥0∞) ≤ ⨆ r, ENNReal.ofReal (l r))
    {A : Set (CadlagPath S)} (hpos : 0 < μ (J ×ˢ A)) :
    ∃ s ∈ gapStarts (x.timesAt a), (l s).toNNReal ∈ J ∧ x.excursionFrom a s ∈ A := by
  have hR : MeasurableSet ({s : ℝ≥0 | (s : ℝ≥0∞) ≤ ⨆ r, ENNReal.ofReal (l r)} ×ˢ (Set.univ : Set (CadlagPath S))) :=
    (measurableSet_le measurable_coe_nnreal_ennreal measurable_const).prod MeasurableSet.univ
  have h1 : μ (J ×ˢ A) = x.excursionPointMeasure a l (J ×ˢ A) := by
    rw [← hc.restr, Measure.restrict_apply' hR, Set.inter_eq_self_of_subset_left]
    exact fun z hz ↦ ⟨hJ _ hz.1, Set.mem_univ _⟩
  rw [h1, MarkMeasure.excursionPointMeasure_apply, ← ENat.toENNReal_zero, ENat.toENNReal_lt, Set.encard_pos] at hpos
  exact hpos

private lemma level_le_iSup (l : ℝ≥0 → ℝ) (t : ℝ≥0) : ((l t).toNNReal : ℝ≥0∞) ≤ ⨆ r, ENNReal.ofReal (l r) :=
  le_iSup (fun r ↦ ENNReal.ofReal (l r)) t

omit [MeasurableSingletonClass (CadlagPath S)] in
private lemma Clocked.nonneg (hc : Clocked a x l μ) (t : ℝ≥0) : 0 ≤ l t := by
  simpa [hc.zero] using hc.mono (bot_le : 0 ≤ t)

/-- For `h > 0`, there cannot be excursions longer than `h` at arbitrarily small positive levels. -/
private lemma Clocked.not_forall_small_level (hc : Clocked a x l μ) {h : ℝ≥0} (hh : 0 < h) {B : Set (CadlagPath S)}
    (hB : B ⊆ longExcursions a h) : ¬ ∀ n : ℕ, 0 < μ (Set.Ioc 0 (1 / ((n : ℝ≥0) + 1)) ×ˢ B) := by
  intro hall
  have hl1 : 0 < (l 1).toNNReal := Real.toNNReal_pos.2 (ClockSupport.pos_of_pos hc.zero hc.mono hc.cont hc.supp hc.start one_pos)
  have hF : (longGapStarts (x.timesAt a) h ∩ Set.Iic 1).Finite := GapRanks.finite_longGapStarts_Iic hh 1
  let Q : Set ℝ≥0 := {q ∈ insert (l 1).toNNReal ((fun s ↦ (l s).toNNReal) '' (longGapStarts (x.timesAt a) h ∩ Set.Iic 1)) | 0 < q}
  have hQ : Q.Finite := ((hF.image _).insert _).subset fun q hq ↦ hq.1
  obtain ⟨ε, hε, hmin⟩ := Set.exists_min_image Q id hQ ⟨_, Set.mem_insert _ _, hl1⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε.2
  have hεl : ε ≤ (l 1).toNNReal := hmin _ ⟨Set.mem_insert _ _, hl1⟩
  obtain ⟨s, hs, hsJ, hsB⟩ := hc.exists_gap
    (fun y hy ↦ (ENNReal.coe_le_coe.2 (hy.2.trans (hn.le.trans hεl))).trans (level_le_iSup l 1)) (hall n)
  have hlt : (l s).toNNReal < ε := hsJ.2.trans_lt hn
  have hs1 : s ≤ 1 := by
    by_contra hnot
    exact (hlt.trans_le hεl).not_ge (Real.toNNReal_le_toNNReal (hc.mono (not_le.1 hnot).le))
  have hsl : s ∈ longGapStarts (x.timesAt a) h := (IdentifyMarks.excursionFrom_mem_longExcursions_iff hs).1 (hB hsB)
  exact hlt.not_ge (hmin _ ⟨Set.mem_insert_of_mem _ ⟨s, ⟨hsl, hs1⟩, rfl⟩, hsJ.1⟩)

/-- The first point of a row in `B` comes from the first gap with its excursion in `B`, if there is
such a gap. -/
private lemma Clocked.first_mark (hc : Clocked a x l μ) {B : Set (CadlagPath S)} (hB : MeasurableSet B) {w : ℕ → ℝ × CadlagPath S}
    (hw : StrictMono (arrival w)) (hpts : μ.restrict (Set.univ ×ˢ B) = points w)
    (hgap : ∃ s ∈ gapStarts (x.timesAt a), x.excursionFrom a s ∈ B) :
    (w 0).2 ∈ B ∧ ∃ s ∈ gapStarts (x.timesAt a), x.excursionFrom a s = (w 0).2 ∧
      ∀ s' ∈ gapStarts (x.timesAt a), x.excursionFrom a s' ∈ B → s ≤ s' := by
  have hBm : MeasurableSet ((Set.univ : Set ℝ≥0) ×ˢ B) := MeasurableSet.univ.prod hB
  have hpt : ∀ A : Set (ℝ≥0 × CadlagPath S), points w A = (({n | (arrival w n, (w n).2) ∈ A} : Set ℕ).encard : ℝ≥0∞) :=
    fun A ↦ MarkMeasure.sum_dirac_all _ A
  -- every gap with its excursion in `B` has a level at least the first arrival
  have hle : ∀ s' ∈ gapStarts (x.timesAt a), x.excursionFrom a s' ∈ B → arrival w 0 ≤ (l s').toNNReal := by
    intro s' hs' hB'
    have h1 := hc.pos_of_gap hs' (Set.mem_singleton (l s').toNNReal) (Set.mem_singleton (x.excursionFrom a s'))
    have h2 : 0 < points w ({(l s').toNNReal} ×ˢ {x.excursionFrom a s'}) := by
      rw [← hpts, Measure.restrict_apply' hBm, Set.inter_eq_self_of_subset_left]
      · exact h1
      · rintro ⟨y, z⟩ ⟨_, hz⟩
        rw [Set.mem_singleton_iff] at hz
        exact ⟨Set.mem_univ _, by rw [hz]; exact hB'⟩
    rw [hpt, ← ENat.toENNReal_zero, ENat.toENNReal_lt, Set.encard_pos] at h2
    obtain ⟨n, hn, -⟩ := h2
    rw [← Set.mem_singleton_iff.1 hn]
    exact hw.monotone (Nat.zero_le n)
  have h0 : 0 < μ.restrict (Set.univ ×ˢ B) ({arrival w 0} ×ˢ {(w 0).2}) := by
    rw [hpts, hpt, ← ENat.toENNReal_zero, ENat.toENNReal_lt, Set.encard_pos]
    exact ⟨0, rfl, rfl⟩
  have hmem : (w 0).2 ∈ B := by
    rw [Measure.restrict_apply' hBm] at h0
    obtain ⟨⟨y, z⟩, ⟨-, hz⟩, -, hzB⟩ := nonempty_of_measure_ne_zero h0.ne'
    rw [Set.mem_singleton_iff] at hz
    rw [← hz]
    exact hzB
  obtain ⟨s₁, hs₁, hB₁⟩ := hgap
  obtain ⟨s, hs, hsJ, hsA⟩ := hc.exists_gap (J := {arrival w 0}) (A := {(w 0).2})
    (by
      intro y hy
      rw [Set.mem_singleton_iff.1 hy]
      exact (ENNReal.coe_le_coe.2 (hle s₁ hs₁ hB₁)).trans (level_le_iSup l s₁))
    (h0.trans_le (Measure.restrict_le_self _))
  refine ⟨hmem, s, hs, hsA, fun s' hs' hB' ↦ ?_⟩
  by_contra hlt
  have h1 := ClockSupport.strictMonoOn_gapStarts hc.mono hc.cont hc.supp hs' hs (not_le.1 hlt)
  have h2 : (l s).toNNReal ≤ (l s').toNNReal := by
    rw [Set.mem_singleton_iff.1 hsJ]
    exact hle s' hs' hB'
  exact h1.not_ge ((Real.toNNReal_le_toNNReal_iff (hc.nonneg s')).1 h2)

omit [MeasurableSpace S] [MeasurableSingletonClass (CadlagPath S)] in
/-- A clock that is a multiple of the occupation time of a path constant at `a` has an infinite
terminal value. -/
private lemma iSup_eq_top_of_const (hx : ∀ t, x.1 t = a) {c : ℝ≥0}
    (hocc : ∀ t : ℝ≥0, lebesgueNNReal (x.timesAt a ∩ Set.Iic t) = ENNReal.ofReal (c * l t)) :
    ⨆ r, ENNReal.ofReal (l r) = ∞ := by
  by_contra hT
  have huniv : x.timesAt a = Set.univ := Set.eq_univ_of_forall hx
  have hb : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ c * ⨆ r, ENNReal.ofReal (l r) := by
    intro t
    have h1 := hocc t
    rw [huniv, Set.univ_inter, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal] at h1
    rw [h1]
    gcongr
    exact le_iSup (fun r ↦ ENNReal.ofReal (l r)) t
  have hfin : (c : ℝ≥0∞) * ⨆ r, ENNReal.ofReal (l r) ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hT
  have h2 := hb (((c : ℝ≥0∞) * ⨆ r, ENNReal.ofReal (l r)).toNNReal + 1)
  rw [ENNReal.coe_add, ENNReal.coe_toNNReal hfin, ENNReal.coe_one] at h2
  exact (ENNReal.lt_add_right hfin one_ne_zero).not_ge h2

end Deterministic

/-! ### The marks of an excursion local time -/

section Marks

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {a : S} {X : Ω → CadlagPath S}
  {ν : Measure (CadlagPath S)} {c : ℝ≥0} {L : ℝ≥0 → Ω → ℝ}
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {π : Ω' → Ω} {ξ : Ω' → Measure (ℝ≥0 × CadlagPath S)}

omit [PolishSpace S] [BorelSpace S] in
private lemma ae_clocked (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) (hL : IsExcursionLocalTime 𝓕 P a X ν c L)
    (hξ : IsExcursionPointProcess a X ν L P π ξ P') :
    ∀ᵐ ω ∂P', Clocked a (X (π ω)) (fun t ↦ L t (π ω)) (ξ ω) := by
  have hq := hξ.measurePreserving.quasiMeasurePreserving
  filter_upwards [hq.ae h0, hq.ae hL.ae_zero, hq.ae hL.ae_monotone, hq.ae hL.ae_continuous, hq.ae hL.ae_support_eq,
    hξ.ae_restrict_eq] with ω h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, by simpa only [terminalValue] using h6⟩

private lemma eq_zero_of_oneSubExpNeg_eq_zero {y : ℝ≥0∞} (hy : ENNReal.oneSubExpNeg y = 0) : y = 0 := by
  have h := Kallenberg.Internal.PointProcesses.min_le_two_mul_oneSubExpNeg y
  rw [hy, mul_zero, nonpos_iff_eq_zero] at h
  rcases min_choice y 1 with h1 | h1
  · rwa [h1] at h
  · rw [h1] at h
    exact absurd h one_ne_zero

/-- For an excursion local time with measure `ν`, almost surely no excursion of the process is in a
given `ν`-null set, measurable or not. -/
theorem IdentifyMarks.ae_excursionFrom_notMem_of_null (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) (hL : IsExcursionLocalTime 𝓕 P a X ν c L)
    (hξ : IsExcursionPointProcess a X ν L P π ξ P') {N : Set (CadlagPath S)} (hN : ν N = 0) :
    ∀ᵐ ω ∂P', ∀ s ∈ gapStarts ((X (π ω)).timesAt a), (X (π ω)).excursionFrom a s ∉ N := by
  have : StandardBorelSpace (CadlagPath S) := (standardBorelSpace_continuousPath_and_cadlagPath (S := S)).2
  have : SigmaFinite ν := hξ.sigmaFinite
  let N' : Set (CadlagPath S) := toMeasurable ν N
  have hE : MeasurableSet ((Set.univ : Set ℝ≥0) ×ˢ N') := MeasurableSet.univ.prod (measurableSet_toMeasurable ν N)
  have h1 : P' {ω | 0 < ξ ω (Set.univ ×ˢ N')} = 0 := by
    rw [Kallenberg.Internal.PointProcesses.measure_poisson_pos hξ.isPoissonProcess hE, Measure.prod_prod, measure_toMeasurable, hN, mul_zero,
      Kallenberg.Internal.PointProcesses.oneSubExpNeg_zero]
  have h2 : ∀ᵐ ω ∂P', ¬ 0 < ξ ω (Set.univ ×ˢ N') := by
    rw [ae_iff]
    simpa only [not_not] using h1
  filter_upwards [h2, ae_clocked h0 hL hξ] with ω hω hc s hs hmem
  exact hω (hc.pos_of_gap hs (Set.mem_univ _) (subset_toMeasurable ν N hmem))

/-- For an excursion local time with measure `ν`, the excursions longer than `h > 0` have a finite
mass for `ν`. -/
theorem IdentifyMarks.measure_longExcursions_ne_top (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) (hL : IsExcursionLocalTime 𝓕 P a X ν c L)
    (hξ : IsExcursionPointProcess a X ν L P π ξ P') {h : ℝ≥0} (hh : 0 < h) : ν (longExcursions a h) ≠ ∞ := by
  have : StandardBorelSpace (CadlagPath S) := (standardBorelSpace_continuousPath_and_cadlagPath (S := S)).2
  have : SigmaFinite ν := hξ.sigmaFinite
  have : IsProbabilityMeasure P' := Kallenberg.isProbabilityMeasure_of_isPoissonProcess hξ.isPoissonProcess
  intro htop
  obtain ⟨B, hBsub, hB, hBeq⟩ := (nullMeasurableSet_longExcursions (a := a) h ν).exists_measurable_subset_ae_eq
  have hall : ∀ᵐ ω ∂P', ∀ n : ℕ, 0 < ξ ω (Set.Ioc 0 (1 / ((n : ℝ≥0) + 1)) ×ˢ B) := by
    refine ae_all_iff.2 fun n ↦ ?_
    have hE : MeasurableSet (Set.Ioc (0 : ℝ≥0) (1 / ((n : ℝ≥0) + 1)) ×ˢ B) := measurableSet_Ioc.prod hB
    have hne : ((1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (by positivity)
    have h1 : P' {ω | 0 < ξ ω (Set.Ioc 0 (1 / ((n : ℝ≥0) + 1)) ×ˢ B)} = 1 := by
      rw [Kallenberg.Internal.PointProcesses.measure_poisson_pos hξ.isPoissonProcess hE, Measure.prod_prod, measure_congr hBeq, htop,
        Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc, ENNReal.coe_zero, tsub_zero, ENNReal.mul_top hne,
        Kallenberg.oneSubExpNeg_spec.2]
    exact (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const
      ((Measure.measurable_coe hE).comp hξ.isPoissonProcess.measurable))).2 h1
  have hfalse : ∀ᵐ ω ∂P', False := by
    filter_upwards [hall, ae_clocked h0 hL hξ] with ω hω hc
    exact hc.not_forall_small_level hh hBsub hω
  exact hfalse.exists.elim fun _ hf ↦ hf

/-- Let `B` be a set of paths with a finite positive mass for the measure `ν` of an excursion local
time, such that almost surely some excursion of the process is in `B`. Then the first excursion in
`B` exists almost surely, and its law is `ν` conditioned on `B`. -/
theorem IdentifyMarks.exists_first_mark (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) (hL : IsExcursionLocalTime 𝓕 P a X ν c L)
    (hξ : IsExcursionPointProcess a X ν L P π ξ P') {B : Set (CadlagPath S)} (hB : MeasurableSet B) (hp : ν B ≠ 0) (hf : ν B ≠ ∞)
    (hgap : ∀ᵐ ω ∂P', ∃ s ∈ gapStarts ((X (π ω)).timesAt a), (X (π ω)).excursionFrom a s ∈ B) :
    ∃ U : Ω' → CadlagPath S, HasLaw U (cond ν B) P' ∧ ∀ᵐ ω ∂P', U ω ∈ B ∧ ∃ s ∈ gapStarts ((X (π ω)).timesAt a),
      (X (π ω)).excursionFrom a s = U ω ∧ ∀ s' ∈ gapStarts ((X (π ω)).timesAt a), (X (π ω)).excursionFrom a s' ∈ B → s ≤ s' := by
  have : StandardBorelSpace (CadlagPath S) := (standardBorelSpace_continuousPath_and_cadlagPath (S := S)).2
  have : SigmaFinite ν := hξ.sigmaFinite
  have : IsProbabilityMeasure P' := Kallenberg.isProbabilityMeasure_of_isPoissonProcess hξ.isPoissonProcess
  obtain ⟨W, -, -, hlaw, hW⟩ := exists_ordered_row hξ.isPoissonProcess hB hp hf
  have : IsProbabilityMeasure (cond ν B) := cond_isProbabilityMeasure_of_finite hp hf
  have : IsProbabilityMeasure (expMeasure (ν B).toReal) := isProbabilityMeasure_expMeasure (ENNReal.toReal_pos hp hf)
  have hsnd : HasLaw Prod.snd (cond ν B) ((expMeasure (ν B).toReal).prod (cond ν B)) :=
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  refine ⟨fun ω ↦ (W 0 ω).2, hsnd.fun_comp (hlaw 0), ?_⟩
  filter_upwards [hW, hgap, ae_clocked h0 hL hξ] with ω hω hg hc
  exact hc.first_mark hB hω.2.1 hω.2.2.2 hg

/-- Suppose that a set `B` of finite positive mass almost surely contains some excursion of the
process. Then a set that almost surely contains no excursion is null for the measure `ν` of the
excursion local time. -/
theorem IdentifyMarks.measure_eq_zero_of_ae_notMem (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) (hL : IsExcursionLocalTime 𝓕 P a X ν c L)
    (hξ : IsExcursionPointProcess a X ν L P π ξ P') {B : Set (CadlagPath S)} (hB : MeasurableSet B) (hp : ν B ≠ 0) (hf : ν B ≠ ∞)
    (hgap : ∀ᵐ ω ∂P', ∃ s ∈ gapStarts ((X (π ω)).timesAt a), (X (π ω)).excursionFrom a s ∈ B)
    {N : Set (CadlagPath S)} (hN : NullMeasurableSet N ν)
    (hno : ∀ᵐ ω ∂P', ∀ s ∈ gapStarts ((X (π ω)).timesAt a), (X (π ω)).excursionFrom a s ∉ N) : ν N = 0 := by
  have : SigmaFinite ν := hξ.sigmaFinite
  by_contra hne
  obtain ⟨N', hN'sub, hN', hN'eq⟩ := hN.exists_measurable_subset_ae_eq
  rw [← measure_congr hN'eq] at hne
  obtain ⟨C, hC, hCsub, hCpos, hCfin⟩ := Measure.exists_subset_measure_lt_top hN' (pos_iff_ne_zero.2 hne)
  have hBCp : ν (B ∪ C) ≠ 0 := fun h ↦ hp (measure_mono_null Set.subset_union_left h)
  have hBCf : ν (B ∪ C) ≠ ∞ := measure_union_ne_top hf hCfin.ne
  obtain ⟨U, hU, hUae⟩ := IdentifyMarks.exists_first_mark h0 hL hξ (hB.union hC) hBCp hBCf
    (hgap.mono fun ω ⟨s, hs, hsB⟩ ↦ ⟨s, hs, Or.inl hsB⟩)
  have h1 : ∀ᵐ ω ∂P', U ω ∉ C := by
    filter_upwards [hUae, hno] with ω hω hnoω hUC
    obtain ⟨-, s, hs, hsU, -⟩ := hω
    exact hnoω s hs (hsU ▸ hN'sub (hCsub hUC))
  have h2 : cond ν (B ∪ C) C = 0 := by
    have h3 := (hU.ae_iff (p := fun u ↦ u ∉ C) (measurableSet_setOfPred.1 hC.compl)).1 h1
    exact measure_eq_zero_iff_ae_notMem.2 h3
  rw [cond_apply (hB.union hC), Set.inter_eq_self_of_subset_right Set.subset_union_right, mul_eq_zero, ENNReal.inv_eq_zero] at h2
  exact h2.elim hBCf hCpos.ne'

/-- If the process almost surely never leaves `a`, then the measure of an excursion local time is
`0`. -/
theorem IdentifyMarks.measure_eq_zero_of_ae_const (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) (hL : IsExcursionLocalTime 𝓕 P a X ν c L)
    (hξ : IsExcursionPointProcess a X ν L P π ξ P') (hconst : ∀ᵐ ω ∂P, ∀ t, (X ω).1 t = a) : ν = 0 := by
  have : StandardBorelSpace (CadlagPath S) := (standardBorelSpace_continuousPath_and_cadlagPath (S := S)).2
  have : SigmaFinite ν := hξ.sigmaFinite
  have hq := hξ.measurePreserving.quasiMeasurePreserving
  have h1 : ∀ᵐ ω ∂P', ¬ 0 < ξ ω (Set.univ ×ˢ Set.univ) := by
    filter_upwards [ae_clocked h0 hL hξ, hq.ae hconst, hq.ae hL.ae_lebesgueNNReal_eq] with ω hc hx hocc hpos
    have hT := iSup_eq_top_of_const hx hocc
    obtain ⟨s, hs, -⟩ := hc.exists_gap (fun y _ ↦ by rw [hT]; exact le_top) hpos
    obtain ⟨r, hsr, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs.2
    exact hr.not_ge (gapEnd_le_of_mem_closure (ENNReal.coe_lt_coe.1 hsr) (subset_closure (hx r)))
  have h2 : ENNReal.oneSubExpNeg ((lebesgueNNReal.prod ν) (Set.univ ×ˢ Set.univ)) = 0 := by
    rw [← Kallenberg.Internal.PointProcesses.measure_poisson_pos hξ.isPoissonProcess (MeasurableSet.univ.prod MeasurableSet.univ)]
    simpa only [ae_iff, not_not] using h1
  have h3 := eq_zero_of_oneSubExpNeg_eq_zero h2
  rw [Measure.prod_prod, mul_eq_zero] at h3
  refine Measure.measure_univ_eq_zero.1 (h3.resolve_left fun h4 ↦ ?_)
  have h5 : lebesgueNNReal (Set.Ioc 0 1) = 0 := measure_mono_null (Set.subset_univ _) h4
  rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc] at h5
  simp at h5

end Marks

section Target

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {a : S} {X : Ω → CadlagPath S}
  {R : Measure (ℝ≥0 → S)}

/-- [kallenberg2021], Theorem 29.11: the measure `ν` of an excursion local time is an excursion law,
the one of Lemma 29.10. -/
theorem isExcursionLaw_of_isExcursionLocalTime [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {ν : Measure (CadlagPath S)} {c : ℝ≥0} {L : ℝ≥0 → Ω → ℝ} (hL : IsExcursionLocalTime 𝓕 P a X ν c L) :
    IsExcursionLaw a X ν P := by
  obtain ⟨Ω', m', P', π, ξ, hξ⟩ := hL.exists_isExcursionPointProcess
  have : SigmaFinite ν := hξ.sigmaFinite
  have : IsProbabilityMeasure P' := Kallenberg.isProbabilityMeasure_of_isPoissonProcess hξ.isPoissonProcess
  have hq := hξ.measurePreserving.quasiMeasurePreserving
  have hnull : ∀ h : ℝ≥0, NullMeasurableSet (longExcursions a h) ν := fun h ↦ nullMeasurableSet_longExcursions h ν
  -- below the critical length there is almost surely a long gap
  have hlong : ∀ h : ℝ≥0, 0 < h → h < criticalExcursionLength a X P →
      ∀ᵐ ω ∂P', ∃ s, s ∈ longGapStarts ((X (π ω)).timesAt a) h := by
    intro h hh hlt
    have h1 := LastReturn.ae_pos_count h𝓕 hX h0 (h := h) fun h2 ↦ hlt.not_ge ((zero_count_iff_le hh).1 h2)
    filter_upwards [hq.ae h1] with ω hω
    rwa [longExcursionCount_eq_encard, Set.encard_pos] at hω
  have hne0 : ∀ h : ℝ≥0, 0 < h → h < criticalExcursionLength a X P → ν (longExcursions a h) ≠ 0 := by
    intro h hh hlt hz
    have hfalse : ∀ᵐ ω ∂P', False := by
      filter_upwards [hlong h hh hlt, IdentifyMarks.ae_excursionFrom_notMem_of_null h0 hL hξ hz] with ω ⟨s, hs⟩ hno
      exact hno s hs.1 ((IdentifyMarks.excursionFrom_mem_longExcursions_iff hs.1).2 hs)
    exact hfalse.exists.elim fun _ hf ↦ hf
  have hntop : ∀ h : ℝ≥0, 0 < h → ν (longExcursions a h) ≠ ∞ := fun h hh ↦ IdentifyMarks.measure_longExcursions_ne_top h0 hL hξ hh
  -- a Borel core of the long excursions, which almost surely contains the same marks
  have hcore : ∀ h : ℝ≥0, ∃ B ⊆ longExcursions a h, MeasurableSet B ∧ B =ᵐ[ν] longExcursions a h ∧
      ∀ᵐ ω ∂P', ∀ s ∈ gapStarts ((X (π ω)).timesAt a),
        ((X (π ω)).excursionFrom a s ∈ B ↔ s ∈ longGapStarts ((X (π ω)).timesAt a) h) := by
    intro h
    obtain ⟨B, hBsub, hB, hBeq⟩ := (hnull h).exists_measurable_subset_ae_eq
    refine ⟨B, hBsub, hB, hBeq, ?_⟩
    have hdiff : ν (longExcursions a h \ B) = 0 := (ae_le_set.1 hBeq.symm.le)
    filter_upwards [IdentifyMarks.ae_excursionFrom_notMem_of_null h0 hL hξ hdiff] with ω hω s hs
    rw [← IdentifyMarks.excursionFrom_mem_longExcursions_iff hs]
    exact ⟨fun hm ↦ hBsub hm, fun hm ↦ by_contra fun hnm ↦ hω s hs ⟨hm, hnm⟩⟩
  -- a null-measurable set without observed marks is null
  have hzero : ∀ N : Set (CadlagPath S), NullMeasurableSet N ν →
      (∀ᵐ ω ∂P', ∀ s ∈ gapStarts ((X (π ω)).timesAt a), (X (π ω)).excursionFrom a s ∉ N) → ν N = 0 := by
    intro N hN hno
    rcases eq_or_ne (criticalExcursionLength a X P) 0 with hcrit | hcrit
    · rw [IdentifyMarks.measure_eq_zero_of_ae_const h0 hL hξ ((critical_zero_iff_const h0).1 hcrit)]
      rfl
    · obtain ⟨k, hk0, hk⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 hcrit)
      have hk0' : 0 < k := ENNReal.coe_pos.1 hk0
      obtain ⟨B, -, hB, hBeq, hBiff⟩ := hcore k
      refine IdentifyMarks.measure_eq_zero_of_ae_notMem h0 hL hξ hB (by rw [measure_congr hBeq]; exact hne0 k hk0' hk)
        (by rw [measure_congr hBeq]; exact hntop k hk0') ?_ hN hno
      filter_upwards [hlong k hk0' hk, hBiff] with ω ⟨s, hs⟩ hiff
      exact ⟨s, hs.1, (hiff s hs.1).2 hs⟩
  refine ⟨?_, hne0, fun h hh _ ↦ hntop h hh, ?_, ?_⟩
  · refine hzero _ ?_ (ae_of_all _ fun ω s hs hmem ↦ hmem (excursionFrom_mem_excursionPaths hs).1)
    rw [← longExcursions_zero]
    exact (hnull 0).compl
  · intro h hh hlt
    obtain ⟨B, -, hB, hBeq, hBiff⟩ := hcore h
    have hgap : ∀ᵐ ω ∂P', ∃ s ∈ gapStarts ((X (π ω)).timesAt a), (X (π ω)).excursionFrom a s ∈ B := by
      filter_upwards [hlong h hh hlt, hBiff] with ω ⟨s, hs⟩ hiff
      exact ⟨s, hs.1, (hiff s hs.1).2 hs⟩
    obtain ⟨U, hU, hUae⟩ := IdentifyMarks.exists_first_mark h0 hL hξ hB (by rw [measure_congr hBeq]; exact hne0 h hh hlt)
      (by rw [measure_congr hBeq]; exact hntop h hh) hgap
    have hYU : (fun ω ↦ (X (π ω)).nthLongExcursion a h 0) =ᵐ[P'] U := by
      filter_upwards [hUae, hBiff] with ω hω hiff
      obtain ⟨hUB, s, hs, hsU, hmin⟩ := hω
      have hslong : s ∈ longGapStarts ((X (π ω)).timesAt a) h := (hiff s hs).1 (hsU ▸ hUB)
      have hnth : nthLongGapStart ((X (π ω)).timesAt a) h 0 = (s : ℝ≥0∞) := by
        refine GapRanks.nth_eq_coe_iff.2 ⟨hslong, ?_⟩
        rw [Nat.cast_zero, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
        rintro s' ⟨hs', hlt'⟩
        exact (Set.mem_Iio.1 hlt').not_ge (hmin s' hs'.1 ((hiff s' hs'.1).2 hs'))
      change (X (π ω)).excursionFrom a (nthLongGapStart ((X (π ω)).timesAt a) h 0).toNNReal = U ω
      rw [hnth, ENNReal.toNNReal_coe, hsU]
    have hXm : Measurable X := Measurable.subtype_mk (measurable_pi_iff.2 fun t ↦ (hX.adapted t).mono (𝓕.le t) le_rfl)
    have hYm : AEMeasurable (fun ω ↦ (X ω).nthLongExcursion a h 0) P := (GapObservations.aemeasurable_nth hXm.aemeasurable h 0).2.2
    refine ⟨hYm, ?_⟩
    have hcond : cond ν B = cond ν (longExcursions a h) := by
      rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr hBeq, Measure.restrict_congr_set hBeq]
    rw [← hcond, ← (hU.congr hYU).map_eq]
    conv_lhs => rw [← hξ.measurePreserving.map_eq]
    exact AEMeasurable.map_map_of_aemeasurable (by rw [hξ.measurePreserving.map_eq]; exact hYm)
      hξ.measurePreserving.measurable.aemeasurable
  · intro h hh hle
    refine hzero _ (hnull h) ?_
    filter_upwards [hq.ae ((zero_count_iff_le hh).2 hle)] with ω hω s hs hmem
    rw [longExcursionCount_eq_encard, Set.encard_eq_zero] at hω
    have hs' := (IdentifyMarks.excursionFrom_mem_longExcursions_iff hs).1 hmem
    rw [hω] at hs'
    exact hs'

end Target

end Kallenberg.Internal.LocalTime
