/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.PointProcesses.PoissonIntegralMoments
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Kallenberg.Internal.PointProcesses.LocalizedPoissonProcesses

/-! # FibreBounds

Fibre bounds for atom-free Poisson processes: almost surely every fibre contains at most one point,
and an extended Poisson process without fixed sites is an ordinary Poisson process. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

variable {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
  [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]

/-- If a Poisson process is almost surely finite on a measurable set `B`, then its intensity is
finite on `B`. -/
lemma measure_lt_top_of_isPoissonProcess_of_ae_measure_lt_top
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure S} {μ : Measure S} (hξ : IsPoissonProcess ξ μ P) {B : Set S}
    (hB : MeasurableSet B) (hBfin : ∀ᵐ ω ∂P, ξ ω B < ∞) : μ B < ∞ := by
  by_contra hμfin
  have hμtop : μ B = ∞ := top_unique (le_of_not_gt hμfin)
  let f : S → ℝ≥0∞ := B.indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hB
  have hlin := lintegral_oneSubExpNeg_poisson hξ hf
  have hfint : ∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ = ∞ := by
    have hconst : ∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ =
        ENNReal.oneSubExpNeg 1 * μ B := by
      rw [← lintegral_indicator_const hB (ENNReal.oneSubExpNeg 1)]
      congr with s
      by_cases hs : s ∈ B
      · simp [f, hs]
      · simp [f, hs, oneSubExpNeg_zero]
    rw [hconst, hμtop]
    have hpos : ENNReal.oneSubExpNeg 1 ≠ 0 := by
      have h1 : (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) := by norm_num
      rw [h1, (oneSubExpNeg_spec).1]
      have hreal : 0 < 1 - Real.exp (-((1 : ℝ≥0) : ℝ)) := by
        have := Real.exp_lt_one_iff.mpr (show -((1 : ℝ≥0) : ℝ) < 0 by norm_num)
        linarith
      exact (ENNReal.ofReal_pos.mpr hreal).ne'
    rw [ENNReal.mul_top hpos]
  have hRHS : ENNReal.oneSubExpNeg (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ) = 1 := by
    rw [hfint, (oneSubExpNeg_spec).2]
  have hfeq : ∀ ω, ∫⁻ s, f s ∂ξ ω = ξ ω B := by
    intro ω
    have h := lintegral_indicator_const (μ := ξ ω) hB (1 : ℝ≥0∞)
    simpa [f] using h
  have hLHS : ∫⁻ ω, ENNReal.oneSubExpNeg (ξ ω B) ∂P = 1 := by
    simpa [hfeq] using hlin.trans hRHS
  have hmeasF : Measurable (fun ω => ENNReal.oneSubExpNeg (ξ ω B)) :=
    measurable_oneSubExpNeg.comp ((Measure.measurable_coe hB).comp hξ.measurable)
  have hLe : ∀ ω, ENNReal.oneSubExpNeg (ξ ω B) ≤ 1 := fun ω => oneSubExpNeg_le_one _
  have hg_fin : ∫⁻ ω, ENNReal.oneSubExpNeg (ξ ω B) ∂P ≠ ∞ := by
    rw [hLHS]
    exact ENNReal.one_ne_top
  have hsub : ∫⁻ ω, (1 - ENNReal.oneSubExpNeg (ξ ω B)) ∂P = 0 := by
    rw [lintegral_sub hmeasF hg_fin (Filter.Eventually.of_forall hLe)]
    rw [lintegral_const, measure_univ, mul_one, hLHS, tsub_self]
  have hae : (fun ω => 1 - ENNReal.oneSubExpNeg (ξ ω B)) =ᵐ[P] 0 := by
    exact (lintegral_eq_zero_iff (measurable_const.sub hmeasF)).mp hsub
  have hae1 : ∀ᵐ ω ∂P, ENNReal.oneSubExpNeg (ξ ω B) = 1 := by
    filter_upwards [hae] with ω hω
    have h1 : 1 - ENNReal.oneSubExpNeg (ξ ω B) = 0 := hω
    have hle := hLe ω
    exact le_antisymm hle (tsub_eq_zero_iff_le.mp h1)
  have htop_ae : ∀ᵐ ω ∂P, ξ ω B = ∞ := by
    filter_upwards [hae1] with ω hω
    exact (oneSubExpNeg_eq_one_iff _).mp hω
  have hcontra : ∀ᵐ ω ∂P, False := by
    filter_upwards [htop_ae, hBfin] with ω htop hfin
    exact (ne_of_lt hfin) htop
  have hP0 : P = 0 := ae_eq_bot.mp ((Filter.eventually_false_iff_eq_bot).mp hcontra)
  have h1 : (0 : ℝ≥0∞) = 1 := by
    have huniv := measure_univ (μ := P)
    rw [hP0] at huniv
    simp at huniv
  exact zero_ne_one h1

/-- A Poisson process on a localized space whose values are almost surely boundedly finite has
boundedly finite intensity. -/
lemma isBoundedlyFinite_of_isPoissonProcess_of_ae_isBoundedlyFinite
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure S} {μ : Measure S}
    (hξ : IsPoissonProcess ξ μ P) (hbf : ∀ᵐ ω ∂P, (ξ ω).IsBoundedlyFinite) :
    μ.IsBoundedlyFinite := by
  rw [Measure.isBoundedlyFinite_iff_measurable]
  intro B hB hBb
  exact measure_lt_top_of_isPoissonProcess_of_ae_measure_lt_top hξ hB
    (hbf.mono fun ω hω => hω.measure_lt_top_of_isBounded hBb)

/-- When every fibre `{s} × T` is null for a measure, it has no fixed sites. -/
private lemma fixedSites_eq_empty_of_forall_eq_zero {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {μ : Measure (S × T)} (h0 : ∀ s : S, μ ({s} ×ˢ Set.univ) = 0) : μ.fixedSites = ∅ := by
  ext s
  simp [Measure.fixedSites, h0 s]

/-- With no fixed sites, the index set `Option μ.fixedSites` is a subsingleton, so independence of
the parts is trivial. -/
private lemma iIndepFun_parts_of_fixedSites_eq_empty {Ω S T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace T] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure (S × T)} {μ : Measure (S × T)} (hD : μ.fixedSites = ∅) :
    iIndepFun (fun (o : Option μ.fixedSites) (ω : Ω) =>
      (ξ ω).restrict (o.elim (μ.fixedSitesᶜ) (fun s => {s.1}) ×ˢ Set.univ)) P := by
  have : Subsingleton (Option μ.fixedSites) :=
    ⟨fun a b => by
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some s =>
          have hs : (s : S) ∈ (∅ : Set S) := by simpa [hD] using s.2
          exact hs.elim
      | some s =>
        have hs : (s : S) ∈ (∅ : Set S) := by simpa [hD] using s.2
        exact hs.elim⟩
  exact iIndepFun.of_subsingleton

/-! ### Fibre bounds for atom-free Poisson processes -/

/-- For a Poisson process, the probability of at least two points in a set is bounded by the
square of its intensity. -/
private lemma measure_two_le_apply_le_sq {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {ξ : Ω → Measure S} {μ : Measure S} {P : Measure Ω}
    (hξ : IsPoissonProcess ξ μ P) {B : Set S} (hB : MeasurableSet B) (hfin : μ B ≠ ∞) :
    P {ω | 2 ≤ ξ ω B} ≤ (μ B) ^ 2 := by
  let X : Ω → ℝ≥0∞ := fun ω => ξ ω B
  have hX : Measurable X := (Measure.measurable_coe hB).comp hξ.measurable
  have hmean : ∫⁻ ω, X ω ∂P = μ B := lintegral_apply_of_isPoissonProcess hξ hB
  have hsecond : ∫⁻ ω, X ω ^ 2 ∂P = μ B + (μ B) ^ 2 := by
    have hf : Measurable (B.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hB
    have h := lintegral_sq_poisson hξ hf
    simp only [lintegral_indicator_const hB, one_mul] at h
    have hind : (fun s => (B.indicator (fun _ => (1 : ℝ≥0∞)) s) ^ 2) =
        B.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext s
      by_cases hs : s ∈ B <;> simp [hs]
    rw [hind, lintegral_indicator_const hB, one_mul] at h
    exact h
  have hlaw : HasLaw X ((poissonMeasure (μ B).toNNReal).map fun n : ℕ => (n : ℝ≥0∞)) P :=
    hξ.hasLaw_apply B hB hfin
  have hpoint : ∀ᵐ ω ∂P, {ω | 2 ≤ X ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω + X ω ≤ X ω ^ 2 := by
    filter_upwards [Kallenberg.Internal.JumpProcess.ae_exists_eq_natCast hlaw] with ω hω
    obtain ⟨n, hn⟩ := hω
    change {ω | 2 ≤ X ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω + X ω ≤ X ω ^ 2
    have hmem : ω ∈ {ω | 2 ≤ X ω} ↔ 2 ≤ (n : ℝ≥0∞) := by
      change 2 ≤ X ω ↔ _
      rw [hn]
    by_cases h2 : 2 ≤ (n : ℝ≥0∞)
    · rw [Set.indicator_of_mem (hmem.mpr h2), hn]
      have hn2 : 2 ≤ n := by exact_mod_cast h2
      exact_mod_cast (show 1 + n ≤ n ^ 2 by nlinarith)
    · rw [Set.indicator_of_notMem (fun hm => h2 (hmem.mp hm)), hn]
      have hn2 : ¬ 2 ≤ n := by exact_mod_cast h2
      have hsq : n ≤ n ^ 2 := by nlinarith
      simpa only [zero_add] using (show (n : ℝ≥0∞) ≤ (n : ℝ≥0∞) ^ 2 by exact_mod_cast hsq)
  have hevent : MeasurableSet {ω | 2 ≤ X ω} := measurableSet_le measurable_const hX
  have hInt : P {ω | 2 ≤ X ω} + μ B ≤ μ B + (μ B) ^ 2 := by
    have h := lintegral_mono_ae hpoint
    rw [lintegral_add_left ((measurable_const.indicator hevent))] at h
    rw [lintegral_indicator_const hevent, one_mul, hmean, hsecond] at h
    exact h
  rw [add_comm (μ B) ((μ B) ^ 2)] at hInt
  exact (ENNReal.add_le_add_iff_right hfin).mp hInt

/-- The cells containing a point in the canonical refining partitions shrink to that point. -/
private lemma iInter_countablePartitionSet {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] (s : S) :
    ⋂ n, MeasurableSpace.countablePartitionSet n s = {s} := by
  ext x
  simp only [Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hsep : @MeasurableSpace.SeparatesPoints S
        (MeasurableSpace.generateFrom (⋃ n, MeasurableSpace.countablePartition S n)) := by
      rw [MeasurableSpace.generateFrom_iUnion_countablePartition]
      infer_instance
    let _ := hsep
    apply MeasurableSpace.separating_of_generateFrom
      (⋃ n, MeasurableSpace.countablePartition S n) x s
    intro Q hQ
    simp only [Set.mem_iUnion] at hQ
    obtain ⟨n, hQ⟩ := hQ
    have hxcell : MeasurableSpace.countablePartitionSet n x =
        MeasurableSpace.countablePartitionSet n s :=
      MeasurableSpace.countablePartitionSet_of_mem
        (MeasurableSpace.countablePartitionSet_mem n s) (hx n)
    constructor
    · intro hxQ
      have hxcellQ : MeasurableSpace.countablePartitionSet n x = Q :=
        MeasurableSpace.countablePartitionSet_of_mem hQ hxQ
      have hscellQ : MeasurableSpace.countablePartitionSet n s = Q := hxcell.symm.trans hxcellQ
      exact (MeasurableSpace.countablePartitionSet_eq_iff s hQ).mp hscellQ
    · intro hsQ
      have hscellQ : MeasurableSpace.countablePartitionSet n s = Q :=
        (MeasurableSpace.countablePartitionSet_eq_iff s hQ).mpr hsQ
      rw [← hscellQ]
      exact hx n
  · intro hx n
    subst x
    exact MeasurableSpace.mem_countablePartitionSet n s

/-- The canonical partition cells containing a fixed point decrease with the level. -/
private lemma antitone_countablePartitionSet {S : Type*} [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S]
    (s : S) : Antitone (fun n => MeasurableSpace.countablePartitionSet n s) := by
  classical
  apply antitone_nat_of_succ_le
  intro n x hx
  change x ∈ memPartitionSet _ (n + 1) s at hx
  rw [memPartitionSet_succ] at hx
  split_ifs at hx <;> exact hx.1

/-- Cell masses around a point converge to the singleton mass. -/
private lemma tendsto_measure_countablePartitionSet {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    (ν : Measure S) [IsFiniteMeasure ν] (s : S) :
    Tendsto (fun n => ν (MeasurableSpace.countablePartitionSet n s)) atTop (𝓝 (ν {s})) := by
  have h := tendsto_measure_iInter_atTop (μ := ν)
    (fun n => (MeasurableSpace.measurableSet_countablePartitionSet n s).nullMeasurableSet)
    (antitone_countablePartitionSet s) ⟨0, measure_ne_top ν _⟩
  rw [iInter_countablePartitionSet] at h
  exact h

/-- Partition-cell masses are a finite indicator sum. -/
private lemma indicator_sum_measure_countablePartitionSet {S : Type*} [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S]
    (ν : Measure S) (n : ℕ) (s : S) :
    ∑ Q ∈ (MeasurableSpace.finite_countablePartition S n).toFinset,
        Q.indicator (fun _ => ν Q) s = ν (MeasurableSpace.countablePartitionSet n s) := by
  classical
  let Q₀ := MeasurableSpace.countablePartitionSet n s
  have hQ₀ : Q₀ ∈ (MeasurableSpace.finite_countablePartition S n).toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact MeasurableSpace.countablePartitionSet_mem n s
  rw [Finset.sum_eq_single_of_mem Q₀ hQ₀]
  · simp [Q₀, MeasurableSpace.mem_countablePartitionSet]
  · intro Q hQ hne
    have hQs : Q ∈ MeasurableSpace.countablePartition S n := (Set.Finite.mem_toFinset _).mp hQ
    have hsQ : s ∉ Q := by
      intro hs
      apply hne
      exact (MeasurableSpace.countablePartitionSet_of_mem hQs hs).symm
    simp [hsQ]

/-- The mass of the partition cell around a point is measurable in that point. -/
private lemma measurable_measure_countablePartitionSet {S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] (ν : Measure S) (n : ℕ) :
    Measurable (fun s => ν (MeasurableSpace.countablePartitionSet n s)) := by
  classical
  have heq : (fun s => ν (MeasurableSpace.countablePartitionSet n s)) = fun s =>
      ∑ Q ∈ (MeasurableSpace.finite_countablePartition S n).toFinset,
        Q.indicator (fun _ => ν Q) s := by
    funext s
    exact (indicator_sum_measure_countablePartitionSet ν n s).symm
  rw [heq]
  exact Finset.measurable_fun_sum _ fun Q hQ =>
    measurable_const.indicator (MeasurableSpace.measurableSet_countablePartition n
      ((Set.Finite.mem_toFinset _).mp hQ))

/-- The integral of partition-cell masses is the sum of their squares. -/
private lemma lintegral_measure_countablePartitionSet {S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] (ν : Measure S) (n : ℕ) :
    ∫⁻ s, ν (MeasurableSpace.countablePartitionSet n s) ∂ν =
      ∑ Q ∈ (MeasurableSpace.finite_countablePartition S n).toFinset, (ν Q) ^ 2 := by
  classical
  calc
    ∫⁻ s, ν (MeasurableSpace.countablePartitionSet n s) ∂ν =
        ∫⁻ s, ∑ Q ∈ (MeasurableSpace.finite_countablePartition S n).toFinset,
          Q.indicator (fun _ => ν Q) s ∂ν := by
      congr with s
      exact (indicator_sum_measure_countablePartitionSet ν n s).symm
    _ = ∑ Q ∈ (MeasurableSpace.finite_countablePartition S n).toFinset,
          ∫⁻ s, Q.indicator (fun _ => ν Q) s ∂ν := by
      rw [lintegral_finsetSum]
      intro Q hQ
      exact measurable_const.indicator (MeasurableSpace.measurableSet_countablePartition n
        ((Set.Finite.mem_toFinset _).mp hQ))
    _ = ∑ Q ∈ (MeasurableSpace.finite_countablePartition S n).toFinset, (ν Q) ^ 2 := by
      apply Finset.sum_congr rfl
      intro Q hQ
      rw [lintegral_indicator_const (MeasurableSpace.measurableSet_countablePartition n
        ((Set.Finite.mem_toFinset _).mp hQ)), pow_two]

/-- On a set of finite atom-free intensity, almost surely no fibre contains two points. -/
private lemma ae_fibre_lt_two_inter_of_ne_top {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [StandardBorelSpace S] [MeasurableSpace T] {P : Measure Ω}
    {ξ : Ω → Measure (S × T)} {μ : Measure (S × T)} (hξ : IsPoissonProcess ξ μ P)
    {A : Set (S × T)} (hA : MeasurableSet A) (hAfin : μ A ≠ ∞)
    (h0 : ∀ s, μ ({s} ×ˢ Set.univ) = 0) :
    ∀ᵐ ω ∂P, ∀ s, ξ ω (({s} ×ˢ Set.univ) ∩ A) < 2 := by
  classical
  let ν : Measure S := (μ.restrict A).fst
  have hνuniv : ν Set.univ ≠ ∞ := by
    change (μ.restrict A).fst Set.univ ≠ ∞
    rw [Measure.fst_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hAfin
  let _ : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr hνuniv⟩
  have hν_apply {Q : Set S} (hQ : MeasurableSet Q) : ν Q = μ ((Q ×ˢ Set.univ) ∩ A) := by
    have hpre : Prod.fst ⁻¹' Q = Q ×ˢ (Set.univ : Set T) := by
      ext p
      simp
    change (μ.restrict A).fst Q = μ ((Q ×ˢ Set.univ) ∩ A)
    rw [Measure.fst_apply hQ, hpre, Measure.restrict_apply (hQ.prod MeasurableSet.univ)]
  have hν_single (s : S) : ν {s} = 0 := by
    rw [hν_apply (measurableSet_singleton s)]
    exact measure_mono_null Set.inter_subset_left (h0 s)
  let B : Set S → Set (S × T) := fun Q => (Q ×ˢ Set.univ) ∩ A
  let E : ℕ → Set Ω := fun n => ⋃ Q ∈ MeasurableSpace.countablePartition S n,
    {ω | 2 ≤ ξ ω (B Q)}
  have hB_meas {Q : Set S} (hQ : MeasurableSet Q) : MeasurableSet (B Q) :=
    (hQ.prod MeasurableSet.univ).inter hA
  have hE_meas (n : ℕ) : MeasurableSet (E n) := by
    apply (MeasurableSpace.finite_countablePartition S n).measurableSet_biUnion
    intro Q hQ
    exact measurableSet_le measurable_const
      ((Measure.measurable_coe (hB_meas (MeasurableSpace.measurableSet_countablePartition n hQ))).comp
        hξ.measurable)
  have hbound (n : ℕ) : P (E n) ≤ ∫⁻ s, ν (MeasurableSpace.countablePartitionSet n s) ∂ν := by
    dsimp only [E]
    calc
      P (E n) ≤ ∑ Q ∈ (MeasurableSpace.finite_countablePartition S n).toFinset,
          P {ω | 2 ≤ ξ ω (B Q)} := by
        simpa only [E, Set.Finite.mem_toFinset] using
          (measure_biUnion_finset_le (μ := P)
            (MeasurableSpace.finite_countablePartition S n).toFinset
            (fun Q => {ω | 2 ≤ ξ ω (B Q)}))
      _ ≤ ∑ Q ∈ (MeasurableSpace.finite_countablePartition S n).toFinset, (μ (B Q)) ^ 2 := by
        apply Finset.sum_le_sum
        intro Q hQ
        have hQs : Q ∈ MeasurableSpace.countablePartition S n := (Set.Finite.mem_toFinset _).mp hQ
        have hQm : MeasurableSet Q := MeasurableSpace.measurableSet_countablePartition n hQs
        have hfin : μ (B Q) ≠ ∞ := by
          apply ne_of_lt
          exact lt_of_le_of_lt (measure_mono Set.inter_subset_right) (lt_top_iff_ne_top.mpr hAfin)
        exact measure_two_le_apply_le_sq hξ (hB_meas hQm) hfin
      _ = ∑ Q ∈ (MeasurableSpace.finite_countablePartition S n).toFinset, (ν Q) ^ 2 := by
        apply Finset.sum_congr rfl
        intro Q hQ
        have hQs : Q ∈ MeasurableSpace.countablePartition S n := (Set.Finite.mem_toFinset _).mp hQ
        rw [hν_apply (MeasurableSpace.measurableSet_countablePartition n hQs)]
      _ = ∫⁻ s, ν (MeasurableSpace.countablePartitionSet n s) ∂ν :=
        (lintegral_measure_countablePartitionSet ν n).symm
  have htend : Tendsto (fun n => ∫⁻ s, ν (MeasurableSpace.countablePartitionSet n s) ∂ν)
      atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ := ν) (fun _ => ν Set.univ)
      (measurable_measure_countablePartitionSet ν)
      (fun n => Eventually.of_forall fun s => measure_mono (Set.subset_univ _))
      (by rw [lintegral_const]; exact ENNReal.mul_ne_top (measure_ne_top ν _) (measure_ne_top ν _))
      (Eventually.of_forall fun s => tendsto_measure_countablePartitionSet ν s)
    simp_rw [hν_single] at h
    simpa using h
  have hinter_le (n : ℕ) : P (⋂ n, E n) ≤ ∫⁻ s, ν (MeasurableSpace.countablePartitionSet n s) ∂ν :=
    (measure_mono (Set.iInter_subset E n)).trans (hbound n)
  have hinter_zero : P (⋂ n, E n) = 0 := by
    have hle : P (⋂ n, E n) ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hinter_le)
    exact le_antisymm hle bot_le
  rw [ae_iff]
  apply measure_mono_null _ hinter_zero
  intro ω hω
  simp only [Set.mem_ofPred_eq, not_forall, not_lt] at hω
  obtain ⟨s, hs⟩ := hω
  simp only [Set.mem_iInter]
  intro n
  apply Set.mem_iUnion₂.mpr
  refine ⟨MeasurableSpace.countablePartitionSet n s,
    MeasurableSpace.countablePartitionSet_mem n s, ?_⟩
  apply hs.trans
  apply measure_mono
  apply Set.inter_subset_inter_left
  apply Set.prod_subset_prod_left
  exact Set.singleton_subset_iff.mpr (MeasurableSpace.mem_countablePartitionSet n s)

/-- Used for `isExtendedPoissonProcess_iff_isPoissonProcess` and
`ae_isSimplePointMeasure_iff_of_isCoxProcess`: if the intensity of a Poisson process on `S × T` does
not charge the fibres `{s} × T`, then almost surely every fibre has at most one point. -/
theorem ae_forall_fibre_le_one {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] [MeasurableSpace T]
    [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure (S × T)} {μ : Measure (S × T)}
    [μ.IsBoundedlyFinite] (hξ : IsPoissonProcess ξ μ P)
    (h0 : ∀ s, μ ({s} ×ˢ Set.univ) = 0) :
    ∀ᵐ ω ∂P, ∀ s, ξ ω ({s} ×ˢ Set.univ) ≤ 1 := by
  let _ : SigmaFinite μ := hξ.sigmaFinite
  let A : ℕ → Set (S × T) := fun k => spanningSets μ k
  have hA_meas (k : ℕ) : MeasurableSet (A k) := measurableSet_spanningSets μ k
  have hA_fin (k : ℕ) : μ (A k) ≠ ∞ := (measure_spanningSets_lt_top μ k).ne
  have hfinite (k : ℕ) : ∀ᵐ ω ∂P, ∀ s, ξ ω (({s} ×ˢ Set.univ) ∩ A k) < 2 :=
    ae_fibre_lt_two_inter_of_ne_top hξ (hA_meas k) (hA_fin k) h0
  have hall : ∀ᵐ ω ∂P, ∀ k s, ξ ω (({s} ×ˢ Set.univ) ∩ A k) < 2 := ae_all_iff.mpr hfinite
  have hpt : IsPointProcess ξ P := isPointProcess_of_isPoissonProcess hξ
  filter_upwards [hall, hpt.ae_isPointMeasure, hpt.ae_isBoundedlyFinite] with ω hω hpm hbf
  have hrestrict_bf (k : ℕ) : ((ξ ω).restrict (A k)).IsBoundedlyFinite := by
    rw [Measure.isBoundedlyFinite_iff_measurable]
    intro B hB hBb
    rw [Measure.restrict_apply hB]
    exact hbf.measure_lt_top_of_isBounded (hBb.subset Set.inter_subset_left)
  have hrestrict_pm (k : ℕ) : ((ξ ω).restrict (A k)).IsPointMeasure := by
    intro B hB hBb
    obtain ⟨n, hn⟩ := hpm (B ∩ A k) (hB.inter (hA_meas k)) (hBb.subset Set.inter_subset_left)
    refine ⟨n, ?_⟩
    rw [Measure.restrict_apply hB, hn]
  have hfibre_le (k : ℕ) (s : S) : ξ ω (({s} ×ˢ Set.univ) ∩ A k) ≤ 1 := by
    let _ : ((ξ ω).restrict (A k)).IsBoundedlyFinite := hrestrict_bf k
    obtain ⟨n, hn⟩ := (Measure.isPointMeasure_iff_ennat ((ξ ω).restrict (A k))).mp
      (hrestrict_pm k) ({s} ×ˢ Set.univ) ((measurableSet_singleton s).prod MeasurableSet.univ)
    have hlt : (n : ℝ≥0∞) < 2 := by
      rw [← hn, Measure.restrict_apply ((measurableSet_singleton s).prod MeasurableSet.univ)]
      exact hω k s
    have hn1 : n ≤ 1 := by
      have htop : n ≠ ⊤ := by
        intro htop
        subst n
        simp at hlt
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hm] at hlt ⊢
      have hm2 : m < 2 := by exact_mod_cast hlt
      have hm1 : m ≤ 1 := by omega
      exact_mod_cast hm1
    rw [← Measure.restrict_apply ((measurableSet_singleton s).prod MeasurableSet.univ), hn]
    exact_mod_cast hn1
  intro s
  have hUnion : ({s} ×ˢ (Set.univ : Set T)) = ⋃ k, (({s} ×ˢ Set.univ) ∩ A k) := by
    rw [← Set.inter_iUnion]
    simp [A, iUnion_spanningSets]
  have hmono : Monotone (fun k => (({s} ×ˢ Set.univ) ∩ A k : Set (S × T))) := by
    intro m n hmn
    exact Set.inter_subset_inter_right _ (monotone_spanningSets μ hmn)
  rw [hUnion, hmono.measure_iUnion]
  exact iSup_le fun k => hfibre_le k s

/-- Check of `IsExtendedPoissonProcess`: without fixed sites, it is the notion of an ordinary
Poisson process. -/
theorem isExtendedPoissonProcess_iff_isPoissonProcess {ξ : Ω → Measure (S × T)}
    (hξ : IsRandomMeasure ξ P) (h0 : ∀ s, P.bind ξ ({s} ×ˢ Set.univ) = 0) :
    IsExtendedPoissonProcess ξ P ↔ IsPoissonProcess ξ (P.bind ξ) P := by
  have hD : (P.bind ξ).fixedSites = ∅ := fixedSites_eq_empty_of_forall_eq_zero h0
  have hrestrict (ν : Measure (S × T)) :
      ν.restrict ((P.bind ξ).fixedSitesᶜ ×ˢ Set.univ) = ν := by
    rw [hD]
    simp
  constructor
  · intro hExt
    have hcompl := hExt.isPoissonProcess_compl
    simpa only [hrestrict] using hcompl
  · intro hPois
    have hbf : (P.bind ξ).IsBoundedlyFinite :=
      isBoundedlyFinite_of_isPoissonProcess_of_ae_isBoundedlyFinite hPois hξ.ae_isBoundedlyFinite
    let _ : (P.bind ξ).IsBoundedlyFinite := hbf
    have hpt : IsPointProcess ξ P := isPointProcess_of_isPoissonProcess hPois
    have hmarked : IsMarkedPointProcess ξ P :=
      { toIsPointProcess := hpt
        ae_le_one := ae_forall_fibre_le_one hPois h0 }
    have hcompl : IsPoissonProcess
        (fun ω => (ξ ω).restrict ((P.bind ξ).fixedSitesᶜ ×ˢ Set.univ))
        ((P.bind ξ).restrict ((P.bind ξ).fixedSitesᶜ ×ˢ Set.univ)) P := by
      simpa only [hrestrict] using hPois
    exact
      { isMarkedPointProcess := hmarked
        isPoissonProcess_compl := hcompl
        iIndepFun_parts := iIndepFun_parts_of_fixedSites_eq_empty (ξ := ξ) hD }

end Kallenberg.Internal.PointProcesses
