/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Kallenberg.Internal.MarkovProcesses.HomogeneityCharacterizations
public import Kallenberg.Internal.Markov.Shift

/-! # The definitions read on the space of càdlàg paths, and the oscillation after a random time

* Proofs of the checks of `Kallenberg.Markov.HomogeneityChecks` on the space of càdlàg paths: strong
  homogeneity, the strong Markov property and the constant paths.
* `exists_partition_dist_lt`: a separable metric space has a countable measurable partition into
  sets of small diameter.
* `tendsto_measure_inter_oscillation`: the event that a right-continuous path is constant after a
  random time, as a limit of events which bound its oscillation at countably many times. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.MarkovProcesses

/-- The image under `Subtype.val` of a kernel `Q` into the space of càdlàg paths gives to a
measurable set of paths the mass which `Q` gives to its inverse image. -/
theorem map_val_real_apply {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (Q : Kernel S (CadlagPath S)) (x : S) {B : Set (ℝ≥0 → S)} (hB : MeasurableSet B) :
    ((Q.map Subtype.val) x).real B = (Q x).real (Subtype.val ⁻¹' B) := by
  rw [Measure.real, Measure.real, Kernel.map_apply' _ measurable_subtype_coe _ hB]

/-- Check of the use of `Q.map Subtype.val`: the strong Markov property at a finite time may be read
on the space of càdlàg paths, with the laws on that space themselves. -/
theorem hasStrongMarkovAt_map_val_iff {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [TopologicalSpace S] [MeasurableSpace S] {X : ℝ≥0 → Ω → S} {Q : Kernel S (CadlagPath S)} {τ : Ω → ℝ≥0}
    (hX : ∀ ω, IsCadlag fun t ↦ X t ω) {𝓖 : MeasurableSpace Ω} :
    HasStrongMarkovAt X (Q.map Subtype.val) (fun ω ↦ (τ ω : WithTop ℝ≥0)) 𝓖 P ↔
      ∀ B : Set (CadlagPath S), MeasurableSet B →
        P⟦{ω | CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hX ω⟩ ∈ B} | 𝓖⟧ =ᵐ[P]
          fun ω ↦ (Q (X (τ ω) ω)).real B := by
  rw [hasStrongMarkovAt_coe_iff_forall]
  constructor
  · intro h B hB
    change MeasurableSet[MeasurableSpace.comap Subtype.val inferInstance] B at hB
    obtain ⟨B', hB', rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB
    change P⟦(fun ω ↦ shiftPath (τ ω) fun t ↦ X t ω) ⁻¹' B' | 𝓖⟧ =ᵐ[P]
      fun ω ↦ (Q (X (τ ω) ω)).real (Subtype.val ⁻¹' B')
    simpa only [map_val_real_apply Q _ hB'] using h B' hB'
  · intro h B hB
    have h' := h (Subtype.val ⁻¹' B) (measurable_subtype_coe hB)
    change P⟦(fun ω ↦ shiftPath (τ ω) fun t ↦ X t ω) ⁻¹' B | 𝓖⟧ =ᵐ[P]
      fun ω ↦ (Q (X (τ ω) ω)).real (Subtype.val ⁻¹' B) at h'
    simpa only [map_val_real_apply Q _ hB] using h'

/-- Check of the use of `Q.map Subtype.val`: strong homogeneity may be read on the space of càdlàg
paths, with the laws on that space themselves. -/
theorem isStronglyHomogeneousAt_map_val_iff {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [TopologicalSpace S] [MeasurableSpace S] {X : ℝ≥0 → Ω → S} {Q : Kernel S (CadlagPath S)} {τ : Ω → ℝ≥0}
    (hX : ∀ ω, IsCadlag fun t ↦ X t ω) :
    IsStronglyHomogeneousAt X (Q.map Subtype.val) τ P ↔
      ∀ B : Set (CadlagPath S), MeasurableSet B →
        P⟦{ω | CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hX ω⟩ ∈ B} |
            MeasurableSpace.comap (fun ω ↦ X (τ ω) ω) inferInstance⟧ =ᵐ[P]
          fun ω ↦ (Q (X (τ ω) ω)).real B := by
  rw [isStronglyHomogeneousAt_iff_hasStrongMarkovAt_comap]
  exact hasStrongMarkovAt_map_val_iff hX

/-- A càdlàg path is constant precisely when all its values equal one fixed state. -/
theorem mem_constantPaths_iff_exists {S : Type*} [TopologicalSpace S] {x : CadlagPath S} :
    x ∈ CadlagPath.constantPaths S ↔ ∃ a, ∀ t, x.1 t = a :=
  ⟨fun h ↦ ⟨x.1 0, h⟩, fun ⟨_, ha⟩ t ↦ (ha t).trans (ha 0).symm⟩

/-- For `h > 0`, a separable metric space has a countable partition into measurable sets, in which
two points of the same set are at distance less than `h`. The sets may be empty. -/
theorem exists_partition_dist_lt {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] {h : ℝ} (hh : 0 < h) :
    ∃ B : ℕ → Set S, (∀ k, MeasurableSet (B k)) ∧
      Pairwise (fun k l ↦ Disjoint (B k) (B l)) ∧ (⋃ k, B k = Set.univ) ∧
      ∀ k, ∀ x ∈ B k, ∀ y ∈ B k, dist x y < h := by
  obtain ⟨B, hB, hbdd, hdiam, hunion, hdisj⟩ := SeparableSpace.exists_measurable_partition_diam_le S (half_pos hh)
  exact ⟨B, hB, hdisj, hunion, fun k x hx y hy ↦
    ((Metric.dist_le_diam_of_mem (hbdd k) hx hy).trans (hdiam k)).trans_lt (half_lt_self hh)⟩

/-- A dense set of times meets every neighborhood of `t` within the times larger than `t`. -/
private lemma frequently_mem_nhdsWithin_Ioi_of_dense {D : Set ℝ≥0} (hD : Dense D) (t : ℝ≥0) :
    ∃ᶠ q in 𝓝[Set.Ioi t] t, q ∈ D := by
  rw [frequently_nhdsWithin_iff]
  have ht : t ∈ closure (Set.Ioi t) := by
    rw [closure_Ioi]
    exact Set.mem_Ici.2 le_rfl
  have hsub : closure (Set.Ioi t) ⊆ closure (Set.Ioi t ∩ D) :=
    closure_minimal (hD.open_subset_closure_inter isOpen_Ioi) isClosed_closure
  exact (mem_closure_iff_frequently.1 (hsub ht)).mono fun q hq ↦ ⟨hq.2, hq.1⟩

/-- Let `X` have right-continuous paths, let `τ` be a finite random time and let `D` be countable
and dense. The events that `X (τ + q)` stays at distance at most `1 / (j + 1)` from `X τ` for the
`q ∈ D` with `τ + q ≤ n₀ + j` have, on a measurable set `C`, measures which converge as `j → ∞` to
the measure on `C` of the event that the path is constant from time `τ` on. -/
theorem tendsto_measure_inter_oscillation {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    [IsFiniteMeasure P] {X : ℝ≥0 → Ω → S} (hX : ∀ t, Measurable (X t))
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) {τ : Ω → ℝ≥0} (hτ : Measurable τ)
    (n₀ : ℝ≥0) {C : Set Ω} (hC : MeasurableSet C) {D : Set ℝ≥0} (hDcount : D.Countable)
    (hDdense : Dense D) :
    Tendsto (fun j : ℕ ↦ P (C ∩ {ω | ∀ q ∈ D, τ ω + q ≤ n₀ + (j : ℝ≥0) →
      dist (X (τ ω) ω) (X (τ ω + q) ω) ≤ 1 / ((j : ℝ) + 1)})) atTop
      (𝓝 (P (C ∩ {ω | ∀ t, X (τ ω + t) ω = X (τ ω) ω}))) := by
  let E : ℕ → Set Ω := fun j ↦ {ω | ∀ q ∈ D, τ ω + q ≤ n₀ + (j : ℝ≥0) →
    dist (X (τ ω) ω) (X (τ ω + q) ω) ≤ 1 / ((j : ℝ) + 1)}
  let F : Set Ω := {ω | ∀ t, X (τ ω + t) ω = X (τ ω) ω}
  have hXτ : Measurable fun ω ↦ X (τ ω) ω :=
    Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous hX hrc hτ
  have hXq (q : ℝ≥0) : Measurable fun ω ↦ X (τ ω + q) ω :=
    Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous hX hrc (hτ.add_const q)
  have hE (j : ℕ) : MeasurableSet (E j) := by
    have hset : E j = ⋂ q ∈ D, {ω | τ ω + q ≤ n₀ + (j : ℝ≥0) →
        dist (X (τ ω) ω) (X (τ ω + q) ω) ≤ 1 / ((j : ℝ) + 1)} := by
      ext ω
      simp [E]
    rw [hset]
    exact MeasurableSet.biInter hDcount fun q _ ↦
      (measurableSet_le (hτ.add_const q) measurable_const).imp
        (measurableSet_le (hXτ.dist (hXq q)) measurable_const)
  have hanti : Antitone E := by
    intro j k hjk ω hω
    have hε : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.succ_le_succ hjk
    intro q hq hcap
    exact (hω q hq (hcap.trans (by gcongr))).trans hε
  have hinter : (⋂ j, E j) = F := by
    apply Set.Subset.antisymm
    · intro ω hω
      have hωE : ∀ j, ω ∈ E j := Set.mem_iInter.1 hω
      intro t
      rw [← dist_eq_zero, dist_comm (X (τ ω + t) ω) (X (τ ω) ω)]
      apply le_antisymm ?_ dist_nonneg
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
      obtain ⟨k, hk⟩ := exists_nat_gt (τ ω + t)
      let K := max j k
      have hcap : τ ω + t < n₀ + (K : ℝ≥0) := calc
        τ ω + t < (k : ℝ≥0) := hk
        _ ≤ (K : ℝ≥0) := Nat.cast_le.2 (le_max_right j k)
        _ ≤ n₀ + (K : ℝ≥0) := self_le_add_left _ _
      have hadd : ContinuousWithinAt (fun q : ℝ≥0 ↦ τ ω + q) (Set.Ioi t) t :=
        continuousWithinAt_const.add continuousWithinAt_id
      have hmaps : Set.MapsTo (fun q : ℝ≥0 ↦ τ ω + q) (Set.Ioi t) (Set.Ioi (τ ω + t)) :=
        fun q hq ↦ add_lt_add_right hq (τ ω)
      have hlim : Tendsto (fun q ↦ X (τ ω + q) ω) (𝓝[Set.Ioi t] t)
          (𝓝 (X (τ ω + t) ω)) := by
        simpa only [Function.comp_def] using ((hrc ω (τ ω + t)).comp hadd hmaps).tendsto
      have hdlim : Tendsto (fun q ↦ dist (X (τ ω) ω) (X (τ ω + q) ω))
          (𝓝[Set.Ioi t] t) (𝓝 (dist (X (τ ω) ω) (X (τ ω + t) ω))) :=
        tendsto_const_nhds.dist hlim
      have htime : Tendsto (fun q : ℝ≥0 ↦ τ ω + q) (𝓝[Set.Ioi t] t) (𝓝 (τ ω + t)) := by
        simpa only [Function.comp_apply] using hadd.tendsto
      have hcap' : ∀ᶠ q in 𝓝[Set.Ioi t] t, τ ω + q ≤ n₀ + (K : ℝ≥0) :=
        (htime.eventually_lt_const hcap).mono fun _ hq ↦ hq.le
      have hfreq : ∃ᶠ q in 𝓝[Set.Ioi t] t,
          dist (X (τ ω) ω) (X (τ ω + q) ω) ≤ 1 / ((K : ℝ) + 1) :=
        ((frequently_mem_nhdsWithin_Ioi_of_dense hDdense t).and_eventually hcap').mono
          fun q ⟨hqD, hqcap⟩ ↦ hωE K q hqD hqcap
      have hbound : dist (X (τ ω) ω) (X (τ ω + t) ω) ≤ 1 / ((K : ℝ) + 1) :=
        le_of_tendsto_of_frequently hdlim hfreq
      have hεK : (1 : ℝ) / ((K : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.succ_le_succ (le_max_left j k)
      simpa only [zero_add] using (hbound.trans hεK).trans hj.le
    · intro ω hω
      apply Set.mem_iInter.2
      intro j q _ _
      rw [hω q, dist_self]
      positivity
  have hlim := tendsto_measure_iInter_atTop (μ := P) (s := fun j ↦ C ∩ E j)
    (fun j ↦ (hC.inter (hE j)).nullMeasurableSet)
    (fun j k hjk ↦ Set.inter_subset_inter_right C (hanti hjk)) ⟨0, measure_ne_top P _⟩
  have heq : (⋂ j, C ∩ E j) = C ∩ F := by
    rw [← Set.inter_iInter, hinter]
  rw [heq] at hlim
  simpa only [Function.comp_def, E, F] using hlim

end Kallenberg.Internal.MarkovProcesses
