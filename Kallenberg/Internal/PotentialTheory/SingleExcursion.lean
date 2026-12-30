/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
-- `import all` for the private `domainExitTime_shift_eq_add`
import all Kallenberg.Internal.PotentialTheory.BrownianExitTimes
public import Kallenberg.Internal.PotentialTheory.CountKernels
public import Kallenberg.Internal.PotentialTheory.ExcursionOrder
-- `import all` for the private `excursionHittingTime_attained`
import all Kallenberg.Internal.PotentialTheory.ExcursionOrder
import Kallenberg.Internal.PotentialTheory.HittingKernelChecks
import Kallenberg.Markov.StrongMarkov
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Auxiliary results: Collapse for identical domains

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.Excursions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

/-- When the hitting time of `K` occurs before the exit from `D`, the last exit time from `K` is the
hitting time plus the last exit time of the shifted path, for a closed set `K ⊆ D`. -/
private lemma lastExitTime_eq_add_shift {E : Type*} [TopologicalSpace E] {D K : Set E}
    (hD : IsOpen D) (hK : IsClosed K) (hKD : K ⊆ D) (ω : ContinuousPath E) {s : ℝ≥0}
    (hs : hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) K ω = (s : WithTop ℝ≥0))
    (hsζ : (s : WithTop ℝ≥0) < domainExitTime D ω) :
    lastExitTime D K ω = (s : WithTop ℝ≥0) + lastExitTime D K (ω.shift s) := by
  have hshiftζ : domainExitTime D ω = (s : WithTop ℝ≥0) + domainExitTime D (ω.shift s) :=
    domainExitTime_shift_eq_add s ω hsζ
  have hsK : ω.1 s ∈ K := by
    have hτ : hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) K ω < domainExitTime D ω := by
      rwa [hs]
    have h0 : excursionHittingTime D D K 0 ω = (s : WithTop ℝ≥0) := by
      unfold excursionHittingTime hittingTimeBeforeExit
      rw [ite_eq_left hτ]
      exact hs
    exact (excursionHittingTime_attained hD le_rfl hK hKD ω 0 s h0).1
  have hle1 : lastExitTime D K ω ≤ (s : WithTop ℝ≥0) + lastExitTime D K (ω.shift s) := by
    refine le_of_forall_lt fun c hc => ?_
    obtain ⟨a, ha, hca⟩ := lt_sSup_iff.1 hc
    obtain ⟨t, ⟨htζ, htK⟩, rfl⟩ := ha
    refine lt_of_lt_of_le hca ?_
    change (t : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0) + lastExitTime D K (ω.shift s)
    by_cases hts : t ≤ s
    · exact (WithTop.coe_le_coe.2 hts).trans le_self_add
    · have hst : s ≤ t := le_of_not_ge hts
      let u : ℝ≥0 := t - s
      have hsu : s + u = t := add_tsub_cancel_of_le hst
      have huζ : (u : WithTop ℝ≥0) < domainExitTime D (ω.shift s) := by
        have h1 : (s : WithTop ℝ≥0) + (u : WithTop ℝ≥0) <
            (s : WithTop ℝ≥0) + domainExitTime D (ω.shift s) := by
          rw [← WithTop.coe_add, hsu, ← hshiftζ]
          exact htζ
        exact (WithTop.add_lt_add_iff_left WithTop.coe_ne_top).1 h1
      have huK : (ω.shift s).1 u ∈ K := by
        change ω.1 (u + s) ∈ K
        rw [add_comm u s, hsu]
        exact htK
      have huL : (u : WithTop ℝ≥0) ≤ lastExitTime D K (ω.shift s) :=
        le_sSup ⟨u, ⟨huζ, huK⟩, rfl⟩
      have ht_eq : (t : WithTop ℝ≥0) = (s : WithTop ℝ≥0) + (u : WithTop ℝ≥0) := by
        rw [← WithTop.coe_add, hsu]
      rw [ht_eq]
      exact add_le_add_right huL _
  have hle2 : (s : WithTop ℝ≥0) + lastExitTime D K (ω.shift s) ≤ lastExitTime D K ω := by
    by_cases htop : lastExitTime D K (ω.shift s) = ⊤
    · rw [htop, WithTop.add_top]
      refine le_of_forall_lt fun c hc => ?_
      obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hc)
      let u : ℝ≥0 := r + 1
      have hu_lt : (u : WithTop ℝ≥0) < lastExitTime D K (ω.shift s) := by
        rw [htop]
        exact WithTop.coe_lt_top u
      have hltL : ((s + u : ℝ≥0) : WithTop ℝ≥0) < lastExitTime D K ω :=
        (LastVisits.add_lt_lastExitTime_iff D K ω s u).2 ⟨hsζ, hu_lt⟩
      have hru : r < s + u := by
        calc r < u := lt_add_of_pos_right r (by norm_num : (0 : ℝ≥0) < 1)
          _ = 0 + u := (zero_add u).symm
          _ ≤ s + u := add_le_add_left (by positivity : (0 : ℝ≥0) ≤ s) u
      exact (WithTop.coe_lt_coe.2 hru).trans hltL
    · obtain ⟨l, hl⟩ := WithTop.ne_top_iff_exists.1 htop
      rw [← hl]
      refine le_of_forall_lt fun c hc => ?_
      have hcf : c ≠ ⊤ := ne_of_lt (hc.trans_le le_top)
      obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.1 hcf
      have hr_lt : r < s + l := by
        have h := hc
        rw [← WithTop.coe_add] at h
        exact WithTop.coe_lt_coe.1 h
      by_cases hsr : s ≤ r
      · let u : ℝ≥0 := r - s
        have hsu : s + u = r := add_tsub_cancel_of_le hsr
        have hu_lt_l : u < l := by
          exact (tsub_lt_iff_left hsr).2 hr_lt
        have hu_lt : (u : WithTop ℝ≥0) < lastExitTime D K (ω.shift s) := by
          rw [← hl]
          exact WithTop.coe_lt_coe.2 hu_lt_l
        have hltL : ((s + u : ℝ≥0) : WithTop ℝ≥0) < lastExitTime D K ω :=
          (LastVisits.add_lt_lastExitTime_iff D K ω s u).2 ⟨hsζ, hu_lt⟩
        rwa [hsu] at hltL
      · have hrs : r < s := lt_of_not_ge hsr
        have hsL : (s : WithTop ℝ≥0) ≤ lastExitTime D K ω :=
          le_sSup ⟨s, ⟨hsζ, hsK⟩, rfl⟩
        exact (WithTop.coe_lt_coe.2 hrs).trans_le hsL
  exact le_antisymm hle1 hle2

namespace SingleExcursion

/-- For an open set `D`, a closed set `K ⊆ D` and every continuous path `ω`, the first quitting time
is finite iff the last exit time is positive and finite; when the last exit time is positive, the
first quitting time equals it. -/
theorem first {E : Type*} [TopologicalSpace E] {D K : Set E}
    (hD : IsOpen D) (hK : IsClosed K) (hKD : K ⊆ D) (ω : ContinuousPath E) :
    (excursionQuittingTime D D K 0 ω < ⊤ ↔ 0 < lastExitTime D K ω ∧ lastExitTime D K ω < ⊤) ∧
      (0 < lastExitTime D K ω → excursionQuittingTime D D K 0 ω = lastExitTime D K ω) := by
  have hpos : 0 < lastExitTime D K ω ↔
      hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) K ω < domainExitTime D ω :=
    lastExitTime_pos_iff D K ω
  have hquit (hτ : hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) K ω < domainExitTime D ω) :
      excursionQuittingTime D D K 0 ω = lastExitTime D K ω := by
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt (hτ.trans_le le_top))
    have hsζ : (s : WithTop ℝ≥0) < domainExitTime D ω := by
      rw [hs]
      exact hτ
    unfold excursionQuittingTime
    change iteratedTime ContinuousPath.shift (hittingTimeBeforeExit D K) (lastExitTime D K) ω = _
    have hhit_eq : hittingTimeBeforeExit D K ω = (s : WithTop ℝ≥0) := by
      unfold hittingTimeBeforeExit
      rw [ite_eq_left hτ]
      exact hs.symm
    rw [iteratedTime_of_eq_coe _ _ (x := ω) (t := s) hhit_eq]
    exact (lastExitTime_eq_add_shift hD hK hKD ω hs.symm hsζ).symm
  constructor
  · constructor
    · intro hlt
      have hτ : hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) K ω < domainExitTime D ω := by
        by_contra h
        have hhit : hittingTimeBeforeExit D K ω = ⊤ := by
          unfold hittingTimeBeforeExit
          exact ite_eq_right h
        have hq : excursionQuittingTime D D K 0 ω = ⊤ := by
          unfold excursionQuittingTime
          change iteratedTime ContinuousPath.shift (hittingTimeBeforeExit D K) (lastExitTime D K) ω = ⊤
          exact iteratedTime_of_eq_top _ _ hhit
        exact (ne_of_lt hlt) hq
      refine ⟨hpos.mpr hτ, ?_⟩
      rwa [hquit hτ] at hlt
    · rintro ⟨hL, hLtop⟩
      have hτ := hpos.mp hL
      rwa [hquit hτ]
  · intro hL
    exact hquit (hpos.mp hL)

end SingleExcursion

/-- At the `j`-th hitting time with `j ≥ 1` in the single-domain excursion sequence, the hitting
time is infinite for every path. -/
private lemma excursionHittingTime_succ_eq_top {E : Type*} [TopologicalSpace E] {D K : Set E}
    (hD : IsOpen D) (hK : IsClosed K) (hKD : K ⊆ D) (ω : ContinuousPath E) (j : ℕ) :
    excursionHittingTime D D K (j + 1) ω = ⊤ := by
  by_cases hτj_top : excursionHittingTime D D K j ω = ⊤
  · change iteratedTime ContinuousPath.shift (excursionQuittingTime D D K j)
        (hittingTimeBeforeExit D K) ω = ⊤
    have hq : excursionQuittingTime D D K j ω = ⊤ := by
      unfold excursionQuittingTime
      exact iteratedTime_of_eq_top _ _ hτj_top
    exact iteratedTime_of_eq_top _ _ hq
  · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hτj_top
    have hτj_eq : excursionHittingTime D D K j ω = (s : WithTop ℝ≥0) := hs.symm
    obtain ⟨-, hsζ⟩ := excursionHittingTime_attained hD le_rfl hK hKD ω j s hτj_eq
    have hσ : (iteratedTime ContinuousPath.shift (excursionHittingTime D D K j)
        (domainExitTime D)) ω = domainExitTime D ω := by
      rw [iteratedTime_of_eq_coe _ _ (x := ω) (t := s) hτj_eq]
      exact (domainExitTime_shift_eq_add s ω hsζ).symm
    obtain ⟨-, -, -, h4⟩ := ExcursionOrder.block hD le_rfl hK hKD ω j
    by_contra hne
    have hlt : excursionHittingTime D D K (j + 1) ω < ⊤ :=
      WithTop.lt_top_iff_ne_top.mpr hne
    obtain ⟨t, hσt, htζ, -⟩ := (h4 ⊤).1 hlt
    rw [hσ] at hσt
    exact not_lt_of_ge htζ.le hσt

/-- If the `j`-th hitting time is infinite, so is the `j`-th quitting time. -/
private lemma excursionQuittingTime_eq_top_of_hittingTime_eq_top {E : Type*} [TopologicalSpace E]
    {D D' K : Set E} {j : ℕ} {ω : ContinuousPath E}
    (h : excursionHittingTime D D' K j ω = ⊤) :
    excursionQuittingTime D D' K j ω = ⊤ := by
  unfold excursionQuittingTime
  exact iteratedTime_of_eq_top _ _ h

variable {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}

/-- Check of the extended kernels: for `D' = D` they are the hitting kernel `H_K^D` and the quitting
kernel `L_K^D`. -/
theorem extendedHittingKernel_self_and_extendedQuittingKernel_self
    (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))))
    (hD : IsOpen D) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsClosed K) (hKD : K ⊆ D) :
    extendedHittingKernel Q D D K = hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) K ∧
      extendedQuittingKernel Q D D K = quittingKernel Q D K := by
  let X : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ ω.1 t
  let τ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 := hittingPos X K
  have hmeas : MeasurableSet {ω | τ ω < domainExitTime D ω} ∧
      Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.1 ((τ ω).untopD 0) := by
    have h := measurableSet_hittingPos_lt_domainExitTime_and_measurable_eval hD hK
    rwa [Set.inter_eq_left.mpr hKD] at h
  have hhitKernel : hittingKernel Q X (domainExitTime D) K = hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) K := rfl
  constructor
  · refine Kernel.ext fun x => Measure.ext fun A hA => ?_
    have happly := (extendedHittingKernel_apply_and_extendedQuittingKernel_apply Q hD hD hK x hA).1
    rw [happly, tsum_eq_zero_add' ENNReal.summable]
    have h0 : Q x {ω | excursionHittingTime D D K 0 ω < ⊤ ∧
        ω.1 ((excursionHittingTime D D K 0 ω).untopD 0) ∈ A} =
        Q x {ω | τ ω < domainExitTime D ω ∧ ω.1 ((τ ω).untopD 0) ∈ A} := by
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq]
      by_cases hτ : τ ω < domainExitTime D ω
      · have heq : excursionHittingTime D D K 0 ω = τ ω := by
          unfold excursionHittingTime hittingTimeBeforeExit
          exact ite_eq_left hτ
        rw [heq]
        exact ⟨fun hmem => ⟨hτ, hmem.2⟩, fun hmem => ⟨hτ.trans_le le_top, hmem.2⟩⟩
      · have heq : excursionHittingTime D D K 0 ω = ⊤ := by
          unfold excursionHittingTime hittingTimeBeforeExit
          exact ite_eq_right hτ
        rw [heq]
        simp [hτ]
    have hsucc : ∀ k : ℕ, Q x {ω | excursionHittingTime D D K (k + 1) ω < ⊤ ∧
        ω.1 ((excursionHittingTime D D K (k + 1) ω).untopD 0) ∈ A} = 0 := by
      intro k
      have hset : {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
          excursionHittingTime D D K (k + 1) ω < ⊤ ∧
            ω.1 ((excursionHittingTime D D K (k + 1) ω).untopD 0) ∈ A} = ∅ := by
        ext ω
        simp [excursionHittingTime_succ_eq_top hD hK hKD ω k]
      rw [hset]
      simp
    have htsum_succ : (∑' k : ℕ, Q x {ω | excursionHittingTime D D K (k + 1) ω < ⊤ ∧
        ω.1 ((excursionHittingTime D D K (k + 1) ω).untopD 0) ∈ A}) = 0 := by
      have hfun : (fun k : ℕ => Q x {ω | excursionHittingTime D D K (k + 1) ω < ⊤ ∧
          ω.1 ((excursionHittingTime D D K (k + 1) ω).untopD 0) ∈ A}) = fun _ => 0 :=
        funext hsucc
      rw [hfun, tsum_zero]
    rw [h0, htsum_succ, add_zero]
    rw [← hhitKernel, hittingKernel_apply_of_measurable Q hmeas.1 hmeas.2 x,
      Measure.map_apply hmeas.2 hA, Measure.restrict_apply (hmeas.2 hA)]
    congr 1
    ext ω
    simp [X, τ, and_comm]
  · refine Kernel.ext fun x => Measure.ext fun A hA => ?_
    have happly := (extendedHittingKernel_apply_and_extendedQuittingKernel_apply Q hD hD hK x hA).2
    rw [happly, tsum_eq_zero_add' ENNReal.summable]
    have h0 : Q x {ω | excursionQuittingTime D D K 0 ω < ⊤ ∧
        ω.1 ((excursionQuittingTime D D K 0 ω).untopD 0) ∈ A} =
        Q x {ω | 0 < lastExitTime D K ω ∧ lastExitTime D K ω < ⊤ ∧
          ω.1 ((lastExitTime D K ω).untopD 0) ∈ A} := by
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq]
      have hfirst := SingleExcursion.first hD hK hKD ω
      constructor
      · rintro ⟨hlt, hmem⟩
        have hpos := hfirst.1.mp hlt
        have heq := hfirst.2 hpos.1
        refine ⟨hpos.1, hpos.2, ?_⟩
        rw [heq] at hmem
        exact hmem
      · rintro ⟨hpos, htop, hmem⟩
        have heq := hfirst.2 hpos
        refine ⟨hfirst.1.mpr ⟨hpos, htop⟩, ?_⟩
        rwa [heq]
    have hsucc : ∀ k : ℕ, Q x {ω | excursionQuittingTime D D K (k + 1) ω < ⊤ ∧
        ω.1 ((excursionQuittingTime D D K (k + 1) ω).untopD 0) ∈ A} = 0 := by
      intro k
      have hset : {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
          excursionQuittingTime D D K (k + 1) ω < ⊤ ∧
            ω.1 ((excursionQuittingTime D D K (k + 1) ω).untopD 0) ∈ A} = ∅ := by
        ext ω
        have htop : excursionHittingTime D D K (k + 1) ω = ⊤ :=
          excursionHittingTime_succ_eq_top hD hK hKD ω k
        have hqtop : excursionQuittingTime D D K (k + 1) ω = ⊤ :=
          excursionQuittingTime_eq_top_of_hittingTime_eq_top htop
        simp [hqtop]
      rw [hset]
      simp
    have htsum_succ : (∑' k : ℕ, Q x {ω | excursionQuittingTime D D K (k + 1) ω < ⊤ ∧
        ω.1 ((excursionQuittingTime D D K (k + 1) ω).untopD 0) ∈ A}) = 0 := by
      have hfun : (fun k : ℕ => Q x {ω | excursionQuittingTime D D K (k + 1) ω < ⊤ ∧
          ω.1 ((excursionQuittingTime D D K (k + 1) ω).untopD 0) ∈ A}) = fun _ => 0 :=
        funext hsucc
      rw [hfun, tsum_zero]
    rw [h0, htsum_succ, add_zero]
    exact (quittingKernel_apply Q hD hK x hA).symm

end Kallenberg.Internal.PotentialTheory
