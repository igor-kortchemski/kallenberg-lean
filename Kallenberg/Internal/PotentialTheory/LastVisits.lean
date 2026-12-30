/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
import Kallenberg.Internal.Martingale.HittingTimes
public import Kallenberg.Internal.LocalTime.PointHittingTimes
-- `import all` for the private `mem_closure_of_hittingPos`
import all Kallenberg.Internal.LocalTime.PointHittingTimes
public import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
-- `import all` for the private `domainExitTime_shift_eq_add`
import all Kallenberg.Internal.PotentialTheory.BrownianExitTimes

/-! # Auxiliary results: Last visits and shifts

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.LastExit`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

/-- Check of `lastExitTime`, for every path: the last exit time from `K` is positive iff `K` is hit,
at a positive time, before the exit from `D`. -/
theorem lastExitTime_pos_iff {E : Type*} [TopologicalSpace E] (D K : Set E) (ω : ContinuousPath E) :
    0 < lastExitTime D K ω ↔ hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) K ω < domainExitTime D ω := by
  constructor
  · intro hpos
    obtain ⟨a, ⟨t, ht, rfl⟩, ha0⟩ := lt_sSup_iff.1 hpos
    have ht0 : 0 < t := WithTop.coe_lt_coe.1 ha0
    exact Kallenberg.Internal.Martingale.hittingPos_lt_iff.2 ⟨t, ht0, ht.2, ht.1⟩
  · intro hhit
    obtain ⟨t, ht0, htK, htζ⟩ := Kallenberg.Internal.Martingale.hittingPos_lt_iff.1 hhit
    have hmem : (t : WithTop ℝ≥0) ∈
        (fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) ''
          {t | (t : WithTop ℝ≥0) < domainExitTime D ω ∧ ω.1 t ∈ K} :=
      ⟨t, ⟨htζ, htK⟩, rfl⟩
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 ht0) (le_sSup hmem)

/-- Check of `lastExitTime`, for every path: when the last exit time from a closed set `K ⊆ D` is
positive and finite, it is smaller than the exit time from `D`, the path is then on the boundary of
`K`, and it does not visit `K` between this time and the exit from `D`. -/
theorem lastExitTime_lt_domainExitTime_and_mem_frontier {E : Type*} [TopologicalSpace E] {D K : Set E} (hD : IsOpen D) (hK : IsClosed K)
    (hKD : K ⊆ D) {ω : ContinuousPath E} (h0 : 0 < lastExitTime D K ω) (htop : lastExitTime D K ω < ⊤) :
    lastExitTime D K ω < domainExitTime D ω ∧ ω.1 ((lastExitTime D K ω).untopD 0) ∈ frontier K ∧
      ∀ t : ℝ≥0, lastExitTime D K ω < t → (t : WithTop ℝ≥0) < domainExitTime D ω → ω.1 t ∉ K := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (WithTop.lt_top_iff_ne_top.mp htop)
  have hγeq : lastExitTime D K ω = (r : WithTop ℝ≥0) := hr.symm
  rw [hγeq] at h0 ⊢
  have hrpos : 0 < r := WithTop.coe_lt_coe.1 h0
  have hleft : ∀ r' : ℝ≥0, r' < r → ∃ t : ℝ≥0, r' < t ∧ t ≤ r ∧
      (t : WithTop ℝ≥0) < domainExitTime D ω ∧ ω.1 t ∈ K := by
    intro r' hr'
    have hlt : (r' : WithTop ℝ≥0) < (r : WithTop ℝ≥0) := WithTop.coe_lt_coe.2 hr'
    rw [← hγeq] at hlt
    obtain ⟨a, haS, hra'⟩ := lt_sSup_iff.1 hlt
    obtain ⟨t, ⟨htζ, htK⟩, rfl⟩ := haS
    have hr't : r' < t := WithTop.coe_lt_coe.1 hra'
    have hle : (t : WithTop ℝ≥0) ≤ lastExitTime D K ω := le_sSup ⟨t, ⟨htζ, htK⟩, rfl⟩
    rw [hγeq] at hle
    have htr : t ≤ r := WithTop.coe_le_coe.1 hle
    exact ⟨t, hr't, htr, htζ, htK⟩
  have hnoafter : ∀ t : ℝ≥0, (r : WithTop ℝ≥0) < t →
      (t : WithTop ℝ≥0) < domainExitTime D ω → ω.1 t ∉ K := by
    intro t hγt htζ htK
    have hmem : (t : WithTop ℝ≥0) ∈
        (fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) ''
          {t | (t : WithTop ℝ≥0) < domainExitTime D ω ∧ ω.1 t ∈ K} :=
      ⟨t, ⟨htζ, htK⟩, rfl⟩
    have hle : (t : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0) := by
      rw [← hγeq]
      exact le_sSup hmem
    exact (not_lt_of_ge hle) hγt
  have hKr : ω.1 r ∈ K := by
    have hclosed : IsClosed (ω.1 ⁻¹' K) := hK.preimage ω.2
    have hrcl : r ∈ closure (ω.1 ⁻¹' K) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δR : ℝ≥0 := ⟨ε / 2, by linarith⟩
      have hδRpos : 0 < δR := by
        change (0 : ℝ) < ε / 2
        linarith
      let step : ℝ≥0 := min (r / 2) (δR / 2)
      have hsteppos : 0 < step := lt_min (half_pos hrpos) (half_pos hδRpos)
      have hstepr : step < r := (min_le_left _ _).trans_lt (NNReal.half_lt_self hrpos.ne')
      have hstepδ : step < δR := (min_le_right _ _).trans_lt (NNReal.half_lt_self hδRpos.ne')
      let r' : ℝ≥0 := r - step
      have hr'lt : r' < r := tsub_lt_self hrpos hsteppos
      obtain ⟨t, hr't, htr, -, htK⟩ := hleft r' hr'lt
      refine ⟨t, htK, ?_⟩
      have hsub : r - t < δR := by
        have h1 : r - t < r - r' := tsub_lt_tsub_left_of_le htr hr't
        have h2 : r - r' = step := tsub_tsub_cancel_of_le hstepr.le
        rw [h2] at h1
        exact h1.trans hstepδ
      rw [NNReal.dist_eq]
      have htrR : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast htr
      rw [abs_of_nonneg (sub_nonneg.2 htrR), ← NNReal.coe_sub htr]
      change ((r - t : ℝ≥0) : ℝ) < ε
      have hsubR : ((r - t : ℝ≥0) : ℝ) < (δR : ℝ) := NNReal.coe_lt_coe.2 hsub
      have hδRval : (δR : ℝ) = ε / 2 := rfl
      linarith
    rwa [hclosed.closure_eq] at hrcl
  have hγleζ : (r : WithTop ℝ≥0) ≤ domainExitTime D ω := by
    rw [← hγeq]
    refine sSup_le ?_
    rintro _ ⟨t, ⟨htζ, -⟩, rfl⟩
    exact le_of_lt htζ
  have hγltζ : (r : WithTop ℝ≥0) < domainExitTime D ω := by
    refine lt_of_le_of_ne hγleζ ?_
    intro heq
    have hζr : domainExitTime D ω = (r : WithTop ℝ≥0) := heq.symm
    have hmemcl : ω.1 r ∈ closure Dᶜ := by
      refine Kallenberg.Internal.LocalTime.mem_closure_of_hittingPos (X := fun t (ω : ContinuousPath E) ↦ ω.1 t)
        ω.2.isRightContinuous (B := Dᶜ) (r := r) ?_
      simpa [domainExitTime] using hζr
    rw [hD.isClosed_compl.closure_eq] at hmemcl
    exact hmemcl (hKD hKr)
  have hnotint : ω.1 r ∉ interior K := by
    intro hint
    have hopen : IsOpen (ω.1 ⁻¹' interior K) := isOpen_interior.preimage ω.2
    obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.1 hopen r hint
    let δR : ℝ≥0 := ⟨ε / 2, by linarith⟩
    have hδRpos : 0 < δR := by
      change (0 : ℝ) < ε / 2
      linarith
    have hγltmin : (r : WithTop ℝ≥0) < min (domainExitTime D ω) ((r + δR : ℝ≥0) : WithTop ℝ≥0) := by
      refine lt_min hγltζ ?_
      exact WithTop.coe_lt_coe.2 (lt_add_of_pos_right r hδRpos)
    obtain ⟨x, hγx, hxmin⟩ := exists_between hγltmin
    have hxζ : x < domainExitTime D ω := (lt_min_iff.1 hxmin).1
    have hxrδ : x < ((r + δR : ℝ≥0) : WithTop ℝ≥0) := (lt_min_iff.1 hxmin).2
    have hxlt : x < ⊤ := lt_of_lt_of_le hxζ le_top
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (WithTop.lt_top_iff_ne_top.mp hxlt)
    rw [← ht] at hγx hxmin hxζ hxrδ
    have hrt : r < t := WithTop.coe_lt_coe.1 hγx
    have htrδ : t < r + δR := WithTop.coe_lt_coe.1 hxrδ
    have hsub : t - r < δR := (tsub_lt_iff_left hrt.le).2 htrδ
    have htint : ω.1 t ∈ interior K := by
      refine hball ?_
      rw [Metric.mem_ball, NNReal.dist_eq]
      have htrR : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hrt.le
      rw [abs_of_nonneg (sub_nonneg.2 htrR), ← NNReal.coe_sub hrt.le]
      change ((t - r : ℝ≥0) : ℝ) < ε
      have hsubR : ((t - r : ℝ≥0) : ℝ) < (δR : ℝ) := NNReal.coe_lt_coe.2 hsub
      have hδRval : (δR : ℝ) = ε / 2 := rfl
      linarith
    exact hnoafter t (WithTop.coe_lt_coe.2 hrt) hxζ (interior_subset htint)
  refine ⟨hγltζ, ?_, hnoafter⟩
  exact (mem_frontier_iff_notMem_interior hKr).2 hnotint

namespace LastVisits

/-- For a continuous path `ω` and nonnegative reals `s` and `t`, the last exit time from `K` exceeds
`s + t` iff the path exits `D` after `s` and the shifted path `ω.shift s` has last exit time from
`K` exceeding `t`. -/
theorem add_lt_lastExitTime_iff {E : Type*} [TopologicalSpace E] (D K : Set E) (ω : ContinuousPath E) (s t : ℝ≥0) :
    (↑(s + t) : WithTop ℝ≥0) < lastExitTime D K ω ↔
      (s : WithTop ℝ≥0) < domainExitTime D ω ∧
        (t : WithTop ℝ≥0) < lastExitTime D K (ω.shift s) := by
  constructor
  · intro h
    obtain ⟨a, ⟨r, ⟨hrζ, hrK⟩, rfl⟩, hlt⟩ := lt_sSup_iff.1 h
    have hstr : s + t < r := WithTop.coe_lt_coe.1 hlt
    have hsr : s < r := lt_of_le_of_lt (le_add_right le_rfl) hstr
    have hsζ : (s : WithTop ℝ≥0) < domainExitTime D ω :=
      lt_of_lt_of_le (WithTop.coe_lt_coe.2 hsr) (le_of_lt hrζ)
    have hζeq := domainExitTime_shift_eq_add s ω hsζ
    let u : ℝ≥0 := r - s
    have hsu : s + u = r := add_tsub_cancel_of_le hsr.le
    have htu : t < u := lt_tsub_iff_left.2 hstr
    have hζshift : (u : WithTop ℝ≥0) < domainExitTime D (ω.shift s) := by
      have h1 : ((s + u : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω := by
        rw [hsu]
        exact hrζ
      rw [hζeq, WithTop.coe_add] at h1
      exact (WithTop.add_lt_add_iff_left (x := (s : WithTop ℝ≥0)) (WithTop.coe_ne_top : (s : WithTop ℝ≥0) ≠ ⊤)).1 h1
    have hshiftK : (ω.shift s).1 u ∈ K := by
      change ω.1 (u + s) ∈ K
      rwa [add_comm u s, hsu]
    refine ⟨hsζ, ?_⟩
    have hmem : (u : WithTop ℝ≥0) ∈
        (fun v : ℝ≥0 ↦ (v : WithTop ℝ≥0)) ''
          {v | (v : WithTop ℝ≥0) < domainExitTime D (ω.shift s) ∧ (ω.shift s).1 v ∈ K} :=
      ⟨u, ⟨hζshift, hshiftK⟩, rfl⟩
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 htu) (le_sSup hmem)
  · rintro ⟨hsζ, htshift⟩
    obtain ⟨a, ⟨u, ⟨huζ, huK⟩, rfl⟩, htu'⟩ := lt_sSup_iff.1 htshift
    have htu : t < u := WithTop.coe_lt_coe.1 htu'
    let r : ℝ≥0 := s + u
    have hrζ : (r : WithTop ℝ≥0) < domainExitTime D ω := by
      rw [domainExitTime_shift_eq_add s ω hsζ]
      change ((s : WithTop ℝ≥0) + (u : WithTop ℝ≥0)) <
        (s : WithTop ℝ≥0) + domainExitTime D (ω.shift s)
      exact WithTop.add_lt_add_left (WithTop.coe_ne_top : (s : WithTop ℝ≥0) ≠ ⊤) huζ
    have hrK : ω.1 r ∈ K := by
      change ω.1 (s + u) ∈ K
      rw [add_comm s u]
      exact huK
    have hstr : s + t < r := by
      change s + t < s + u
      calc s + t = t + s := add_comm s t
        _ < u + s := add_lt_add_left htu s
        _ = s + u := add_comm u s
    have hmem : (r : WithTop ℝ≥0) ∈
        (fun v : ℝ≥0 ↦ (v : WithTop ℝ≥0)) ''
          {v | (v : WithTop ℝ≥0) < domainExitTime D ω ∧ ω.1 v ∈ K} :=
      ⟨r, ⟨hrζ, hrK⟩, rfl⟩
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 hstr) (le_sSup hmem)

end LastVisits

end Kallenberg.Internal.PotentialTheory
