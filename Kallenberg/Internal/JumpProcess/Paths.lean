/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Markov.PathLaws
public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.JumpProcess.Definitions

/-! # Auxiliary results: start of Chapter 13: paths, jump times, laws

Lemmas for the proofs of the statements of `Kallenberg.JumpProcess.Basic`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.JumpProcess

/-! ### The next jump -/

section Paths

variable {S : Type*} {x : ℝ≥0 → S}

/-- The next jump after `s` is at most any later time with another value. -/
theorem nextJump_le {s t : ℝ≥0} (hst : s < t) (h : x t ≠ x s) : nextJump x s ≤ t :=
  (WithTop.isGLB_sInf _).1 ⟨t, ⟨hst, h⟩, rfl⟩

/-- Lower bounds of the next jump after `s`. -/
theorem le_nextJump {s : ℝ≥0} {a : WithTop ℝ≥0} (h : ∀ r : ℝ≥0, s < r → x r ≠ x s → a ≤ r) :
    a ≤ nextJump x s := by
  refine (WithTop.isGLB_sInf _).2 ?_
  rintro _ ⟨r, ⟨hr, hne⟩, rfl⟩
  exact h r hr hne

/-- A path keeps the value `x s` from `s` until the next jump. -/
theorem eq_of_lt_nextJump {s r : ℝ≥0} (hsr : s ≤ r) (h : (r : WithTop ℝ≥0) < nextJump x s) :
    x r = x s := by
  rcases hsr.eq_or_lt with rfl | hlt
  · rfl
  · by_contra hne
    exact absurd (nextJump_le hlt hne) (not_le.2 h)

/-- A path of pure jump type keeps its value for a positive time. -/
theorem lt_nextJump (hx : IsPureJumpPath x) (s : ℝ≥0) : (s : WithTop ℝ≥0) < nextJump x s := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hx.eventually_right s)
  refine lt_of_lt_of_le (WithTop.coe_lt_coe.2 hu) (le_nextJump fun r hr hne ↦ ?_)
  exact WithTop.coe_le_coe.2 (not_lt.1 fun h ↦ hne (hsub ⟨hr, h⟩))

/-- For a path of pure jump type, the next jump is attained. -/
theorem nextJump_eq_coe_iff (hx : IsPureJumpPath x) (s t : ℝ≥0) :
    nextJump x s = t ↔ s < t ∧ x t ≠ x s ∧ ∀ r, s ≤ r → r < t → x r = x s := by
  constructor
  · intro h
    have hst : s < t := WithTop.coe_lt_coe.1 (h ▸ lt_nextJump hx s)
    have hconst : ∀ r, s ≤ r → r < t → x r = x s := fun r hsr hrt ↦
      eq_of_lt_nextJump hsr (h ▸ WithTop.coe_lt_coe.2 hrt)
    refine ⟨hst, fun heq ↦ ?_, hconst⟩
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hx.eventually_right t)
    have hle : (u : WithTop ℝ≥0) ≤ nextJump x s := by
      refine le_nextJump fun r hr hne ↦ WithTop.coe_le_coe.2 (not_lt.1 fun hru ↦ hne ?_)
      rcases lt_trichotomy r t with h1 | rfl | h1
      · exact hconst r hr.le h1
      · exact heq
      · exact (hsub ⟨h1, hru⟩ : x r = x t).trans heq
    rw [h] at hle
    exact absurd (WithTop.coe_le_coe.1 hle) (not_le.2 hu)
  · rintro ⟨hst, hne, hconst⟩
    refine le_antisymm (nextJump_le hst hne) (le_nextJump fun r hr hner ↦ ?_)
    exact WithTop.coe_le_coe.2 (not_lt.1 fun h ↦ hner (hconst r hr.le h))

/-! ### Jump times -/

/-- The first of the jump times is `0`. -/
@[simp] theorem jumpTime_zero (x : ℝ≥0 → S) : jumpTime x 0 = 0 := rfl

/-- After a finite jump time `s`, the next one is `nextJump x s`. -/
theorem jumpTime_succ_of_eq_coe {n : ℕ} {s : ℝ≥0} (h : jumpTime x n = s) :
    jumpTime x (n + 1) = nextJump x s := by
  rw [jumpTime, h]
  rfl

/-- After an infinite jump time, the next one is infinite. -/
theorem jumpTime_succ_of_eq_top {n : ℕ} (h : jumpTime x n = ⊤) : jumpTime x (n + 1) = ⊤ := by
  rw [jumpTime, h]
  rfl

/-- The first jump time is the next jump after `0`. -/
theorem jumpTime_one (x : ℝ≥0 → S) : jumpTime x 1 = nextJump x 0 := jumpTime_succ_of_eq_coe rfl

/-- The jump times of any path are non-decreasing. -/
theorem jumpTime_mono (x : ℝ≥0 → S) : Monotone (jumpTime x) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rcases h : jumpTime x n with _ | s
  · exact (jumpTime_succ_of_eq_top h).ge
  · rw [jumpTime_succ_of_eq_coe h]
    exact le_nextJump fun r hr _ ↦ WithTop.coe_le_coe.2 hr.le

/-- A path is constant between two successive jump times. -/
theorem eq_of_jumpTime_eq_coe {n : ℕ} {s r : ℝ≥0} (h : jumpTime x n = s) (hsr : s ≤ r)
    (hr : (r : WithTop ℝ≥0) < jumpTime x (n + 1)) : x r = x s :=
  eq_of_lt_nextJump hsr (jumpTime_succ_of_eq_coe h ▸ hr)

/-- For a path of pure jump type, the jump times are strictly increasing while finite. -/
theorem lt_jumpTime_succ (hx : IsPureJumpPath x) {n : ℕ} {s : ℝ≥0} (h : jumpTime x n = s) :
    (s : WithTop ℝ≥0) < jumpTime x (n + 1) :=
  jumpTime_succ_of_eq_coe h ▸ lt_nextJump hx s

/-- Check of `jumpTime`: for a path of pure jump type, `τ_{n+1} = t` iff `τ_n` is a finite time
`s < t`, the path is constant on `[s, t)`, and it has another value at `t`. So the jump times are
attained and strictly increasing while finite. -/
theorem jumpTime_succ_eq_coe_iff {x : ℝ≥0 → S} (hx : IsPureJumpPath x) (n : ℕ) (t : ℝ≥0) :
    jumpTime x (n + 1) = t ↔ ∃ s : ℝ≥0, jumpTime x n = s ∧ s < t ∧ x t ≠ x s ∧
      ∀ r, s ≤ r → r < t → x r = x s := by
  constructor
  · intro h
    rcases hn : jumpTime x n with _ | s
    · rw [jumpTime_succ_of_eq_top hn] at h
      exact absurd h WithTop.top_ne_coe
    · exact ⟨s, rfl, (nextJump_eq_coe_iff hx s t).1 (jumpTime_succ_of_eq_coe hn ▸ h)⟩
  · rintro ⟨s, hs, h⟩
    rw [jumpTime_succ_of_eq_coe hs]
    exact (nextJump_eq_coe_iff hx s t).2 h

/-- The jump times of a path of pure jump type exceed every finite time. -/
theorem exists_lt_jumpTime (hx : IsPureJumpPath x) (t : ℝ≥0) :
    ∃ n, (t : WithTop ℝ≥0) < jumpTime x n := by
  by_contra! hle
  have hfin : ∀ n, ∃ s : ℝ≥0, jumpTime x n = s := fun n ↦
    ⟨_, (WithTop.coe_untop _ (ne_top_of_le_ne_top WithTop.coe_ne_top (hle n))).symm⟩
  choose s hs using hfin
  have hlt : ∀ n, s n < s (n + 1) := fun n ↦
    WithTop.coe_lt_coe.1 (hs (n + 1) ▸ lt_jumpTime_succ hx (hs n))
  have hbdd : BddAbove (Set.range s) :=
    ⟨t, by rintro _ ⟨n, rfl⟩; exact WithTop.coe_le_coe.1 (hs n ▸ hle n)⟩
  have hltL : ∀ n, s n < ⨆ k, s k := fun n ↦ (hlt n).trans_le (le_ciSup hbdd (n + 1))
  obtain ⟨a, ha⟩ := hx.eventually_left (⨆ k, s k)
  obtain ⟨b, hb, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (hltL 0)).1 ha
  obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup (show b < ⨆ k, s k from hb)
  have h1 : x (s n) = a := hsub ⟨hn, hltL n⟩
  have h2 : x (s (n + 1)) = a := hsub ⟨hn.trans (hlt n), hltL (n + 1)⟩
  exact ((nextJump_eq_coe_iff hx _ _).1 (jumpTime_succ_of_eq_coe (hs n) ▸ hs (n + 1))).2.1
    (h2.trans h1.symm)

/-- Every time lies in an interval `[τ_n, τ_{n+1})` of a path of pure jump type, where `τ_n = s` is
finite and the path is constant. -/
theorem exists_jumpTime_eq_coe (hx : IsPureJumpPath x) (t : ℝ≥0) :
    ∃ (n : ℕ) (s : ℝ≥0), jumpTime x n = s ∧ s ≤ t ∧ (t : WithTop ℝ≥0) < jumpTime x (n + 1) ∧
      x t = x s := by
  classical
  have hex := exists_lt_jumpTime hx t
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 ↦ ?_
    have h := Nat.find_spec hex
    rw [h0, jumpTime_zero] at h
    exact absurd h (not_lt.2 (WithTop.coe_le_coe.2 zero_le))
  have hlt : (t : WithTop ℝ≥0) < jumpTime x (n + 1) := hn ▸ Nat.find_spec hex
  have hle : jumpTime x n ≤ t := not_lt.1 (Nat.find_min hex (by omega))
  obtain ⟨s, hs, hst⟩ := WithTop.le_coe_iff.1 hle
  exact ⟨n, s, hs, hst, hlt, eq_of_jumpTime_eq_coe hs hst hlt⟩

/-- Check of `IsPureJumpPath` and `jumpTime`: a path is of pure jump type iff every time `t` lies in
an interval `[τ_n, τ_{n+1})`. In particular `τ_n → ∞`: there are finitely many jumps in bounded
time. -/
theorem isPureJumpPath_iff_exists_jumpTime {x : ℝ≥0 → S} :
    IsPureJumpPath x ↔ ∀ t : ℝ≥0, ∃ n, jumpTime x n ≤ t ∧ t < jumpTime x (n + 1) := by
  constructor
  · intro hx t
    obtain ⟨n, s, hs, hst, hlt, _⟩ := exists_jumpTime_eq_coe hx t
    exact ⟨n, hs ▸ WithTop.coe_le_coe.2 hst, hlt⟩
  intro h
  -- if `τ_n = s < t ≤ τ_{n+1}`, the path is constant just before `t`
  have key : ∀ (n : ℕ) (s t : ℝ≥0), jumpTime x n = s → s < t →
      (t : WithTop ℝ≥0) ≤ jumpTime x (n + 1) → ∀ᶠ r in 𝓝[<] t, x r = x s := by
    intro n s t hs hst ht
    filter_upwards [Ioo_mem_nhdsLT hst] with r hr
    exact eq_of_jumpTime_eq_coe hs hr.1.le ((WithTop.coe_lt_coe.2 hr.2).trans_le ht)
  have hjump : ∀ (n : ℕ) (t : ℝ≥0), jumpTime x n = t → ∃ a, ∀ᶠ r in 𝓝[<] t, x r = a := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have h0 : t = 0 := (WithTop.coe_eq_coe.1 (ht : ((0 : ℝ≥0) : WithTop ℝ≥0) = t)).symm
      refine ⟨x 0, ?_⟩
      rw [h0]
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact absurd hr (not_lt.2 (zero_le : (0 : ℝ≥0) ≤ r))
    | succ n ih =>
      intro t ht
      obtain ⟨s, hs, hst⟩ := WithTop.le_coe_iff.1 (ht ▸ jumpTime_mono x n.le_succ)
      rcases hst.eq_or_lt with rfl | hlt
      · exact ih _ hs
      · exact ⟨x s, key n s t hs hlt ht.ge⟩
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨n, hle, hlt⟩ := h t
    obtain ⟨s, hs, hst⟩ := WithTop.le_coe_iff.1 hle
    have hcont : ∀ᶠ r : ℝ≥0 in 𝓝[>] t, (r : WithTop ℝ≥0) < jumpTime x (n + 1) :=
      nhdsWithin_le_nhds (WithTop.continuous_coe.continuousAt.eventually_lt_const hlt)
    filter_upwards [hcont, self_mem_nhdsWithin] with r hr htr
    exact (eq_of_jumpTime_eq_coe hs (hst.trans (le_of_lt htr)) hr).trans
      (eq_of_jumpTime_eq_coe hs hst hlt).symm
  · obtain ⟨n, hle, hlt⟩ := h t
    obtain ⟨s, hs, hst⟩ := WithTop.le_coe_iff.1 hle
    rcases hst.eq_or_lt with rfl | hst
    · exact hjump n _ hs
    · exact ⟨x s, key n s t hs hst hlt.le⟩

/-- For a path of pure jump type, `τ_{n+1} ≤ t` iff two times `u < v ≤ t` with `τ_n ≤ u` have
distinct values; these times can be taken in a given dense set, or equal to `t`. -/
theorem jumpTime_succ_le_iff (hx : IsPureJumpPath x) {D : Set ℝ≥0} (hD : Dense D) (n : ℕ)
    (t : ℝ≥0) : jumpTime x (n + 1) ≤ t ↔
      ∃ u ∈ insert t D, ∃ v ∈ insert t D, u < v ∧ v ≤ t ∧ jumpTime x n ≤ u ∧ x u ≠ x v := by
  constructor
  · intro h
    obtain ⟨t', ht', hle⟩ := WithTop.le_coe_iff.1 h
    obtain ⟨s, hs, hst, hne, hconst⟩ := (jumpTime_succ_eq_coe_iff hx n t').1 ht'
    obtain ⟨u, huD, hu⟩ := hD.exists_between hst
    obtain ⟨v, hvD, htv, hvt, hv⟩ : ∃ v ∈ insert t D, t' ≤ v ∧ v ≤ t ∧ x v = x t' := by
      rcases hle.eq_or_lt with rfl | hlt
      · exact ⟨t', Set.mem_insert _ _, le_rfl, le_rfl, rfl⟩
      · obtain ⟨w, hw, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hx.eventually_right t')
        obtain ⟨v, hvD, hv⟩ := hD.exists_between (lt_min hw hlt)
        exact ⟨v, Set.mem_insert_of_mem _ hvD, hv.1.le, (hv.2.trans_le (min_le_right _ _)).le,
          hsub ⟨hv.1, hv.2.trans_le (min_le_left _ _)⟩⟩
    refine ⟨u, Set.mem_insert_of_mem _ huD, v, hvD, hu.2.trans_le htv, hvt,
      hs ▸ WithTop.coe_le_coe.2 hu.1.le, ?_⟩
    rw [hv, hconst u hu.1.le hu.2]
    exact hne.symm
  · rintro ⟨u, -, v, -, huv, hvt, hu, hne⟩
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨s, hs, hsu⟩ := WithTop.le_coe_iff.1 hu
    have h (r : ℝ≥0) (hsr : s ≤ r) (hrt : r ≤ t) : x r = x s :=
      eq_of_jumpTime_eq_coe hs hsr ((WithTop.coe_le_coe.2 hrt).trans_lt hlt)
    exact hne ((h u hsu (huv.le.trans hvt)).trans (h v (hsu.trans huv.le) hvt).symm)

end Paths

/-! ### Measurability -/

section Measurability

variable {S Ω : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]

/-- The jump times of an adapted process with paths of pure jump type are optional times, for any
filtration, as soon as the diagonal of the state space is measurable. -/
theorem isStoppingTime_jumpTime_of_measurableEq [MeasurableEq S] {X : ℝ≥0 → Ω → S}
    {𝓕 : Filtration ℝ≥0 m} (hX : Adapted 𝓕 X) (hj : ∀ ω, IsPureJumpPath fun t ↦ X t ω) (n : ℕ) :
    IsStoppingTime 𝓕 fun ω ↦ jumpTime (fun t ↦ X t ω) n := by
  induction n with
  | zero => exact isStoppingTime_const 𝓕 0
  | succ n ih =>
    intro t
    obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
    have hc : (insert t D).Countable := hDc.insert t
    have hset : {ω | jumpTime (fun t ↦ X t ω) (n + 1) ≤ t} =
        ⋃ u ∈ insert t D, ⋃ v ∈ insert t D, {ω | u < v ∧ v ≤ t ∧
          jumpTime (fun t ↦ X t ω) n ≤ u ∧ X u ω ≠ X v ω} := by
      ext ω
      simp only [Set.mem_iUnion, exists_prop]
      exact jumpTime_succ_le_iff (hj ω) hD n t
    rw [hset]
    refine MeasurableSet.biUnion hc fun u _ ↦ MeasurableSet.biUnion hc fun v _ ↦ ?_
    by_cases huv : u < v ∧ v ≤ t
    · have hu : Measurable[𝓕 t] (X u) := (hX u).mono (𝓕.mono (huv.1.le.trans huv.2)) le_rfl
      have hv : Measurable[𝓕 t] (X v) := (hX v).mono (𝓕.mono huv.2) le_rfl
      have h1 : MeasurableSet[𝓕 t] {ω | jumpTime (fun t ↦ X t ω) n ≤ u} :=
        𝓕.mono (huv.1.le.trans huv.2) _ (ih u)
      have h2 : MeasurableSet[𝓕 t] {ω | X u ω ≠ X v ω} :=
        (@measurableSet_eq_fun _ _ (𝓕 t) _ _ _ _ hu hv).compl
      convert h1.inter h2 using 1
      ext ω
      exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨huv.1, huv.2, h⟩⟩
    · convert @MeasurableSet.empty _ (𝓕 t) using 1
      exact Set.eq_empty_of_forall_notMem fun ω h ↦ huv ⟨h.1, h.2.1⟩

/-- [kallenberg2021], start of Chapter 13: the jump times of a process are optional. Here all paths
are of pure jump type, and the filtration need not be right-continuous. The states are observable,
since `S` is a Borel space. -/
theorem isStoppingTime_jumpTime {S : Type*} {Ω : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]
    [StandardBorelSpace S] {X : ℝ≥0 → Ω → S} {𝓕 : Filtration ℝ≥0 m} (hX : Adapted 𝓕 X)
    (hj : ∀ ω, IsPureJumpPath fun t ↦ X t ω) (n : ℕ) :
    IsStoppingTime 𝓕 fun ω ↦ jumpTime (fun t ↦ X t ω) n :=
  isStoppingTime_jumpTime_of_measurableEq hX hj n

/-- The jump times of a process with paths of pure jump type are measurable. -/
theorem measurable_jumpTime_process [MeasurableEq S] {X : ℝ≥0 → Ω → S} (hX : ∀ t, Measurable (X t))
    (hj : ∀ ω, IsPureJumpPath fun t ↦ X t ω) (n : ℕ) :
    Measurable fun ω ↦ jumpTime (fun t ↦ X t ω) n :=
  (isStoppingTime_jumpTime_of_measurableEq (𝓕 := ⟨fun _ ↦ m, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩)
    hX hj n).measurable'

/-- Approximation of all times strictly from the right, by measurable maps with countably many
values: the least multiple of `1 / (k + 1)` above `t`. -/
private theorem exists_right_approx : ∃ (c : ℕ → ℕ → ℝ≥0) (v : ℕ → ℝ≥0 → ℕ),
    (∀ k, Measurable (v k)) ∧ ∀ t, Tendsto (fun k ↦ c k (v k t)) atTop (𝓝[>] t) := by
  refine ⟨fun k j ↦ ((j : ℝ≥0) + 1) / ((k : ℝ≥0) + 1), fun k t ↦ ⌊t * ((k : ℝ≥0) + 1)⌋₊,
    fun k ↦ Nat.measurable_floor.comp (measurable_id.mul_const _), fun t ↦ ?_⟩
  have hk (k : ℕ) : (0 : ℝ≥0) < (k : ℝ≥0) + 1 := by positivity
  have hlt (k : ℕ) : t < ((⌊t * ((k : ℝ≥0) + 1)⌋₊ : ℝ≥0) + 1) / ((k : ℝ≥0) + 1) :=
    (lt_div_iff₀ (hk k)).2 (Nat.lt_floor_add_one _)
  have hle (k : ℕ) : ((⌊t * ((k : ℝ≥0) + 1)⌋₊ : ℝ≥0) + 1) / ((k : ℝ≥0) + 1) ≤
      t + 1 / ((k : ℝ≥0) + 1) := by
    rw [div_le_iff₀ (hk k), add_mul, one_div, inv_mul_cancel₀ (hk k).ne']
    exact add_le_add (Nat.floor_le zero_le) le_rfl
  have hlim : Tendsto (fun k : ℕ ↦ t + 1 / ((k : ℝ≥0) + 1)) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  exact tendsto_nhdsWithin_iff.2 ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k ↦ (hlt k).le) hle, .of_forall hlt⟩

/-- A process with paths of pure jump type is jointly measurable in the time and the outcome. The
state space is any measurable space. -/
theorem measurable_uncurry_of_isPureJumpPath {X : ℝ≥0 → Ω → S} (hX : ∀ t, Measurable (X t))
    (hj : ∀ ω, IsPureJumpPath fun t ↦ X t ω) : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2 := by
  obtain ⟨c, v, hv, hlim⟩ := exists_right_approx
  have hu (k : ℕ) : Measurable fun p : ℝ≥0 × Ω ↦ X (c k (v k p.1)) p.2 := by
    have h : Measurable fun q : ℕ × Ω ↦ X (c k q.1) q.2 :=
      measurable_from_prod_countable_right fun j ↦ hX (c k j)
    exact h.comp (((hv k).comp measurable_fst).prodMk measurable_snd)
  intro B hB
  have hset : (fun p : ℝ≥0 × Ω ↦ X p.1 p.2) ⁻¹' B =
      liminf (fun k ↦ (fun p : ℝ≥0 × Ω ↦ X (c k (v k p.1)) p.2) ⁻¹' B) atTop := by
    ext p
    have hev : ∀ᶠ k in atTop, X (c k (v k p.1)) p.2 = X p.1 p.2 :=
      (hlim p.1).eventually ((hj p.2).eventually_right p.1)
    rw [mem_liminf_iff_eventually_mem]
    constructor
    · intro hp
      filter_upwards [hev] with k hk
      change X (c k (v k p.1)) p.2 ∈ B
      rw [hk]
      exact hp
    · intro hp
      obtain ⟨k, hk, hk'⟩ := (hev.and hp).exists
      change X p.1 p.2 ∈ B
      rw [← hk]
      exact hk'
  rw [hset]
  exact MeasurableSet.measurableSet_liminf fun k ↦ hu k hB

/-- The coordinates on the space of paths of pure jump type are measurable. -/
@[local fun_prop]
theorem measurable_pureJumpPath_apply (t : ℝ≥0) : Measurable fun y : PureJumpPath S ↦ y.1 t :=
  (measurable_pi_apply t).comp measurable_subtype_coe

/-- The evaluation `(t, y) ↦ y t` on the space of paths of pure jump type is jointly measurable. The
state space is any measurable space. -/
theorem measurable_pureJumpPath_uncurry :
    Measurable fun p : ℝ≥0 × PureJumpPath S ↦ p.2.1 p.1 :=
  measurable_uncurry_of_isPureJumpPath (X := fun t (y : PureJumpPath S) ↦ y.1 t)
    measurable_pureJumpPath_apply fun y ↦ y.2

/-- The jump times are measurable on the space of paths of pure jump type. -/
theorem measurable_jumpTime [MeasurableEq S] (n : ℕ) :
    Measurable fun y : PureJumpPath S ↦ jumpTime y.1 n :=
  measurable_jumpTime_process (X := fun t (y : PureJumpPath S) ↦ y.1 t)
    measurable_pureJumpPath_apply (fun y ↦ y.2) n

/-- The position at a random time is measurable, for a process with paths of pure jump type. -/
theorem measurable_comp_time_of_isPureJumpPath {X : ℝ≥0 → Ω → S} (hX : ∀ t, Measurable (X t))
    (hj : ∀ ω, IsPureJumpPath fun t ↦ X t ω) {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    Measurable fun ω ↦ X (τ ω) ω :=
  (measurable_uncurry_of_isPureJumpPath hX hj).comp (hτ.prodMk measurable_id)

/-- The position at the `n`-th jump time is measurable on the space of paths of pure jump type. For
fewer than `n` jumps, it is read at the time `d`. -/
theorem measurable_apply_jumpTime [MeasurableEq S] (n : ℕ) (d : ℝ≥0) :
    Measurable fun y : PureJumpPath S ↦ y.1 ((jumpTime y.1 n).untopD d) :=
  measurable_comp_time_of_isPureJumpPath (X := fun t (y : PureJumpPath S) ↦ y.1 t)
    measurable_pureJumpPath_apply (fun y ↦ y.2) ((measurable_jumpTime n).untopD d)

/-- The event that the `n`-th jump time is finite, with a position in `B` at that time, is
measurable. -/
theorem measurableSet_apply_jumpTime_mem [MeasurableEq S] (n : ℕ) {B : Set S} (hB : MeasurableSet B) :
    MeasurableSet {y : PureJumpPath S | ∃ t : ℝ≥0, jumpTime y.1 n = t ∧ y.1 t ∈ B} := by
  have h : {y : PureJumpPath S | ∃ t : ℝ≥0, jumpTime y.1 n = t ∧ y.1 t ∈ B} =
      {y | jumpTime y.1 n = ⊤}ᶜ ∩ (fun y ↦ y.1 ((jumpTime y.1 n).untopD 0)) ⁻¹' B := by
    ext y
    constructor
    · rintro ⟨t, ht, hy⟩
      refine ⟨fun h ↦ WithTop.coe_ne_top (ht.symm.trans h), ?_⟩
      change y.1 ((jumpTime y.1 n).untopD 0) ∈ B
      rwa [ht]
    · rintro ⟨hne, hy⟩
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hne
      refine ⟨t, ht.symm, ?_⟩
      change y.1 ((jumpTime y.1 n).untopD 0) ∈ B at hy
      rwa [← ht] at hy
  rw [h]
  exact ((measurable_jumpTime n) (measurableSet_singleton ⊤)).compl.inter
    (measurable_apply_jumpTime n 0 hB)

end Measurability

/-! ### Laws on the space of paths of pure jump type -/

section Laws

variable {S : Type*} [MeasurableSpace S]

/-- A measure on the space of paths of pure jump type is determined by its image on the product
space. -/
theorem map_subtype_val_injective :
    Function.Injective fun ρ : Measure (PureJumpPath S) ↦ ρ.map Subtype.val := by
  intro ρ ρ' h
  refine Measure.ext fun A hA ↦ ?_
  obtain ⟨B, hB, rfl⟩ := hA
  have h' := congrArg (fun η : Measure (ℝ≥0 → S) ↦ η B) h
  simpa only [Measure.map_apply measurable_subtype_coe hB] using h'

/-- A process with almost surely paths of pure jump type is almost surely equal to a random element
of the space of such paths. -/
theorem exists_measurable_pureJumpPath {Ω : Type*} {m : MeasurableSpace Ω} [Nonempty S]
    {P : Measure Ω} {X : ℝ≥0 → Ω → S} (hX : ∀ t, Measurable (X t))
    (hj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω) :
    ∃ Y : Ω → PureJumpPath S, Measurable Y ∧ ∀ᵐ ω ∂P, (Y ω).1 = fun t ↦ X t ω := by
  classical
  obtain ⟨a⟩ := ‹Nonempty S›
  let N : Set Ω := toMeasurable P {ω | ¬ IsPureJumpPath fun t ↦ X t ω}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : P N = 0 := (measure_toMeasurable _).trans hj
  have hgood {ω : Ω} (hω : ω ∉ N) : IsPureJumpPath fun t ↦ X t ω :=
    not_not.1 fun h ↦ hω (subset_toMeasurable P _ h)
  let Z (ω : Ω) : ℝ≥0 → S := if ω ∈ N then fun _ ↦ a else fun t ↦ X t ω
  have hZ (ω : Ω) : IsPureJumpPath (Z ω) := by
    by_cases hω : ω ∈ N
    · simp only [Z, ite_eq_left hω]
      exact ⟨fun _ ↦ .of_forall fun _ ↦ rfl, fun _ ↦ ⟨a, .of_forall fun _ ↦ rfl⟩⟩
    · simp only [Z, ite_eq_right hω]
      exact hgood hω
  have hZm : Measurable Z :=
    Measurable.ite hN measurable_const (Measurable.of_eval hX)
  refine ⟨fun ω ↦ ⟨Z ω, hZ ω⟩, hZm.subtype_mk, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω
  exact ite_eq_right hω

variable {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}

/-- [kallenberg2021], start of Chapter 13: if for every state `x` there is a Markov process with
transition semigroup `μ`, started from `x`, whose paths are almost surely of pure jump type, then
the laws `P_x` on the space of such paths exist, and form a kernel. The processes may live on
different spaces. -/
theorem exists_isPureJumpFamily (hμ : Kernel.IsTransitionSemigroup μ) {Ω : S → Type*}
    {m : ∀ x, MeasurableSpace (Ω x)} {P : ∀ x, Measure (Ω x)} [∀ x, IsProbabilityMeasure (P x)]
    {𝓕 : ∀ x, Filtration ℝ≥0 (m x)} {X : ∀ x, ℝ≥0 → Ω x → S}
    (hX : ∀ x, HasTransitionKernels (X x) (𝓕 x) (fun s t ↦ μ (t - s)) (P x))
    (h0 : ∀ x, (P x).map (X x 0) = Measure.dirac x)
    (hj : ∀ x, ∀ᵐ ω ∂P x, IsPureJumpPath fun t ↦ X x t ω) :
    ∃ Q : Kernel S (PureJumpPath S), IsPureJumpFamily μ Q := by
  have hXm (x : S) (t : ℝ≥0) : Measurable (X x t) :=
    ((hX x).adapted t).mono ((𝓕 x).le t) le_rfl
  have hY (x : S) : ∃ Y : Ω x → PureJumpPath S, Measurable Y ∧
      ∀ᵐ ω ∂P x, (Y ω).1 = fun t ↦ X x t ω :=
    have : Nonempty S := ⟨x⟩
    exists_measurable_pureJumpPath (hXm x) (hj x)
  choose Y hYm hYX using hY
  have hlaw (x : S) : ((P x).map (Y x)).map Subtype.val = (P x).map fun ω t ↦ X x t ω := by
    rw [Measure.map_map measurable_subtype_coe (hYm x)]
    exact Measure.map_congr (hYX x)
  have hpath (x : S) : IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x)
      (((P x).map (Y x)).map Subtype.val) := by
    rw [hlaw x, ← h0 x]
    exact Kallenberg.Internal.Markov.isPathLaw_map (hX x)
  have hmeas : Measurable fun x ↦ (P x).map (Y x) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    obtain ⟨B, hB, rfl⟩ := hA
    have h := (Measure.measurable_coe hB).comp (Kallenberg.Internal.Markov.pathLaw_mixture hpath).1
    simpa only [Function.comp_def, Measure.map_apply measurable_subtype_coe hB] using h
  exact ⟨⟨fun x ↦ (P x).map (Y x), hmeas⟩, hμ, hpath⟩

/-- The laws `P_x` are determined by the semigroup. -/
theorem IsPureJumpFamily_unique {Q' : Kernel S (PureJumpPath S)} (hQ : IsPureJumpFamily μ Q)
    (hQ' : IsPureJumpFamily μ Q') : Q = Q' := by
  refine Kernel.ext fun x ↦ map_subtype_val_injective (Measure.ext fun A hA ↦ ?_)
  have h := (Kallenberg.Internal.Markov.pathLaw_mixture hQ.isPathLaw).2 _ _ (hQ'.isPathLaw x) A hA
  exact (h.trans (lintegral_dirac' x ((Measure.measurable_coe hA).comp
    (Kallenberg.Internal.Markov.pathLaw_mixture hQ.isPathLaw).1))).symm

/-- The laws `P_x` are probability measures. -/
theorem isMarkovKernel_of_isPureJumpFamily (hQ : IsPureJumpFamily μ Q) : IsMarkovKernel Q where
  isProbabilityMeasure x := by
    have h := (hQ.isPathLaw x).isProbabilityMeasure.measure_univ
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ] at h
    exact ⟨h⟩

/-- Under `P_x`, the path starts from `x`, in law. -/
theorem map_apply_zero_of_isPureJumpFamily (hQ : IsPureJumpFamily μ Q) (x : S) :
    (Q x).map (fun y ↦ y.1 0) = Measure.dirac x := by
  have h := (hQ.isPathLaw x).map_bot
  rwa [Measure.map_map (measurable_pi_apply _) measurable_subtype_coe] at h

/-- [kallenberg2021], start of Chapter 13: a pure jump-type Markov process with initial distribution
`ν` has, on the path space, the law `P_ν = ∫ P_x ν(dx)`. -/
theorem map_path_eq_bind {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → S} {𝓕 : Filtration ℝ≥0 m} (hQ : IsPureJumpFamily μ Q)
    (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P) :
    P.map (fun ω t ↦ X t ω) = ((P.map (X 0)).bind Q).map Subtype.val := by
  refine Measure.ext fun A hA ↦ ?_
  have h := (Kallenberg.Internal.Markov.pathLaw_mixture hQ.isPathLaw).2 (P.map (X 0)) _
    (Kallenberg.Internal.Markov.isPathLaw_map hX) A hA
  rw [Measure.map_apply measurable_subtype_coe hA,
    Measure.bind_apply (measurable_subtype_coe hA) Q.aemeasurable]
  simpa only [Measure.map_apply measurable_subtype_coe hA] using h

end Laws

end Kallenberg.Internal.JumpProcess
