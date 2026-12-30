/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Compensator.RandomMeasureDefinitions
public import Kallenberg.Internal.Compensator.PredictableSigmaField
public import Kallenberg.Internal.Compensator.TimeProcesses
public import Kallenberg.Internal.Compensator.DefinitionChecks
public import Kallenberg.Martingale.OptionalTimes
public import Kallenberg.Martingale.ContinuousTime
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # Auxiliary results ([kallenberg2021], 10.13)

Lemmas for the proofs of the statements of `Kallenberg.Compensator.PredictableCriteria`. -/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.style.longFile 0

namespace Kallenberg.Internal.Compensator

section Paths

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The untop of a finite `WithTop` value is the value itself. -/
@[local simp] private lemma node_untopA_coe (x : ℝ≥0) : ((x : WithTop ℝ≥0)).untopA = x := by
  rw [WithTop.untopA_eq_untop (WithTop.coe_ne_top)]
  rfl

/-- The Stieltjes measure of an increasing process gives `A q` to `(0, q] ∪ {0} = Iic q`. -/
private lemma node_pathMeasure_Iic {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A) (ω : Ω) (q : ℝ≥0) :
    pathMeasure (fun t ↦ A t ω) (Set.Iic q) = ENNReal.ofReal (A q ω) := by
  have hspec := pathMeasure_spec (hA.mono ω) (hA.isRightContinuous ω)
  have hset : Set.Iic q = ({0} : Set ℝ≥0) ∪ Set.Ioc 0 q := by
    ext y
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · intro hy
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ y) with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨h, hy⟩
    · rintro (rfl | ⟨_, hy⟩)
      · exact zero_le
      · exact hy
  have hdisj : Disjoint ({0} : Set ℝ≥0) (Set.Ioc 0 q) := by
    rw [Set.disjoint_left]
    intro y hy0 hy
    rw [Set.mem_singleton_iff] at hy0
    exact (ne_of_gt hy.1) hy0
  rw [hset, measure_union hdisj measurableSet_Ioc, hspec.2.1 0, pathJump_zero,
    ENNReal.ofReal_zero, zero_add, hspec.1 0 q, hA.zero ω, sub_zero]

/-- The Stieltjes measure of an increasing process has no mass at `0`. -/
private lemma node_pathMeasure_zero {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A) (ω : Ω) :
    pathMeasure (fun t ↦ A t ω) {0} = 0 := by
  have hspec := pathMeasure_spec (hA.mono ω) (hA.isRightContinuous ω)
  rw [hspec.2.1 0, pathJump_zero, ENNReal.ofReal_zero]

/-- The path measure of `{t | t ≤ ρ ω}` is the terminal value of the stopped process. -/
private lemma node_pathMeasure_le_withTop_eq_terminalValue {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A)
    (ρ : Ω → WithTop ℝ≥0) (ω : Ω) :
    pathMeasure (fun t ↦ A t ω) {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ ρ ω} =
      terminalValue (stoppedProcess A ρ) ω := by
  cases hρ : ρ ω with
  | top =>
    have hset : {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)} = Set.univ := by
      ext t
      exact ⟨fun _ => Set.mem_univ _, fun _ => show (t : WithTop ℝ≥0) ≤ ⊤ from le_top⟩
    rw [hset]
    have hspec := pathMeasure_spec (hA.mono ω) (hA.isRightContinuous ω)
    rw [hspec.2.2]
    unfold terminalValue
    congr 1
    funext t
    rw [hA.zero ω, sub_zero]
    have hmin : min (t : WithTop ℝ≥0) (ρ ω) = (t : WithTop ℝ≥0) := by
      rw [hρ]
      exact min_eq_left le_top
    simp only [stoppedProcess, hmin, node_untopA_coe]
  | coe r =>
    have hset : {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0)} = Set.Iic r := by
      ext t
      exact WithTop.coe_le_coe
    rw [hset, node_pathMeasure_Iic hA ω r]
    unfold terminalValue
    symm
    refine le_antisymm ?_ ?_
    · refine iSup_le fun t => ?_
      have hmono : A (min t r) ω ≤ A r ω := hA.mono ω (min_le_right t r)
      have hstop : stoppedProcess A ρ t ω = A (min t r) ω := by
        simp only [stoppedProcess, hρ, ← WithTop.coe_min, node_untopA_coe]
      rw [hstop]
      exact ENNReal.ofReal_le_ofReal hmono
    · refine le_iSup_of_le r ?_
      have hstop : stoppedProcess A ρ r ω = A r ω := by
        simp only [stoppedProcess, hρ, min_self, node_untopA_coe]
      rw [hstop]

/-- Stopping an increasing process at an earlier stopping time increases its terminal value. -/
private lemma node_terminalValue_stoppedProcess_mono {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A)
    {σ τ : Ω → WithTop ℝ≥0} (hστ : ∀ ω, σ ω ≤ τ ω) (ω : Ω) :
    terminalValue (stoppedProcess A σ) ω ≤ terminalValue (stoppedProcess A τ) ω := by
  unfold terminalValue
  refine iSup_le fun t => ?_
  have hmin : min (t : WithTop ℝ≥0) (σ ω) ≤ min (t : WithTop ℝ≥0) (τ ω) :=
    min_le_min_left _ (hστ ω)
  have hnt : min (t : WithTop ℝ≥0) (τ ω) ≠ ⊤ := by
    exact ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) (min_le_left _ _)
  have hle_untop : (min (t : WithTop ℝ≥0) (σ ω)).untopA ≤
      (min (t : WithTop ℝ≥0) (τ ω)).untopA :=
    WithTop.untopA_mono (x := min (t : WithTop ℝ≥0) (τ ω))
      (y := min (t : WithTop ℝ≥0) (σ ω)) hnt hmin
  have hle : stoppedProcess A σ t ω ≤ stoppedProcess A τ t ω := hA.mono ω hle_untop
  exact (ENNReal.ofReal_le_ofReal hle).trans
    (le_iSup (fun t => ENNReal.ofReal (stoppedProcess A τ t ω)) t)

/-- Stopping an increasing process at an earlier stopping time preserves integrability of its limit.
-/
private lemma node_hasIntegrableLimit_stoppedProcess_of_le {P : Measure Ω} {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) {σ τ : Ω → WithTop ℝ≥0} (hστ : ∀ ω, σ ω ≤ τ ω)
    (hint : HasIntegrableLimit P (stoppedProcess A τ)) :
    HasIntegrableLimit P (stoppedProcess A σ) := by
  unfold HasIntegrableLimit at hint ⊢
  exact lt_of_le_of_lt (lintegral_mono fun ω => node_terminalValue_stoppedProcess_mono hA hστ ω) hint

end Paths

section Regularity

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A stopped real process with right-continuous paths and a bounded stopping time is measurable at
a fixed time. -/
private lemma node_measurable_stoppedProcess_of_rightContinuous {X : ℝ≥0 → Ω → ℝ}
    (hXa : Adapted 𝓕 X) (hXrc : ∀ ω, IsRightContinuous fun t ↦ X t ω)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ) (t : ℝ≥0) :
    Measurable[𝓕 t] (stoppedProcess X ρ t) := by
  let τρ : Ω → WithTop ℝ≥0 := fun ω ↦ min (ρ ω) (t : WithTop ℝ≥0)
  have hτρ : IsStoppingTime 𝓕 τρ := hρ.min_const t
  let τval : Ω → ℝ≥0 := fun ω ↦ (τρ ω).untopA
  have hτmeas : Measurable[𝓕 t] τval :=
    (hτρ.measurable_of_le (fun ω => min_le_right _ _)).untopA
  have hτval_le : ∀ ω, τval ω ≤ t := by
    intro ω
    change (τρ ω).untopA ≤ t
    exact (WithTop.untopA_le_iff (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t))
      (min_le_right _ _))).mpr (min_le_right _ _)
  let qv : ℕ → Ω → ℝ≥0 := fun n ω =>
    min t (((⌊(2 : ℝ≥0) ^ n * τval ω⌋₊ + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n)
  have hstep_meas (n : ℕ) : Measurable[𝓕 t] fun ω ↦ X (qv n ω) ω := by
    let T : Ω → ℕ := fun ω ↦ ⌊(2 : ℝ≥0) ^ n * τval ω⌋₊ + 1
    have hT : Measurable[𝓕 t] T :=
      (Nat.measurable_floor.comp (hτmeas.const_mul ((2 : ℝ≥0) ^ n))).add_const 1
    let q : ℕ → ℝ≥0 := fun m ↦ min t ((m : ℝ≥0) / (2 : ℝ≥0) ^ n)
    have hf (m : ℕ) : Measurable[𝓕 t] fun ω ↦ X (q m) ω := by
      have hqle : q m ≤ t := min_le_left _ _
      exact (hXa (q m)).mono (𝓕.mono hqle) le_rfl
    have hp (m : ℕ) : MeasurableSet[𝓕 t] {ω | T ω = m} :=
      hT (measurableSet_singleton m)
    let h_ex : ∀ ω, ∃ m : ℕ, T ω = m := fun ω => ⟨T ω, rfl⟩
    have hfind : Measurable[𝓕 t] fun ω ↦ X (q (Nat.find (h_ex ω))) ω :=
      Measurable.find (f := fun m ω ↦ X (q m) ω) hf hp h_ex
    have hfun_eq : (fun ω ↦ X (q (Nat.find (h_ex ω))) ω) = (fun ω ↦ X (qv n ω) ω) := by
      funext ω
      have hspec : T ω = Nat.find (h_ex ω) := Nat.find_spec (h_ex ω)
      have hqv_eq : qv n ω = q (Nat.find (h_ex ω)) := by
        simp only [q, qv, T]
        rw [← hspec]
      rw [hqv_eq]
    rw [hfun_eq] at hfind
    exact hfind
  have hconv (ω : Ω) : Tendsto (fun n => X (qv n ω) ω) atTop (𝓝 (X (τval ω) ω)) := by
    have hq_ge (n : ℕ) : τval ω ≤ qv n ω := by
      have hle_t : τval ω ≤ t := hτval_le ω
      have hfloor : (2 : ℝ≥0) ^ n * τval ω <
          ((⌊(2 : ℝ≥0) ^ n * τval ω⌋₊ + 1 : ℕ) : ℝ≥0) := by
        exact_mod_cast Nat.lt_floor_add_one ((2 : ℝ≥0) ^ n * τval ω)
      have hdiv : τval ω < ((⌊(2 : ℝ≥0) ^ n * τval ω⌋₊ + 1 : ℕ) : ℝ≥0) /
          (2 : ℝ≥0) ^ n := by
        rw [lt_div_iff₀ (by positivity)]
        simpa [mul_comm] using hfloor
      exact le_min hle_t (le_of_lt hdiv)
    have hq_le (n : ℕ) : qv n ω ≤ τval ω + (1 / 2 : ℝ≥0) ^ n := by
      have hfloor_le : (((⌊(2 : ℝ≥0) ^ n * τval ω⌋₊ + 1 : ℕ) : ℝ≥0) /
          (2 : ℝ≥0) ^ n) ≤ τval ω + 1 / (2 : ℝ≥0) ^ n := by
        rw [div_le_iff₀ (by positivity)]
        have hlt : ((⌊(2 : ℝ≥0) ^ n * τval ω⌋₊ : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ n * τval ω :=
          Nat.floor_le (by positivity)
        calc
          ((⌊(2 : ℝ≥0) ^ n * τval ω⌋₊ + 1 : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ n * τval ω + 1 := by
            push_cast
            exact add_le_add hlt le_rfl
          _ = (τval ω + 1 / (2 : ℝ≥0) ^ n) * (2 : ℝ≥0) ^ n := by
            field_simp [show (2 : ℝ≥0) ^ n ≠ 0 by positivity]
      calc
        qv n ω ≤ ((⌊(2 : ℝ≥0) ^ n * τval ω⌋₊ + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n := min_le_right _ _
        _ ≤ τval ω + 1 / (2 : ℝ≥0) ^ n := hfloor_le
        _ = τval ω + (1 / 2 : ℝ≥0) ^ n := by
          congr 1
          rw [one_div_pow]
    have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 0) :=
      NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    have hq_tend : Tendsto (fun n => qv n ω) atTop (𝓝 (τval ω)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hq_ge hq_le
      have hconst : Tendsto (fun _ : ℕ => τval ω) atTop (𝓝 (τval ω)) := tendsto_const_nhds
      simpa using hconst.add hpow
    have h5 : ContinuousWithinAt (fun s : ℝ≥0 ↦ X s ω) (Set.Ici (τval ω)) (τval ω) :=
      continuousWithinAt_Ioi_iff_Ici.1 (hXrc ω (τval ω))
    exact h5.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hq_tend, Filter.Eventually.of_forall hq_ge⟩)
  have hfun_eq : stoppedProcess X ρ t = fun ω => X (τval ω) ω := by
    funext ω
    simp only [stoppedProcess]
    have hmin : (min (t : WithTop ℝ≥0) (ρ ω)).untopA = τval ω := by
      simp only [τval, τρ, min_comm]
    rw [hmin]
  rw [hfun_eq]
  exact @measurable_of_tendsto_metrizable Ω ℝ (𝓕 t) _ _ _ _
    (fun n ω => X (qv n ω) ω) (fun ω => X (τval ω) ω)
    (fun n => hstep_meas n) (tendsto_pi_nhds.2 fun ω => hconv ω)

/-- A right-continuous adapted real process stopped at a stopping time is strongly adapted. -/
private lemma node_stronglyAdapted_stoppedProcess_of_rightContinuous {X : ℝ≥0 → Ω → ℝ}
    (hXa : Adapted 𝓕 X) (hXrc : ∀ ω, IsRightContinuous fun t ↦ X t ω)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ) :
    StronglyAdapted 𝓕 (stoppedProcess X ρ) := by
  intro t
  exact (node_measurable_stoppedProcess_of_rightContinuous hXa hXrc hρ t).stronglyMeasurable

/-- Stopping a right-continuous path at a random time preserves right-continuity. -/
private lemma node_isRightContinuous_stoppedProcess {x : ℝ≥0 → ℝ} (hx : IsRightContinuous x)
    (τ : WithTop ℝ≥0) :
    IsRightContinuous fun t : ℝ≥0 => x (min (t : WithTop ℝ≥0) τ).untopA := by
  intro a
  by_cases h : τ ≤ (a : WithTop ℝ≥0)
  · have hev : (fun t : ℝ≥0 => x (min (t : WithTop ℝ≥0) τ).untopA) =ᶠ[𝓝[>] a]
        fun _ => x τ.untopA := by
      filter_upwards [self_mem_nhdsWithin (s := Set.Ioi a)] with t ht
      have h1 : τ ≤ (t : WithTop ℝ≥0) := h.trans (WithTop.coe_le_coe.mpr ht.le)
      rw [min_eq_right h1]
    have ha : x (min (a : WithTop ℝ≥0) τ).untopA = x τ.untopA := by
      rw [min_eq_right h]
    exact (continuousWithinAt_const).congr_of_eventuallyEq hev ha
  · have ha : (a : WithTop ℝ≥0) < τ := lt_of_not_ge h
    have hev : (fun t : ℝ≥0 => x (min (t : WithTop ℝ≥0) τ).untopA) =ᶠ[𝓝[>] a]
        fun t : ℝ≥0 => x t := by
      have hopen : IsOpen {t : ℝ≥0 | (t : WithTop ℝ≥0) < τ} :=
        isOpen_Iio.preimage WithTop.continuous_coe
      have hmem : {t : ℝ≥0 | (t : WithTop ℝ≥0) < τ} ∈ 𝓝 a := hopen.mem_nhds ha
      filter_upwards [nhdsWithin_le_nhds hmem] with t ht
      rw [min_eq_left ht.le, node_untopA_coe]
    have haeq : x (min (a : WithTop ℝ≥0) τ).untopA = x a := by
      rw [min_eq_left ha.le, node_untopA_coe]
    exact (hx a).congr_of_eventuallyEq hev haeq

end Regularity

section PathKernel

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The partition of `ℝ≥0` into `{0}` and the unit intervals `(n-1, n]`. -/
private def nodeAnnulus (n : ℕ) : Set ℝ≥0 :=
  if n = 0 then {0} else Set.Ioc (((n - 1 : ℕ) : ℝ≥0)) (n : ℝ≥0)

private lemma node_measurableSet_nodeAnnulus (n : ℕ) : MeasurableSet (nodeAnnulus n) := by
  by_cases h : n = 0
  · simp [nodeAnnulus, h]
  · simp [nodeAnnulus, h, measurableSet_Ioc]

private lemma node_pairwiseDisjoint_nodeAnnulus :
    Pairwise fun m n => Disjoint (nodeAnnulus m) (nodeAnnulus n) := by
  intro m n hmn
  rw [Set.disjoint_left]
  intro x hxm hxn
  simp only [nodeAnnulus] at hxm hxn
  rcases m with _ | m <;> rcases n with _ | n
  · exact hmn rfl
  · simp only [Nat.succ_ne_zero, ite_false, ite_true, Set.mem_singleton_iff,
      Set.mem_Ioc] at hxm hxn
    subst x
    exact not_lt_of_ge (by positivity : (0 : ℝ≥0) ≤ (n : ℝ≥0)) hxn.1
  · simp only [Nat.succ_ne_zero, ite_false, ite_true, Set.mem_singleton_iff,
      Set.mem_Ioc] at hxm hxn
    subst x
    exact not_lt_of_ge (by positivity : (0 : ℝ≥0) ≤ (m : ℝ≥0)) hxm.1
  · simp only [Nat.succ_ne_zero, ite_false, Set.mem_Ioc] at hxm hxn
    have hmn' : m ≠ n := fun h => hmn (by rw [h])
    rcases lt_or_gt_of_ne hmn' with hlt | hgt
    · have hle : ((m + 1 : ℕ) : ℝ≥0) ≤ (n : ℝ≥0) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      exact not_lt_of_ge hxm.2 (lt_of_le_of_lt hle hxn.1)
    · have hle : ((n + 1 : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by
        exact_mod_cast Nat.succ_le_of_lt hgt
      exact not_lt_of_ge hxn.2 (lt_of_le_of_lt hle hxm.1)

private lemma node_iUnion_nodeAnnulus : ⋃ n, nodeAnnulus n = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases hx : x = 0
  · exact ⟨0, by simp [nodeAnnulus, hx]⟩
  · have hxpos : 0 < x := pos_iff_ne_zero.mpr hx
    let n : ℕ := ⌈x⌉₊
    have hn0 : n ≠ 0 := by
      intro h0
      have hxle : x ≤ 0 := by
        simpa [n, h0] using Nat.le_ceil x
      exact not_lt_of_ge hxle hxpos
    refine ⟨n, ?_⟩
    simp only [nodeAnnulus, hn0, ite_false]
    refine ⟨?_, ?_⟩
    · have hlt : n - 1 < n := Nat.sub_lt (Nat.pos_of_ne_zero hn0) (by norm_num)
      have h := (Nat.lt_ceil (a := x) (n := n - 1)).mp (by simpa [n] using hlt)
      exact h
    · simpa [n] using Nat.le_ceil x

/-- The kernel sending `ω` to the Lebesgue–Stieltjes measure of the path `A · ω`. -/
noncomputable def nodePathKernel (A : ℝ≥0 → Ω → ℝ) (hA : IsIncreasingProcess 𝓕 A) :
    Kernel Ω ℝ≥0 :=
  ⟨fun ω => pathMeasure fun t => A t ω,
    (isTimeRandomMeasure_pathMeasure_and_massProcess.1 A hA).1.measurable⟩

/-- The value band of a path at time `n`. -/
private def nodeBand (A : ℝ≥0 → Ω → ℝ) (n k : ℕ) : Set Ω :=
  {ω | (k : ℝ≥0) ≤ A (n : ℝ≥0) ω} ∩ {ω | A (n : ℝ≥0) ω < ((k + 1 : ℕ) : ℝ≥0)}

private lemma node_measurableSet_nodeBand (A : ℝ≥0 → Ω → ℝ) (hA : IsIncreasingProcess 𝓕 A)
    (n k : ℕ) : MeasurableSet (nodeBand A n k) := by
  have hAn : Measurable (A (n : ℝ≥0)) :=
    (hA.adapted (n : ℝ≥0)).mono (𝓕.le _) le_rfl
  exact (measurableSet_le measurable_const hAn).inter
    (measurableSet_lt hAn measurable_const)

/-- The piece of the path kernel on the `n`-th time annulus and `k`-th value band. -/
private noncomputable def nodePathKernelPiece (A : ℝ≥0 → Ω → ℝ) (hA : IsIncreasingProcess 𝓕 A)
    (n k : ℕ) : Kernel Ω ℝ≥0 := by
  classical
  exact Kernel.piecewise (node_measurableSet_nodeBand A hA n k)
    ((nodePathKernel A hA).restrict (node_measurableSet_nodeAnnulus n)) 0

private instance nodeIsFiniteKernel_piece (A : ℝ≥0 → Ω → ℝ) (hA : IsIncreasingProcess 𝓕 A)
    (n k : ℕ) : IsFiniteKernel (nodePathKernelPiece A hA n k) := by
  classical
  refine ⟨⟨((k + 1 : ℕ) : ℝ≥0∞), by simp, fun ω => ?_⟩⟩
  rw [nodePathKernelPiece, Kernel.piecewise_apply']
  split_ifs with hω
  · have hsub : nodeAnnulus n ⊆ Set.Iic (n : ℝ≥0) := by
      by_cases hn : n = 0
      · simp [nodeAnnulus, hn]
      · simp only [nodeAnnulus, hn, ite_false]
        intro x hx
        exact hx.2
    have hle1 : (pathMeasure fun t => A t ω) (nodeAnnulus n) ≤
        (pathMeasure fun t => A t ω) (Set.Iic (n : ℝ≥0)) := measure_mono hsub
    rw [node_pathMeasure_Iic hA ω (n : ℝ≥0)] at hle1
    have hnonneg : 0 ≤ A (n : ℝ≥0) ω := by
      have h := hA.mono ω (zero_le : (0 : ℝ≥0) ≤ (n : ℝ≥0))
      simpa [hA.zero ω, stoppedProcess] using h
    have hAle : A (n : ℝ≥0) ω ≤ ((k + 1 : ℕ) : ℝ≥0) := le_of_lt hω.2
    have hred : ((nodePathKernel A hA).restrict (node_measurableSet_nodeAnnulus n)) ω Set.univ =
        (pathMeasure fun t => A t ω) (nodeAnnulus n) := by
      rw [Kernel.restrict_apply, Measure.restrict_apply MeasurableSet.univ]
      simp [nodePathKernel]
    rw [hred]
    calc
      (pathMeasure fun t => A t ω) (nodeAnnulus n) ≤ ENNReal.ofReal (A (n : ℝ≥0) ω) := hle1
      _ ≤ ENNReal.ofReal (((k + 1 : ℕ) : ℝ≥0) : ℝ) :=
        ENNReal.ofReal_le_ofReal (by exact_mod_cast hAle)
      _ = ((k + 1 : ℕ) : ℝ≥0∞) := by
        rw [ENNReal.ofReal_coe_nnreal]
        norm_num
  · change (0 : Measure ℝ≥0) Set.univ ≤ ((k + 1 : ℕ) : ℝ≥0∞)
    simp

private lemma node_kernel_sum_piece_inner (A : ℝ≥0 → Ω → ℝ) (hA : IsIncreasingProcess 𝓕 A)
    (ω : Ω) (n : ℕ) :
    Kernel.sum (fun k => nodePathKernelPiece A hA n k) ω =
      (nodePathKernel A hA ω).restrict (nodeAnnulus n) := by
  classical
  ext B hB
  rw [Kernel.sum_apply' (fun k => nodePathKernelPiece A hA n k) ω hB]
  rw [Measure.restrict_apply hB]
  let U : ℕ → Set Ω := fun k => nodeBand A n k
  let k0 : ℕ := ⌊A (n : ℝ≥0) ω⌋₊
  have hnonneg : 0 ≤ A (n : ℝ≥0) ω := by
    have h := hA.mono ω (zero_le : (0 : ℝ≥0) ≤ (n : ℝ≥0))
    simpa [hA.zero ω, stoppedProcess] using h
  have hiff (k : ℕ) : ω ∈ U k ↔ k = k0 := by
    constructor
    · intro hk
      simp only [U, nodeBand, Set.mem_inter_iff, Set.mem_ofPred_eq] at hk
      have hfloor : k0 = k := (Nat.floor_eq_iff hnonneg).mpr ⟨hk.1, by simpa using hk.2⟩
      exact hfloor.symm
    · intro hk
      subst k
      have hmem := (Nat.floor_eq_iff hnonneg).mp (rfl : k0 = k0)
      simp only [U, nodeBand, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · simpa using hmem.1
      · push_cast
        exact hmem.2
  have hterm (k : ℕ) : (nodePathKernelPiece A hA n k ω) B =
      if k = k0 then (pathMeasure fun t => A t ω) (B ∩ nodeAnnulus n) else 0 := by
    rw [nodePathKernelPiece, Kernel.piecewise_apply']
    by_cases hk : k = k0
    · subst k
      have hmem : ω ∈ nodeBand A n k0 := (hiff k0).mpr rfl
      simp only [hmem, ite_true, ite_true]
      rw [Kernel.restrict_apply, Measure.restrict_apply hB]
      simp [nodePathKernel]
    · have hmem : ω ∉ nodeBand A n k := by
        simpa only [U] using (fun h => hk ((hiff k).mp h))
      simp only [hmem, ite_false, hk]
      simp
  simp_rw [hterm]
  exact tsum_ite_eq k0 (fun _ => (pathMeasure fun t => A t ω) (B ∩ nodeAnnulus n))

private lemma node_kernel_sum_piece (A : ℝ≥0 → Ω → ℝ) (hA : IsIncreasingProcess 𝓕 A) :
    Kernel.sum (fun n => Kernel.sum fun k => nodePathKernelPiece A hA n k) =
      nodePathKernel A hA := by
  ext ω B hB
  rw [Kernel.sum_apply' (fun n => Kernel.sum fun k => nodePathKernelPiece A hA n k) ω hB]
  have hterm (n : ℕ) : ((Kernel.sum fun k => nodePathKernelPiece A hA n k) ω) B =
      (nodePathKernel A hA ω) (B ∩ nodeAnnulus n) := by
    rw [node_kernel_sum_piece_inner A hA ω n, Measure.restrict_apply hB]
  simp_rw [hterm]
  have hdisj : Pairwise fun m n => Disjoint (B ∩ nodeAnnulus m) (B ∩ nodeAnnulus n) := by
    intro m n hmn
    exact (node_pairwiseDisjoint_nodeAnnulus hmn).mono Set.inter_subset_right
      Set.inter_subset_right
  have hmeas : ∀ n, MeasurableSet (B ∩ nodeAnnulus n) := fun n =>
    hB.inter (node_measurableSet_nodeAnnulus n)
  rw [← measure_iUnion hdisj hmeas]
  congr 1
  ext x
  simp only [Set.mem_iUnion, Set.mem_inter_iff]
  constructor
  · rintro ⟨n, hxB, _⟩
    exact hxB
  · intro hxB
    have hxuniv : x ∈ ⋃ n, nodeAnnulus n := by
      rw [node_iUnion_nodeAnnulus]
      exact Set.mem_univ x
    rcases Set.mem_iUnion.mp hxuniv with ⟨n, hn⟩
    exact ⟨n, hxB, hn⟩

/-- The path kernel of an increasing process is s-finite. -/
instance nodeIsSFiniteKernel_pathKernel (A : ℝ≥0 → Ω → ℝ) (hA : IsIncreasingProcess 𝓕 A) :
    IsSFiniteKernel (nodePathKernel A hA) := by
  rw [← node_kernel_sum_piece A hA]
  have hinner (n : ℕ) : IsSFiniteKernel (Kernel.sum fun k : ℕ => nodePathKernelPiece A hA n k) :=
    Kernel.isSFiniteKernel_sum_of_denumerable (κs := fun k => nodePathKernelPiece A hA n k)
      (fun k => inferInstance)
  exact Kernel.isSFiniteKernel_sum_of_denumerable
    (κs := fun n : ℕ => Kernel.sum fun k : ℕ => nodePathKernelPiece A hA n k) hinner

end PathKernel

section Localization

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-- For a stopping time `ρ`, the set `{(ω, t) | ρ ω < t}` is measurable in the product. -/
private lemma node_measurableSet_lt_stoppingTime {ρ : Ω → WithTop ℝ≥0}
    (hρ : IsStoppingTime 𝓕 ρ) :
    MeasurableSet {p : Ω × ℝ≥0 | ρ p.1 < (p.2 : WithTop ℝ≥0)} := by
  have hset : {p : Ω × ℝ≥0 | ρ p.1 < (p.2 : WithTop ℝ≥0)} =
      ⋃ q : ℚ≥0, {ω | ρ ω ≤ (((q : ℚ≥0) : ℝ≥0) : WithTop ℝ≥0)} ×ˢ Set.Ioi (q : ℝ≥0) := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Ioi, Set.mem_ofPred_eq]
    constructor
    · intro hlt
      obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, ρ p.1 = (r : WithTop ℝ≥0) := by
        cases hp : ρ p.1 with
        | top => rw [hp] at hlt; exact absurd hlt (WithTop.not_top_lt _)
        | coe r => exact ⟨r, rfl⟩
      have hrlt : r < p.2 := by
        exact WithTop.coe_lt_coe.mp (by simpa [hr] using hlt)
      have hrltR : (r : ℝ) < (p.2 : ℝ) := by exact_mod_cast hrlt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hrltR
      have hq0R : (0 : ℝ) ≤ (q : ℝ) :=
        le_of_lt (lt_of_le_of_lt (NNReal.coe_nonneg r) hq1)
      have hq0 : 0 ≤ q := by exact_mod_cast hq0R
      let q' : ℚ≥0 := ⟨q, hq0⟩
      refine ⟨q', ?_, ?_⟩
      · rw [hr]
        exact WithTop.coe_le_coe.mpr (by exact_mod_cast hq1.le)
      · exact_mod_cast hq2
    · rintro ⟨q, hρq, hqt⟩
      exact lt_of_le_of_lt hρq (WithTop.coe_lt_coe.mpr hqt)
  rw [hset]
  exact MeasurableSet.iUnion fun q : ℚ≥0 =>
    ((𝓕.le (q : ℝ≥0)) _ (hρ.measurableSet_le (q : ℝ≥0))).prod measurableSet_Ioi

/-- For a stopping time `ρ`, the region `{(ω, t) | t ≤ ρ ω}` is measurable in the product. -/
private lemma node_measurableSet_le_stoppingTime {ρ : Ω → WithTop ℝ≥0}
    (hρ : IsStoppingTime 𝓕 ρ) :
    MeasurableSet {p : Ω × ℝ≥0 | (p.2 : WithTop ℝ≥0) ≤ ρ p.1} := by
  have hset : {p : Ω × ℝ≥0 | (p.2 : WithTop ℝ≥0) ≤ ρ p.1} =
      {p : Ω × ℝ≥0 | ρ p.1 < (p.2 : WithTop ℝ≥0)}ᶜ := by
    ext p
    change (p.2 : WithTop ℝ≥0) ≤ ρ p.1 ↔ ¬ (ρ p.1 < (p.2 : WithTop ℝ≥0))
    exact not_lt.symm
  rw [hset]
  exact (node_measurableSet_lt_stoppingTime hρ).compl

/-- The product measure `P ⊗ pathMeasure(A ·)` restricted to the localization region `t ≤ ρ ω`. -/
private noncomputable def nodeLocalizedProduct (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℝ≥0 → Ω → ℝ) (hA : IsIncreasingProcess 𝓕 A) (ρ : Ω → WithTop ℝ≥0) :
    Measure (Ω × ℝ≥0) :=
  (P.compProd (nodePathKernel A hA)).restrict
    {p : Ω × ℝ≥0 | (p.2 : WithTop ℝ≥0) ≤ ρ p.1}

/-- The same localized product measure, with the time and sample coordinates swapped. -/
private noncomputable def nodeLocalizedMeasure (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℝ≥0 → Ω → ℝ) (hA : IsIncreasingProcess 𝓕 A) (ρ : Ω → WithTop ℝ≥0) :
    Measure (ℝ≥0 × Ω) :=
  (nodeLocalizedProduct P A hA ρ).map Prod.swap

private lemma nodeLocalizedProduct_apply (A : ℝ≥0 → Ω → ℝ) (hA : IsIncreasingProcess 𝓕 A)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ)
    {s : Set (Ω × ℝ≥0)} (hs : MeasurableSet s) :
    nodeLocalizedProduct P A hA ρ s =
      ∫⁻ ω, (pathMeasure fun t => A t ω)
        {t : ℝ≥0 | (ω, t) ∈ s ∧ (t : WithTop ℝ≥0) ≤ ρ ω} ∂P := by
  have hE := node_measurableSet_le_stoppingTime (𝓕 := 𝓕) hρ
  unfold nodeLocalizedProduct
  rw [Measure.restrict_apply hs, Measure.compProd_apply (hs.inter hE)]
  exact lintegral_congr fun ω => rfl

private lemma nodeLocalizedMeasure_apply (A : ℝ≥0 → Ω → ℝ) (hA : IsIncreasingProcess 𝓕 A)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ)
    {B : Set (ℝ≥0 × Ω)} (hB : MeasurableSet B) :
    nodeLocalizedMeasure P A hA ρ B =
      ∫⁻ ω, (pathMeasure fun t => A t ω)
        {t : ℝ≥0 | (t, ω) ∈ B ∧ (t : WithTop ℝ≥0) ≤ ρ ω} ∂P := by
  unfold nodeLocalizedMeasure
  rw [Measure.map_apply measurable_swap hB]
  rw [nodeLocalizedProduct_apply A hA hρ (measurable_swap hB)]
  exact lintegral_congr fun ω => rfl

private lemma nodeLocalizedProduct_univ (A : ℝ≥0 → Ω → ℝ) (hA : IsIncreasingProcess 𝓕 A)
    (ρ : Ω → WithTop ℝ≥0) (hρ : IsStoppingTime 𝓕 ρ) :
    nodeLocalizedProduct P A hA ρ Set.univ =
      ∫⁻ ω, terminalValue (stoppedProcess A ρ) ω ∂P := by
  rw [nodeLocalizedProduct_apply A hA hρ MeasurableSet.univ]
  refine lintegral_congr fun ω => ?_
  have hset : {t : ℝ≥0 | (ω, t) ∈ (Set.univ : Set (Ω × ℝ≥0)) ∧
      (t : WithTop ℝ≥0) ≤ ρ ω} = {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ ρ ω} := by
    ext t
    simp
  rw [hset, node_pathMeasure_le_withTop_eq_terminalValue hA ρ ω]

private lemma nodeLocalizedMeasure_univ_ne_top (A : ℝ≥0 → Ω → ℝ) (hA : IsIncreasingProcess 𝓕 A)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ)
    (hint : HasIntegrableLimit P (stoppedProcess A ρ)) :
    nodeLocalizedMeasure P A hA ρ Set.univ ≠ ⊤ := by
  unfold nodeLocalizedMeasure
  rw [Measure.map_apply measurable_swap MeasurableSet.univ]
  have hpre : Prod.swap ⁻¹' (Set.univ : Set (ℝ≥0 × Ω)) = Set.univ := rfl
  rw [hpre, nodeLocalizedProduct_univ A hA ρ hρ]
  exact hint.ne

private lemma node_measurableSet_localization_inner
    (ρ : Ω → WithTop ℝ≥0) (s t : ℝ≥0) (ω : Ω) :
    MeasurableSet {u : ℝ≥0 | u ∈ Set.Ioc s t ∧ (u : WithTop ℝ≥0) ≤ ρ ω} := by
  have h2 : MeasurableSet {u : ℝ≥0 | (u : WithTop ℝ≥0) ≤ ρ ω} := by
    cases hρ : ρ ω with
    | top =>
      have hset : {u : ℝ≥0 | (u : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)} = Set.univ := by
        ext u
        constructor
        · intro _; exact Set.mem_univ u
        · intro _
          show (u : WithTop ℝ≥0) ≤ ⊤
          exact le_top
      rw [hset]
      exact MeasurableSet.univ
    | coe r =>
      have hset : {u : ℝ≥0 | (u : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0)} = Set.Iic r := by
        ext u
        change (u : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0) ↔ u ≤ r
        exact WithTop.coe_le_coe
      rw [hset]
      exact measurableSet_Iic
  exact measurableSet_Ioc.inter h2

/-- Path measure mass of `(s, t]` cut at a random time. -/
private lemma node_pathMeasure_ioc_le_withTop {x : ℝ≥0 → ℝ} (hmono : Monotone x)
    (hrc : IsRightContinuous x) (r : WithTop ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t) :
    pathMeasure x {u : ℝ≥0 | u ∈ Set.Ioc s t ∧ (u : WithTop ℝ≥0) ≤ r} =
      ENNReal.ofReal (x (min (t : WithTop ℝ≥0) r).untopA - x (min (s : WithTop ℝ≥0) r).untopA) := by
  have hspec := pathMeasure_spec hmono hrc
  cases hr : r with
  | top =>
    have hset : {u : ℝ≥0 | u ∈ Set.Ioc s t ∧ (u : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)} =
        Set.Ioc s t := by
      ext u
      constructor
      · intro hu; exact hu.1
      · intro hu; exact ⟨hu, le_top⟩
    rw [hset, hspec.1 s t]
    have hmt : (min (t : WithTop ℝ≥0) (⊤ : WithTop ℝ≥0)).untopA = t := by
      rw [min_eq_left le_top, node_untopA_coe]
    have hms : (min (s : WithTop ℝ≥0) (⊤ : WithTop ℝ≥0)).untopA = s := by
      rw [min_eq_left le_top, node_untopA_coe]
    rw [hmt, hms]
  | coe r0 =>
    rcases le_total r0 s with hrs | hsr
    · have hset : {u : ℝ≥0 | u ∈ Set.Ioc s t ∧ (u : WithTop ℝ≥0) ≤ (r0 : WithTop ℝ≥0)} = ∅ := by
        ext u
        simp only [Set.mem_Ioc, WithTop.coe_le_coe, Set.mem_empty_iff_false]
        constructor
        · rintro ⟨⟨hsu, _⟩, hur⟩
          exact not_lt_of_ge hur (lt_of_le_of_lt hrs hsu)
        · intro h
          exact h.elim
      rw [hset, measure_empty]
      have hmt : min (t : WithTop ℝ≥0) (r0 : WithTop ℝ≥0) = (r0 : WithTop ℝ≥0) := by
        exact min_eq_right (WithTop.coe_le_coe.mpr (le_trans hrs hst))
      have hms : min (s : WithTop ℝ≥0) (r0 : WithTop ℝ≥0) = (r0 : WithTop ℝ≥0) := by
        exact min_eq_right (WithTop.coe_le_coe.mpr hrs)
      rw [hmt, hms, node_untopA_coe, sub_self, ENNReal.ofReal_zero]
    · rcases le_total r0 t with hrt | htr
      · have hset : {u : ℝ≥0 | u ∈ Set.Ioc s t ∧ (u : WithTop ℝ≥0) ≤ (r0 : WithTop ℝ≥0)} =
            Set.Ioc s r0 := by
          ext u
          simp only [Set.mem_Ioc, WithTop.coe_le_coe]
          constructor
          · rintro ⟨⟨hsu, _⟩, hur⟩
            exact ⟨hsu, hur⟩
          · rintro ⟨hsu, hur⟩
            exact ⟨⟨hsu, le_trans hur hrt⟩, hur⟩
        rw [hset, hspec.1 s r0]
        have hmt : min (t : WithTop ℝ≥0) (r0 : WithTop ℝ≥0) = (r0 : WithTop ℝ≥0) := by
          exact min_eq_right (WithTop.coe_le_coe.mpr hrt)
        have hms : min (s : WithTop ℝ≥0) (r0 : WithTop ℝ≥0) = (s : WithTop ℝ≥0) := by
          exact min_eq_left (WithTop.coe_le_coe.mpr hsr)
        rw [hmt, hms]
        simp only [node_untopA_coe]
      · have hset : {u : ℝ≥0 | u ∈ Set.Ioc s t ∧ (u : WithTop ℝ≥0) ≤ (r0 : WithTop ℝ≥0)} =
            Set.Ioc s t := by
          ext u
          simp only [Set.mem_Ioc, WithTop.coe_le_coe]
          constructor
          · rintro ⟨⟨hsu, hut⟩, _⟩
            exact ⟨hsu, hut⟩
          · rintro ⟨hsu, hut⟩
            exact ⟨⟨hsu, hut⟩, le_trans hut htr⟩
        rw [hset, hspec.1 s t]
        have hmt : min (t : WithTop ℝ≥0) (r0 : WithTop ℝ≥0) = (t : WithTop ℝ≥0) := by
          exact min_eq_left (WithTop.coe_le_coe.mpr htr)
        have hms : min (s : WithTop ℝ≥0) (r0 : WithTop ℝ≥0) = (s : WithTop ℝ≥0) := by
          exact min_eq_left (WithTop.coe_le_coe.mpr (le_trans hst htr))
        rw [hmt, hms]
        simp only [node_untopA_coe]

open Classical in
/-- The Stieltjes integral of the indicator of `(s, t] × F` cut at a random time. -/
private lemma node_stieltjesLIntegral_ioc_le_stoppingTime (A : ℝ≥0 → Ω → ℝ)
    (hA : IsIncreasingProcess 𝓕 A) (ρ : Ω → WithTop ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t) (F : Set Ω)
    (ω : Ω) :
    stieltjesLIntegral
      (fun u ω' => if u ∈ Set.Ioc s t ∧ ω' ∈ F ∧ (u : WithTop ℝ≥0) ≤ ρ ω' then 1 else 0) A ω =
      if ω ∈ F then ENNReal.ofReal (stoppedProcess A ρ t ω - stoppedProcess A ρ s ω) else 0 := by
  classical
  by_cases hω : ω ∈ F
  · rw [ite_eq_left hω]
    let G : Set ℝ≥0 := {u : ℝ≥0 | u ∈ Set.Ioc s t ∧ (u : WithTop ℝ≥0) ≤ ρ ω}
    have hG : MeasurableSet G := node_measurableSet_localization_inner ρ s t ω
    have hfun : (fun u : ℝ≥0 => (if u ∈ Set.Ioc s t ∧ ω ∈ F ∧ (u : WithTop ℝ≥0) ≤ ρ ω then
        (1 : ℝ≥0∞) else 0)) = G.indicator (fun _ => 1) := by
      funext u
      by_cases h12 : u ∈ G
      · have h12' : u ∈ Set.Ioc s t ∧ (u : WithTop ℝ≥0) ≤ ρ ω := by simpa [G] using h12
        rw [ite_eq_left (show u ∈ Set.Ioc s t ∧ ω ∈ F ∧ (u : WithTop ℝ≥0) ≤ ρ ω from
          ⟨h12'.1, hω, h12'.2⟩)]
        rw [Set.indicator_of_mem h12]
      · have h12' : ¬ (u ∈ Set.Ioc s t ∧ (u : WithTop ℝ≥0) ≤ ρ ω) := by simpa [G] using h12
        rw [ite_eq_right (show ¬ (u ∈ Set.Ioc s t ∧ ω ∈ F ∧ (u : WithTop ℝ≥0) ≤ ρ ω) from
          fun h => h12' ⟨h.1, h.2.2⟩)]
        rw [Set.indicator_of_notMem h12]
    unfold stieltjesLIntegral
    rw [hfun]
    have hli : lintegral (pathMeasure fun t => A t ω) (G.indicator (fun _ => (1 : ℝ≥0∞))) =
        (pathMeasure fun t => A t ω) G := lintegral_indicator_one hG
    rw [hli]
    have hpm := node_pathMeasure_ioc_le_withTop (hA.mono ω) (hA.isRightContinuous ω) (ρ ω) hst
    simpa [G, stoppedProcess] using hpm
  · rw [ite_eq_right hω]
    have hzero : (fun u : ℝ≥0 => (if u ∈ Set.Ioc s t ∧ ω ∈ F ∧ (u : WithTop ℝ≥0) ≤ ρ ω then
        (1 : ℝ≥0∞) else 0)) = 0 := by
      funext u
      simp [hω]
    unfold stieltjesLIntegral
    rw [hzero]
    exact lintegral_zero

private lemma node_iUnion_Ioc_add_nat (s : ℝ≥0) :
    (⋃ m : ℕ, Set.Ioc s (s + (m : ℝ≥0))) = Set.Ioi s := by
  ext t
  simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
  constructor
  · rintro ⟨m, hs, _⟩
    exact hs
  · intro hst
    obtain ⟨m, hm⟩ := exists_nat_ge (t : ℝ≥0)
    refine ⟨m, hst, ?_⟩
    exact le_trans hm (le_add_of_nonneg_left (by positivity : (0 : ℝ≥0) ≤ s))

end Localization

section MartingaleMeasures

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

private lemma node_stoppedProcess_sub (X Y : ℝ≥0 → Ω → ℝ) (ρ : Ω → WithTop ℝ≥0) :
    stoppedProcess (fun t ω => X t ω - Y t ω) ρ =
      fun t ω => stoppedProcess X ρ t ω - stoppedProcess Y ρ t ω := by
  funext t ω
  simp [stoppedProcess]

private lemma node_stoppedProcess_mono {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A)
    (ρ : Ω → WithTop ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    stoppedProcess A ρ s ω ≤ stoppedProcess A ρ t ω := by
  have hmin : min (s : WithTop ℝ≥0) (ρ ω) ≤ min (t : WithTop ℝ≥0) (ρ ω) :=
    min_le_min (WithTop.coe_le_coe.mpr hst) le_rfl
  have hnt : min (t : WithTop ℝ≥0) (ρ ω) ≠ ⊤ := by
    exact ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) (min_le_left _ _)
  have hle : (min (s : WithTop ℝ≥0) (ρ ω)).untopA ≤
      (min (t : WithTop ℝ≥0) (ρ ω)).untopA :=
    WithTop.untopA_mono hnt hmin
  exact hA.mono ω hle

private lemma node_stoppedProcess_nonneg {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A)
    (ρ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    0 ≤ stoppedProcess A ρ t ω := by
  have h := hA.mono ω (by positivity : (0 : ℝ≥0) ≤ (min (t : WithTop ℝ≥0) (ρ ω)).untopA)
  simpa [hA.zero ω, stoppedProcess] using h

omit [IsProbabilityMeasure P] in
private lemma node_integrable_stoppedProcess {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ)
    (hint : HasIntegrableLimit P (stoppedProcess A ρ)) (t : ℝ≥0) :
    Integrable (stoppedProcess A ρ t) P := by
  have hmeasM : Measurable (stoppedProcess A ρ t) :=
    (node_measurable_stoppedProcess_of_rightContinuous hA.adapted hA.isRightContinuous hρ t).mono
      (𝓕.le t) le_rfl
  have hmeas : AEStronglyMeasurable (stoppedProcess A ρ t) P := hmeasM.aestronglyMeasurable
  have hnn : 0 ≤ᵐ[P] stoppedProcess A ρ t :=
    Filter.Eventually.of_forall fun ω => node_stoppedProcess_nonneg hA ρ t ω
  have hle : ∫⁻ ω, ENNReal.ofReal (stoppedProcess A ρ t ω) ∂P ≤
      ∫⁻ ω, terminalValue (stoppedProcess A ρ) ω ∂P :=
    lintegral_mono fun ω =>
      le_iSup (fun t => ENNReal.ofReal (stoppedProcess A ρ t ω)) t
  have hne : ∫⁻ ω, ENNReal.ofReal (stoppedProcess A ρ t ω) ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top hint.ne hle
  exact (lintegral_ofReal_ne_top_iff_integrable hmeas hnn).mp hne

open Classical in
/-- Integral formula for `(s, t] × F` against the localized measure. -/
private lemma nodeLocalizedMeasure_ioc_prod (A : ℝ≥0 → Ω → ℝ) (hA : IsIncreasingProcess 𝓕 A)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ) {s t : ℝ≥0} (hst : s ≤ t)
    {F : Set Ω} (hF : MeasurableSet F) :
    nodeLocalizedMeasure P A hA ρ (Set.Ioc s t ×ˢ F) =
      ∫⁻ ω, (if ω ∈ F then
        ENNReal.ofReal (stoppedProcess A ρ t ω - stoppedProcess A ρ s ω) else 0) ∂P := by
  classical
  rw [nodeLocalizedMeasure_apply A hA hρ (measurableSet_Ioc.prod hF)]
  refine lintegral_congr fun ω => ?_
  have hV := node_stieltjesLIntegral_ioc_le_stoppingTime A hA ρ hst F ω
  rw [← hV]
  have hS : {u : ℝ≥0 | (u, ω) ∈ Set.Ioc s t ×ˢ F ∧ (u : WithTop ℝ≥0) ≤ ρ ω} =
      {u : ℝ≥0 | u ∈ Set.Ioc s t ∧ ω ∈ F ∧ (u : WithTop ℝ≥0) ≤ ρ ω} := by
    ext u
    simp only [Set.mem_prod, Set.mem_ofPred_eq]
    tauto
  rw [hS]
  have hmeasS : MeasurableSet {u : ℝ≥0 | u ∈ Set.Ioc s t ∧ ω ∈ F ∧ (u : WithTop ℝ≥0) ≤ ρ ω} := by
    by_cases hω : ω ∈ F
    · have heq : {u : ℝ≥0 | u ∈ Set.Ioc s t ∧ ω ∈ F ∧ (u : WithTop ℝ≥0) ≤ ρ ω} =
          {u : ℝ≥0 | u ∈ Set.Ioc s t ∧ (u : WithTop ℝ≥0) ≤ ρ ω} := by
        ext u
        simp [hω]
      rw [heq]
      exact node_measurableSet_localization_inner ρ s t ω
    · have heq : {u : ℝ≥0 | u ∈ Set.Ioc s t ∧ ω ∈ F ∧ (u : WithTop ℝ≥0) ≤ ρ ω} = ∅ := by
        ext u
        simp [hω]
      rw [heq]
      exact MeasurableSet.empty
  rw [← lintegral_indicator_one (μ := pathMeasure fun t => A t ω) hmeasS]
  unfold stieltjesLIntegral
  congr 1
  funext u
  symm
  dsimp only
  by_cases h : u ∈ Set.Ioc s t ∧ ω ∈ F ∧ (u : WithTop ℝ≥0) ≤ ρ ω
  · have hmem : u ∈ {u : ℝ≥0 | u ∈ Set.Ioc s t ∧ ω ∈ F ∧ (u : WithTop ℝ≥0) ≤ ρ ω} := by
      simpa using h
    rw [ite_eq_left h, Set.indicator_of_mem hmem]
    rfl
  · have hmem : u ∉ {u : ℝ≥0 | u ∈ Set.Ioc s t ∧ ω ∈ F ∧ (u : WithTop ℝ≥0) ≤ ρ ω} := by
      simpa using h
    rw [ite_eq_right h, Set.indicator_of_notMem hmem]

open Classical in
/-- Martingale property implies equality of the localized measures on intervals `(s, t] × F`. -/
private lemma nodeLocalizedMeasure_ioc_eq_of_martingale {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsIncreasingProcess 𝓕 X) (hY : IsIncreasingProcess 𝓕 Y)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ)
    (hXint : HasIntegrableLimit P (stoppedProcess X ρ))
    (hYint : HasIntegrableLimit P (stoppedProcess Y ρ))
    (hMart : Martingale (stoppedProcess (fun t ω => X t ω - Y t ω) ρ) 𝓕 P)
    {s t : ℝ≥0} (hst : s ≤ t) {F : Set Ω} (hF : MeasurableSet[𝓕 s] F) :
    nodeLocalizedMeasure P X hX ρ (Set.Ioc s t ×ˢ F) =
      nodeLocalizedMeasure P Y hY ρ (Set.Ioc s t ×ˢ F) := by
  classical
  have hFm : MeasurableSet F := (𝓕.le s) F hF
  rw [nodeLocalizedMeasure_ioc_prod (P := P) X hX hρ hst hFm,
    nodeLocalizedMeasure_ioc_prod (P := P) Y hY hρ hst hFm]
  have hXintt := node_integrable_stoppedProcess hX hρ hXint t
  have hXints := node_integrable_stoppedProcess hX hρ hXint s
  have hYintt := node_integrable_stoppedProcess hY hρ hYint t
  have hYints := node_integrable_stoppedProcess hY hρ hYint s
  have hMpt := node_stoppedProcess_sub X Y ρ
  have hMartInt : ∫ ω in F, stoppedProcess (fun t ω => X t ω - Y t ω) ρ t ω ∂P =
      ∫ ω in F, stoppedProcess (fun t ω => X t ω - Y t ω) ρ s ω ∂P :=
    (hMart.setIntegral_eq hst hF).symm
  have hStep : ∫ ω in F, (stoppedProcess X ρ t ω - stoppedProcess Y ρ t ω) ∂P =
      ∫ ω in F, (stoppedProcess X ρ s ω - stoppedProcess Y ρ s ω) ∂P := by
    simpa only [hMpt] using hMartInt
  have hrealF : ∫ ω in F, (stoppedProcess X ρ t ω - stoppedProcess X ρ s ω) ∂P =
      ∫ ω in F, (stoppedProcess Y ρ t ω - stoppedProcess Y ρ s ω) ∂P := by
    rw [integral_sub hXintt.integrableOn hXints.integrableOn,
      integral_sub hYintt.integrableOn hYints.integrableOn]
    rw [integral_sub hXintt.integrableOn hYintt.integrableOn,
      integral_sub hXints.integrableOn hYints.integrableOn] at hStep
    linarith
  have hrealInd :
      ∫ ω, F.indicator (fun ω => stoppedProcess X ρ t ω - stoppedProcess X ρ s ω) ω ∂P =
      ∫ ω, F.indicator (fun ω => stoppedProcess Y ρ t ω - stoppedProcess Y ρ s ω) ω ∂P := by
    rw [integral_indicator hFm, integral_indicator hFm]
    exact hrealF
  have hIX : Integrable (F.indicator fun ω => stoppedProcess X ρ t ω - stoppedProcess X ρ s ω) P :=
    (hXintt.sub hXints).indicator hFm
  have hIY : Integrable (F.indicator fun ω => stoppedProcess Y ρ t ω - stoppedProcess Y ρ s ω) P :=
    (hYintt.sub hYints).indicator hFm
  have hIXnn : 0 ≤ᵐ[P] (F.indicator fun ω => stoppedProcess X ρ t ω - stoppedProcess X ρ s ω) :=
    Filter.Eventually.of_forall fun ω => by
      by_cases hω : ω ∈ F
      · rw [Set.indicator_of_mem hω]
        exact sub_nonneg.mpr (node_stoppedProcess_mono hX ρ hst ω)
      · rw [Set.indicator_of_notMem hω]
        exact le_rfl
  have hIYnn : 0 ≤ᵐ[P] (F.indicator fun ω => stoppedProcess Y ρ t ω - stoppedProcess Y ρ s ω) :=
    Filter.Eventually.of_forall fun ω => by
      by_cases hω : ω ∈ F
      · rw [Set.indicator_of_mem hω]
        exact sub_nonneg.mpr (node_stoppedProcess_mono hY ρ hst ω)
      · rw [Set.indicator_of_notMem hω]
        exact le_rfl
  have hlinX :
      ∫⁻ ω, ENNReal.ofReal
        (F.indicator (fun ω => stoppedProcess X ρ t ω - stoppedProcess X ρ s ω) ω) ∂P =
      ENNReal.ofReal (∫ ω, F.indicator
        (fun ω => stoppedProcess X ρ t ω - stoppedProcess X ρ s ω) ω ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hIX hIXnn).symm
  have hlinY :
      ∫⁻ ω, ENNReal.ofReal
        (F.indicator (fun ω => stoppedProcess Y ρ t ω - stoppedProcess Y ρ s ω) ω) ∂P =
      ENNReal.ofReal (∫ ω, F.indicator
        (fun ω => stoppedProcess Y ρ t ω - stoppedProcess Y ρ s ω) ω ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hIY hIYnn).symm
  have haX : (fun ω => if ω ∈ F then
        ENNReal.ofReal (stoppedProcess X ρ t ω - stoppedProcess X ρ s ω) else 0) =
      fun ω => ENNReal.ofReal
        (F.indicator (fun ω => stoppedProcess X ρ t ω - stoppedProcess X ρ s ω) ω) := by
    funext ω
    by_cases hω : ω ∈ F
    · rw [ite_eq_left hω, Set.indicator_of_mem hω]
    · rw [ite_eq_right hω, Set.indicator_of_notMem hω]
      simp
  have haY : (fun ω => if ω ∈ F then
        ENNReal.ofReal (stoppedProcess Y ρ t ω - stoppedProcess Y ρ s ω) else 0) =
      fun ω => ENNReal.ofReal
        (F.indicator (fun ω => stoppedProcess Y ρ t ω - stoppedProcess Y ρ s ω) ω) := by
    funext ω
    by_cases hω : ω ∈ F
    · rw [ite_eq_left hω, Set.indicator_of_mem hω]
    · rw [ite_eq_right hω, Set.indicator_of_notMem hω]
      simp
  rw [haX, haY, hlinX, hlinY, hrealInd]

end MartingaleMeasures

section PredictableEquality

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-- The predictable σ-field is contained in the product σ-field on `ℝ≥0 × Ω`. -/
lemma node_predictable_le_product (𝓕 : Filtration ℝ≥0 m) :
    𝓕.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) := by
  rw [predictable_eq_generateFrom_prod]
  refine MeasurableSpace.generateFrom_le ?_
  rintro B (⟨A, hA, rfl⟩ | ⟨t, A, hA, rfl⟩)
  · exact MeasurableSet.univ.prod ((𝓕.le 0) A hA)
  · exact measurableSet_Ioi.prod ((𝓕.le t) A hA)

private lemma node_isPiSystem_predictable_generators (𝓕 : Filtration ℝ≥0 m) :
    IsPiSystem ({B | ∃ A : Set Ω, MeasurableSet[𝓕 0] A ∧ B = Set.univ ×ˢ A} ∪
      {B | ∃ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 t] A ∧ B = Set.Ioi t ×ˢ A}) := by
  rintro B (⟨A1, hA1, rfl⟩ | ⟨s1, A1, hA1, rfl⟩) C (⟨A2, hA2, rfl⟩ | ⟨s2, A2, hA2, rfl⟩)
  · intro _
    refine Set.mem_union_left _ (Set.mem_ofPred_eq.mpr ?_)
    refine ⟨A1 ∩ A2, hA1.inter hA2, ?_⟩
    ext p
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and]
  · intro _
    refine Set.mem_union_right _ (Set.mem_ofPred_eq.mpr ?_)
    refine ⟨s2, A1 ∩ A2, ?_, ?_⟩
    · exact ((𝓕.mono (by positivity : (0 : ℝ≥0) ≤ s2) A1 hA1).inter hA2)
    · ext p
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ioi]
      tauto
  · intro _
    refine Set.mem_union_right _ (Set.mem_ofPred_eq.mpr ?_)
    refine ⟨s1, A1 ∩ A2, ?_, ?_⟩
    · exact (hA1.inter ((𝓕.mono (by positivity : (0 : ℝ≥0) ≤ s1) A2 hA2)))
    · ext p
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ioi]
      tauto
  · intro _
    refine Set.mem_union_right _ (Set.mem_ofPred_eq.mpr ?_)
    refine ⟨max s1 s2, A1 ∩ A2, ?_, ?_⟩
    · exact ((𝓕.mono (le_max_left s1 s2) A1 hA1).inter (𝓕.mono (le_max_right s1 s2) A2 hA2))
    · ext p
      rcases p with ⟨t, ω⟩
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi]
      constructor
      · rintro ⟨⟨h1, hω1⟩, ⟨h2, hω2⟩⟩
        exact ⟨max_lt h1 h2, hω1, hω2⟩
      · rintro ⟨hmax, hω1, hω2⟩
        exact ⟨⟨(max_lt_iff.mp hmax).1, hω1⟩, ⟨(max_lt_iff.mp hmax).2, hω2⟩⟩

private lemma nodeLocalizedMeasure_zero_time (A : ℝ≥0 → Ω → ℝ) (hA : IsIncreasingProcess 𝓕 A)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ) {F : Set Ω} (hF : MeasurableSet F) :
    nodeLocalizedMeasure P A hA ρ ({0} ×ˢ F) = 0 := by
  rw [nodeLocalizedMeasure_apply A hA hρ ((measurableSet_singleton (0 : ℝ≥0)).prod hF)]
  have hzero : (fun ω => (pathMeasure fun t => A t ω)
      {t : ℝ≥0 | (t, ω) ∈ ({0} ×ˢ F) ∧ (t : WithTop ℝ≥0) ≤ ρ ω}) = fun _ => 0 := by
    funext ω
    refine measure_mono_null ?_ (node_pathMeasure_zero hA ω)
    intro t ht
    rcases ht with ⟨⟨ht0, _⟩, _⟩
    simpa using ht0
  rw [hzero]
  exact lintegral_zero

open Classical in
/-- Equality on time rays `(s, ∞) × F` for a martingale. -/
private lemma nodeLocalizedMeasure_Ioi_prod_eq_of_martingale {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsIncreasingProcess 𝓕 X) (hY : IsIncreasingProcess 𝓕 Y)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ)
    (hXint : HasIntegrableLimit P (stoppedProcess X ρ))
    (hYint : HasIntegrableLimit P (stoppedProcess Y ρ))
    (hMart : Martingale (stoppedProcess (fun t ω => X t ω - Y t ω) ρ) 𝓕 P)
    (s : ℝ≥0) {F : Set Ω} (hF : MeasurableSet[𝓕 s] F) :
    nodeLocalizedMeasure P X hX ρ (Set.Ioi s ×ˢ F) =
      nodeLocalizedMeasure P Y hY ρ (Set.Ioi s ×ˢ F) := by
  let f : ℕ → Set (ℝ≥0 × Ω) := fun m => Set.Ioc s (s + (m : ℝ≥0)) ×ˢ F
  have hmono : Monotone f := by
    intro m n hmn
    refine Set.prod_mono ?_ (Set.Subset.refl F)
    have hmn' : (m : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast hmn
    exact Set.Ioc_subset_Ioc_right (by simpa [add_comm] using add_le_add_left hmn' s)
  have hiUnion : ⋃ m : ℕ, f m = Set.Ioi s ×ˢ F := by
    ext p
    rcases p with ⟨t, ω⟩
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioc, f]
    constructor
    · rintro ⟨m, ⟨hst, _⟩, hω⟩
      exact ⟨hst, hω⟩
    · rintro ⟨hst, hω⟩
      have ht : t ∈ ⋃ m : ℕ, Set.Ioc s (s + (m : ℝ≥0)) := by
        rw [node_iUnion_Ioc_add_nat]
        exact hst
      rcases Set.mem_iUnion.mp ht with ⟨m, hm⟩
      exact ⟨m, hm, hω⟩
  have hUX : nodeLocalizedMeasure P X hX ρ (Set.Ioi s ×ˢ F) =
      ⨆ m : ℕ, nodeLocalizedMeasure P X hX ρ (f m) := by
    rw [← hiUnion]
    exact hmono.measure_iUnion
  have hUY : nodeLocalizedMeasure P Y hY ρ (Set.Ioi s ×ˢ F) =
      ⨆ m : ℕ, nodeLocalizedMeasure P Y hY ρ (f m) := by
    rw [← hiUnion]
    exact hmono.measure_iUnion
  rw [hUX, hUY]
  congr 1
  funext m
  exact nodeLocalizedMeasure_ioc_eq_of_martingale hX hY hρ hXint hYint hMart
    (le_add_of_nonneg_right (by positivity : (0 : ℝ≥0) ≤ (m : ℝ≥0))) hF

open Classical in
/-- Equality on `univ × F` for a martingale. -/
private lemma nodeLocalizedMeasure_univ_prod_eq_of_martingale {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsIncreasingProcess 𝓕 X) (hY : IsIncreasingProcess 𝓕 Y)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ)
    (hXint : HasIntegrableLimit P (stoppedProcess X ρ))
    (hYint : HasIntegrableLimit P (stoppedProcess Y ρ))
    (hMart : Martingale (stoppedProcess (fun t ω => X t ω - Y t ω) ρ) 𝓕 P)
    {F : Set Ω} (hF : MeasurableSet[𝓕 0] F) :
    nodeLocalizedMeasure P X hX ρ (Set.univ ×ˢ F) =
      nodeLocalizedMeasure P Y hY ρ (Set.univ ×ˢ F) := by
  have hFm : MeasurableSet F := (𝓕.le 0) F hF
  have hset : (Set.univ : Set ℝ≥0) ×ˢ F =
      (Set.Ioi (0 : ℝ≥0) ×ˢ F) ∪ (({(0 : ℝ≥0)} : Set ℝ≥0) ×ˢ F) := by
    ext p
    rcases p with ⟨t, ω⟩
    simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_union, Set.mem_Ioi,
      Set.mem_singleton_iff]
    constructor
    · intro hω
      rcases eq_or_lt_of_le (by positivity : (0 : ℝ≥0) ≤ t) with ht | ht
      · exact Or.inr ⟨ht.symm, hω⟩
      · exact Or.inl ⟨ht, hω⟩
    · rintro (⟨_, hω⟩ | ⟨_, hω⟩) <;> exact hω
  have hdisj : Disjoint (Set.Ioi (0 : ℝ≥0) ×ˢ F) (({(0 : ℝ≥0)} : Set ℝ≥0) ×ˢ F) := by
    rw [Set.disjoint_left]
    rintro p ⟨hp1, _⟩ ⟨hp2, _⟩
    exact (ne_of_gt hp1) (by simpa using hp2)
  have hmeas0 : MeasurableSet (({(0 : ℝ≥0)} : Set ℝ≥0) ×ˢ F) :=
    (measurableSet_singleton (0 : ℝ≥0)).prod hFm
  have hzX := nodeLocalizedMeasure_zero_time (P := P) X hX hρ hFm
  have hzY := nodeLocalizedMeasure_zero_time (P := P) Y hY hρ hFm
  have hi := nodeLocalizedMeasure_Ioi_prod_eq_of_martingale hX hY hρ hXint hYint hMart 0 hF
  rw [hset]
  calc
    nodeLocalizedMeasure P X hX ρ ((Set.Ioi (0 : ℝ≥0) ×ˢ F) ∪
        (({(0 : ℝ≥0)} : Set ℝ≥0) ×ˢ F)) =
        nodeLocalizedMeasure P X hX ρ (Set.Ioi (0 : ℝ≥0) ×ˢ F) +
          nodeLocalizedMeasure P X hX ρ (({(0 : ℝ≥0)} : Set ℝ≥0) ×ˢ F) := measure_union hdisj hmeas0
    _ = nodeLocalizedMeasure P Y hY ρ (Set.Ioi (0 : ℝ≥0) ×ˢ F) +
          nodeLocalizedMeasure P Y hY ρ (({(0 : ℝ≥0)} : Set ℝ≥0) ×ˢ F) := by rw [hi, hzX, hzY]
    _ = nodeLocalizedMeasure P Y hY ρ ((Set.Ioi (0 : ℝ≥0) ×ˢ F) ∪
        (({(0 : ℝ≥0)} : Set ℝ≥0) ×ˢ F)) := (measure_union hdisj hmeas0).symm

/-- Equality of the localized measures on every predictable set, from the martingale property. -/
private lemma nodeLocalizedMeasure_eq_of_martingale_pred {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsIncreasingProcess 𝓕 X) (hY : IsIncreasingProcess 𝓕 Y)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ)
    (hXint : HasIntegrableLimit P (stoppedProcess X ρ))
    (hYint : HasIntegrableLimit P (stoppedProcess Y ρ))
    (hfinX : nodeLocalizedMeasure P X hX ρ Set.univ ≠ ⊤)
    (hfinY : nodeLocalizedMeasure P Y hY ρ Set.univ ≠ ⊤)
    (hMart : Martingale (stoppedProcess (fun t ω => X t ω - Y t ω) ρ) 𝓕 P) :
    ∀ t, MeasurableSet[𝓕.predictable] t →
      nodeLocalizedMeasure P X hX ρ t = nodeLocalizedMeasure P Y hY ρ t := by
  let S : Set (Set (ℝ≥0 × Ω)) :=
    {B | ∃ A : Set Ω, MeasurableSet[𝓕 0] A ∧ B = Set.univ ×ˢ A} ∪
      {B | ∃ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 t] A ∧ B = Set.Ioi t ×ˢ A}
  have hle := node_predictable_le_product 𝓕
  have huniv : nodeLocalizedMeasure P X hX ρ Set.univ =
      nodeLocalizedMeasure P Y hY ρ Set.univ := by
    have h := nodeLocalizedMeasure_univ_prod_eq_of_martingale hX hY hρ hXint hYint hMart
      (F := Set.univ) MeasurableSet.univ
    simpa only [Set.univ_prod_univ] using h
  refine MeasurableSpace.induction_on_inter (C := fun s _ =>
      nodeLocalizedMeasure P X hX ρ s = nodeLocalizedMeasure P Y hY ρ s)
    (h_eq := predictable_eq_generateFrom_prod 𝓕)
    (h_inter := node_isPiSystem_predictable_generators 𝓕) ?_ ?_ ?_ ?_
  · simp
  · rintro B (⟨A, hA, rfl⟩ | ⟨s, A, hA, rfl⟩)
    · exact nodeLocalizedMeasure_univ_prod_eq_of_martingale hX hY hρ hXint hYint hMart hA
    · exact nodeLocalizedMeasure_Ioi_prod_eq_of_martingale hX hY hρ hXint hYint hMart s hA
  · intro t ht hEq
    have htp : MeasurableSet t := hle t ht
    have hfinXt : nodeLocalizedMeasure P X hX ρ t ≠ ⊤ :=
      ne_top_of_le_ne_top hfinX (measure_mono (Set.subset_univ t))
    have hfinYt : nodeLocalizedMeasure P Y hY ρ t ≠ ⊤ :=
      ne_top_of_le_ne_top hfinY (measure_mono (Set.subset_univ t))
    rw [measure_compl htp hfinXt, measure_compl htp hfinYt, hEq, huniv]
  · intro f hdisj hfm hEq
    rw [measure_iUnion hdisj (fun i => hle _ (hfm i)),
      measure_iUnion hdisj (fun i => hle _ (hfm i))]
    congr 1
    funext i
    exact hEq i

/-- Equality of the localized integrals for every predictable nonnegative process. -/
private lemma nodeLocalizedMeasure_lintegral_eq_of_martingale_pred {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsIncreasingProcess 𝓕 X) (hY : IsIncreasingProcess 𝓕 Y)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ)
    (hXint : HasIntegrableLimit P (stoppedProcess X ρ))
    (hYint : HasIntegrableLimit P (stoppedProcess Y ρ))
    (hfinX : nodeLocalizedMeasure P X hX ρ Set.univ ≠ ⊤)
    (hfinY : nodeLocalizedMeasure P Y hY ρ Set.univ ≠ ⊤)
    (hMart : Martingale (stoppedProcess (fun t ω => X t ω - Y t ω) ρ) 𝓕 P)
    {V : ℝ≥0 → Ω → ℝ≥0∞} (hV : Measurable[𝓕.predictable] (Function.uncurry V)) :
    ∫⁻ p, Function.uncurry V p ∂(nodeLocalizedMeasure P X hX ρ) =
      ∫⁻ p, Function.uncurry V p ∂(nodeLocalizedMeasure P Y hY ρ) := by
  let νX := nodeLocalizedMeasure P X hX ρ
  let νY := nodeLocalizedMeasure P Y hY ρ
  have hpred := nodeLocalizedMeasure_eq_of_martingale_pred hX hY hρ hXint hYint hfinX hfinY hMart
  change ∫⁻ p, Function.uncurry V p ∂νX = ∫⁻ p, Function.uncurry V p ∂νY
  let hle := node_predictable_le_product 𝓕
  refine @Measurable.ennreal_induction (ℝ≥0 × Ω) 𝓕.predictable
    (fun f => ∫⁻ p, f p ∂νX = ∫⁻ p, f p ∂νY) ?_ ?_ ?_ _ hV
  · intro c s hs
    have hsP : MeasurableSet s := hle s hs
    calc
      ∫⁻ p, s.indicator (fun _ => c) p ∂νX = c * νX s :=
        lintegral_indicator_const (μ := νX) hsP c
      _ = c * νY s := by
        have hsEq : νX s = νY s := hpred s hs
        rw [hsEq]
      _ = ∫⁻ p, s.indicator (fun _ => c) p ∂νY :=
        (lintegral_indicator_const (μ := νY) hsP c).symm
  · intro f g _ hf hg hMf hMg
    have hfP : Measurable f := hf.mono hle le_rfl
    calc
      ∫⁻ p, (f + g) p ∂νX = ∫⁻ p, f p ∂νX + ∫⁻ p, g p ∂νX :=
        lintegral_add_left hfP g
      _ = ∫⁻ p, f p ∂νY + ∫⁻ p, g p ∂νY := by rw [hMf, hMg]
      _ = ∫⁻ p, (f + g) p ∂νY := (lintegral_add_left hfP g).symm
  · intro f hf hm hMf
    have hfP : ∀ n, Measurable (f n) := fun n => (hf n).mono hle le_rfl
    calc
      ∫⁻ p, (fun x => ⨆ n, f n x) p ∂νX = ⨆ n, ∫⁻ p, f n p ∂νX := lintegral_iSup hfP hm
      _ = ⨆ n, ∫⁻ p, f n p ∂νY := by
        congr 1
        funext n
        exact hMf n
      _ = ∫⁻ p, (fun x => ⨆ n, f n x) p ∂νY := (lintegral_iSup hfP hm).symm

end PredictableEquality

section Localizing

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

private lemma node_coe_untopA {x : WithTop ℝ≥0} (hx : x ≠ ⊤) :
    ((x.untopA : ℝ≥0) : WithTop ℝ≥0) = x := by
  cases x with
  | top => exact absurd rfl hx
  | coe r => exact congrArg (fun y : ℝ≥0 => (y : WithTop ℝ≥0)) (node_untopA_coe r)

private lemma node_stoppedProcess_stoppedProcess {M : ℝ≥0 → Ω → ℝ}
    {ρ υ : Ω → WithTop ℝ≥0} (hρυ : ∀ ω, ρ ω ≤ υ ω) :
    stoppedProcess (stoppedProcess M υ) ρ = stoppedProcess M ρ := by
  funext a ω
  simp only [stoppedProcess]
  have hmin_fin : min (a : WithTop ℝ≥0) (ρ ω) ≠ ⊤ :=
    ne_top_of_le_ne_top (WithTop.coe_ne_top (a := a)) (min_le_left _ _)
  rw [node_coe_untopA hmin_fin]
  have hle : min (a : WithTop ℝ≥0) (ρ ω) ≤ υ ω :=
    le_trans (min_le_right _ _) (hρυ ω)
  rw [min_eq_left hle]

/-- Stopping a martingale at a smaller stopping time yields a martingale, in continuous time under
right-continuity. -/
private lemma node_martingale_stoppedProcess_of_le {M : ℝ≥0 → Ω → ℝ}
    {υ ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ) (hρυ : ∀ ω, ρ ω ≤ υ ω)
    (hSA : StronglyAdapted 𝓕 (stoppedProcess M ρ))
    (hM : Martingale (stoppedProcess M υ) 𝓕 P)
    (hMrc : ∀ ω, IsRightContinuous fun t => M t ω) :
    Martingale (stoppedProcess M ρ) 𝓕 P := by
  let N : ℝ≥0 → Ω → ℝ := stoppedProcess M υ
  have hN : Martingale N 𝓕 P := hM
  have hNrc : ∀ᵐ ω ∂P, IsRightContinuous fun t => N t ω :=
    ae_of_all _ fun ω => node_isRightContinuous_stoppedProcess (hMrc ω) (υ ω)
  have hN_eq : stoppedProcess N ρ = stoppedProcess M ρ :=
    node_stoppedProcess_stoppedProcess hρυ
  refine ⟨hSA, fun s t hst => ?_⟩
  let τmin : Ω → WithTop ℝ≥0 := fun ω => min (t : WithTop ℝ≥0) (ρ ω)
  have hτmin : IsStoppingTime 𝓕 τmin :=
    (isStoppingTime_const 𝓕 t).min hρ
  have hbdd : IsAEBoundedTime P τmin := ⟨t, ae_of_all _ fun ω => min_le_left _ _⟩
  obtain ⟨hσ, hσamb⟩ := Kallenberg.ambientSpace_const 𝓕 s
  have hNst : ∀ ω, stoppedValue N τmin ω = stoppedProcess M ρ t ω := by
    intro ω
    have h1 : stoppedValue N τmin ω = stoppedProcess N ρ t ω := rfl
    rw [h1, hN_eq]
  have hNstL : ∀ ω,
      stoppedValue N (fun ω => min (s : WithTop ℝ≥0) (τmin ω)) ω =
        stoppedProcess M ρ s ω := by
    intro ω
    have hmin : min (s : WithTop ℝ≥0) (τmin ω) = min (s : WithTop ℝ≥0) (ρ ω) := by
      simp only [τmin]
      rw [← min_assoc, min_eq_left (WithTop.coe_le_coe.mpr hst)]
    have h1 : stoppedValue N (fun ω => min (s : WithTop ℝ≥0) (τmin ω)) ω =
        stoppedProcess N ρ s ω := by
      simp only [stoppedValue, stoppedProcess, hmin]
    rw [h1, hN_eq]
  have hle := (submartingale_stoppedValue_min_le_condExp hN.submartingale hNrc hσ hτmin hbdd).2
  have hle' : stoppedProcess M ρ s ≤ᵐ[P] P[stoppedProcess M ρ t | 𝓕 s] := by
    have hle'' : stoppedValue N (fun ω => min (s : WithTop ℝ≥0) (τmin ω)) ≤ᵐ[P]
        P[stoppedValue N τmin | hσ.ambientSpace] := hle
    have hEqL : stoppedValue N (fun ω => min (s : WithTop ℝ≥0) (τmin ω)) =ᵐ[P]
        stoppedProcess M ρ s := Filter.Eventually.of_forall hNstL
    have hEqR : stoppedValue N τmin =ᵐ[P] stoppedProcess M ρ t :=
      Filter.Eventually.of_forall hNst
    have hcond : P[stoppedValue N τmin | hσ.ambientSpace] =ᵐ[P]
        P[stoppedProcess M ρ t | 𝓕 s] := by
      rw [hσamb]
      exact condExp_congr_ae hEqR
    filter_upwards [hle'', hEqL, hcond] with ω h1 h2 h3
    rwa [h2, h3] at h1
  have hleNeg := (submartingale_stoppedValue_min_le_condExp
    hN.neg.submartingale (hNrc.mono fun ω hω => hω.neg) hσ hτmin hbdd).2
  have hleNeg' : P[stoppedProcess M ρ t | 𝓕 s] ≤ᵐ[P] stoppedProcess M ρ s := by
    have hleNeg'' : stoppedValue (-N) (fun ω => min (s : WithTop ℝ≥0) (τmin ω)) ≤ᵐ[P]
        P[stoppedValue (-N) τmin | hσ.ambientSpace] := hleNeg
    have hNegL : stoppedValue (-N) (fun ω => min (s : WithTop ℝ≥0) (τmin ω)) =
        - stoppedValue N (fun ω => min (s : WithTop ℝ≥0) (τmin ω)) := by
      funext ω
      simp [stoppedValue]
    have hNegR : stoppedValue (-N) τmin = - stoppedValue N τmin := by
      funext ω
      simp [stoppedValue]
    have hcond : P[stoppedValue (-N) τmin | hσ.ambientSpace] =ᵐ[P]
        - P[stoppedProcess M ρ t | 𝓕 s] := by
      rw [hσamb]
      calc
        P[stoppedValue (-N) τmin | 𝓕 s] =ᵐ[P]
            P[-stoppedValue N τmin | 𝓕 s] := condExp_congr_ae
              (Filter.Eventually.of_forall fun ω => by simp [hNegR])
        _ =ᵐ[P] - P[stoppedValue N τmin | 𝓕 s] := condExp_neg _ _
        _ =ᵐ[P] - P[stoppedProcess M ρ t | 𝓕 s] :=
          (condExp_congr_ae (Filter.Eventually.of_forall hNst)).neg
    have hEqL : stoppedValue (-N) (fun ω => min (s : WithTop ℝ≥0) (τmin ω)) =ᵐ[P]
        - stoppedProcess M ρ s := by
      filter_upwards [Filter.Eventually.of_forall (fun ω => congrFun hNegL ω),
        Filter.Eventually.of_forall hNstL] with ω h1 h2
      rw [h1]
      simp only [Pi.neg_apply]
      exact congrArg Neg.neg h2
    filter_upwards [hleNeg'', hEqL, hcond] with ω h1 h2 h3
    rw [h2, h3] at h1
    simpa using h1
  exact (hle'.antisymm hleNeg').symm

end Localizing

section LocalizedLimit

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

private lemma nodeLocalizedMeasure_lintegral_eq_compProd (A : ℝ≥0 → Ω → ℝ)
    (hA : IsIncreasingProcess 𝓕 A) (ρ : Ω → WithTop ℝ≥0)
    {V : ℝ≥0 → Ω → ℝ≥0∞} (hV : Measurable[𝓕.predictable] (Function.uncurry V)) :
    ∫⁻ q, Function.uncurry V q ∂(nodeLocalizedMeasure P A hA ρ) =
      ∫⁻ p in {p : Ω × ℝ≥0 | (p.2 : WithTop ℝ≥0) ≤ ρ p.1},
        Function.uncurry V (Prod.swap p) ∂(P.compProd (nodePathKernel A hA)) := by
  have hVprod : Measurable (Function.uncurry V) :=
    hV.mono (node_predictable_le_product 𝓕) le_rfl
  unfold nodeLocalizedMeasure nodeLocalizedProduct
  rw [lintegral_map hVprod measurable_swap]

/-- The localized integrals converge to the unlocalized integral along a localizing sequence. -/
private lemma node_tendsto_localized_lintegral (A : ℝ≥0 → Ω → ℝ) (hA : IsIncreasingProcess 𝓕 A)
    {ρ : ℕ → Ω → WithTop ℝ≥0} (hρ : IsLocalizingSequence 𝓕 ρ P)
    {V : ℝ≥0 → Ω → ℝ≥0∞} (hV : Measurable[𝓕.predictable] (Function.uncurry V)) :
    Tendsto (fun n => ∫⁻ q, Function.uncurry V q ∂(nodeLocalizedMeasure P A hA (ρ n)))
      atTop (𝓝 (∫⁻ ω, stieltjesLIntegral V A ω ∂P)) := by
  classical
  let μ : Measure (Ω × ℝ≥0) := P.compProd (nodePathKernel A hA)
  let E : ℕ → Set (Ω × ℝ≥0) := fun n => {p : Ω × ℝ≥0 | (p.2 : WithTop ℝ≥0) ≤ ρ n p.1}
  let f : Ω × ℝ≥0 → ℝ≥0∞ := fun p => Function.uncurry V (Prod.swap p)
  have hVprod : Measurable (Function.uncurry V) :=
    hV.mono (node_predictable_le_product 𝓕) le_rfl
  have hf : Measurable f := by
    simpa [f, Function.comp_def] using hVprod.comp measurable_swap
  have hEmeas (n : ℕ) : MeasurableSet (E n) :=
    node_measurableSet_le_stoppingTime (hρ.isStoppingTime n)
  let g : ℕ → Ω × ℝ≥0 → ℝ≥0∞ := fun n p => (E n).indicator f p
  have hgmeas (n : ℕ) : Measurable (g n) := (hf.indicator (hEmeas n))
  have hae_good : ∀ᵐ ω ∂P, (Monotone fun n => ρ n ω) ∧
      Tendsto (fun n => ρ n ω) atTop (𝓝 ⊤) := hρ.mono.and hρ.tendsto_top
  have hfail : P {ω | ¬ ((Monotone fun n => ρ n ω) ∧
      Tendsto (fun n => ρ n ω) atTop (𝓝 ⊤))} = 0 := (ae_iff.mp hae_good)
  obtain ⟨N, hNsub, hNmeas, hNzero⟩ := exists_measurable_superset_of_null hfail
  let G : Set Ω := Nᶜ
  have hGgood : ∀ ω ∈ G, (Monotone fun n => ρ n ω) ∧
      Tendsto (fun n => ρ n ω) atTop (𝓝 ⊤) := by
    intro ω hω
    by_contra hbad
    exact hω (hNsub hbad)
  have hNprod : μ (N ×ˢ Set.univ) = 0 := by
    change (P.compProd (nodePathKernel A hA)) (N ×ˢ Set.univ) = 0
    rw [Measure.compProd_apply_prod hNmeas MeasurableSet.univ]
    have hrest : P.restrict N = 0 := Measure.restrict_eq_zero.mpr hNzero
    rw [show (∫⁻ a in N, (nodePathKernel A hA) a Set.univ ∂P) =
        ∫⁻ a, (nodePathKernel A hA) a Set.univ ∂(P.restrict N) from rfl,
      hrest, lintegral_zero_measure]
  have hμ_ae : ∀ᵐ p ∂μ, p.1 ∈ G := by
    rw [ae_iff]
    have hset : {p : Ω × ℝ≥0 | ¬ p.1 ∈ G} = N ×ˢ Set.univ := by
      ext p
      simp [G]
    rw [hset]
    exact hNprod
  have hmono_good : ∀ p, p.1 ∈ G → Monotone fun n => g n p := by
    intro p hp m n hmn
    have hρmono := (hGgood p.1 hp).1 hmn
    have hsub : p ∈ E m → p ∈ E n := fun hm => le_trans hm hρmono
    simp only [g]
    by_cases hm : p ∈ E m
    · have hn : p ∈ E n := hsub hm
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hn]
    · rw [Set.indicator_of_notMem hm]
      exact zero_le
  have htend_good : ∀ p, p.1 ∈ G → Tendsto (fun n => g n p) atTop (𝓝 (f p)) := by
    intro p hp
    have hev : ∀ᶠ n in atTop, p ∈ E n := by
      have hmem : Set.Ici (p.2 : WithTop ℝ≥0) ∈ 𝓝 (⊤ : WithTop ℝ≥0) :=
        Filter.mem_of_superset (Ioi_mem_nhds (WithTop.coe_lt_top p.2))
          (fun y hy => Set.mem_Ici.mpr (le_of_lt hy))
      exact (hGgood p.1 hp).2.eventually hmem
    refine (tendsto_const_nhds (x := f p)).congr' ?_
    filter_upwards [hev] with n hn
    simp [g, Set.indicator_of_mem hn]
  have hmono_ae : ∀ᵐ p ∂μ, Monotone fun n => g n p :=
    hμ_ae.mono fun p hp => hmono_good p hp
  have htend_ae : ∀ᵐ p ∂μ, Tendsto (fun n => g n p) atTop (𝓝 (f p)) :=
    hμ_ae.mono fun p hp => htend_good p hp
  have hT := lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (hgmeas n).aemeasurable) hmono_ae htend_ae
  have hrep (n : ℕ) :
      ∫⁻ q, Function.uncurry V q ∂(nodeLocalizedMeasure P A hA (ρ n)) = ∫⁻ p, g n p ∂μ := by
    rw [nodeLocalizedMeasure_lintegral_eq_compProd A hA (ρ n) hV]
    change (∫⁻ p in E n, f p ∂μ) = ∫⁻ p, g n p ∂μ
    exact (lintegral_indicator (hEmeas n) f).symm
  have hTloc : Tendsto (fun n => ∫⁻ q, Function.uncurry V q ∂(nodeLocalizedMeasure P A hA (ρ n)))
      atTop (𝓝 (∫⁻ p, f p ∂μ)) := by
    simpa only [← hrep] using hT
  have hcomp : ∫⁻ p, f p ∂μ = ∫⁻ ω, stieltjesLIntegral V A ω ∂P := by
    change ∫⁻ p, Function.uncurry V (Prod.swap p) ∂(P.compProd (nodePathKernel A hA)) =
      ∫⁻ ω, stieltjesLIntegral V A ω ∂P
    rw [Measure.lintegral_compProd (by
      simpa [Function.comp_def] using hVprod.comp measurable_swap)]
    rfl
  rw [hcomp] at hTloc
  exact hTloc

end LocalizedLimit

section DirectionOne

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

private lemma node_lintegral_eq_of_isCompensator {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsIncreasingProcess 𝓕 X) (hXint : HasLocallyIntegrableLimit 𝓕 P X)
    (hY : IsIncreasingProcess 𝓕 Y) (hYint : HasLocallyIntegrableLimit 𝓕 P Y)
    (hMloc : IsLocalMartingale 𝓕 P fun t ω => X t ω - Y t ω)
    {V : ℝ≥0 → Ω → ℝ≥0∞} (hV : Measurable[𝓕.predictable] (Function.uncurry V)) :
    ∫⁻ ω, stieltjesLIntegral V X ω ∂P = ∫⁻ ω, stieltjesLIntegral V Y ω ∂P := by
  classical
  obtain ⟨τX, hτXloc, hτXint⟩ := hXint
  obtain ⟨τY, hτYloc, hτYint⟩ := hYint
  obtain ⟨τM, hτMloc, hτMmart⟩ := hMloc.exists_localizing
  let ρ : ℕ → Ω → WithTop ℝ≥0 := min τM (min τX τY)
  have hρloc : IsLocalizingSequence 𝓕 ρ P := hτMloc.min (hτXloc.min hτYloc)
  have hρstopping (n : ℕ) : IsStoppingTime 𝓕 (ρ n) := hρloc.isStoppingTime n
  have hρ_le_τM (n : ℕ) : ∀ ω, ρ n ω ≤ τM n ω := by
    intro ω
    exact min_le_left (τM n ω) (min (τX n ω) (τY n ω))
  have hρ_le_τX (n : ℕ) : ∀ ω, ρ n ω ≤ τX n ω := by
    intro ω
    exact le_trans (min_le_right (τM n ω) (min (τX n ω) (τY n ω)))
      (min_le_left (τX n ω) (τY n ω))
  have hρ_le_τY (n : ℕ) : ∀ ω, ρ n ω ≤ τY n ω := by
    intro ω
    exact le_trans (min_le_right (τM n ω) (min (τX n ω) (τY n ω)))
      (min_le_right (τX n ω) (τY n ω))
  have hρXint (n : ℕ) : HasIntegrableLimit P (stoppedProcess X (ρ n)) :=
    node_hasIntegrableLimit_stoppedProcess_of_le hX (hρ_le_τX n) (hτXint n)
  have hρYint (n : ℕ) : HasIntegrableLimit P (stoppedProcess Y (ρ n)) :=
    node_hasIntegrableLimit_stoppedProcess_of_le hY (hρ_le_τY n) (hτYint n)
  let M : ℝ≥0 → Ω → ℝ := fun t ω => X t ω - Y t ω
  have hM0point : ∀ ω, M 0 ω = 0 := by
    intro ω
    simp [M, hX.zero ω, hY.zero ω]
  have hτM_mart (n : ℕ) : Martingale (stoppedProcess M (τM n)) 𝓕 P := by
    have hM_eq : (fun t ω => stoppedProcess M (τM n) t ω - M 0 ω) =
        stoppedProcess M (τM n) := by
      funext t ω
      rw [hM0point ω, sub_zero]
    have h := hτMmart n
    rwa [hM_eq] at h
  have hMrc : ∀ ω, IsRightContinuous fun t : ℝ≥0 => M t ω :=
    fun ω => (hX.isRightContinuous ω).sub (hY.isRightContinuous ω)
  have hρSA (n : ℕ) : StronglyAdapted 𝓕 (stoppedProcess M (ρ n)) := by
    have hpt : stoppedProcess M (ρ n) =
        fun t ω => stoppedProcess X (ρ n) t ω - stoppedProcess Y (ρ n) t ω :=
      node_stoppedProcess_sub X Y (ρ n)
    rw [hpt]
    exact (node_stronglyAdapted_stoppedProcess_of_rightContinuous hX.adapted hX.isRightContinuous
        (hρstopping n)).sub
      (node_stronglyAdapted_stoppedProcess_of_rightContinuous hY.adapted hY.isRightContinuous
        (hρstopping n))
  have hρ_mart (n : ℕ) : Martingale (stoppedProcess M (ρ n)) 𝓕 P :=
    node_martingale_stoppedProcess_of_le (hρstopping n) (hρ_le_τM n) (hρSA n) (hτM_mart n) hMrc
  have hfinX (n : ℕ) : nodeLocalizedMeasure P X hX (ρ n) Set.univ ≠ ⊤ :=
    nodeLocalizedMeasure_univ_ne_top (P := P) X hX (hρstopping n) (hρXint n)
  have hfinY (n : ℕ) : nodeLocalizedMeasure P Y hY (ρ n) Set.univ ≠ ⊤ :=
    nodeLocalizedMeasure_univ_ne_top (P := P) Y hY (hρstopping n) (hρYint n)
  have hloc (n : ℕ) :
      ∫⁻ q, Function.uncurry V q ∂(nodeLocalizedMeasure P X hX (ρ n)) =
        ∫⁻ q, Function.uncurry V q ∂(nodeLocalizedMeasure P Y hY (ρ n)) :=
    nodeLocalizedMeasure_lintegral_eq_of_martingale_pred hX hY (hρstopping n)
      (hρXint n) (hρYint n) (hfinX n) (hfinY n) (hρ_mart n) hV
  have hTX := node_tendsto_localized_lintegral X hX hρloc hV
  have hTY := node_tendsto_localized_lintegral Y hY hρloc hV
  have hseq : (fun n : ℕ => ∫⁻ q, Function.uncurry V q
        ∂(nodeLocalizedMeasure P X hX (ρ n))) =
      fun n : ℕ => ∫⁻ q, Function.uncurry V q
        ∂(nodeLocalizedMeasure P Y hY (ρ n)) := by
    funext n
    exact hloc n
  have hTX' : Tendsto (fun n : ℕ => ∫⁻ q, Function.uncurry V q
        ∂(nodeLocalizedMeasure P Y hY (ρ n))) atTop
      (𝓝 (∫⁻ ω, stieltjesLIntegral V X ω ∂P)) := by
    simpa only [hseq] using hTX
  exact tendsto_nhds_unique hTX' hTY

end DirectionOne

section DirectionTwo

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

open Classical in
/-- The indicator of `(s, t] × F` cut at a stopping time is predictable. -/
private lemma node_predictable_ioc_le_rho_indicator {ρ : Ω → WithTop ℝ≥0}
    (hρ : IsStoppingTime 𝓕 ρ) {s t : ℝ≥0} {F : Set Ω}
    (hF : MeasurableSet[𝓕 s] F) :
    Measurable[𝓕.predictable]
      (Function.uncurry fun u ω => if u ∈ Set.Ioc s t ∧ ω ∈ F ∧
        (u : WithTop ℝ≥0) ≤ ρ ω then (1 : ℝ≥0∞) else 0) := by
  classical
  let W : Set (ℝ≥0 × Ω) :=
    (Set.Ioc s t ×ˢ F) ∩ {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ ρ p.2}
  have hW1 : MeasurableSet[𝓕.predictable] (Set.Ioc s t ×ˢ F) :=
    measurableSet_predictable_Ioc_prod (𝓕 := 𝓕) s t hF
  have hlt : MeasurableSet[𝓕.predictable]
      {p : ℝ≥0 × Ω | ρ p.2 < (p.1 : WithTop ℝ≥0)} := by
    rw [predictable_eq_generateFrom_Ioi_time]
    exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨ρ, hρ, rfl⟩)
  have hW2 : MeasurableSet[𝓕.predictable]
      {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ ρ p.2} := by
    have hset : {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ ρ p.2} =
        {p : ℝ≥0 × Ω | ρ p.2 < (p.1 : WithTop ℝ≥0)}ᶜ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
    rw [hset]
    exact hlt.compl
  have hW : MeasurableSet[𝓕.predictable] W := hW1.inter hW2
  have hfun : (Function.uncurry fun u ω =>
      if u ∈ Set.Ioc s t ∧ ω ∈ F ∧ (u : WithTop ℝ≥0) ≤ ρ ω then (1 : ℝ≥0∞) else 0) =
      W.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext p
    rcases p with ⟨u, ω⟩
    change (if u ∈ Set.Ioc s t ∧ ω ∈ F ∧ (u : WithTop ℝ≥0) ≤ ρ ω then (1 : ℝ≥0∞) else 0) =
      W.indicator (fun _ => (1 : ℝ≥0∞)) (u, ω)
    by_cases h : u ∈ Set.Ioc s t ∧ ω ∈ F ∧ (u : WithTop ℝ≥0) ≤ ρ ω
    · have hmem : (u, ω) ∈ W := by
        simp only [W, Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq]
        exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
      rw [ite_eq_left h, Set.indicator_of_mem hmem]
    · have hmem : (u, ω) ∉ W := by
        simp only [W, Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq]
        tauto
      rw [ite_eq_right h, Set.indicator_of_notMem hmem]
  rw [hfun]
  exact (measurable_const (a := (1 : ℝ≥0∞))).indicator hW

omit [IsProbabilityMeasure P] in
open Classical in
/-- Turn equality of Stieltjes `lintegral`s of interval indicators into equality of real set
integrals. -/
private lemma node_real_setIntegral_eq_of_lintegral_if_eq {A B : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (hB : IsIncreasingProcess 𝓕 B)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ)
    (hAint : HasIntegrableLimit P (stoppedProcess A ρ))
    (hBint : HasIntegrableLimit P (stoppedProcess B ρ))
    {s t : ℝ≥0} (hst : s ≤ t) {F : Set Ω} (hF : MeasurableSet F)
    (hlin : ∫⁻ ω, (if ω ∈ F then
        ENNReal.ofReal (stoppedProcess A ρ t ω - stoppedProcess A ρ s ω) else 0) ∂P =
      ∫⁻ ω, (if ω ∈ F then
        ENNReal.ofReal (stoppedProcess B ρ t ω - stoppedProcess B ρ s ω) else 0) ∂P) :
    ∫ ω in F, (stoppedProcess A ρ t ω - stoppedProcess A ρ s ω) ∂P =
      ∫ ω in F, (stoppedProcess B ρ t ω - stoppedProcess B ρ s ω) ∂P := by
  classical
  have hAt := node_integrable_stoppedProcess hA hρ hAint t
  have hAs := node_integrable_stoppedProcess hA hρ hAint s
  have hBt := node_integrable_stoppedProcess hB hρ hBint t
  have hBs := node_integrable_stoppedProcess hB hρ hBint s
  have hIA : Integrable (F.indicator fun ω => stoppedProcess A ρ t ω - stoppedProcess A ρ s ω) P :=
    (hAt.sub hAs).indicator hF
  have hIB : Integrable (F.indicator fun ω => stoppedProcess B ρ t ω - stoppedProcess B ρ s ω) P :=
    (hBt.sub hBs).indicator hF
  have hIAnn : 0 ≤ᵐ[P] (F.indicator fun ω => stoppedProcess A ρ t ω - stoppedProcess A ρ s ω) :=
    Filter.Eventually.of_forall fun ω => by
      by_cases hω : ω ∈ F
      · rw [Set.indicator_of_mem hω]
        exact sub_nonneg.mpr (node_stoppedProcess_mono hA ρ hst ω)
      · rw [Set.indicator_of_notMem hω]
        exact le_rfl
  have hIBnn : 0 ≤ᵐ[P] (F.indicator fun ω => stoppedProcess B ρ t ω - stoppedProcess B ρ s ω) :=
    Filter.Eventually.of_forall fun ω => by
      by_cases hω : ω ∈ F
      · rw [Set.indicator_of_mem hω]
        exact sub_nonneg.mpr (node_stoppedProcess_mono hB ρ hst ω)
      · rw [Set.indicator_of_notMem hω]
        exact le_rfl
  have haA : (fun ω => if ω ∈ F then
        ENNReal.ofReal (stoppedProcess A ρ t ω - stoppedProcess A ρ s ω) else 0) =
      fun ω => ENNReal.ofReal
        (F.indicator (fun ω => stoppedProcess A ρ t ω - stoppedProcess A ρ s ω) ω) := by
    funext ω
    by_cases hω : ω ∈ F
    · rw [ite_eq_left hω, Set.indicator_of_mem hω]
    · rw [ite_eq_right hω, Set.indicator_of_notMem hω]
      simp
  have haB : (fun ω => if ω ∈ F then
        ENNReal.ofReal (stoppedProcess B ρ t ω - stoppedProcess B ρ s ω) else 0) =
      fun ω => ENNReal.ofReal
        (F.indicator (fun ω => stoppedProcess B ρ t ω - stoppedProcess B ρ s ω) ω) := by
    funext ω
    by_cases hω : ω ∈ F
    · rw [ite_eq_left hω, Set.indicator_of_mem hω]
    · rw [ite_eq_right hω, Set.indicator_of_notMem hω]
      simp
  have hlinInd :
      ∫⁻ ω, ENNReal.ofReal
        (F.indicator (fun ω => stoppedProcess A ρ t ω - stoppedProcess A ρ s ω) ω) ∂P =
      ∫⁻ ω, ENNReal.ofReal
        (F.indicator (fun ω => stoppedProcess B ρ t ω - stoppedProcess B ρ s ω) ω) ∂P := by
    rw [← haA, ← haB]
    exact hlin
  rw [← ofReal_integral_eq_lintegral_ofReal hIA hIAnn,
    ← ofReal_integral_eq_lintegral_ofReal hIB hIBnn] at hlinInd
  have hrealInt : ENNReal.ofReal
        (∫ ω, F.indicator (fun ω => stoppedProcess A ρ t ω - stoppedProcess A ρ s ω) ω ∂P) =
      ENNReal.ofReal
        (∫ ω, F.indicator (fun ω => stoppedProcess B ρ t ω - stoppedProcess B ρ s ω) ω ∂P) :=
    hlinInd
  have hreal := (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun ω => by
      by_cases hω : ω ∈ F
      · rw [Set.indicator_of_mem hω]
        exact sub_nonneg.mpr (node_stoppedProcess_mono hA ρ hst ω)
      · rw [Set.indicator_of_notMem hω]
        simp)
    (integral_nonneg fun ω => by
      by_cases hω : ω ∈ F
      · rw [Set.indicator_of_mem hω]
        exact sub_nonneg.mpr (node_stoppedProcess_mono hB ρ hst ω)
      · rw [Set.indicator_of_notMem hω]
        simp)).mp hrealInt
  rw [integral_indicator hF, integral_indicator hF] at hreal
  exact hreal

private lemma node_isLocalMartingale_of_lintegral_eq {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsIncreasingProcess 𝓕 X) (hXint : HasLocallyIntegrableLimit 𝓕 P X)
    (hY : IsIncreasingProcess 𝓕 Y) (hYint : HasLocallyIntegrableLimit 𝓕 P Y)
    (hV : ∀ V : ℝ≥0 → Ω → ℝ≥0∞, Measurable[𝓕.predictable] (Function.uncurry V) →
      ∫⁻ ω, stieltjesLIntegral V X ω ∂P = ∫⁻ ω, stieltjesLIntegral V Y ω ∂P) :
    IsLocalMartingale 𝓕 P fun t ω => X t ω - Y t ω := by
  classical
  obtain ⟨τX, hτXloc, hτXint⟩ := hXint
  obtain ⟨τY, hτYloc, hτYint⟩ := hYint
  let ρ : ℕ → Ω → WithTop ℝ≥0 := min τX τY
  have hρloc : IsLocalizingSequence 𝓕 ρ P := hτXloc.min hτYloc
  have hρstopping (n : ℕ) : IsStoppingTime 𝓕 (ρ n) := hρloc.isStoppingTime n
  have hρ_le_τX (n : ℕ) : ∀ ω, ρ n ω ≤ τX n ω := fun ω =>
    min_le_left (τX n ω) (τY n ω)
  have hρ_le_τY (n : ℕ) : ∀ ω, ρ n ω ≤ τY n ω := fun ω =>
    min_le_right (τX n ω) (τY n ω)
  have hρXint (n : ℕ) : HasIntegrableLimit P (stoppedProcess X (ρ n)) :=
    node_hasIntegrableLimit_stoppedProcess_of_le hX (hρ_le_τX n) (hτXint n)
  have hρYint (n : ℕ) : HasIntegrableLimit P (stoppedProcess Y (ρ n)) :=
    node_hasIntegrableLimit_stoppedProcess_of_le hY (hρ_le_τY n) (hτYint n)
  let M : ℝ≥0 → Ω → ℝ := fun t ω => X t ω - Y t ω
  have hXst (n : ℕ) : StronglyAdapted 𝓕 (stoppedProcess X (ρ n)) :=
    node_stronglyAdapted_stoppedProcess_of_rightContinuous hX.adapted hX.isRightContinuous
      (hρstopping n)
  have hYst (n : ℕ) : StronglyAdapted 𝓕 (stoppedProcess Y (ρ n)) :=
    node_stronglyAdapted_stoppedProcess_of_rightContinuous hY.adapted hY.isRightContinuous
      (hρstopping n)
  have hMpt (n : ℕ) (a : ℝ≥0) : stoppedProcess M (ρ n) a =
      fun ω => stoppedProcess X (ρ n) a ω - stoppedProcess Y (ρ n) a ω :=
    congrFun (node_stoppedProcess_sub X Y (ρ n)) a
  have hSA (n : ℕ) : StronglyAdapted 𝓕 (stoppedProcess M (ρ n)) := by
    intro a
    rw [hMpt n a]
    exact (hXst n a).sub (hYst n a)
  have hMart (n : ℕ) : Martingale (stoppedProcess M (ρ n)) 𝓕 P := by
    refine ⟨hSA n, fun s t hst => ?_⟩
    · have hXt := node_integrable_stoppedProcess hX (hρstopping n) (hρXint n) t
      have hXs := node_integrable_stoppedProcess hX (hρstopping n) (hρXint n) s
      have hYt := node_integrable_stoppedProcess hY (hρstopping n) (hρYint n) t
      have hYs := node_integrable_stoppedProcess hY (hρstopping n) (hρYint n) s
      symm
      refine @ae_eq_condExp_of_forall_setIntegral_eq Ω ℝ (𝓕 s) m P _ _ _
        (𝓕.le s) _ (fun x => stoppedProcess M (ρ n) t x)
        (fun x => stoppedProcess M (ρ n) s x) ?hf ?hg_int ?hg_eq ?hgm
      · rw [hMpt n t]
        exact hXt.sub hYt
      · intro F hF _
        rw [hMpt n s]
        exact (hXs.sub hYs).integrableOn
      · intro F hF _
        have hFm : MeasurableSet F := (𝓕.le s) F hF
        have hVpred : Measurable[𝓕.predictable]
            (Function.uncurry fun u ω => if u ∈ Set.Ioc s t ∧ ω ∈ F ∧
              (u : WithTop ℝ≥0) ≤ ρ n ω then (1 : ℝ≥0∞) else 0) :=
          node_predictable_ioc_le_rho_indicator (hρstopping n) hF
        have hVeq := hV _ hVpred
        have hlinA :
            ∫⁻ ω, stieltjesLIntegral
              (fun u ω' => if u ∈ Set.Ioc s t ∧ ω' ∈ F ∧
                (u : WithTop ℝ≥0) ≤ ρ n ω' then 1 else 0) X ω ∂P =
            ∫⁻ ω, (if ω ∈ F then ENNReal.ofReal
              (stoppedProcess X (ρ n) t ω - stoppedProcess X (ρ n) s ω) else 0) ∂P :=
          lintegral_congr fun ω =>
            node_stieltjesLIntegral_ioc_le_stoppingTime X hX (ρ n) hst F ω
        have hlinB :
            ∫⁻ ω, stieltjesLIntegral
              (fun u ω' => if u ∈ Set.Ioc s t ∧ ω' ∈ F ∧
                (u : WithTop ℝ≥0) ≤ ρ n ω' then 1 else 0) Y ω ∂P =
            ∫⁻ ω, (if ω ∈ F then ENNReal.ofReal
              (stoppedProcess Y (ρ n) t ω - stoppedProcess Y (ρ n) s ω) else 0) ∂P :=
          lintegral_congr fun ω =>
            node_stieltjesLIntegral_ioc_le_stoppingTime Y hY (ρ n) hst F ω
        have hlinEq :
            ∫⁻ ω, (if ω ∈ F then ENNReal.ofReal
              (stoppedProcess X (ρ n) t ω - stoppedProcess X (ρ n) s ω) else 0) ∂P =
            ∫⁻ ω, (if ω ∈ F then ENNReal.ofReal
              (stoppedProcess Y (ρ n) t ω - stoppedProcess Y (ρ n) s ω) else 0) ∂P :=
          hlinA.symm.trans (hVeq.trans hlinB)
        have hreal := node_real_setIntegral_eq_of_lintegral_if_eq hX hY (hρstopping n)
          (hρXint n) (hρYint n) hst hFm hlinEq
        have hreal' :
            ∫ ω in F, (stoppedProcess X (ρ n) t ω - stoppedProcess Y (ρ n) t ω) ∂P =
            ∫ ω in F, (stoppedProcess X (ρ n) s ω - stoppedProcess Y (ρ n) s ω) ∂P := by
          rw [integral_sub hXt.integrableOn hYt.integrableOn,
            integral_sub hXs.integrableOn hYs.integrableOn]
          rw [integral_sub hXt.integrableOn hXs.integrableOn,
            integral_sub hYt.integrableOn hYs.integrableOn] at hreal
          linarith
        calc
          ∫ x in F, stoppedProcess M (ρ n) s x ∂P
              = ∫ x in F, (stoppedProcess X (ρ n) s x - stoppedProcess Y (ρ n) s x) ∂P := by
                simp only [hMpt n s]
          _ = ∫ x in F, (stoppedProcess X (ρ n) t x - stoppedProcess Y (ρ n) t x) ∂P :=
                hreal'.symm
          _ = ∫ x in F, stoppedProcess M (ρ n) t x ∂P := by
                simp only [hMpt n t]
      · exact (hSA n s).aestronglyMeasurable
  have hM0point : ∀ ω, M 0 ω = 0 := by
    intro ω
    simp [M, hX.zero ω, hY.zero ω]
  have hMart_cent (n : ℕ) :
      Martingale (fun t ω => stoppedProcess M (ρ n) t ω - M 0 ω) 𝓕 P := by
    have hEq : (fun t ω => stoppedProcess M (ρ n) t ω - M 0 ω) =
        stoppedProcess M (ρ n) := by
      funext t ω
      rw [hM0point ω, sub_zero]
    rw [hEq]
    exact hMart n
  refine ⟨?_, ⟨ρ, hρloc, hMart_cent⟩⟩
  intro t
  have hmeas : Measurable[𝓕 t] (M t) := (hX.adapted t).sub (hY.adapted t)
  exact hmeas.stronglyMeasurable

end DirectionTwo

section MainTheorem

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], Lemma 10.13: for locally integrable increasing processes `X`, `Y`, with `Y`
predictable, `Y` is a compensator of `X` iff `E ∫ V dX = E ∫ V dY` for every predictable `V ≥ 0`.
The values of `V` and the expectations are in `[0, ∞]`. -/
theorem isCompensator_iff_lintegral_eq (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsIncreasingProcess 𝓕 X) (hXint : HasLocallyIntegrableLimit 𝓕 P X)
    (hY : IsIncreasingProcess 𝓕 Y) (hYint : HasLocallyIntegrableLimit 𝓕 P Y)
    (hYpred : IsStronglyPredictable 𝓕 Y) :
    IsCompensator 𝓕 P X Y ↔ ∀ V : ℝ≥0 → Ω → ℝ≥0∞, Measurable[𝓕.predictable] (Function.uncurry V) →
      ∫⁻ ω, stieltjesLIntegral V X ω ∂P = ∫⁻ ω, stieltjesLIntegral V Y ω ∂P := by
  have _ := h𝓕
  constructor
  · intro hcomp V hV
    exact node_lintegral_eq_of_isCompensator hX hXint hY hYint hcomp.isLocalMartingale hV
  · intro hV
    refine ⟨hY, hYint, hYpred, ?_, ?_⟩
    · exact node_isLocalMartingale_of_lintegral_eq hX hXint hY hYint hV
    · exact Filter.Eventually.of_forall fun ω => hX.isRightContinuous ω

end MainTheorem

end Kallenberg.Internal.Compensator
