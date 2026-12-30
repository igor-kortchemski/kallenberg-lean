/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.PotentialTheory.HittingKernelChecks
import Kallenberg.Internal.PotentialTheory.DomainOrder
import Kallenberg.Internal.PotentialTheory.ExcursionOrder
import Kallenberg.Internal.PotentialTheory.FiniteLastExit
import Kallenberg.Internal.PotentialTheory.LastVisits
import Kallenberg.Internal.PotentialTheory.RandomEvaluation
import Kallenberg.Internal.PotentialTheory.RegularUnions
import Kallenberg.Internal.PotentialTheory.TraceHit
import Kallenberg.Internal.PotentialTheory.UnitPotential
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.WithTop

/-! # Auxiliary results: Vanishing return count

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.DomainDependence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

namespace GrowingDomain

/-- If the `j`-th excursion hitting time is infinite, then so is the next one. -/
private lemma excursionHittingTime_succ_of_eq_top {E : Type*} [TopologicalSpace E] {D D' K : Set E}
    (ω : ContinuousPath E) (j : ℕ)
    (h : excursionHittingTime D D' K j ω = ⊤) :
    excursionHittingTime D D' K (j + 1) ω = ⊤ := by
  unfold excursionHittingTime
  have hinner : iteratedTime ContinuousPath.shift (excursionHittingTime D D' K j)
      (lastExitTime D K) ω = ⊤ :=
    iteratedTime_of_eq_top ContinuousPath.shift (lastExitTime D K) h
  exact iteratedTime_of_eq_top ContinuousPath.shift (hittingTimeBeforeExit D' K) hinner

/-- For nested sets `S ⊆ T` contained in `V`, if the `j`-th excursion hitting times are
ordered, then the corresponding first exit times from `S` and `T` are ordered. -/
private lemma iterated_exit_le_of_subset {d : ℕ}
    {S T V K : Set (EuclideanSpace ℝ (Fin d))}
    (hT : IsOpen T) (hST : S ⊆ T) (hTV : T ⊆ V)
    (hK : IsClosed K) (hKS : K ⊆ S) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) (j : ℕ)
    (hτ : excursionHittingTime S V K j ω ≤ excursionHittingTime T V K j ω) :
    iteratedTime ContinuousPath.shift (excursionHittingTime S V K j) (domainExitTime S) ω ≤
      iteratedTime ContinuousPath.shift (excursionHittingTime T V K j) (domainExitTime T) ω := by
  classical
  have hKT : K ⊆ T := hKS.trans hST
  by_cases hTtop : excursionHittingTime T V K j ω = ⊤
  · rw [iteratedTime_of_eq_top _ _ hTtop]
    exact le_top
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hTtop
  have hTeq : excursionHittingTime T V K j ω = (t : WithTop ℝ≥0) := ht.symm
  have hSlt : excursionHittingTime S V K j ω < ⊤ :=
    lt_of_le_of_lt hτ (by rw [hTeq]; exact WithTop.coe_lt_top t)
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hSlt.ne
  have hSeq : excursionHittingTime S V K j ω = (s : WithTop ℝ≥0) := hs.symm
  have hst : s ≤ t := WithTop.coe_le_coe.1 (by simpa [hSeq, hTeq] using hτ)
  have hattT := (excursionHittingTime_le_and_exists_notMem hT hTV hK hKT ω j).2.1
    (by rw [hTeq]; exact WithTop.coe_lt_top t)
  have hωtK : ω.1 t ∈ K := by
    have h := hattT.1
    rwa [hTeq, WithTop.untopD_coe] at h
  have hωtT : ω.1 t ∈ T := hKT hωtK
  have hshift0T : (ω.shift t).1 0 ∈ T := by
    change ω.1 (0 + t) ∈ T
    simpa using hωtT
  rw [iteratedTime_of_eq_coe _ _ hSeq, iteratedTime_of_eq_coe _ _ hTeq]
  by_cases hζT_top : domainExitTime T (ω.shift t) = ⊤
  · rw [hζT_top, WithTop.add_top]
    exact le_top
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp hζT_top
  have hζTeq : domainExitTime T (ω.shift t) = (q : WithTop ℝ≥0) := hq.symm
  have hζTpos : 0 < domainExitTime T (ω.shift t) :=
    domainExitTime_pos_of_mem hT hshift0T
  have hqpos : 0 < q := by
    rw [hζTeq] at hζTpos
    exact WithTop.coe_pos.1 hζTpos
  have hnotTshift : (ω.shift t).1 q ∉ T := by
    intro hqT
    have hall : ∀ v : ℝ≥0, v ≤ q → (ω.shift t).1 v ∈ T := by
      intro v hv
      rcases lt_or_eq_of_le hv with hlt | rfl
      · rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ v) with hv0 | hvpos
        · rw [← hv0]
          exact hshift0T
        · exact domainExitTime_mem_of_lt (ω.shift t) hvpos
            (by rw [hζTeq]; exact WithTop.coe_lt_coe.2 hlt)
      · exact hqT
    have hlt := (lt_domainExitTime_iff hT hshift0T q).2 hall
    rw [hζTeq] at hlt
    exact lt_irrefl _ hlt
  have hnotT : ω.1 (t + q) ∉ T := by
    intro hmem
    apply hnotTshift
    change ω.1 (q + t) ∈ T
    rwa [add_comm q t]
  refine le_of_not_gt fun hgt => ?_
  have hsr : s < t + q := by
    calc s ≤ t := hst
      _ < t + q := lt_add_of_pos_right t hqpos
  have hsum : s + ((t + q) - s) = t + q := add_tsub_cancel_of_le hsr.le
  rw [hζTeq, ← WithTop.coe_add] at hgt
  have hsum_lt : (s : WithTop ℝ≥0) + (((t + q) - s : ℝ≥0) : WithTop ℝ≥0) <
      (s : WithTop ℝ≥0) + domainExitTime S (ω.shift s) := by
    calc
      (s : WithTop ℝ≥0) + (((t + q) - s : ℝ≥0) : WithTop ℝ≥0)
          = ((t + q : ℝ≥0) : WithTop ℝ≥0) := by rw [← WithTop.coe_add, hsum]
      _ < (s : WithTop ℝ≥0) + domainExitTime S (ω.shift s) := hgt
  have hu_lt : ((((t + q) - s : ℝ≥0) : WithTop ℝ≥0)) < domainExitTime S (ω.shift s) :=
    (WithTop.add_lt_add_iff_left (WithTop.coe_ne_top : (s : WithTop ℝ≥0) ≠ ⊤)).1 hsum_lt
  have hu_pos : 0 < (t + q) - s := tsub_pos_of_lt hsr
  have hmemS_shift : (ω.shift s).1 ((t + q) - s) ∈ S :=
    domainExitTime_mem_of_lt (ω.shift s) hu_pos hu_lt
  have hmemS : ω.1 (t + q) ∈ S := by
    change ω.1 (((t + q) - s) + s) ∈ S at hmemS_shift
    rwa [add_comm ((t + q) - s) s, add_tsub_cancel_of_le hsr.le] at hmemS_shift
  exact hnotT (hST hmemS)

/-- For nested open sets `S ⊆ T` contained in `V`, the excursion hitting times in `S` are at most
those in `T`, pathwise and for every index. -/
private lemma excursionHittingTime_le_of_subset {d : ℕ}
    {S T V K : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsOpen S) (hT : IsOpen T) (hST : S ⊆ T) (hSV : S ⊆ V) (hTV : T ⊆ V)
    (hK : IsClosed K) (hKS : K ⊆ S) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
    ∀ j : ℕ, excursionHittingTime S V K j ω ≤ excursionHittingTime T V K j ω := by
  classical
  have hKT : K ⊆ T := hKS.trans hST
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
      have hσle := iterated_exit_le_of_subset hT hST hTV hK hKS ω j ih
      have hblockS := (ExcursionOrder.block hS hSV hK hKS ω j).2.2.2
      have hblockT := (ExcursionOrder.block hT hTV hK hKT ω j).2.2.2
      by_contra hnotle
      have hlt : excursionHittingTime T V K (j + 1) ω < excursionHittingTime S V K (j + 1) ω :=
        lt_of_not_ge hnotle
      by_cases htopS : excursionHittingTime S V K (j + 1) ω = ⊤
      · have hTlt_top : excursionHittingTime T V K (j + 1) ω < ⊤ := by
          simpa [htopS] using hlt
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hTlt_top.ne
        have hTeq : excursionHittingTime T V K (j + 1) ω = (r : WithTop ℝ≥0) := hr.symm
        have hb : excursionHittingTime T V K (j + 1) ω < ((r + 1 : ℝ≥0) : WithTop ℝ≥0) := by
          rw [hTeq]
          exact WithTop.coe_lt_coe.2 (lt_add_one r)
        obtain ⟨t, hσTt, htζ, htb, htK⟩ :=
          (hblockT ((r + 1 : ℝ≥0) : WithTop ℝ≥0)).1 hb
        have hσSlt : iteratedTime ContinuousPath.shift (excursionHittingTime S V K j)
            (domainExitTime S) ω < (t : WithTop ℝ≥0) :=
          lt_of_le_of_lt hσle hσTt
        have hltS : excursionHittingTime S V K (j + 1) ω <
            ((r + 1 : ℝ≥0) : WithTop ℝ≥0) :=
          (hblockS ((r + 1 : ℝ≥0) : WithTop ℝ≥0)).2 ⟨t, hσSlt, htζ, htb, htK⟩
        rw [htopS] at hltS
        exact not_top_lt hltS
      · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp htopS
        have hSeq : excursionHittingTime S V K (j + 1) ω = (r : WithTop ℝ≥0) := hr.symm
        rw [hSeq] at hlt
        obtain ⟨t, hσTt, htζ, htr, htK⟩ := (hblockT (r : WithTop ℝ≥0)).1 hlt
        have hσSlt : iteratedTime ContinuousPath.shift (excursionHittingTime S V K j)
            (domainExitTime S) ω < (t : WithTop ℝ≥0) :=
          lt_of_le_of_lt hσle hσTt
        have hltS : excursionHittingTime S V K (j + 1) ω < (r : WithTop ℝ≥0) :=
          (hblockS (r : WithTop ℝ≥0)).2 ⟨t, hσSlt, htζ, htr, htK⟩
        rw [hSeq] at hltS
        exact lt_irrefl _ hltS

/-- For nested open sets `S ⊆ T` with `K ⊆ S`, the number of excursions in `T` that hit `K`
before leaving `V` is at most the corresponding number in `S`. -/
private lemma count_le_of_subset {d : ℕ}
    {S T V K : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsOpen S) (hT : IsOpen T) (hST : S ⊆ T) (hSV : S ⊆ V) (hTV : T ⊆ V)
    (hK : IsClosed K) (hKS : K ⊆ S) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
    DomainOrder.count T V K ω ≤ DomainOrder.count S V K ω := by
  unfold DomainOrder.count
  refine ENNReal.tsum_le_tsum fun j => ?_
  have hτ := excursionHittingTime_le_of_subset hS hT hST hSV hTV hK hKS ω j
  by_cases h : excursionHittingTime T V K j ω < ⊤
  · have hS' : excursionHittingTime S V K j ω < ⊤ := lt_of_le_of_lt hτ h
    simp [h, hS']
  · have h0 : ({w | excursionHittingTime T V K j w < ⊤}.indicator
        (fun _ => (1 : ℝ≥0∞))) ω = 0 := by simp [h]
    rw [h0]
    exact zero_le

end GrowingDomain

/-- [kallenberg2021], Corollary 34.20, continuity from below: let the open sets `U_n` increase to
`D = ⋃ U_n`, a Greenian set; then all the `U_n` are Greenian. For a compact set `K ⊆ D` with regular
boundary, `μ_K^{U_n}(A) → μ_K^D(A)` for every set `A`. In particular the capacities converge, and
the measures converge weakly. The set `K` is contained in `U_n` for all large `n`; the other terms
do not matter. -/
theorem tendsto_equilibriumMeasure_apply_of_monotone_domain {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {U : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hU : ∀ n, IsOpen (U n)) (hmono : Monotone U) (hG : IsGreenian Q (⋃ n, U n))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ regularCompacts Q (⋃ n, U n))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    Tendsto (fun n ↦ equilibriumMeasure Q (U n) K A) atTop
      (𝓝 (equilibriumMeasure Q (⋃ n, U n) K A)) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let V : Set E := ⋃ n, U n
  have hVopen : IsOpen V := isOpen_iUnion hU
  have hUV : ∀ n, U n ⊆ V := fun n => Set.subset_iUnion U n
  obtain ⟨hKcomp, hKV, hKreg⟩ := (mem_regularCompacts_iff Q).1 hK
  have hKclosed : IsClosed K := hKcomp.isClosed
  obtain ⟨N0, hKN0⟩ := by
    have hdirected : Directed (· ⊆ ·) U := fun i j =>
      ⟨max i j, hmono (le_max_left _ _), hmono (le_max_right _ _)⟩
    exact hKcomp.elim_directed_cover U hU (by simpa [V] using hKV) hdirected
  have hKn : ∀ n, N0 ≤ n → K ∈ regularCompacts Q (U n) := by
    intro n hn
    rw [mem_regularCompacts_iff Q]
    exact ⟨hKcomp, hKN0.trans (hmono hn), hKreg⟩
  let ν : Measure (ContinuousPath E) := (equilibriumMeasure Q V K).bind Q
  have hQtrans : Kallenberg.Internal.LocalTime.IsTranslationFamily Q :=
    Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hμ_supp : equilibriumMeasure Q V K Kᶜ = 0 :=
    (greenPotential_equilibriumMeasure_eq_one_and_unique hQ hVopen hG hK).1
  have hgood_meas : MeasurableSet {ω : ContinuousPath E |
      ω.1 0 ∈ K ∧
      hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) K ω = 0 ∧
      0 < domainExitTime V ω ∧
      lastExitTime V K ω < ⊤} := by
    have heval0 : Measurable fun ω : ContinuousPath E => ω.1 0 :=
      Kallenberg.Internal.LocalTime.measurable_continuousPath_eval 0
    have hhit : Measurable fun ω : ContinuousPath E =>
        hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) K ω := by
      simpa [Set.inter_univ] using
        (measurable_hittingPos_inter (E := E) (D := Set.univ) (C := K) isOpen_univ hKclosed)
    have hζ : Measurable (domainExitTime V) := measurable_domainExitTime hVopen
    have hγ : Measurable (lastExitTime V K) := RandomEvaluation.last hVopen hKclosed
    exact (heval0 hKclosed.measurableSet).inter
      ((measurableSet_eq_fun hhit measurable_const).inter
        ((measurableSet_lt measurable_const hζ).inter
          (measurableSet_lt hγ measurable_const)))
  have hgood : ∀ᵐ ω ∂ν, ω.1 0 ∈ K ∧
      hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) K ω = 0 ∧
      0 < domainExitTime V ω ∧ lastExitTime V K ω < ⊤ := by
    refine Measure.ae_comp_of_ae_ae hgood_meas ?_
    filter_upwards [mem_ae_iff.2 hμ_supp] with x hx
    filter_upwards [hQtrans.ae_eval_zero x,
      TraceHit.instant hQ hVopen hK.2 hx,
      ae_lastExitTime_lt_top hQ hVopen hG hKcomp x] with ω hω0 hinst hγfin
    refine ⟨?_, hinst.1, hinst.2, hγfin⟩
    rw [hω0]
    exact hx
  have heventual : ∀ᵐ ω ∂ν, ∀ᶠ n in atTop,
      DomainOrder.count (U n) V K ω = 1 := by
    filter_upwards [hgood] with ω hgoodω
    rcases hgoodω with ⟨hω0K, hhit0, hζpos, hγfin⟩
    have hω0V : ω.1 0 ∈ V := hKV hω0K
    have hγpos : 0 < lastExitTime V K ω := by
      rw [lastExitTime_pos_iff]
      rw [hhit0]
      exact hζpos
    have hlast := lastExitTime_lt_domainExitTime_and_mem_frontier hVopen hKclosed hKV hγpos hγfin
    have hγζ : lastExitTime V K ω < domainExitTime V ω := hlast.1
    have hnoK := hlast.2.2
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hγfin.ne
    have hγeq : lastExitTime V K ω = (r : WithTop ℝ≥0) := hr.symm
    have hγζr : (r : WithTop ℝ≥0) < domainExitTime V ω := by
      rwa [hγeq] at hγζ
    have hmonoSucc : ∀ n, U n ⊆ U (n + 1) := fun n => hmono (Nat.le_succ n)
    obtain ⟨N1, hN1⟩ :=
      (lt_domainExitTime_iff_exists_of_increasing (D := U) (Dlim := V)
        hVopen hU hmonoSucc rfl hω0V r).1 hγζr
    have hτ0 : ∀ n, excursionHittingTime (U n) V K 0 ω = 0 := by
      intro n
      unfold excursionHittingTime hittingTimeBeforeExit
      rw [hhit0]
      simp [hζpos]
    refine eventually_atTop.2 ⟨max N0 N1, fun n hn => ?_⟩
    have hN0n : N0 ≤ n := le_of_max_le_left hn
    have hN1n : N1 ≤ n := le_of_max_le_right hn
    have hKUn : K ⊆ U n := hKN0.trans (hmono hN0n)
    have hτ0n : excursionHittingTime (U n) V K 0 ω = 0 := hτ0 n
    have hγζUn : lastExitTime V K ω < domainExitTime (U n) ω := by
      have hle : domainExitTime (U N1) ω ≤ domainExitTime (U n) ω :=
        domainExitTime_le_of_subset (hmono hN1n) ω
      exact hγeq ▸ lt_of_lt_of_le hN1 hle
    have hshift0 : ω.shift (0 : ℝ≥0) = ω := by
      apply Subtype.ext
      funext s
      simp [ContinuousPath.shift, shiftPath]
    have hσ_eq : iteratedTime ContinuousPath.shift
        (excursionHittingTime (U n) V K 0) (domainExitTime (U n)) ω =
        domainExitTime (U n) ω := by
      rw [iteratedTime_of_eq_coe _ _ hτ0n]
      change (0 : WithTop ℝ≥0) + domainExitTime (U n) (ω.shift 0) = domainExitTime (U n) ω
      rw [hshift0]
      simp
    have hblock := (ExcursionOrder.block (hU n) (hUV n) hKclosed hKUn ω 0).2.2.2
    have hnot : ¬ excursionHittingTime (U n) V K 1 ω < ⊤ := by
      intro hlt
      obtain ⟨t, hσt, htζ, -, htK⟩ := (hblock ⊤).1 hlt
      have hσt' : domainExitTime (U n) ω < (t : WithTop ℝ≥0) := by
        rwa [hσ_eq] at hσt
      exact (hnoK t (lt_trans hγζUn hσt') htζ) htK
    have hτ1 : excursionHittingTime (U n) V K 1 ω = ⊤ :=
      le_antisymm le_top (not_lt.mp hnot)
    have htail : ∀ k : ℕ, excursionHittingTime (U n) V K (k + 1) ω = ⊤ := by
      intro k
      induction k with
      | zero => exact hτ1
      | succ k ih => exact GrowingDomain.excursionHittingTime_succ_of_eq_top ω (k + 1) ih
    unfold DomainOrder.count
    rw [tsum_eq_single 0]
    · simp [hτ0n]
    · intro j hj
      cases j with
      | zero => exact absurd rfl hj
      | succ k =>
          have htop := htail k
          simp [htop]
  let bound : ContinuousPath E → ℝ≥0∞ := DomainOrder.count (U N0) V K
  have hF_meas : ∀ᶠ n in atTop, Measurable fun ω : ContinuousPath E =>
      DomainOrder.count (U n) V K ω := by
    filter_upwards [eventually_ge_atTop N0] with n hn
    exact DomainOrder.meas (hU n) hVopen (hUV n) hKcomp (hKN0.trans (hmono hn))
  have h_bound : ∀ᶠ n in atTop, ∀ᵐ ω ∂ν,
      DomainOrder.count (U n) V K ω ≤ bound ω := by
    filter_upwards [eventually_ge_atTop N0] with n hn
    refine Filter.Eventually.of_forall fun ω => ?_
    exact GrowingDomain.count_le_of_subset (hU N0) (hU n) (hmono hn) (hUV N0) (hUV n)
      hKclosed hKN0 ω
  have hKN0reg : K ∈ regularCompacts Q (U N0) := hKn N0 le_rfl
  have hmassN0 : ∫⁻ ω, bound ω ∂ν = greenCapacity Q (U N0) K :=
    (DomainOrder.mass hQ (hU N0) hVopen (hUV N0) hG hKN0reg).symm
  have h_fin : ∫⁻ ω, bound ω ∂ν ≠ ∞ := by
    rw [hmassN0]
    exact measure_ne_top (equilibriumMeasure Q (U N0) K) Set.univ
  have h_lim : ∀ᵐ ω ∂ν, Tendsto (fun n => DomainOrder.count (U n) V K ω) atTop
      (𝓝 (1 : ℝ≥0∞)) := by
    filter_upwards [heventual] with ω hω
    exact tendsto_nhds_of_eventually_eq hω
  have hint_tendsto : Tendsto (fun n => ∫⁻ ω, DomainOrder.count (U n) V K ω ∂ν) atTop
      (𝓝 (∫⁻ _ : ContinuousPath E, (1 : ℝ≥0∞) ∂ν)) :=
    tendsto_lintegral_filter_of_dominated_convergence (μ := ν)
      (F := fun n ω => DomainOrder.count (U n) V K ω)
      (f := fun _ => (1 : ℝ≥0∞)) bound hF_meas h_bound h_fin h_lim
  have hQprob : ∀ x : E, IsProbabilityMeasure (Q x) := fun x =>
    hQtrans.isMarkovKernel.isProbabilityMeasure x
  have hν_univ : ν Set.univ = greenCapacity Q V K := by
    dsimp [ν]
    rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable Q)]
    simp_rw [show ∀ x : E, Q x Set.univ = 1 from fun x => (hQprob x).measure_univ]
    rw [lintegral_one]
    rfl
  have hint_lim_eq : ∫⁻ _ : ContinuousPath E, (1 : ℝ≥0∞) ∂ν = greenCapacity Q V K := by
    rw [lintegral_one, hν_univ]
  have hint_tendsto' : Tendsto (fun n => ∫⁻ ω, DomainOrder.count (U n) V K ω ∂ν) atTop
      (𝓝 (greenCapacity Q V K)) := by
    simpa [hint_lim_eq] using hint_tendsto
  have hcap_tendsto : Tendsto (fun n => greenCapacity Q (U n) K) atTop
      (𝓝 (greenCapacity Q V K)) := by
    refine hint_tendsto'.congr' ?_
    filter_upwards [eventually_ge_atTop N0] with n hn
    exact (DomainOrder.mass hQ (hU n) hVopen (hUV n) hG (hKn n hn)).symm
  have hmono_measure : ∀ᶠ n in atTop,
      equilibriumMeasure Q (U n) K ≤ equilibriumMeasure Q V K ∨
      equilibriumMeasure Q V K ≤ equilibriumMeasure Q (U n) K := by
    filter_upwards [eventually_ge_atTop N0] with n hn
    exact Or.inr (equilibriumMeasure_anti_domain hQ (hU n) hVopen hG (hUV n) (hKn n hn))
  have htotal : Tendsto (fun n => equilibriumMeasure Q (U n) K Set.univ) atTop
      (𝓝 (equilibriumMeasure Q V K Set.univ)) := by
    simpa only [greenCapacity] using hcap_tendsto
  have hsets := DomainOrder.sets (ν := fun n => equilibriumMeasure Q (U n) K)
    (μ := equilibriumMeasure Q V K) hmono_measure htotal A
  simpa [V] using hsets

end Kallenberg.Internal.PotentialTheory
