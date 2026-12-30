/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.DomainOrder
-- `import all` for the private `isGreenian_of_subset`
import all Kallenberg.Internal.PotentialTheory.MeanCount
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.PotentialTheory.ExcursionOrder
import Kallenberg.Internal.PotentialTheory.ExcursionStops
import Kallenberg.Internal.PotentialTheory.RegularUnions
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Order.LiminfLimsup

/-! # Auxiliary results: Persistence of finite excursion prefixes

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.DomainDependence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

namespace ShrinkingDomain

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D D' : Set (EuclideanSpace ℝ (Fin d))}

/-- For a decreasing sequence of open sets with open intersection, if a path has a finite
`j`-th excursion hitting time in the intersection, then for all large indices the corresponding
hitting time in the larger open sets agrees with it. -/
private lemma eventually_excursionHittingTime_eq_of_antitone_domain
    {U : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hU : ∀ n, IsOpen (U n)) (hanti : Antitone U) (hDopen : IsOpen (⋂ n, U n))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hKD : K ⊆ ⋂ n, U n) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
    ∀ j : ℕ, excursionHittingTime (⋂ n, U n) (U 0) K j ω < ⊤ →
      ∀ᶠ n in atTop, excursionHittingTime (U n) (U 0) K j ω =
        excursionHittingTime (⋂ n, U n) (U 0) K j ω := by
  classical
  let D : Set (EuclideanSpace ℝ (Fin d)) := ⋂ n, U n
  let V : Set (EuclideanSpace ℝ (Fin d)) := U 0
  have hsub : ∀ n, D ⊆ U n := fun n => Set.iInter_subset U n
  have hDV : D ⊆ V := hsub 0
  have hUV : ∀ n, U n ⊆ V := fun n => hanti (Nat.zero_le n)
  have hVopen : IsOpen V := hU 0
  have hKclosed : IsClosed K := hK.isClosed
  intro j
  induction j with
  | zero =>
      intro _
      exact Filter.Eventually.of_forall fun n => rfl
  | succ j ih =>
      intro hτsucc
      let σD : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 :=
        fun w => iteratedTime ContinuousPath.shift (excursionHittingTime D V K j) (domainExitTime D) w
      have hblock := (ExcursionOrder.block hDopen hDV hKclosed hKD ω j).2.2.2 ⊤
      obtain ⟨t, hσDt, -, -, -⟩ := hblock.1 hτsucc
      have hσD_fin : σD ω < ⊤ := hσDt.trans (WithTop.coe_lt_top t)
      have hτj_fin : excursionHittingTime D V K j ω < ⊤ := by
        rcases hτj : excursionHittingTime D V K j ω with _ | s
        · have hσD_fin' : iteratedTime ContinuousPath.shift
              (excursionHittingTime D V K j) (domainExitTime D) ω < ⊤ := hσD_fin
          rw [iteratedTime_of_eq_top _ _ hτj] at hσD_fin'
          exact absurd hσD_fin' not_top_lt
        · exact WithTop.coe_lt_top s
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hτj_fin.ne
      have hτj_eq : excursionHittingTime D V K j ω = (s : WithTop ℝ≥0) := hs.symm
      let η : ContinuousPath (EuclideanSpace ℝ (Fin d)) := ω.shift s
      have hatt := excursionHittingTime_le_and_exists_notMem hDopen hDV hKclosed hKD ω j
      have hη0K : η.1 0 ∈ K := by
        have h := (hatt.2.1 hτj_fin).1
        rw [hτj_eq, WithTop.untopD_coe] at h
        change ω.1 (0 + s) ∈ K
        rwa [zero_add]
      have hη0D : η.1 0 ∈ D := hKD hη0K
      have hσD_eq : σD ω = (s : WithTop ℝ≥0) + domainExitTime D η := by
        dsimp only [σD]
        exact iteratedTime_of_eq_coe _ _ hτj_eq
      have hζD_fin : domainExitTime D η < ⊤ := by
        refine WithTop.lt_top_iff_ne_top.2 fun htop => ?_
        rw [hσD_eq, htop, WithTop.add_top] at hσD_fin
        exact not_top_lt hσD_fin
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hζD_fin.ne
      have hζD_eq : domainExitTime D η = (r : WithTop ℝ≥0) := hr.symm
      have hposζ : 0 < domainExitTime D η := domainExitTime_pos_of_mem hDopen hη0D
      have hr0 : 0 < r := by
        rw [hζD_eq] at hposζ
        exact WithTop.coe_pos.1 hposζ
      have hfront : η.1 r ∈ frontier D := by
        have h := domainExitTime_mem_frontier_of_mem hDopen hη0D hζD_fin
        rwa [hζD_eq, WithTop.untopD_coe] at h
      have hy_notD : η.1 r ∉ D := by
        intro hyD
        have hmem : η.1 r ∈ D ∩ frontier D := ⟨hyD, hfront⟩
        rw [hDopen.inter_frontier_eq] at hmem
        simp at hmem
      have hy_not_all : ¬ ∀ n, η.1 r ∈ U n := fun hall =>
        hy_notD (by simpa [D] using hall)
      obtain ⟨n0, hn0⟩ := not_forall.mp hy_not_all
      have hIH := ih hτj_fin
      have hOutside : ∀ᶠ n in atTop, η.1 r ∉ U n := by
        refine eventually_atTop.2 ⟨n0, fun n hn hyUn => ?_⟩
        exact hn0 (hanti hn hyUn)
      filter_upwards [hIH, hOutside] with n hτjn hyn
      have hτjW : excursionHittingTime (U n) V K j ω = (s : WithTop ℝ≥0) :=
        hτjn.trans hτj_eq
      have hζW_ge : domainExitTime D η ≤ domainExitTime (U n) η :=
        domainExitTime_le_of_subset (hsub n) η
      have hζW_le : domainExitTime (U n) η ≤ (r : WithTop ℝ≥0) := by
        unfold domainExitTime hittingPos
        exact sInf_le ⟨r, ⟨hr0, hyn⟩, rfl⟩
      have hζW_eq : domainExitTime (U n) η = (r : WithTop ℝ≥0) :=
        le_antisymm hζW_le (by simpa [hζD_eq] using hζW_ge)
      let σW : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 :=
        fun w => iteratedTime ContinuousPath.shift (excursionHittingTime (U n) V K j) (domainExitTime (U n)) w
      have hσW_eq : σW ω = (s : WithTop ℝ≥0) + domainExitTime (U n) η := by
        dsimp only [σW]
        exact iteratedTime_of_eq_coe _ _ hτjW
      have hσ_eq : σW ω = σD ω := by
        rw [hσW_eq, hσD_eq, hζW_eq, hζD_eq]
      let H : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 :=
        hittingPos (fun t (w : ContinuousPath (EuclideanSpace ℝ (Fin d))) => w.1 t) K
      let aD : WithTop ℝ≥0 := iteratedTime ContinuousPath.shift σD H ω
      let aW : WithTop ℝ≥0 := iteratedTime ContinuousPath.shift σW H ω
      have ha_eq : aW = aD := by
        simp only [aW, aD, iteratedTime, hσ_eq]
      have hreD : excursionHittingTime D V K (j + 1) ω =
          if aD < domainExitTime V ω then aD else ⊤ := by
        simpa [σD, H, aD] using ExcursionStops.restart hDopen hVopen hDV hKclosed hKD j ω
      have hreW : excursionHittingTime (U n) V K (j + 1) ω =
          if aW < domainExitTime V ω then aW else ⊤ := by
        simpa [σW, H, aW] using
          ExcursionStops.restart (hU n) hVopen (hUV n) hKclosed (hKD.trans (hsub n)) j ω
      rw [hreD, hreW, ha_eq]

end ShrinkingDomain

/-- [kallenberg2021], Corollary 34.20, continuity from above: let the open sets `U_n` decrease, with
an intersection `D = ⋂ U_n` that is open, and let `U_0` be Greenian; then all these sets are
Greenian. For a compact set `K ⊆ D` with regular boundary, `μ_K^{U_n}(A) → μ_K^D(A)` for every set
`A`. In particular the capacities converge, and the measures converge weakly. The open set `D` must
be the intersection itself: to take for `D` the interior of an intersection that is not open would
not be enough. -/
theorem tendsto_equilibriumMeasure_apply_of_antitone_domain {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {U : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hU : ∀ n, IsOpen (U n)) (hanti : Antitone U) (hD : IsOpen (⋂ n, U n)) (hG : IsGreenian Q (U 0)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : K ∈ regularCompacts Q (⋂ n, U n)) (A : Set (EuclideanSpace ℝ (Fin d))) :
    Tendsto (fun n ↦ equilibriumMeasure Q (U n) K A) atTop (𝓝 (equilibriumMeasure Q (⋂ n, U n) K A)) := by
  classical
  let D : Set (EuclideanSpace ℝ (Fin d)) := ⋂ n, U n
  let V : Set (EuclideanSpace ℝ (Fin d)) := U 0
  have hsub : ∀ n, D ⊆ U n := fun n => Set.iInter_subset U n
  have hDV : D ⊆ V := hsub 0
  have hUV : ∀ n, U n ⊆ V := fun n => hanti (Nat.zero_le n)
  have hVopen : IsOpen V := hU 0
  have hKiff := (mem_regularCompacts_iff Q).1 hK
  have hKcomp : IsCompact K := hKiff.1
  have hKD : K ⊆ D := hKiff.2.1
  have hKreg := hKiff.2.2
  have hKn : ∀ n, K ∈ regularCompacts Q (U n) := by
    intro n
    rw [mem_regularCompacts_iff Q]
    exact ⟨hKcomp, hKD.trans (hsub n), hKreg⟩
  have hGn : ∀ n, IsGreenian Q (U n) := fun n =>
    Kallenberg.Internal.PotentialTheory.MeanCount.isGreenian_of_subset (hUV n) hG
  let ν : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    (equilibriumMeasure Q V K).bind Q
  let countD : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    DomainOrder.count D V K
  let countW : ℕ → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    fun n => DomainOrder.count (U n) V K
  have hcount_le_liminf : ∀ ω : ContinuousPath (EuclideanSpace ℝ (Fin d)),
      countD ω ≤ liminf (fun n => countW n ω) atTop := by
    intro ω
    have hpartial : ∀ k : ℕ,
        (∑ j ∈ Finset.range k,
          ({w | excursionHittingTime D V K j w < ⊤}.indicator (fun _ => (1 : ℝ≥0∞))) ω)
        ≤ liminf (fun n => countW n ω) atTop := by
      intro k
      have hevent : ∀ᶠ n in atTop,
          ∀ j ∈ Finset.range k,
            ({w | excursionHittingTime D V K j w < ⊤}.indicator (fun _ => (1 : ℝ≥0∞))) ω ≤
            ({w | excursionHittingTime (U n) V K j w < ⊤}.indicator (fun _ => (1 : ℝ≥0∞))) ω := by
        rw [Filter.eventually_all_finset]
        intro j _
        by_cases hmem : excursionHittingTime D V K j ω < ⊤
        · have hEq := ShrinkingDomain.eventually_excursionHittingTime_eq_of_antitone_domain
            hU hanti hD hKcomp hKD ω j hmem
          filter_upwards [hEq] with n hn
          have hmemW : excursionHittingTime (U n) V K j ω < ⊤ := by rwa [hn]
          simp [hmem, hmemW]
        · have h0 : ({w | excursionHittingTime D V K j w < ⊤}.indicator
              (fun _ => (1 : ℝ≥0∞))) ω = 0 := by
            simp [hmem]
          rw [h0]
          simp
      have hbound : ∀ᶠ n in atTop,
          (∑ j ∈ Finset.range k,
            ({w | excursionHittingTime D V K j w < ⊤}.indicator (fun _ => (1 : ℝ≥0∞))) ω) ≤
            countW n ω := by
        filter_upwards [hevent] with n hn
        calc
          (∑ j ∈ Finset.range k,
              ({w | excursionHittingTime D V K j w < ⊤}.indicator (fun _ => (1 : ℝ≥0∞))) ω)
              ≤ ∑ j ∈ Finset.range k,
                  ({w | excursionHittingTime (U n) V K j w < ⊤}.indicator (fun _ => (1 : ℝ≥0∞))) ω :=
                Finset.sum_le_sum fun j hj => hn j hj
          _ ≤ ∑' j, ({w | excursionHittingTime (U n) V K j w < ⊤}.indicator
                (fun _ => (1 : ℝ≥0∞))) ω := ENNReal.sum_le_tsum (Finset.range k)
          _ = countW n ω := rfl
      exact le_liminf_of_le (by isBoundedDefault) hbound
    calc
      countD ω = ∑' j, ({w | excursionHittingTime D V K j w < ⊤}.indicator
          (fun _ => (1 : ℝ≥0∞))) ω := rfl
      _ = ⨆ k : ℕ, ∑ j ∈ Finset.range k,
          ({w | excursionHittingTime D V K j w < ⊤}.indicator (fun _ => (1 : ℝ≥0∞))) ω :=
            ENNReal.tsum_eq_iSup_nat
      _ ≤ liminf (fun n => countW n ω) atTop := iSup_le hpartial
  have hmeasW : ∀ n, Measurable (countW n) := fun n =>
    DomainOrder.meas (hU n) hVopen (hUV n) hKcomp (hKD.trans (hsub n))
  have h_lower_int :
      ∫⁻ ω, countD ω ∂ν ≤ liminf (fun n => ∫⁻ ω, countW n ω ∂ν) atTop := by
    calc
      ∫⁻ ω, countD ω ∂ν ≤ ∫⁻ ω, liminf (fun n => countW n ω) atTop ∂ν :=
        lintegral_mono hcount_le_liminf
      _ ≤ liminf (fun n => ∫⁻ ω, countW n ω ∂ν) atTop :=
        lintegral_liminf_le (μ := ν) (f := fun n ω => countW n ω) (u := atTop) hmeasW
  have hintW : ∀ n, ∫⁻ ω, countW n ω ∂ν = greenCapacity Q (U n) K := fun n =>
    (DomainOrder.mass hQ (hU n) hVopen (hUV n) hG (hKn n)).symm
  have hintD : ∫⁻ ω, countD ω ∂ν = greenCapacity Q D K :=
    (DomainOrder.mass hQ hD hVopen hDV hG hK).symm
  have hcap_le : ∀ n, greenCapacity Q (U n) K ≤ greenCapacity Q D K := fun n =>
    equilibriumMeasure_anti_domain hQ hD (hU n) (hGn n) (hsub n) hK Set.univ
  have h_upper_event : ∀ᶠ n in atTop,
      (∫⁻ ω, countW n ω ∂ν) ≤ ∫⁻ ω, countD ω ∂ν := by
    filter_upwards with n
    rw [hintW n, hintD]
    exact hcap_le n
  have h_upper_int :
      limsup (fun n => ∫⁻ ω, countW n ω ∂ν) atTop ≤ ∫⁻ ω, countD ω ∂ν :=
    limsup_le_of_le (by isBoundedDefault) h_upper_event
  have hcap_lower : greenCapacity Q D K ≤ liminf (fun n => greenCapacity Q (U n) K) atTop := by
    rw [← hintD]
    simp_rw [← hintW]
    exact h_lower_int
  have hcap_upper : limsup (fun n => greenCapacity Q (U n) K) atTop ≤ greenCapacity Q D K := by
    rw [← hintD]
    simp_rw [← hintW]
    exact h_upper_int
  have hcap_tendsto : Tendsto (fun n => greenCapacity Q (U n) K) atTop
      (𝓝 (greenCapacity Q D K)) :=
    tendsto_of_le_liminf_of_limsup_le hcap_lower hcap_upper
  have hanti_measure : ∀ n, equilibriumMeasure Q (U n) K ≤ equilibriumMeasure Q D K := fun n =>
    equilibriumMeasure_anti_domain hQ hD (hU n) (hGn n) (hsub n) hK
  have hsets : Tendsto (fun n => equilibriumMeasure Q (U n) K A) atTop
      (𝓝 (equilibriumMeasure Q D K A)) :=
    DomainOrder.sets (ν := fun n => equilibriumMeasure Q (U n) K)
      (μ := equilibriumMeasure Q D K)
      (Eventually.of_forall fun n => Or.inl (hanti_measure n))
      (by simpa [greenCapacity, V, D] using hcap_tendsto) A
  simpa [D] using hsets

end Kallenberg.Internal.PotentialTheory
