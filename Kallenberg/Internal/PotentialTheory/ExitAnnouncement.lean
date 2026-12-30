/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
public import Kallenberg.Internal.StochasticCalculus.ExitTimeAnnouncement
-- `import all` for the private `tendsto_inv_succ_zero`
import all Kallenberg.Internal.StochasticCalculus.ExitTimeAnnouncement

/-! # Auxiliary results: Approach to an open exit

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.KilledFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

/-- Along the natural numbers, the capped deterministic times tend to infinity in `WithTop ℝ≥0`. -/
private lemma tendsto_minCap_atTop :
    Tendsto (fun n : ℕ ↦ (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0)) atTop (𝓝 ⊤) := by
  rw [WithTop.tendsto_nhds_top_iff]
  intro r
  rw [Filter.eventually_atTop]
  obtain ⟨N, hN⟩ := exists_nat_gt (r : ℝ)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [WithTop.coe_lt_coe]
  have hNr : r < (N : ℝ≥0) := by
    rw [← NNReal.coe_lt_coe]
    simpa using hN
  have hNn : (N : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast hn
  calc r < (N : ℝ≥0) := hNr
    _ ≤ (n : ℝ≥0) := hNn
    _ < (n : ℝ≥0) + 1 := lt_add_one _

/-- Taking the minimum with a sequence tending to `⊤` does not change the limit along `atTop`. -/
private lemma tendsto_minCap {a : ℕ → WithTop ℝ≥0} {ζ : WithTop ℝ≥0}
    (ha : Tendsto a atTop (𝓝 ζ)) (ha_le : ∀ n, a n ≤ ζ) :
    Tendsto (fun n : ℕ ↦ min (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) (a n))
      atTop (𝓝 ζ) := by
  have hcap := tendsto_minCap_atTop
  by_cases hζ : ζ = ⊤
  · subst hζ
    rw [WithTop.tendsto_nhds_top_iff] at ha hcap ⊢
    intro r
    filter_upwards [ha r, hcap r] with n han hcn
    exact lt_min hcn han
  · obtain ⟨ζ₀, rfl⟩ := WithTop.ne_top_iff_exists.mp hζ
    have hcap_ev : ∀ᶠ n : ℕ in atTop,
        ζ₀ < (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) :=
      (WithTop.tendsto_nhds_top_iff _).mp hcap ζ₀
    have heq : (fun n : ℕ ↦ min (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) (a n)) =ᶠ[atTop] a := by
      filter_upwards [hcap_ev] with n hn
      have han : a n ≤ (ζ₀ : WithTop ℝ≥0) := ha_le n
      exact min_eq_right (han.trans hn.le)
    exact ha.congr' heq.symm

section

variable {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}

/-- The open exhaustion of `D` by points at `infEDist` from `Dᶜ` greater than `(n + 1)⁻¹`. -/
private noncomputable def exitApproxSet (D : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ((n : ℝ≥0∞) + 1)⁻¹ < Metric.infEDist x Dᶜ}

/-- The sets `exitApproxSet n` are open. -/
private lemma isOpen_exitApproxSet (n : ℕ) : IsOpen (exitApproxSet D n) := by
  unfold exitApproxSet
  exact isOpen_lt continuous_const (Metric.continuous_infEDist (s := Dᶜ))

/-- The sets `exitApproxSet n` increase with `n`. -/
private lemma exitApproxSet_mono : Monotone (exitApproxSet D) := by
  intro n m hnm x hx
  unfold exitApproxSet at hx ⊢
  have hle : ((n : ℝ≥0∞) + 1) ≤ ((m : ℝ≥0∞) + 1) := by
    have hnm' : (n : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by exact_mod_cast hnm
    simpa [add_comm] using add_le_add_right hnm' 1
  exact lt_of_le_of_lt (ENNReal.inv_le_inv' hle) hx

/-- The sets `exitApproxSet n` increase to `D`. -/
private lemma iUnion_exitApproxSet (hD : IsOpen D) : (⋃ n, exitApproxSet D n) = D := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    unfold exitApproxSet at hn
    have hpos : 0 < Metric.infEDist x Dᶜ := lt_of_le_of_lt zero_le hn
    have hnot : x ∉ closure Dᶜ := Metric.infEDist_pos_iff_notMem_closure.mp hpos
    rw [hD.isClosed_compl.closure_eq] at hnot
    simpa using hnot
  · intro hx
    have hpos : 0 < Metric.infEDist x Dᶜ := by
      rw [Metric.infEDist_pos_iff_notMem_closure, hD.isClosed_compl.closure_eq]
      simpa using hx
    have hev : ∀ᶠ n : ℕ in atTop, ((n : ℝ≥0∞) + 1)⁻¹ < Metric.infEDist x Dᶜ :=
      Kallenberg.Internal.StochasticCalculus.tendsto_inv_succ_zero.eventually (Iio_mem_nhds hpos)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    exact Set.mem_iUnion.mpr ⟨N, hN N le_rfl⟩

/-- The debut in the definition of `approachTime` is `0` when the path starts outside
`exitApproxSet n`, and is `domainExitTime (exitApproxSet n)` when it starts inside it. -/
private lemma debut_approachSet (n : ℕ) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
    debut {p : ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d)) |
        Metric.infEDist (p.2.1 p.1) Dᶜ ≤ ((n : ℝ≥0∞) + 1)⁻¹} ω =
      if ω.1 0 ∈ exitApproxSet D n then domainExitTime (exitApproxSet D n) ω else 0 := by
  by_cases hω : ω.1 0 ∈ exitApproxSet D n
  · rw [ite_eq_left hω]
    have hset : {t : ℝ≥0 | (t, ω) ∈ {p : ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d)) |
          Metric.infEDist (p.2.1 p.1) Dᶜ ≤ ((n : ℝ≥0∞) + 1)⁻¹}} =
        {t : ℝ≥0 | 0 < t ∧ ω.1 t ∈ (exitApproxSet D n)ᶜ} := by
      ext t
      constructor
      · intro ht
        simp only [Set.mem_ofPred_eq] at ht
        have ht0 : t ≠ 0 := by
          rintro rfl
          have hω' : ((n : ℝ≥0∞) + 1)⁻¹ < Metric.infEDist (ω.1 0) Dᶜ := by
            simpa [exitApproxSet] using hω
          exact (not_lt_of_ge ht) hω'
        refine ⟨pos_iff_ne_zero.mpr ht0, ?_⟩
        simp only [Set.mem_compl_iff, exitApproxSet, Set.mem_ofPred_eq]
        exact not_lt.mpr ht
      · rintro ⟨-, hmem⟩
        simp only [Set.mem_compl_iff, exitApproxSet, Set.mem_ofPred_eq] at hmem
        exact le_of_not_gt hmem
    unfold debut domainExitTime hittingPos
    rw [hset]
  · rw [ite_eq_right hω]
    unfold debut
    have hle : Metric.infEDist (ω.1 0) Dᶜ ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
      simpa only [exitApproxSet, Set.mem_ofPred_eq, not_lt] using hω
    apply le_antisymm
    · refine sInf_le ⟨(0 : ℝ≥0), ?_, rfl⟩
      simp only [Set.mem_ofPred_eq]
      simpa using hle
    · refine le_sInf ?_
      rintro y ⟨t, -, rfl⟩
      exact zero_le

/-- The approach times are monotone in `n` pathwise. -/
private lemma approachTime_monotone (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
    Monotone fun n : ℕ ↦ approachTime (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) D n ω := by
  intro n m hnm
  unfold approachTime
  have hcap : (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) ≤
      (((m : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) := by
    rw [WithTop.coe_le_coe]
    have hnm' : (n : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast hnm
    simpa [add_comm] using add_le_add_right hnm' 1
  have hslice : {t : ℝ≥0 | (t, ω) ∈ {p : ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d)) |
        Metric.infEDist (p.2.1 p.1) Dᶜ ≤ ((m : ℝ≥0∞) + 1)⁻¹}} ⊆
      {t : ℝ≥0 | (t, ω) ∈ {p : ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d)) |
        Metric.infEDist (p.2.1 p.1) Dᶜ ≤ ((n : ℝ≥0∞) + 1)⁻¹}} := by
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht ⊢
    have hle : ((n : ℝ≥0∞) + 1) ≤ ((m : ℝ≥0∞) + 1) := by
      have hnm' : (n : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by exact_mod_cast hnm
      simpa [add_comm] using add_le_add_right hnm' 1
    exact le_trans ht (ENNReal.inv_le_inv' hle)
  have hdebut : debut {p : ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d)) |
        Metric.infEDist (p.2.1 p.1) Dᶜ ≤ ((n : ℝ≥0∞) + 1)⁻¹} ω ≤
      debut {p : ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d)) |
        Metric.infEDist (p.2.1 p.1) Dᶜ ≤ ((m : ℝ≥0∞) + 1)⁻¹} ω := by
    unfold debut
    exact sInf_le_sInf (Set.image_mono hslice)
  exact min_le_min hcap hdebut

/-- For a path started in `D`, the approach times tend to the exit time of `D`. -/
private lemma approachTime_tendsto_domainExitTime (hD : IsOpen D)
    {ω : ContinuousPath (EuclideanSpace ℝ (Fin d))} (hω0 : ω.1 0 ∈ D) :
    Tendsto (fun n : ℕ ↦
        approachTime (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) D n ω)
      atTop (𝓝 (domainExitTime D ω)) := by
  have hUnion : (⋃ n, exitApproxSet D n) = D := iUnion_exitApproxSet hD
  have hUopen : ∀ n, IsOpen (exitApproxSet D n) := fun n ↦ isOpen_exitApproxSet n
  have hUmono : ∀ n, exitApproxSet D n ⊆ exitApproxSet D (n + 1) := fun n ↦
    exitApproxSet_mono (Nat.le_succ n)
  have hmemU : ω.1 0 ∈ ⋃ n, exitApproxSet D n := by rw [hUnion]; exact hω0
  obtain ⟨n0, hn0⟩ := Set.mem_iUnion.mp hmemU
  let a : ℕ → WithTop ℝ≥0 := fun n ↦ domainExitTime (exitApproxSet D n) ω
  have ha_mono : Monotone a := fun n m hnm ↦
    domainExitTime_le_of_subset (exitApproxSet_mono hnm) ω
  have hsup : (⨆ n, a n) = domainExitTime D ω :=
    domainExitTime_eq_iSup_of_increasing hD hUopen hUmono hUnion hω0
  have ha_tendsto : Tendsto a atTop (𝓝 (domainExitTime D ω)) := by
    have h := tendsto_atTop_iSup ha_mono
    rwa [hsup] at h
  have ha_le : ∀ n, a n ≤ domainExitTime D ω := fun n ↦ by
    rw [← hsup]
    exact le_iSup (fun n ↦ domainExitTime (exitApproxSet D n) ω) n
  have heq : (fun n : ℕ ↦
        approachTime (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) D n ω) =ᶠ[atTop]
      (fun n : ℕ ↦ min (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) (a n)) := by
    filter_upwards [Filter.eventually_ge_atTop n0] with n hn
    have hmem : ω.1 0 ∈ exitApproxSet D n := exitApproxSet_mono hn hn0
    unfold approachTime
    rw [debut_approachSet]
    rw [ite_eq_left hmem]
  have hmin := tendsto_minCap ha_tendsto ha_le
  exact hmin.congr' heq.symm

/-- For a path started in `D` with positive exit time, the approach times are strictly below the
exit time. -/
private lemma approachTime_lt_domainExitTime (hD : IsOpen D)
    {ω : ContinuousPath (EuclideanSpace ℝ (Fin d))} (hω0 : ω.1 0 ∈ D)
    (hζpos : 0 < domainExitTime D ω) (n : ℕ) :
    approachTime (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) D n ω <
      domainExitTime D ω := by
  by_cases hζtop : domainExitTime D ω = ⊤
  · rw [hζtop]
    unfold approachTime
    exact lt_of_le_of_lt (min_le_left _ _) (WithTop.coe_lt_top _)
  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hζtop
    have hζ : domainExitTime D ω = (r : WithTop ℝ≥0) := hr.symm
    have hrpos : 0 < r := by
      have hpos : (0 : WithTop ℝ≥0) < (r : WithTop ℝ≥0) := by simpa [← hζ] using hζpos
      exact WithTop.coe_lt_coe.mp hpos
    have hfin : domainExitTime D ω < ⊤ := hζ ▸ WithTop.coe_lt_top r
    have hfront : ω.1 ((domainExitTime D ω).untopD 0) ∈ frontier D :=
      domainExitTime_mem_frontier_of_mem hD hω0 hfin
    have hfront_r : ω.1 r ∈ frontier D := by
      rw [hζ, WithTop.untopD_coe] at hfront
      exact hfront
    rw [frontier_eq_closure_inter_closure] at hfront_r
    have hcomp : ω.1 r ∈ Dᶜ := by
      simpa [hD.isClosed_compl.closure_eq] using hfront_r.2
    have hFzero : Metric.infEDist (ω.1 r) Dᶜ = 0 :=
      (Metric.mem_iff_infEDist_zero_of_closed hD.isClosed_compl).mp hcomp
    let c : ℝ≥0∞ := ((n : ℝ≥0∞) + 1)⁻¹
    have hcpos : 0 < c := by simp [c]
    let F : ℝ≥0 → ℝ≥0∞ := fun t ↦ Metric.infEDist (ω.1 t) Dᶜ
    have hFcont : Continuous F := (Metric.continuous_infEDist (s := Dᶜ)).comp ω.2
    have hev : ∀ᶠ t : ℝ≥0 in 𝓝 r, F t < c :=
      hFcont.continuousAt.eventually (isOpen_Iio.mem_nhds (by simpa [F, hFzero] using hcpos))
    have hev' : ∀ᶠ t : ℝ≥0 in 𝓝[<] r, F t < c := hev.filter_mono nhdsWithin_le_nhds
    have hne : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hrpos⟩
    obtain ⟨s, hsc, hslt⟩ := (hev'.and (self_mem_nhdsWithin : Set.Iio r ∈ 𝓝[<] r)).exists
    have hdebut_le : debut {p : ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d)) |
          Metric.infEDist (p.2.1 p.1) Dᶜ ≤ ((n : ℝ≥0∞) + 1)⁻¹} ω ≤ (s : WithTop ℝ≥0) := by
      refine sInf_le ⟨s, ?_, rfl⟩
      simp only [Set.mem_ofPred_eq]
      simpa [F, c] using le_of_lt hsc
    calc approachTime (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) D n ω
        = min (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0)
            (debut {p : ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d)) |
              Metric.infEDist (p.2.1 p.1) Dᶜ ≤ ((n : ℝ≥0∞) + 1)⁻¹} ω) := rfl
      _ ≤ debut {p : ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d)) |
            Metric.infEDist (p.2.1 p.1) Dᶜ ≤ ((n : ℝ≥0∞) + 1)⁻¹} ω := min_le_right _ _
      _ ≤ (s : WithTop ℝ≥0) := hdebut_le
      _ < domainExitTime D ω := by
        rw [hζ]
        exact WithTop.coe_lt_coe.mpr hslt

/-- The exit time `ζ_D` of an open set is announced by the times `approachTime`, for the filtration
which is not completed, and for any law of paths started in `D`. So the notions on `[0, ζ_D)` are
not void. -/
theorem isAnnouncedBy_domainExitTime (hD : IsOpen D)
    {P : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} (h0 : ∀ᵐ ω ∂P, ω.1 0 ∈ D) :
    IsAnnouncedBy (Filtration.pathRightCont Continuous) P (domainExitTime D)
      (approachTime (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) D) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    let U : Set (EuclideanSpace ℝ (Fin d)) := exitApproxSet D n
    let cap : ℝ≥0 := (n : ℝ≥0) + 1
    let s : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) := {ω | ω.1 0 ∈ U}
    have hζstop : IsStoppingTime (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous)
        (domainExitTime U) := isStoppingTime_domainExitTime (isOpen_exitApproxSet n)
    have hτstop : IsStoppingTime (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous)
        (fun ω ↦ min (domainExitTime U ω) (cap : WithTop ℝ≥0)) :=
      hζstop.min_const cap
    have hX0 : Measurable[Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous 0]
        (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.1 0) :=
      Kallenberg.Internal.LocalTime.adapted_pathRightCont (E := EuclideanSpace ℝ (Fin d)) 0
    have hinf : Measurable[Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous 0]
        (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ Metric.infEDist (ω.1 0) Dᶜ) :=
      (Metric.continuous_infEDist (s := Dᶜ)).measurable.comp hX0
    have hs : MeasurableSet[Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous 0] s := by
      have hIoi : IsOpen (Set.Ioi ((n : ℝ≥0∞) + 1)⁻¹) := isOpen_Ioi
      change MeasurableSet[Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous 0]
        ((fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ Metric.infEDist (ω.1 0) Dᶜ) ⁻¹'
          Set.Ioi ((n : ℝ≥0∞) + 1)⁻¹)
      exact hinf hIoi.measurableSet
    have hpiece : IsStoppingTime (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous)
        (s.piecewise (fun ω ↦ min (domainExitTime U ω) (cap : WithTop ℝ≥0))
          (fun _ ↦ (0 : WithTop ℝ≥0))) := by
      exact hτstop.piecewise_of_le (isStoppingTime_const _ (0 : ℝ≥0))
        (fun _ ↦ zero_le) (fun _ ↦ le_rfl) hs
    have heq : approachTime (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) D n =
        s.piecewise (fun ω ↦ min (domainExitTime U ω) (cap : WithTop ℝ≥0))
          (fun _ ↦ (0 : WithTop ℝ≥0)) := by
      funext ω
      by_cases hω : ω ∈ s
      · rw [Set.piecewise_eq_of_mem _ _ _ hω]
        have hωU : ω.1 0 ∈ exitApproxSet D n := hω
        unfold approachTime
        rw [debut_approachSet]
        rw [ite_eq_left hωU]
        exact min_comm _ _
      · rw [Set.piecewise_eq_of_notMem _ _ _ hω]
        have hωU : ω.1 0 ∉ exitApproxSet D n := hω
        unfold approachTime
        rw [debut_approachSet]
        rw [ite_eq_right hωU]
        exact min_eq_right zero_le
    rw [heq]
    exact hpiece
  · exact Filter.Eventually.of_forall fun ω ↦ approachTime_monotone (d := d) (D := D) ω
  · filter_upwards [h0] with ω hω
    exact approachTime_tendsto_domainExitTime hD hω
  · filter_upwards [h0] with ω hω hζpos n
    exact approachTime_lt_domainExitTime hD hω hζpos n

end

end Kallenberg.Internal.PotentialTheory
