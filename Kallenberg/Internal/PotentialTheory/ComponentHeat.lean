/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.KilledBrownianDensity
public import Kallenberg.Internal.PotentialTheory.LocalHeat
public import Kallenberg.Internal.PotentialTheory.GreenSymmetry
public import Mathlib.Topology.Connected.Basic
import Kallenberg.Internal.PotentialTheory.KilledDensitySymmetry
-- `import all` for the private `measurableSet_lt_domainExitTime`
import all Kallenberg.Internal.PotentialTheory.KilledBrownianDensity
import Kallenberg.Internal.JumpProcess.Points
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Connected.LocallyConnected

/-! # Auxiliary results: Propagation along connected components

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.GreenFunctions`: the killed
density is positive for all positive times on the connected component of the starting point, and the
Green function is positive exactly there. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

namespace ComponentHeat

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- Composition of two positive steps of the killed density through an intermediate point of `D`. -/
private lemma killedDensity_add_pos (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t) {x z y : EuclideanSpace ℝ (Fin d)}
    (h1 : 0 < killedDensity Q D s x z) (h2 : 0 < killedDensity Q D t z y) :
    0 < killedDensity Q D (s + t) x y := by
  have hzD : z ∈ D := by
    by_contra hz
    rw [killedDensity_of_notMem_right x hz] at h1
    exact lt_irrefl _ h1
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun w ↦ killedDensity Q D s x w * killedDensity Q D t w y
  have hgnn : 0 ≤ g := fun w ↦
    mul_nonneg (killedDensity_nonneg hQ hD hs x w) (killedDensity_nonneg hQ hD ht w y)
  have hgi : Integrable g := integrable_killedDensity_mul hQ hD hs ht x y
  have hcont1 : ContinuousAt (fun w ↦ killedDensity Q D s x w) z :=
    (continuousOn_killedDensity_right hQ hD hs x).continuousAt (hD.mem_nhds hzD)
  have hcont2 : ContinuousAt (fun w ↦ killedDensity Q D t w y) z :=
    (continuousOn_killedDensity_left hQ hD ht y).continuousAt (hD.mem_nhds hzD)
  have hcont : ContinuousAt g z := hcont1.mul hcont2
  have hgz : 0 < g z := mul_pos h1 h2
  have hev : ∀ᶠ w in 𝓝 z, 0 < g w :=
    ContinuousAt.eventually_lt continuousAt_const hcont hgz
  have hsupp : Function.support g ∈ 𝓝 z :=
    Filter.mem_of_superset hev fun w hw ↦ ne_of_gt hw
  have hvol : 0 < volume (Function.support g) := Measure.measure_pos_of_mem_nhds volume hsupp
  have hint : 0 < ∫ w, g w :=
    (integral_pos_iff_support_of_nonneg hgnn hgi).2 hvol
  rw [killedDensity_add hQ hD hs ht x y]
  exact hint

/-- A small diagonal step is positive, and iterating it gives positivity at every positive time. -/
private lemma killedDensity_self_pos (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) {t : ℝ≥0} (ht : 0 < t) :
    0 < killedDensity Q D t x x := by
  obtain ⟨a, ha, hnear⟩ := (Kallenberg.Internal.PotentialTheory.LocalHeat.eventually_exists_pos_killedDensity hQ hD hx).self_of_nhds
  have htR : (0 : ℝ) < (t : ℝ) := ht
  have haR : (0 : ℝ) < (a : ℝ) := ha
  obtain ⟨m, hm⟩ := exists_nat_gt ((t : ℝ) / (a : ℝ))
  have hmpos : 0 < m := by
    have h0 : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (div_pos htR haR) hm.le
    exact_mod_cast h0
  let mR : ℝ≥0 := (m : ℝ≥0)
  have hmR0 : (0 : ℝ≥0) < mR := by
    change (0 : ℝ≥0) < ((m : ℕ) : ℝ≥0)
    exact_mod_cast hmpos
  let δ : ℝ≥0 := t / mR
  have hδcoe : (δ : ℝ) = (t : ℝ) / (m : ℝ) := by
    simp [δ, mR]
  have hδpos : 0 < δ := div_pos ht hmR0
  have hδle : δ ≤ a := by
    rw [← NNReal.coe_le_coe, hδcoe, div_le_iff₀ (by exact_mod_cast hmpos)]
    have hle : (t : ℝ) < (m : ℝ) * (a : ℝ) := (div_lt_iff₀ haR).1 hm
    simpa [mul_comm] using hle.le
  have hδ : 0 < killedDensity Q D δ x x := hnear δ hδpos hδle
  have hmul : mR * δ = t := by
    apply NNReal.coe_inj.1
    rw [NNReal.coe_mul, hδcoe]
    have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast hmpos.ne'
    exact mul_div_cancel₀ (t : ℝ) hmne
  have hstep : ∀ k : ℕ, 0 < killedDensity Q D (((k + 1 : ℕ) : ℝ≥0) * δ) x x := by
    intro k
    induction k with
    | zero => simpa using hδ
    | succ k ih =>
        have hgoal : (((k + 1 + 1 : ℕ) : ℝ≥0)) * δ = (((k + 1 : ℕ) : ℝ≥0)) * δ + δ := by
          push_cast
          ring
        rw [hgoal]
        have hs : 0 < (((k + 1 : ℕ) : ℝ≥0)) * δ :=
          mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hδpos
        exact killedDensity_add_pos hQ hD hs hδpos (z := x) ih hδ
  have hk := hstep (m - 1)
  have hmcast : (((m - 1 + 1 : ℕ) : ℝ≥0)) = mR := by
    have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hmpos
    rw [hsub]
  rw [hmcast, hmul] at hk
  exact hk

/-- Reachability by killed Brownian motion in every positive time. -/
private def heatReach (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))))
    (D : Set (EuclideanSpace ℝ (Fin d))) (x y : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t : ℝ≥0, 0 < t → 0 < killedDensity Q D t x y

private lemma heatReach_symm (hQ : IsBrownianFamily Q) (hD : IsOpen D) {x y : EuclideanSpace ℝ (Fin d)}
    (h : heatReach Q D x y) : heatReach Q D y x := by
  intro t ht
  rw [(killedDensity_comm_and_continuousOn hQ hD ht).1 y x]
  exact h t ht

private lemma heatReach_trans (hQ : IsBrownianFamily Q) (hD : IsOpen D) {x y z : EuclideanSpace ℝ (Fin d)}
    (h1 : heatReach Q D x y) (h2 : heatReach Q D y z) : heatReach Q D x z := by
  intro t ht
  have ht2 : 0 < t / 2 := half_pos ht
  have hsum : t / 2 + t / 2 = t := add_halves t
  rw [← hsum]
  exact killedDensity_add_pos hQ hD ht2 ht2 (z := y) (h1 (t / 2) ht2) (h2 (t / 2) ht2)

private lemma heatReach_of_mem {x y : EuclideanSpace ℝ (Fin d)}
    (hy : heatReach Q D x y) : y ∈ D := by
  by_contra hyD
  have h := hy 1 zero_lt_one
  rw [killedDensity_of_notMem_right x hyD] at h
  exact lt_irrefl _ h

private lemma isOpen_heatReach (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {x : EuclideanSpace ℝ (Fin d)} : IsOpen {y | heatReach Q D x y} := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hyD : y ∈ D := heatReach_of_mem hy
  have hnear : ∀ᶠ z in 𝓝 y, ∃ a : ℝ≥0, 0 < a ∧
      ∀ s : ℝ≥0, 0 < s → s ≤ a → 0 < killedDensity Q D s y z :=
    Kallenberg.Internal.PotentialTheory.LocalHeat.eventually_exists_pos_killedDensity hQ hD hyD
  filter_upwards [hnear] with z hz
  obtain ⟨a, ha, hza⟩ := hz
  intro t ht
  let s : ℝ≥0 := min (t / 2) a
  have hs0 : 0 < s := lt_min (half_pos ht) ha
  have hsa : s ≤ a := min_le_right _ _
  have hst : s < t := (min_le_left _ _).trans_lt (half_lt_self ht)
  have hts : 0 < t - s := tsub_pos_of_lt hst
  have hsum : t - s + s = t := tsub_add_cancel_of_le hst.le
  rw [← hsum]
  exact killedDensity_add_pos hQ hD hts hs0 (z := y) (hy (t - s) hts) (hza s hs0 hsa)

/-- For an open set `D`, the killed density `p_t^D(x, y)` is positive for every positive time when
`y` is in the connected component of `x` in `D`. -/
theorem killedDensity_pos_of_mem_connectedComponentIn (hQ : IsBrownianFamily Q) (hD : IsOpen D) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ connectedComponentIn D x) {t : ℝ≥0} (ht : 0 < t) :
    0 < killedDensity Q D t x y := by
  let C : Set (EuclideanSpace ℝ (Fin d)) := {y | heatReach Q D x y}
  have hC_open : IsOpen C := isOpen_heatReach (Q := Q) (D := D) hQ hD
  have hDC_open : IsOpen (D \ C) := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hclass_open : IsOpen {z | heatReach Q D y z} := isOpen_heatReach (Q := Q) (D := D) hQ hD
    have hyclass : y ∈ {z | heatReach Q D y z} :=
      fun t ht ↦ killedDensity_self_pos hQ hD hy.1 ht
    refine Filter.mem_of_superset (hclass_open.mem_nhds hyclass) ?_
    intro z hz
    refine ⟨heatReach_of_mem hz, ?_⟩
    intro hzC
    exact hy.2 (heatReach_trans hQ hD hzC (heatReach_symm hQ hD hz))
  have hdisj : Disjoint C (D \ C) := by
    rw [Set.disjoint_left]
    intro z hzC hzDC
    exact hzDC.2 hzC
  have hsub : connectedComponentIn D x ⊆ C ∪ (D \ C) := by
    intro z hz
    have hzD := connectedComponentIn_subset D x hz
    by_cases hzC : z ∈ C
    · exact Or.inl hzC
    · exact Or.inr ⟨hzD, hzC⟩
  rcases (isPreconnected_connectedComponentIn (x := x) (F := D)).subset_or_subset
      hC_open hDC_open hdisj hsub with hsubC | hsubDC
  · exact hsubC hy t ht
  · exfalso
    have hxmem : x ∈ connectedComponentIn D x := mem_connectedComponentIn hx
    have hxC : x ∈ C := fun t ht ↦ killedDensity_self_pos hQ hD hx ht
    exact (hsubDC hxmem).2 hxC

/-- The complement of a connected component in an open set is open. -/
private lemma isOpen_diff_connectedComponentIn (hD : IsOpen D) {x : EuclideanSpace ℝ (Fin d)} :
    IsOpen (D \ connectedComponentIn D x) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hC_y_open : IsOpen (connectedComponentIn D y) := hD.connectedComponentIn
  have hy_mem : y ∈ connectedComponentIn D y := mem_connectedComponentIn hy.1
  refine Filter.mem_of_superset (hC_y_open.mem_nhds hy_mem) ?_
  intro z hz
  have hzD : z ∈ D := connectedComponentIn_subset D y hz
  refine ⟨hzD, ?_⟩
  intro hzC
  have hyC : y ∈ connectedComponentIn D x := by
    have h1 : connectedComponentIn D y = connectedComponentIn D z := connectedComponentIn_eq hz
    have h2 : connectedComponentIn D x = connectedComponentIn D z := connectedComponentIn_eq hzC
    rw [h2, ← h1]
    exact hy_mem
  exact hy.2 hyC

/-- Outside the connected component of `x` in `D`, the killed density vanishes at every positive
time. -/
private lemma killedDensity_eq_zero_of_notMem_connectedComponent (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∉ connectedComponentIn D x) {t : ℝ≥0} (ht : 0 < t) :
    killedDensity Q D t x y = 0 := by
  by_cases hyD : y ∈ D
  swap
  · exact killedDensity_of_notMem_right x hyD
  let C := connectedComponentIn D x
  let B := D \ C
  have hB_open : IsOpen B := isOpen_diff_connectedComponentIn hD
  have hB_meas : MeasurableSet B := hB_open.measurableSet
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have htrans_zero :
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t (B.indicator 1) x = 0 := by
    rw [killedTransitionENNReal]
    have hS : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
        (t : WithTop ℝ≥0) < domainExitTime D ω} := measurableSet_lt_domainExitTime hD t
    have hf : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
        (B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)) (ω.1 t) :=
      (measurable_one.indicator hB_meas).comp (Internal.LocalTime.measurable_continuousPath_eval t)
    rw [setLIntegral_eq_zero_iff hS hf]
    filter_upwards [hT.ae_eval_zero x] with ω hω0 hωt
    have hωD0 : ω.1 0 ∈ D := by rw [hω0]; exact hx
    have hall : ∀ s : ℝ≥0, s ≤ t → ω.1 s ∈ D := (lt_domainExitTime_iff hD hωD0 t).1 hωt
    have himg_pre : IsPreconnected (ω.1 '' Set.Icc (0 : ℝ≥0) t) :=
      isPreconnected_Icc.image _ ω.2.continuousOn
    have hxmem : x ∈ ω.1 '' Set.Icc (0 : ℝ≥0) t :=
      ⟨0, ⟨le_rfl, zero_le⟩, by simpa using hω0⟩
    have himgD : ω.1 '' Set.Icc (0 : ℝ≥0) t ⊆ D := by
      rintro z ⟨s, hs, rfl⟩
      exact hall s hs.2
    have himgC : ω.1 '' Set.Icc (0 : ℝ≥0) t ⊆ C :=
      himg_pre.subset_connectedComponentIn hxmem himgD
    have hωtC : ω.1 t ∈ C := himgC ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩
    have hnotB : ω.1 t ∉ B := fun hB ↦ hB.2 hωtC
    exact Set.indicator_of_notMem hnotB (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
  have hmul : ∫⁻ z, ENNReal.ofReal (killedDensity Q D t x z) * (B.indicator 1) z
      = ∫⁻ z in B, ENNReal.ofReal (killedDensity Q D t x z) := by
    rw [← lintegral_indicator hB_meas]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ B <;> simp [hz]
  have hlin' : ∫⁻ z in B, ENNReal.ofReal (killedDensity Q D t x z) = 0 := by
    rw [← hmul]
    rw [← killedTransitionENNReal_eq_lintegral hQ hD ht (measurable_one.indicator hB_meas) hx]
    exact htrans_zero
  have hae : ∀ᵐ z ∂volume, z ∈ B → killedDensity Q D t x z = 0 := by
    have hzero := (setLIntegral_eq_zero_iff hB_meas
      (measurable_killedDensity_right hQ hD t x).ennreal_ofReal).1 hlin'
    filter_upwards [hzero] with z hz hzB
    have hz0 : ENNReal.ofReal (killedDensity Q D t x z) = 0 := hz hzB
    exact le_antisymm (ENNReal.ofReal_eq_zero.1 hz0) (killedDensity_nonneg hQ hD ht x z)
  have hae' : (fun z ↦ killedDensity Q D t x z) =ᵐ[volume.restrict B] 0 :=
    (ae_restrict_iff' hB_meas).2 hae
  have hcont : ContinuousOn (fun z ↦ killedDensity Q D t x z) B :=
    (continuousOn_killedDensity_right hQ hD ht x).mono Set.sdiff_subset
  have hyB : y ∈ B := ⟨hyD, hy⟩
  exact Measure.eqOn_open_of_ae_eq hae' hB_open hcont continuousOn_const hyB

/-- Outside the connected component of `x` in `D`, the Green function vanishes. -/
private lemma greenFunction_eq_zero_of_notMem_connectedComponent (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∉ connectedComponentIn D x) : greenFunction Q D x y = 0 := by
  by_cases hyD : y ∈ D
  swap
  · exact Kallenberg.Internal.PotentialTheory.GreenSymmetry.greenFunction_eq_zero_of_notMem Q D x y (Or.inr hyD)
  unfold greenFunction
  have hmeas : Measurable fun t : ℝ≥0 => ENNReal.ofReal (killedDensity Q D t x y) :=
    (measurable_killedDensity hQ hD).comp
      (measurable_id.prodMk (measurable_const.prodMk measurable_const)) |>.ennreal_ofReal
  rw [lintegral_eq_zero_iff' hmeas.aemeasurable]
  have hne : ∀ᵐ t ∂lebesgueNNReal, t ≠ 0 := by
    rw [ae_iff]
    have hset : {t : ℝ≥0 | ¬ t ≠ 0} = {0} := by ext t; simp
    rw [hset, Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0]
  filter_upwards [hne] with t ht
  rw [killedDensity_eq_zero_of_notMem_connectedComponent hQ hD hx hy (pos_iff_ne_zero.mpr ht)]
  simp

/-- For an open set `D` and `x ∈ D`, the Green function `g^D(x, y)` is positive exactly when `y` is
in the connected component of `x` in `D`. -/
theorem greenFunction_pos_iff_mem_connectedComponentIn (hQ : IsBrownianFamily Q) (hD : IsOpen D) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D)
    (y : EuclideanSpace ℝ (Fin d)) :
    0 < greenFunction Q D x y ↔ y ∈ connectedComponentIn D x := by
  constructor
  · intro hpos
    by_contra hy
    rw [greenFunction_eq_zero_of_notMem_connectedComponent hQ hD hx hy] at hpos
    exact lt_irrefl _ hpos
  · intro hy
    unfold greenFunction
    have hmeas : Measurable fun t : ℝ≥0 => ENNReal.ofReal (killedDensity Q D t x y) :=
      (measurable_killedDensity hQ hD).comp
        (measurable_id.prodMk (measurable_const.prodMk measurable_const)) |>.ennreal_ofReal
    rw [lintegral_pos_iff_support hmeas]
    have hsub : Set.Ioc (0 : ℝ≥0) 1 ⊆
        Function.support (fun t : ℝ≥0 => ENNReal.ofReal (killedDensity Q D t x y)) := by
      intro t ht
      rw [Function.mem_support]
      exact ENNReal.ofReal_ne_zero_iff.2 (killedDensity_pos_of_mem_connectedComponentIn hQ hD hx hy ht.1)
    have hpos_meas : 0 < lebesgueNNReal (Set.Ioc (0 : ℝ≥0) 1) := by
      rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc 0 1]
      simp
    exact hpos_meas.trans_le (measure_mono hsub)

end ComponentHeat

end Kallenberg.Internal.PotentialTheory
