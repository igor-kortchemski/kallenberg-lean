/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.SingularDebut
public import Kallenberg.Internal.OneDimensionalDiffusions.ClockInverse
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Auxiliary results: Unboundedness and finite inverse

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Clocks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

open Kallenberg.Internal.LocalTime

namespace ClockGrowth

/-- The clock `A_s = ∫ L_s^y ν(dy)` is nondecreasing in the time `s`. -/
theorem levelClock_mono (ν : Measure ℝ) {w : ContinuousPath ℝ} (hw : IsOccGood w) {s t : ℝ≥0} (hst : s ≤ t) :
    levelClock ν occDensity s w ≤ levelClock ν occDensity t w :=
  lintegral_mono fun y => ENNReal.ofReal_le_ofReal (occDensity_mono hw y hst)

/-- The clock `A_s = ∫ L_s^y ν(dy)` vanishes at time `0`. -/
theorem levelClock_zero (ν : Measure ℝ) (w : ContinuousPath ℝ) :
    levelClock ν occDensity 0 w = 0 := by
  simp [levelClock, occDensity_zero_time]

/-- Measurability in the level `y` of the density of the clock at a fixed time `s` and fixed path.
-/
private lemma measurable_ofReal_occDensity (w : ContinuousPath ℝ) (s : ℝ≥0) :
    Measurable fun y : ℝ => ENNReal.ofReal (occDensity y s w) := by
  let mR : MeasurableSpace ℝ := inferInstance
  let mC : MeasurableSpace (ContinuousPath ℝ) := inferInstance
  have hocc : @Measurable (ℝ × ContinuousPath ℝ) ℝ (mR.prod mC) mR
      (fun q : ℝ × ContinuousPath ℝ => occDensity q.1 s q.2) :=
    measurable_occDensity_prod_univ s
  have hm : @Measurable ℝ (ℝ × ContinuousPath ℝ) mR (mR.prod mC)
      (fun y : ℝ => (y, w)) :=
    @Measurable.prodMk ℝ mR ℝ (ContinuousPath ℝ) mR mC (fun y : ℝ => y) (fun _ : ℝ => w)
      measurable_id measurable_const
  have hbase : @Measurable ℝ ℝ mR mR (fun y : ℝ => occDensity y s w) :=
    @Measurable.comp ℝ (ℝ × ContinuousPath ℝ) ℝ mR (mR.prod mC) mR
      (fun q : ℝ × ContinuousPath ℝ => occDensity q.1 s q.2) (fun y : ℝ => (y, w)) hocc hm
  have hof : @Measurable ℝ ℝ≥0∞ mR inferInstance (fun x : ℝ => ENNReal.ofReal x) :=
    ENNReal.continuous_ofReal.measurable
  exact @Measurable.comp ℝ ℝ ℝ≥0∞ mR mR inferInstance
    (fun x : ℝ => ENNReal.ofReal x) (fun y : ℝ => occDensity y s w) hof hbase

/-- The clock `A_s = ∫ L_s^y ν(dy)` equals the supremum of its values at the times strictly before
`s`. -/
theorem levelClock_left (ν : Measure ℝ) {w : ContinuousPath ℝ} (hw : IsOccGood w) (s : ℝ≥0) :
    levelClock ν occDensity s w = ⨆ r < s, levelClock ν occDensity r w := by
  by_cases hs : s = 0
  · subst hs
    rw [levelClock_zero]
    have hzero : (⨆ r : ℝ≥0, ⨆ (_ : r < (0 : ℝ≥0)), levelClock ν occDensity r w) = ⊥ := by
      rw [iSup_eq_bot]
      intro r
      rw [iSup_eq_bot]
      intro hr
      exact absurd hr (not_lt_of_ge (zero_le : (0 : ℝ≥0) ≤ r))
    rw [hzero]
    rfl
  · have hspos : (0 : ℝ≥0) < s := lt_of_le_of_ne zero_le (Ne.symm hs)
    refine le_antisymm ?_ (iSup_le fun r => iSup_le fun hr => levelClock_mono ν hw hr.le)
    obtain ⟨u, humono, hult, hutend⟩ := Real.exists_seq_rat_strictMono_tendsto (s : ℝ)
    have hev : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (u n : ℝ) := by
      have hmem : Set.Ioi ((s : ℝ) / 2) ∈ 𝓝 (s : ℝ) :=
        Ioi_mem_nhds (by have : (0 : ℝ) < s := hspos; linarith)
      filter_upwards [hutend.eventually hmem] with n hn
      have : (0 : ℝ) < s := hspos
      linarith
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    let r : ℕ → ℝ≥0 := fun n => ⟨(u (n + N) : ℝ), le_of_lt (hN (n + N) (Nat.le_add_left N n))⟩
    have hr_coe (n : ℕ) : (r n : ℝ) = (u (n + N) : ℝ) := rfl
    have hr_lt (n : ℕ) : r n < s := by
      rw [← NNReal.coe_lt_coe, hr_coe]
      exact hult (n + N)
    have hr_mono : Monotone r := by
      intro m n hmn
      rw [← NNReal.coe_le_coe, hr_coe, hr_coe]
      exact_mod_cast humono.monotone (Nat.add_le_add_right hmn N)
    have hr_tend : Tendsto r atTop (𝓝 s) := by
      refine (NNReal.tendsto_coe (f := atTop) (m := r) (x := s)).1 ?_
      change Tendsto (fun n : ℕ => (r n : ℝ)) atTop (𝓝 (s : ℝ))
      have hr_eq : (fun n : ℕ => (r n : ℝ)) = fun n : ℕ => (u (n + N) : ℝ) := funext hr_coe
      rw [hr_eq]
      exact hutend.comp (tendsto_add_atTop_nat N)
    have hpoint (y : ℝ) :
        ENNReal.ofReal (occDensity y s w) =
          ⨆ n : ℕ, ENNReal.ofReal (occDensity y (r n) w) := by
      refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (occDensity_mono hw y (hr_lt n).le))
      by_contra h
      rw [not_le] at h
      obtain ⟨c, hc_lt, hc_bd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
      have hcr : (c : ℝ) < occDensity y s w := ENNReal.coe_lt_ofReal.1 hc_bd
      have htend : Tendsto (fun n => occDensity y (r n) w) atTop (𝓝 (occDensity y s w)) :=
        ((continuous_occDensity_time hw y).tendsto s).comp hr_tend
      obtain ⟨n, hn⟩ := (htend.eventually (Ioi_mem_nhds hcr)).exists
      have hlt : (c : ℝ≥0∞) < ENNReal.ofReal (occDensity y (r n) w) :=
        ENNReal.coe_lt_ofReal.2 hn
      exact (not_lt_of_ge (le_iSup (fun n => ENNReal.ofReal (occDensity y (r n) w)) n)) (hc_lt.trans hlt)
    calc levelClock ν occDensity s w
        = ∫⁻ y, ENNReal.ofReal (occDensity y s w) ∂ν := rfl
      _ = ∫⁻ y, (⨆ n : ℕ, ENNReal.ofReal (occDensity y (r n) w)) ∂ν :=
          lintegral_congr hpoint
      _ = ⨆ n : ℕ, ∫⁻ y, ENNReal.ofReal (occDensity y (r n) w) ∂ν :=
          lintegral_iSup (fun n => measurable_ofReal_occDensity w (r n))
            (fun m n hmn y => ENNReal.ofReal_le_ofReal (occDensity_mono hw y (hr_mono hmn)))
      _ = ⨆ n : ℕ, levelClock ν occDensity (r n) w := rfl
      _ ≤ ⨆ r < s, levelClock ν occDensity r w :=
          iSup_le fun n => le_iSup_of_le (r n) (le_iSup_of_le (hr_lt n) le_rfl)

/-- For a path with a continuous occupation density, the clock `A_s = ∫ L_s^y ν(dy)` is monotone in
time, vanishes at time `0`, is left-continuous at every positive time, and is continuous on every
prefix on which it is finite. It need not be right-continuous at a trap. -/
theorem regular (ν : Measure ℝ) {w : ContinuousPath ℝ} (hw : IsOccGood w) :
    Monotone (fun s ↦ levelClock ν occDensity s w) ∧
    levelClock ν occDensity 0 w = 0 ∧
    (∀ s : ℝ≥0, levelClock ν occDensity s w = ⨆ r < s, levelClock ν occDensity r w) ∧
    (∀ s, levelClock ν occDensity s w < ∞ → ContinuousOn (fun r ↦ levelClock ν occDensity r w) (Set.Iic s)) := by
  refine ⟨fun a b hab => levelClock_mono ν hw hab, levelClock_zero ν w, levelClock_left ν hw, ?_⟩
  intro s hsfin x _
  have hF_meas : ∀ᶠ r : ℝ≥0 in 𝓝[Set.Iic s] x,
      Measurable fun y : ℝ => ENNReal.ofReal (occDensity y r w) :=
    Filter.Eventually.of_forall fun r => measurable_ofReal_occDensity w r
  have h_bound : ∀ᶠ r : ℝ≥0 in 𝓝[Set.Iic s] x,
      ∀ᵐ y ∂ν, ENNReal.ofReal (occDensity y r w) ≤ ENNReal.ofReal (occDensity y s w) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact Filter.Eventually.of_forall fun y =>
      ENNReal.ofReal_le_ofReal (occDensity_mono hw y hr)
  have h_fin : ∫⁻ y, ENNReal.ofReal (occDensity y s w) ∂ν ≠ ∞ := ne_of_lt hsfin
  have h_lim : ∀ᵐ y ∂ν,
      Tendsto (fun r : ℝ≥0 => ENNReal.ofReal (occDensity y r w)) (𝓝[Set.Iic s] x)
        (𝓝 (ENNReal.ofReal (occDensity y x w))) :=
    Filter.Eventually.of_forall fun y => by
      have hcont : Continuous fun r : ℝ≥0 => ENNReal.ofReal (occDensity y r w) :=
        ENNReal.continuous_ofReal.comp (continuous_occDensity_time hw y)
      exact (hcont.tendsto x).mono_left nhdsWithin_le_nhds
  exact tendsto_lintegral_filter_of_dominated_convergence
    (fun y : ℝ => ENNReal.ofReal (occDensity y s w)) hF_meas h_bound h_fin h_lim

/-- At a time `s` of the inverse clock `σ_t = inf {r ; A_r > t}`, the clock `A` is at most `t` up to
`s`, and strictly above `t` after `s`. -/
theorem cut (ν : Measure ℝ) {w : ContinuousPath ℝ} (hw : IsOccGood w) {s t : ℝ≥0}
    (hs : ClockInverse.inv ν t w = s) :
    levelClock ν occDensity s w ≤ t ∧
      (∀ r < s, levelClock ν occDensity r w ≤ t) ∧
      ∀ r > s, (t : ℝ≥0∞) < levelClock ν occDensity r w := by
  let T : Set ℝ≥0 := {p : ℝ≥0 | (t : ℝ≥0∞) < levelClock ν occDensity p w}
  have hsInf : sInf ((fun p : ℝ≥0 => (p : WithTop ℝ≥0)) '' T) = (s : WithTop ℝ≥0) := by
    have h := ClockInverse.eq ν hw t
    rw [hs] at h
    simpa [inverseRate, debut, T] using h.symm
  have hTne : T.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have htop : sInf ((fun p : ℝ≥0 => (p : WithTop ℝ≥0)) '' T) = ⊤ := by
      rw [hemp, Set.image_empty, sInf_empty]
    rw [htop] at hsInf
    exact WithTop.coe_ne_top hsInf.symm
  have hbdd : BddBelow T := ⟨0, fun p _ => zero_le⟩
  have hcoe : sInf T = s := by
    refine WithTop.coe_inj.1 ?_
    rw [WithTop.coe_sInf' hTne hbdd]
    exact hsInf
  have hleft : ∀ r < s, levelClock ν occDensity r w ≤ t := by
    intro r hr
    by_contra h
    rw [not_le] at h
    have hrT : r ∈ T := h
    have hsr : s ≤ r := by
      rw [← hcoe]
      exact csInf_le hbdd hrT
    exact (not_lt_of_ge hsr) hr
  have hfs : levelClock ν occDensity s w ≤ t := by
    rw [levelClock_left ν hw s]
    exact iSup_le fun r => iSup_le fun hr => hleft r hr
  have hright : ∀ r > s, (t : ℝ≥0∞) < levelClock ν occDensity r w := by
    intro r hr
    have hlt : sInf T < r := by
      rw [hcoe]
      exact hr
    obtain ⟨p, hpT, hpr⟩ := exists_lt_of_csInf_lt hTne hlt
    exact hpT.trans_le (levelClock_mono ν hw hpr.le)
  exact ⟨hfs, hleft, hright⟩

/-- For Brownian motion and a nonzero measure `ν`, the inverse clock `σ_t = inf {s ; A_s > t}` is
almost surely finite at every level `t`. -/
theorem finite {W : Kernel ℝ (ContinuousPath ℝ)} {ν : Measure ℝ}
    (hW : IsRealBrownianFamily W) (hn : ν ≠ 0) (x : ℝ) :
    ∀ᵐ w ∂W x, ∀ t : ℝ≥0, ClockInverse.inv ν t w < ⊤ := by
  classical
  by_cases hS : ν.singularitySet.Nonempty
  · obtain ⟨ξ, hξ⟩ := hS
    filter_upwards [Internal.LocalTime.ae_isOccGood hW x, SingularDebut.afterHit hW ν x,
      BrownianLevels.start hW x] with w hgood hafter hstart
    intro t
    obtain ⟨s₀, hs₀⟩ := hstart.2.2 ξ
    have hmem : w.1 s₀ ∈ ν.singularitySet := by
      rw [hs₀]
      exact hξ
    have htop : levelClock ν occDensity (s₀ + 1) w = ⊤ :=
      hafter s₀ (s₀ + 1) (lt_add_of_pos_right s₀ zero_lt_one) hmem
    rw [ClockInverse.eq ν hgood t]
    have hle : inverseRate (levelClock ν occDensity) (t : ℝ≥0∞) w ≤ (s₀ + 1 : ℝ≥0) := by
      refine sInf_le ⟨s₀ + 1, ?_, rfl⟩
      change (t : ℝ≥0∞) < levelClock ν occDensity (s₀ + 1) w
      rw [htop]
      exact ENNReal.coe_lt_top
    exact lt_of_le_of_lt hle (WithTop.coe_lt_top _)
  · have hSempty : ν.singularitySet = ∅ := Set.not_nonempty_iff_eq_empty.1 hS
    have : IsLocallyFiniteMeasure ν := ⟨fun y => by
      have hy : ¬ ∀ U ∈ 𝓝 y, ν U = ∞ := by
        intro h
        have hmem : y ∈ ν.singularitySet := h
        rw [hSempty] at hmem
        exact Set.notMem_empty y hmem
      push Not at hy
      obtain ⟨U, hU, hUfin⟩ := hy
      exact ⟨U, hU, lt_top_iff_ne_top.2 hUfin⟩⟩
    have : IsProbabilityMeasure (W x) := (hW x).isGaussianProcess.isProbabilityMeasure
    let Good : ℝ → ContinuousPath ℝ → Prop :=
      fun y w => ∀ r : ℕ, ∃ n : ℕ, (r : ℝ) < occDensity y (n : ℝ≥0) w
    let B : Set (ContinuousPath ℝ × ℝ) := {p | ¬ Good p.2 p.1}
    have hBmeas : MeasurableSet B := by
      have hmeas_occ (n : ℕ) :
          Measurable fun p : ContinuousPath ℝ × ℝ => occDensity p.2 (n : ℝ≥0) p.1 := by
        let mR : MeasurableSpace ℝ := inferInstance
        let mC : MeasurableSpace (ContinuousPath ℝ) := inferInstance
        let mCR : MeasurableSpace (ContinuousPath ℝ × ℝ) := mC.prod mR
        have hocc : @Measurable (ℝ × ContinuousPath ℝ) ℝ (mR.prod mC) mR
            (fun q : ℝ × ContinuousPath ℝ => occDensity q.1 (n : ℝ≥0) q.2) :=
          measurable_occDensity_prod_univ (n : ℝ≥0)
        have hm : @Measurable (ContinuousPath ℝ × ℝ) (ℝ × ContinuousPath ℝ) mCR (mR.prod mC)
            (fun p : ContinuousPath ℝ × ℝ => (p.2, p.1)) :=
          @Measurable.prodMk (ContinuousPath ℝ × ℝ) mCR ℝ (ContinuousPath ℝ) mR mC
            (fun p => p.2) (fun p => p.1) measurable_snd measurable_fst
        exact @Measurable.comp (ContinuousPath ℝ × ℝ) (ℝ × ContinuousPath ℝ) ℝ mCR
          (mR.prod mC) mR
          (fun q : ℝ × ContinuousPath ℝ => occDensity q.1 (n : ℝ≥0) q.2)
          (fun p : ContinuousPath ℝ × ℝ => (p.2, p.1)) hocc hm
      have hB_eq : B = ⋃ r : ℕ, ⋂ n : ℕ,
          {p : ContinuousPath ℝ × ℝ | occDensity p.2 (n : ℝ≥0) p.1 ≤ (r : ℝ)} := by
        ext p
        simp only [B, Good, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter,
          not_forall, not_exists, not_lt]
      rw [hB_eq]
      exact MeasurableSet.iUnion fun r => MeasurableSet.iInter fun n =>
        measurableSet_le (hmeas_occ n) measurable_const
    have hzero_y (y : ℝ) : (W x) ((fun w : ContinuousPath ℝ => (w, y)) ⁻¹' B) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [BrownianLevels.grow hW x y] with w hw hmem
      exact hmem (fun r : ℕ => hw (r : ℝ))
    have hprod_zero : ((W x).prod ν) B = 0 := by
      rw [Measure.prod_apply_symm hBmeas]
      exact (lintegral_congr fun y => hzero_y y).trans lintegral_zero
    have hae : ∀ᵐ w ∂W x, ν {y : ℝ | ¬ Good y w} = 0 := by
      rw [Measure.prod_apply hBmeas] at hprod_zero
      have hmeas : Measurable fun w : ContinuousPath ℝ => ν (Prod.mk w ⁻¹' B) :=
        measurable_measure_prodMk_left hBmeas
      filter_upwards [(lintegral_eq_zero_iff hmeas).1 hprod_zero] with w hw
      exact hw
    filter_upwards [Internal.LocalTime.ae_isOccGood hW x, ae_iff.2 hae] with w hgood hgood_y
    have htop_y : ∀ᵐ y ∂ν,
        (⨆ n : ℕ, ENNReal.ofReal (occDensity y (n : ℝ≥0) w)) = ⊤ := by
      filter_upwards [hgood_y] with y hy
      rw [iSup_eq_top]
      intro b hb
      lift b to ℝ≥0 using ne_of_lt hb
      obtain ⟨r, hbr⟩ := exists_nat_ge (b : ℝ)
      obtain ⟨n, hn⟩ := hy r
      exact ⟨n, ENNReal.coe_lt_ofReal.2 (lt_of_le_of_lt hbr hn)⟩
    have hsup : (⨆ n : ℕ, levelClock ν occDensity (n : ℝ≥0) w) = ⊤ := by
      calc (⨆ n : ℕ, levelClock ν occDensity (n : ℝ≥0) w)
          = (⨆ n : ℕ, ∫⁻ y, ENNReal.ofReal (occDensity y (n : ℝ≥0) w) ∂ν) := rfl
        _ = ∫⁻ y, (⨆ n : ℕ, ENNReal.ofReal (occDensity y (n : ℝ≥0) w)) ∂ν :=
            (lintegral_iSup (fun n => measurable_ofReal_occDensity w (n : ℝ≥0))
              (fun m n hmn y =>
                ENNReal.ofReal_le_ofReal (occDensity_mono hgood y (Nat.cast_le.2 hmn)))).symm
        _ = ∫⁻ y, (⊤ : ℝ≥0∞) ∂ν := lintegral_congr_ae htop_y
        _ = ⊤ * ν Set.univ := lintegral_const ⊤
        _ = ⊤ := ENNReal.top_mul (fun h0 => hn (Measure.measure_univ_eq_zero.1 h0))
    intro t
    rw [ClockInverse.eq ν hgood t]
    have hlt : (t : ℝ≥0∞) < ⨆ n : ℕ, levelClock ν occDensity (n : ℝ≥0) w := by
      rw [hsup]
      exact ENNReal.coe_lt_top
    obtain ⟨n, hnlt⟩ := lt_iSup_iff.1 hlt
    have hle : inverseRate (levelClock ν occDensity) (t : ℝ≥0∞) w ≤ (n : WithTop ℝ≥0) :=
      sInf_le ⟨n, hnlt, rfl⟩
    exact lt_of_le_of_lt hle (WithTop.coe_lt_top (n : ℝ≥0))

end ClockGrowth

end Kallenberg.Internal.OneDimensionalDiffusions
