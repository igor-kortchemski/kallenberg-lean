/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions
public import Kallenberg.Appendix.HilbertSpace
public import Kallenberg.Internal.VagueConvergence.MeasureVersion
public import Kallenberg.Internal.VagueConvergence.VagueTopologyCharacterization

/-! # Auxiliary results

Checks of the vague topology; comparison with compact supports; the metric of a locally compact
space.

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.VagueTopology`. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.VagueConvergence

variable {S : Type*}

/-! ### Checks of the vague topology -/

/-- Check of the vague topology: in a metric space, `δ_{x_i} → δ_x` iff `x_i → x`, and `δ_{x_i} → 0`
if `x_i` leaves every bounded set. -/
theorem tendsto_dirac_boundedlyFiniteVersion_iff_and_tendsto_zero_of_cobounded [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {ι : Type*} {l : Filter ι} {x : ι → S} :
    (∀ y : S, Tendsto (fun i ↦ (Measure.dirac (x i)).boundedlyFiniteVersion) l (𝓝 (Measure.dirac y).boundedlyFiniteVersion) ↔
        Tendsto x l (𝓝 y)) ∧
      (Tendsto x l (Bornology.cobounded S) →
        Tendsto (fun i ↦ (Measure.dirac (x i)).boundedlyFiniteVersion) l (𝓝 (0 : Measure S).boundedlyFiniteVersion)) := by
  have hIntegralDirac : ∀ (f : S → ℝ≥0) (z : S), Measurable (fun s ↦ (f s : ℝ≥0∞)) →
      ∫⁻ s, (f s : ℝ≥0∞) ∂Measure.dirac z = (f z : ℝ≥0∞) := fun f z hf =>
    lintegral_dirac' z hf
  constructor
  · intro y
    constructor
    · intro hy
      rw [Metric.tendsto_nhds]
      intro ε hε
      let f : S → ℝ≥0 := fun s ↦ Real.toNNReal (1 - dist s y / ε)
      have hf_cont : Continuous f := by
        dsimp [f]
        fun_prop
      have hf_supp : Bornology.IsBounded (Function.support f) := by
        refine (Metric.isBounded_closedBall (x := y) (r := ε)).subset ?_
        intro s hs
        rw [Metric.mem_closedBall]
        rw [Function.mem_support] at hs
        have hpos : 0 < 1 - dist s y / ε := by
          by_contra hle
          have hle' : 1 - dist s y / ε ≤ 0 := not_lt.mp hle
          exact hs (show f s = 0 by
            dsimp [f]
            exact Real.toNNReal_eq_zero.mpr hle')
        have hlt : dist s y / ε < 1 := by linarith
        exact (div_lt_one hε).mp hlt |>.le
      have hf_bdd : ∃ C : ℝ≥0, ∀ s, f s ≤ C := by
        refine ⟨1, fun s ↦ ?_⟩
        have hle : 1 - dist s y / ε ≤ 1 := by
          linarith [div_nonneg (dist_nonneg : 0 ≤ dist s y) hε.le]
        simpa [f] using Real.toNNReal_mono hle
      have hf : IsVagueTestFunction f := ⟨hf_cont, hf_bdd, hf_supp⟩
      have hmeas : Measurable (fun s ↦ (f s : ℝ≥0∞)) :=
        (ENNReal.continuous_coe.comp hf_cont).measurable
      have hconv := (tendsto_boundedlyFiniteMeasure_iff.mp hy) f hf
      have hconv' : Tendsto (fun i ↦ (f (x i) : ℝ≥0∞)) l (𝓝 (f y : ℝ≥0∞)) := by
        simpa only [coe_boundedlyFiniteVersion_dirac, hIntegralDirac f _ hmeas] using hconv
      have hfy : (f y : ℝ≥0∞) = 1 := by simp [f]
      have hmem : Set.Ioi (1 / 2 : ℝ≥0∞) ∈ 𝓝 (f y : ℝ≥0∞) := by
        rw [hfy]
        exact Ioi_mem_nhds (by norm_num)
      filter_upwards [hconv'.eventually hmem] with i hi
      have hhalf : (1 / 2 : ℝ≥0) < f (x i) := by
        have hi' : ((1 / 2 : ℝ≥0) : ℝ≥0∞) < (f (x i) : ℝ≥0∞) := by simpa using hi
        exact ENNReal.coe_lt_coe.mp hi'
      have hreal_lt : Real.toNNReal (1 / 2 : ℝ) < Real.toNNReal (1 - dist (x i) y / ε) := by
        have h12 : Real.toNNReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0) := by
          norm_num [Real.toNNReal_eq_iff_eq_coe]
        rw [h12]
        exact hhalf
      have hreal : (1 / 2 : ℝ) < 1 - dist (x i) y / ε := Real.lt_of_toNNReal_lt hreal_lt
      have hlt : dist (x i) y / ε < 1 / 2 := by linarith
      have hdist : dist (x i) y < ε := by
        have := (div_lt_iff₀ hε).mp hlt
        nlinarith
      exact hdist
    · intro hx
      rw [tendsto_boundedlyFiniteMeasure_iff]
      intro f hf
      have hmeas : Measurable (fun s ↦ (f s : ℝ≥0∞)) :=
        (ENNReal.continuous_coe.comp hf.continuous).measurable
      have hfx : Tendsto (fun i ↦ f (x i)) l (𝓝 (f y)) :=
        (hf.continuous.tendsto y).comp hx
      have hcomp : Tendsto (fun i ↦ (f (x i) : ℝ≥0∞)) l (𝓝 (f y : ℝ≥0∞)) :=
        (ENNReal.continuous_coe.tendsto (f y)).comp hfx
      simpa only [coe_boundedlyFiniteVersion_dirac, hIntegralDirac f _ hmeas] using hcomp
  · intro hcob
    rw [tendsto_boundedlyFiniteMeasure_iff]
    intro f hf
    have hmeas : Measurable (fun s ↦ (f s : ℝ≥0∞)) :=
      (ENNReal.continuous_coe.comp hf.continuous).measurable
    have hmem : (Function.support f)ᶜ ∈ Bornology.cobounded S :=
      Bornology.isCobounded_def.mp (Bornology.isCobounded_compl_iff.mpr hf.isBounded_support)
    have hallzero : ∀ᶠ i in l, f (x i) = 0 := by
      filter_upwards [hcob.eventually hmem] with i hi
      simpa [Function.mem_support] using hi
    have hlim : Tendsto (fun i ↦ (f (x i) : ℝ≥0∞)) l (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [hallzero] with i hi
        simp [hi])
    simpa only [coe_boundedlyFiniteVersion_dirac, coe_boundedlyFiniteVersion_zero,
      hIntegralDirac f _ hmeas, lintegral_zero_measure] using hlim

/-- Check of `IsVagueTestFunction`: if the bounded sets are the relatively compact ones, the class
`Ĉ_S` consists of the continuous functions with compact support. -/
theorem isVagueTestFunction_iff_continuous_and_hasCompactSupport [TopologicalSpace S] [Bornology S]
    (hb : ∀ B : Set S, Bornology.IsBounded B ↔ IsCompact (closure B)) {f : S → ℝ≥0} :
    IsVagueTestFunction f ↔ Continuous f ∧ HasCompactSupport f := by
  constructor
  · intro hf
    refine ⟨hf.continuous, ?_⟩
    exact hasCompactSupport_def.mpr ((hb (Function.support f)).mp hf.isBounded_support)
  · rintro ⟨hcont, hcs⟩
    refine ⟨hcont, ?_, ?_⟩
    · by_cases hne : (Function.support f).Nonempty
      · have hcl : (closure (Function.support f)).Nonempty := hne.mono subset_closure
        have hcs' : IsCompact (closure (Function.support f)) := hasCompactSupport_def.mp hcs
        obtain ⟨a, _, ha⟩ := hcs'.exists_isMaxOn hcl hcont.continuousOn
        refine ⟨f a, fun s ↦ ?_⟩
        by_cases hs : f s = 0
        · simp [hs]
        · exact ha (subset_closure hs)
      · refine ⟨0, fun s ↦ ?_⟩
        have hs : f s = 0 := by
          by_contra hfs
          exact hne ⟨s, by simpa [Function.mem_support] using hfs⟩
        simp [hs]
    · have hcs' : IsCompact (closure (Function.support f)) := hasCompactSupport_def.mp hcs
      exact (hb (Function.support f)).mpr hcs'

/-- Comparison of the vague topology with `Measure.TendstoVaguely`, which uses compact supports: in
a metric space, the convergence in `𝓜_S` implies the other one. -/
theorem tendstoVaguely_of_tendsto_boundedlyFiniteMeasure [MetricSpace S] [MeasurableSpace S] {ι : Type*} {l : Filter ι}
    {μ : ι → BoundedlyFiniteMeasure S} {ν : BoundedlyFiniteMeasure S} (h : Tendsto μ l (𝓝 ν)) :
    Measure.TendstoVaguely (fun i ↦ (μ i : Measure S)) l ν := by
  intro f hf_cont hf_supp hf_nonneg
  let g : S → ℝ≥0 := fun s ↦ Real.toNNReal (f s)
  have hsupp : Function.support g = Function.support f := by
    ext s
    simp only [Function.mem_support, g]
    constructor
    · intro hs hfs
      apply hs
      simp [hfs]
    · intro hfs
      have hpos : 0 < f s := lt_of_le_of_ne (hf_nonneg s) (Ne.symm hfs)
      exact (Real.toNNReal_pos.mpr hpos).ne'
  have hg_cont : Continuous g := continuous_real_toNNReal.comp hf_cont
  have hg_bdd : ∃ C : ℝ≥0, ∀ s, g s ≤ C := by
    obtain ⟨C, hC⟩ := hf_supp.exists_bound_of_continuous hf_cont
    refine ⟨Real.toNNReal C, fun s ↦ ?_⟩
    exact Real.toNNReal_mono (le_trans (le_abs_self (f s)) (hC s))
  have hg_supp : Bornology.IsBounded (Function.support g) := by
    rw [hsupp]
    have hcomp : IsCompact (closure (Function.support f)) := hasCompactSupport_def.mp hf_supp
    exact (hcomp.isBounded).subset subset_closure
  have hg : IsVagueTestFunction g := ⟨hg_cont, hg_bdd, hg_supp⟩
  have hconv := (tendsto_boundedlyFiniteMeasure_iff.mp h) g hg
  simpa only [g, ENNReal.ofNNReal_toNNReal] using hconv

/-- Comparison of the vague topology with `Measure.TendstoVaguely`, continued: the two convergences
agree if the bounded sets are the relatively compact ones. -/
theorem tendsto_boundedlyFiniteMeasure_iff_tendstoVaguely [TopologicalSpace S] [MeasurableSpace S] [Bornology S]
    (hb : ∀ B : Set S, Bornology.IsBounded B ↔ IsCompact (closure B)) {ι : Type*} {l : Filter ι}
    {μ : ι → BoundedlyFiniteMeasure S} {ν : BoundedlyFiniteMeasure S} :
    Tendsto μ l (𝓝 ν) ↔ Measure.TendstoVaguely (fun i ↦ (μ i : Measure S)) l ν := by
  constructor
  · intro h f hf_cont hf_supp hf_nonneg
    let g : S → ℝ≥0 := fun s ↦ Real.toNNReal (f s)
    have hsupp : Function.support g = Function.support f := by
      ext s
      simp only [Function.mem_support, g]
      constructor
      · intro hs hfs
        apply hs
        simp [hfs]
      · intro hfs
        have hpos : 0 < f s := lt_of_le_of_ne (hf_nonneg s) (Ne.symm hfs)
        exact (Real.toNNReal_pos.mpr hpos).ne'
    have hg_cont : Continuous g := continuous_real_toNNReal.comp hf_cont
    have hg_bdd : ∃ C : ℝ≥0, ∀ s, g s ≤ C := by
      obtain ⟨C, hC⟩ := hf_supp.exists_bound_of_continuous hf_cont
      refine ⟨Real.toNNReal C, fun s ↦ ?_⟩
      exact Real.toNNReal_mono (le_trans (le_abs_self (f s)) (hC s))
    have hg_supp : Bornology.IsBounded (Function.support g) := by
      rw [hsupp]
      have hcomp : IsCompact (closure (Function.support f)) := hasCompactSupport_def.mp hf_supp
      exact (hb (Function.support f)).mpr hcomp
    have hg : IsVagueTestFunction g := ⟨hg_cont, hg_bdd, hg_supp⟩
    have hconv := (tendsto_boundedlyFiniteMeasure_iff.mp h) g hg
    simpa only [g, ENNReal.ofNNReal_toNNReal] using hconv
  · intro hv
    rw [tendsto_boundedlyFiniteMeasure_iff]
    intro f hf
    have hcont : Continuous f := ((isVagueTestFunction_iff_continuous_and_hasCompactSupport hb).mp hf).1
    have hsupp : HasCompactSupport f := ((isVagueTestFunction_iff_continuous_and_hasCompactSupport hb).mp hf).2
    let g : S → ℝ := fun s ↦ (f s : ℝ)
    have hg_cont : Continuous g := NNReal.continuous_coe.comp hcont
    have hg_supp : HasCompactSupport g := by
      have hsupp_eq : Function.support g = Function.support f := by
        ext s
        simp only [Function.mem_support, g]
        exact ⟨fun hs hfs ↦ hs (congrArg (fun a : ℝ≥0 ↦ (a : ℝ)) hfs),
          fun hfs hg0 ↦ hfs (NNReal.coe_eq_zero.mp hg0)⟩
      simpa only [HasCompactSupport, tsupport, hsupp_eq] using hsupp
    have hg_nonneg : ∀ s, 0 ≤ g s := fun s ↦ NNReal.coe_nonneg (f s)
    have hconv := hv g hg_cont hg_supp hg_nonneg
    simpa only [g, ENNReal.ofReal_coe_nnreal] using hconv

/-- A locally compact, second countable Hausdorff space, with a bornology whose bounded sets are
the relatively compact sets, carries a complete metric whose topology and bornology are those
given. -/
theorem exists_metricSpace_of_locallyCompact
    (S : Type*) [t : TopologicalSpace S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [T2Space S] [b : Bornology S]
    (hb : ∀ B : Set S, Bornology.IsBounded B ↔ IsCompact (closure B)) :
    ∃ m : MetricSpace S, m.toUniformSpace.toTopologicalSpace = t ∧
      m.toBornology = b ∧ @CompleteSpace S m.toUniformSpace := by
  obtain ⟨m0, htop0, _, hcomp0, hb0⟩ :=
    Kallenberg.exists_metricSpace_bounded_iff_isCompact_closure S
  let m1 : MetricSpace S := m0.replaceTopology htop0.symm
  have htop1 : m1.toUniformSpace.toTopologicalSpace = t := rfl
  have huni1 : m1.toUniformSpace = m0.toUniformSpace := UniformSpace.ext rfl
  have hcomp1 : @CompleteSpace S m1.toUniformSpace := huni1 ▸ hcomp0
  have hborn1 : m1.toBornology = m0.toBornology := rfl
  have hbor : ∀ s : Set S, Bornology.IsBounded s ↔
      @Bornology.IsBounded S m1.toPseudoMetricSpace.toBornology s := by
    intro s
    rw [hborn1]
    exact (hb s).trans (hb0 s).symm
  let m2 : MetricSpace S := m1.replaceBornology hbor
  have huni2 : m2.toUniformSpace = m1.toUniformSpace := by
    with_reducible_and_instances rfl
  have htop2 : m2.toUniformSpace.toTopologicalSpace = t := by
    rw [huni2, htop1]
  have hborn2 : m2.toBornology = b := rfl
  have hcomp2 : @CompleteSpace S m2.toUniformSpace := huni2 ▸ hcomp1
  exact ⟨m2, htop2, hborn2, hcomp2⟩

end Kallenberg.Internal.VagueConvergence
