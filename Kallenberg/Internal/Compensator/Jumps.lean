/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Internal.Compensator.DefinitionChecks
public import Kallenberg.Martingale.OptionalSampling
public import Kallenberg.Martingale.ContinuousTime
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Auxiliary results ([kallenberg2021], 10.9)

Lemmas for the proofs of the statements of `Kallenberg.Compensator.DoobMeyer`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Classical
open scoped BigOperators ENNReal NNReal Topology

set_option linter.style.longFile 0

namespace Kallenberg.Internal.Compensator

set_option linter.unusedSectionVars false

section Measurability

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-- Replacing a process by an almost surely equal one preserves strong measurability with respect to
a complete filtration. -/
private lemma stronglyMeasurable_of_ae_eq_of_isCompleteFor (h𝓕 : 𝓕.IsCompleteFor P) {t : ℝ≥0}
    {f g : Ω → ℝ} (hf : StronglyMeasurable[𝓕 t] f) (hfg : f =ᵐ[P] g) :
    StronglyMeasurable[𝓕 t] g := by
  refine Measurable.stronglyMeasurable fun B hB => ?_
  have h1 : MeasurableSet[𝓕 t] {ω | f ω ≠ g ω} :=
    h𝓕.measurableSet_of_null t _ (ae_iff.1 hfg)
  have h2 : MeasurableSet[𝓕 t] (g ⁻¹' B ∩ {ω | f ω ≠ g ω}) :=
    h𝓕.measurableSet_of_null t _ (measure_mono_null Set.inter_subset_right (ae_iff.1 hfg))
  have h3 : g ⁻¹' B = (f ⁻¹' B \ {ω | f ω ≠ g ω}) ∪ (g ⁻¹' B ∩ {ω | f ω ≠ g ω}) := by
    ext ω
    by_cases hω : f ω = g ω
    · simp [hω]
    · simp [hω]
  rw [h3]
  exact ((hf.measurable hB).diff h1).union h2

/-- A strongly adapted process with right-continuous paths is jointly measurable. -/
private lemma measurable_uncurry_of_rightContinuous {X : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted 𝓕 X) (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) :
    Measurable (Function.uncurry X) := by
  let c : ℕ → ℕ → ℝ≥0 := fun k n ↦ ((n : ℝ≥0) + 1) / ((k : ℝ≥0) + 1)
  let a : ℕ → ℝ≥0 → ℕ := fun k s ↦ ⌊((k : ℝ≥0) + 1) * s⌋₊
  have h1 (k : ℕ) : Measurable fun p : ℝ≥0 × Ω ↦ X (c k (a k p.1)) p.2 := by
    have h : Measurable fun q : ℕ × Ω ↦ X (c k q.1) q.2 :=
      measurable_from_prod_countable_right fun n ↦ ((hX (c k n)).mono (𝓕.le _)).measurable
    have h' : Measurable fun p : ℝ≥0 × Ω ↦ (a k p.1, p.2) :=
      ((Nat.measurable_floor.comp (measurable_id.const_mul _)).comp measurable_fst).prodMk
        measurable_snd
    simpa [Function.comp_def] using h.comp h'
  refine measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun p ↦ ?_)
  obtain ⟨s, ω⟩ := p
  change Tendsto (fun k ↦ X (c k (a k s)) ω) atTop (𝓝 (X s ω))
  have h2 (k : ℕ) : s ≤ c k (a k s) := by
    simp only [c, a]
    rw [le_div_iff₀ (by positivity : (0 : ℝ≥0) < (k : ℝ≥0) + 1)]
    rw [mul_comm s]
    exact_mod_cast (Nat.lt_floor_add_one (((k : ℝ≥0) + 1) * s)).le
  have h3 (k : ℕ) : c k (a k s) ≤ s + 1 / ((k : ℝ≥0) + 1) := by
    have hk : (k : ℝ≥0) + 1 ≠ 0 := by positivity
    simp only [c, a]
    rw [div_le_iff₀ (by positivity)]
    calc
      (⌊((k : ℝ≥0) + 1) * s⌋₊ : ℝ≥0) + 1 ≤ ((k : ℝ≥0) + 1) * s + 1 := by
        have hfloor : (⌊((k : ℝ≥0) + 1) * s⌋₊ : ℝ≥0) ≤ ((k : ℝ≥0) + 1) * s :=
          Nat.floor_le (by positivity)
        exact add_le_add hfloor le_rfl
      _ = (s + 1 / ((k : ℝ≥0) + 1)) * ((k : ℝ≥0) + 1) := by
        field_simp [hk]
  have h4 : Tendsto (fun k ↦ c k (a k s)) atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ h2 h3
    simpa using (tendsto_const_nhds (x := s)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have h5 : ContinuousWithinAt (fun s : ℝ≥0 ↦ X s ω) (Set.Ici s) s :=
    continuousWithinAt_Ioi_iff_Ici.1 (hrc ω s)
  exact h5.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h4, Filter.Eventually.of_forall h2⟩)

/-- The left limit of a càdlàg path is measurable in the time variable. -/
private lemma measurable_leftLim_of_isCadlag {X : ℝ≥0 → Ω → ℝ}
    (hX : Measurable (Function.uncurry X)) (hcad : ∀ ω, IsCadlag fun t ↦ X t ω) :
    Measurable fun p : ℝ≥0 × Ω ↦ Function.leftLim (fun s ↦ X s p.2) p.1 := by
  let u : ℕ → ℝ≥0 → ℝ≥0 := fun n t ↦ t * ((n : ℝ≥0) / ((n : ℝ≥0) + 1))
  have hu_meas (n : ℕ) : Measurable (u n) := by
    simp only [u]
    exact measurable_id.mul measurable_const
  have h1 (n : ℕ) : Measurable fun p : ℝ≥0 × Ω ↦ X (u n p.1) p.2 := by
    have hmap : Measurable fun p : ℝ≥0 × Ω ↦ (u n p.1, p.2) :=
      ((hu_meas n).comp measurable_fst).prodMk measurable_snd
    simpa [Function.comp_def] using hX.comp hmap
  refine measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun p ↦ ?_)
  obtain ⟨t, ω⟩ := p
  change Tendsto (fun n ↦ X (u n t) ω) atTop
    (𝓝 (Function.leftLim (fun s ↦ X s ω) t))
  by_cases ht : t = 0
  · subst ht
    have hbot : IsBot (0 : ℝ≥0) := fun _ => zero_le
    rw [leftLim_eq_of_isBot hbot]
    have hu0 : ∀ n, u n 0 = 0 := fun n => by simp [u]
    have hconst : (fun n => X (u n 0) ω) = fun _ => X 0 ω := funext fun n => by rw [hu0 n]
    rw [hconst]
    exact tendsto_const_nhds
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
    have hu_lt (n : ℕ) : u n t < t := by
      simp only [u]
      have hfrac : (n : ℝ≥0) / ((n : ℝ≥0) + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        exact_mod_cast Nat.lt_succ_self n
      have := mul_lt_mul_of_pos_left hfrac htpos
      simpa [mul_one] using this
    have hu_tend : Tendsto (fun n : ℕ => u n t) atTop (𝓝 t) := by
      have hlim : Tendsto (fun n : ℕ => (n : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 1) := by
        simpa [add_comm] using tendsto_natCast_div_add_atTop (𝕜 := ℝ≥0) (1 : ℝ≥0)
      have := (tendsto_const_nhds (x := t)).mul hlim
      simpa [u, mul_comm, mul_one] using this
    have hu_mem : Tendsto (fun n : ℕ => u n t) atTop (𝓝[<] t) :=
      tendsto_nhdsWithin_iff.2 ⟨hu_tend, Filter.Eventually.of_forall hu_lt⟩
    exact (hcad ω).tendsto_nhdsLT_leftLim t |>.comp hu_mem

/-- The jump of a jointly measurable càdlàg process is jointly measurable. -/
private lemma measurable_pathJump_of_isCadlag {X : ℝ≥0 → Ω → ℝ}
    (hX : Measurable (Function.uncurry X)) (hcad : ∀ ω, IsCadlag fun t ↦ X t ω) :
    Measurable fun p : ℝ≥0 × Ω ↦ pathJump (fun s ↦ X s p.2) p.1 := by
  have hleft := measurable_leftLim_of_isCadlag hX hcad
  have hsub : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2 - Function.leftLim (fun s ↦ X s p.2) p.1 :=
    hX.sub hleft
  simpa [pathJump] using hsub

/-- The terminal value of an increasing process is measurable. -/
private lemma measurable_terminalValue {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A) :
    Measurable (terminalValue A) := by
  have heq : terminalValue A = fun ω => ⨆ n : ℕ, ENNReal.ofReal (A (n : ℝ≥0) ω) := by
    funext ω
    apply le_antisymm
    · refine iSup_le fun t => ?_
      obtain ⟨n, hn⟩ := exists_nat_ge t
      have hle : ENNReal.ofReal (A t ω) ≤ ENNReal.ofReal (A (n : ℝ≥0) ω) :=
        ENNReal.ofReal_le_ofReal (hA.mono ω hn)
      exact hle.trans (le_iSup (fun n : ℕ => ENNReal.ofReal (A (n : ℝ≥0) ω)) n)
    · refine iSup_le fun n => ?_
      exact le_iSup (fun t : ℝ≥0 => ENNReal.ofReal (A t ω)) (n : ℝ≥0)
  rw [heq]
  refine Measurable.iSup fun n => ?_
  have hm : Measurable (A (n : ℝ≥0)) := (hA.adapted (n : ℝ≥0)).mono (𝓕.le _) le_rfl
  exact ENNReal.measurable_ofReal.comp hm

end Measurability

section PathMeasureIntegral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-- The Stieltjes measure of an increasing process gives `A q` to `Iic q`. -/
private lemma pathMeasure_Iic_of_increasing {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (q : ℝ≥0) (ω : Ω) :
    pathMeasure (fun t => A t ω) (Set.Iic q) = ENNReal.ofReal (A q ω) := by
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
    simp [Set.mem_Ioc]
  rw [hset, measure_union hdisj measurableSet_Ioc, hspec.2.1 0, hspec.1 0 q,
    pathJump_zero (fun t => A t ω), ENNReal.ofReal_zero, zero_add, hA.zero ω, sub_zero]

/-- The total mass of the Stieltjes measure of an increasing process is its terminal value. -/
private lemma pathMeasure_univ_eq_terminalValue {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (ω : Ω) :
    pathMeasure (fun t => A t ω) Set.univ = terminalValue A ω := by
  have hspec := pathMeasure_spec (hA.mono ω) (hA.isRightContinuous ω)
  rw [hspec.2.2]
  simp [terminalValue, hA.zero ω]

/-- Any bounded set in `ℝ≥0` is contained in some `Iic b`. -/
private lemma bounded_subset_Iic_nnreal {S : Set ℝ≥0} (hS : Bornology.IsBounded S) :
    ∃ b : ℝ≥0, S ⊆ Set.Iic b :=
  ⟨sSup S, fun _ hx => (hS.subset_Icc_sInf_sSup hx).2⟩

/-- Measurability of the path measure of an increasing process, restricted to a bounded measurable
set. -/
private lemma measurable_pathMeasure_bounded {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) {B : Set ℝ≥0} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) :
    Measurable fun ω ↦ pathMeasure (fun t ↦ A t ω) B := by
  obtain ⟨b, hb⟩ := bounded_subset_Iic_nnreal hBb
  let ν : Ω → Measure ℝ≥0 := fun ω => (pathMeasure (fun t => A t ω)).restrict (Set.Iic b)
  have hν_finite : ∀ ω, IsFiniteMeasure (ν ω) := by
    intro ω
    refine ⟨?huni⟩
    rw [show ν ω Set.univ = (pathMeasure (fun t => A t ω)) (Set.Iic b) from Measure.restrict_apply_univ _]
    rw [pathMeasure_Iic_of_increasing hA b ω]
    exact ENNReal.ofReal_lt_top
  have hmeas : ∀ t, Measurable (A t) := fun t => (hA.adapted t).mono (𝓕.le t) le_rfl
  have hνmeas : Measurable ν := by
    have hgen : (inferInstance : MeasurableSpace ℝ≥0) =
        MeasurableSpace.generateFrom (Set.range (Set.Iic : ℝ≥0 → Set ℝ≥0)) := by
      rw [BorelSpace.measurable_eq (α := ℝ≥0)]
      exact borel_eq_generateFrom_Iic ℝ≥0
    refine @Measurable.measure_of_isPiSystem Ω ℝ≥0 m (inferInstance : MeasurableSpace ℝ≥0) ν
      hν_finite (Set.range (Set.Iic : ℝ≥0 → Set ℝ≥0)) hgen isPiSystem_Iic ?_ ?_
    · rintro _ ⟨t, rfl⟩
      have hfun : (fun ω => ν ω (Set.Iic t)) =
          fun ω => ENNReal.ofReal (A (min t b) ω) := by
        funext ω
        simp only [ν]
        rw [Measure.restrict_apply measurableSet_Iic]
        have hset : Set.Iic t ∩ Set.Iic b = Set.Iic (min t b) := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_Iic, le_min_iff]
        rw [hset, pathMeasure_Iic_of_increasing hA (min t b) ω]
      rw [hfun]
      exact ENNReal.measurable_ofReal.comp (hmeas (min t b))
    · have hfun : (fun ω => ν ω Set.univ) =
          fun ω => ENNReal.ofReal (A b ω) := by
        funext ω
        simp only [ν]
        rw [Measure.restrict_apply_univ, pathMeasure_Iic_of_increasing hA b ω]
      rw [hfun]
      exact ENNReal.measurable_ofReal.comp (hmeas b)
  have heq : (fun ω => pathMeasure (fun t => A t ω) B) = fun ω => ν ω B := by
    funext ω
    simp only [ν]
    rw [Measure.restrict_apply hB]
    congr 1
    exact (Set.inter_eq_left.mpr hb).symm
  rw [heq]
  exact (Measure.measurable_coe hB).comp hνmeas

/-- Measurability of the path measure of an increasing process. -/
private lemma measurable_pathMeasure {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A) :
    Measurable fun ω ↦ pathMeasure (fun t ↦ A t ω) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have hUnion : B = ⋃ n : ℕ, B ∩ Set.Iic ((n : ℕ) : ℝ≥0) := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Iic]
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := exists_nat_ge y
      exact ⟨n, hy, hn⟩
    · rintro ⟨n, hy, _⟩
      exact hy
  have hmonoB : Monotone (fun n : ℕ => B ∩ Set.Iic ((n : ℕ) : ℝ≥0)) :=
    fun m n hmn => Set.inter_subset_inter_right B
      (Set.Iic_subset_Iic.mpr (by exact_mod_cast hmn))
  have heval : (fun ω => pathMeasure (fun t => A t ω) B) =
      fun ω => ⨆ n : ℕ, pathMeasure (fun t => A t ω) (B ∩ Set.Iic ((n : ℕ) : ℝ≥0)) := by
    funext ω
    have h := hmonoB.measure_iUnion (μ := pathMeasure (fun t => A t ω))
    rwa [← hUnion] at h
  rw [heval]
  refine Measurable.iSup fun n => ?_
  have hbounded : Bornology.IsBounded (Set.Iic ((n : ℕ) : ℝ≥0)) := by
    have hset : Set.Iic ((n : ℕ) : ℝ≥0) = Set.Icc (0 : ℝ≥0) ((n : ℕ) : ℝ≥0) := by
      ext x; simp
    rw [hset]
    exact Metric.isBounded_Icc 0 _
  exact measurable_pathMeasure_bounded hA (hB.inter measurableSet_Iic)
    (hbounded.subset Set.inter_subset_right)

/-- A kernel with finite measures everywhere is s-finite. -/
private lemma isSFiniteKernel_of_eval_univ_lt_top (κ : Kernel Ω ℝ≥0)
    (hfin : ∀ ω, κ ω Set.univ < ∞) : IsSFiniteKernel κ := by
  let mass : Ω → ℝ≥0∞ := fun ω => κ ω Set.univ
  have hmass : Measurable mass :=
    (Measure.measurable_coe (s := (Set.univ : Set ℝ≥0)) MeasurableSet.univ).comp κ.measurable
  let T : ℕ → Set Ω := fun n => {ω | mass ω < (n + 1 : ℕ)} \ {ω | mass ω < (n : ℕ)}
  have hTmeas : ∀ n, MeasurableSet (T n) := fun n =>
    (measurableSet_lt hmass measurable_const).diff (measurableSet_lt hmass measurable_const)
  let κn : ℕ → Kernel Ω ℝ≥0 := fun n => Kernel.piecewise (hTmeas n) κ 0
  have hfin_n : ∀ n, IsFiniteKernel (κn n) := by
    intro n
    refine ⟨⟨((n + 1 : ℕ) : ℝ≥0∞), by simp, fun a => ?_⟩⟩
    rw [Kernel.piecewise_apply']
    split_ifs with ha
    · exact ((Set.mem_sdiff a).mp ha).1.le
    · simp
  have hsum : Kernel.sum κn = κ := by
    ext a s
    rw [Kernel.sum_apply]
    rw [Measure.sum_apply _ (by assumption)]
    have hlt : ∃ n : ℕ, mass a < (n + 1 : ℕ) := by
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ne_of_lt (hfin a))
      refine ⟨n, ?_⟩
      exact lt_of_lt_of_le hn (by exact_mod_cast Nat.le_succ n)
    let N := Nat.find hlt
    have hN1 : mass a < (N + 1 : ℕ) := Nat.find_spec hlt
    have hN2 : ¬ mass a < (N : ℕ) := by
      by_cases hN0 : N = 0
      · simp [hN0]
      · have hpos : 0 < N := Nat.pos_of_ne_zero hN0
        have hMlt : N - 1 < Nat.find hlt := by
          have hNeq : N = Nat.find hlt := rfl
          rw [← hNeq]
          exact Nat.sub_lt hpos (by norm_num)
        have hmin : ¬ mass a < ((N - 1) + 1 : ℕ) := Nat.find_min hlt hMlt
        have hsucc : (N - 1) + 1 = N := Nat.sub_add_cancel hpos
        rwa [hsucc] at hmin
    have haT : a ∈ T N := (Set.mem_sdiff a).mpr ⟨hN1, hN2⟩
    have huniq : ∀ n, a ∈ T n → n = N := by
      intro n hn
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · have hn1 : mass a < (n + 1 : ℕ) := ((Set.mem_sdiff a).mp hn).1
        have hNle : (n + 1 : ℕ) ≤ N := hlt'
        have hle : ((n + 1 : ℕ) : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by exact_mod_cast hNle
        exact hN2 (lt_of_lt_of_le hn1 hle)
      · have hn2 : ¬ mass a < (n : ℕ) := ((Set.mem_sdiff a).mp hn).2
        have hNlt : N + 1 ≤ n := hgt'
        have hle : ((N + 1 : ℕ) : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast hNlt
        exact hn2 (lt_of_lt_of_le hN1 hle)
    rw [tsum_eq_single N]
    · rw [Kernel.piecewise_apply']
      simp [haT]
    · intro n hn
      rw [Kernel.piecewise_apply']
      have hnot : a ∉ T n := fun h => hn (huniq n h)
      simp [hnot]
  rw [← hsum]
  infer_instance

/-- The kernel whose value at `ω` is the Stieltjes measure of the path `t ↦ A t ω`, set to zero
off the almost sure finiteness event. -/
private noncomputable def pathMeasureKernel {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) : Kernel Ω ℝ≥0 :=
  { toFun := fun ω => if terminalValue A ω < ⊤ then pathMeasure (fun t => A t ω) else 0
    measurable' := by
      have hterm : Measurable (terminalValue A) := measurable_terminalValue hA
      have hpm : Measurable fun ω => pathMeasure (fun t => A t ω) := measurable_pathMeasure hA
      exact hpm.ite (measurableSet_lt hterm measurable_const) measurable_const }

private lemma pathMeasureKernel_univ_lt_top {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (ω : Ω) :
    pathMeasureKernel hA ω Set.univ < ∞ := by
  simp only [pathMeasureKernel]
  by_cases h : terminalValue A ω < ⊤
  · simp [h, pathMeasure_univ_eq_terminalValue hA ω]
  · simp [h]

private lemma isSFiniteKernel_pathMeasureKernel {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) : IsSFiniteKernel (pathMeasureKernel hA) :=
  isSFiniteKernel_of_eval_univ_lt_top (pathMeasureKernel hA) (pathMeasureKernel_univ_lt_top hA)

/-- The Stieltjes integral of a jointly measurable process against an increasing process is
almost surely strongly measurable in the sample point. -/
private lemma aestronglyMeasurable_stieltjesIntegral {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (hint : HasIntegrableLimit P A)
    {V : ℝ≥0 → Ω → ℝ} (hV : Measurable (Function.uncurry V)) :
    AEStronglyMeasurable (fun ω => stieltjesIntegral V A ω) P := by
  let κ := pathMeasureKernel hA
  have : IsSFiniteKernel κ := isSFiniteKernel_pathMeasureKernel hA
  have hV' : StronglyMeasurable (Function.uncurry (fun (ω : Ω) (t : ℝ≥0) => V t ω)) := by
    have hswap : Function.uncurry (fun (ω : Ω) (t : ℝ≥0) => V t ω) =
        (Function.uncurry V) ∘ Prod.swap := by
      funext p
      rfl
    rw [hswap]
    exact hV.stronglyMeasurable.comp_measurable measurable_swap
  have hκmeas : StronglyMeasurable (fun ω => ∫ t, V t ω ∂κ ω) :=
    hV'.integral_kernel_prod_right
  have hfin_ae : ∀ᵐ ω ∂P, κ ω = pathMeasure (fun t => A t ω) := by
    filter_upwards [ae_lt_top (measurable_terminalValue hA) hint.ne] with ω hω
    simp [κ, pathMeasureKernel, hω]
  have hEq : (fun ω => stieltjesIntegral V A ω) =ᵐ[P] (fun ω => ∫ t, V t ω ∂κ ω) := by
    filter_upwards [hfin_ae] with ω hω
    simp [stieltjesIntegral, hω]
  exact hκmeas.aestronglyMeasurable.congr hEq.symm

/-- Bound of a bounded Stieltjes integral by the terminal value of the integrator. -/
private lemma norm_stieltjesIntegral_le {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) {C : ℝ} (hC : 0 ≤ C) {V : ℝ≥0 → Ω → ℝ}
    (hVb : ∀ t ω, |V t ω| ≤ C) {ω : Ω} (hω : terminalValue A ω ≠ ⊤) :
    |stieltjesIntegral V A ω| ≤ C * (terminalValue A ω).toReal := by
  let μ := pathMeasure (fun t => A t ω)
  have hμuniv : μ Set.univ = terminalValue A ω := pathMeasure_univ_eq_terminalValue hA ω
  calc
    |stieltjesIntegral V A ω| = ‖∫ t, V t ω ∂μ‖ := by
      simp [stieltjesIntegral, μ, Real.norm_eq_abs]
    _ ≤ (∫⁻ t, ENNReal.ofReal ‖V t ω‖ ∂μ).toReal := norm_integral_le_lintegral_norm _
    _ ≤ (∫⁻ t, ENNReal.ofReal C ∂μ).toReal := by
      refine ENNReal.toReal_mono ?_ (lintegral_mono fun t => ?_)
      · rw [lintegral_const, hμuniv]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hω
      · exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hVb t ω)
    _ = (ENNReal.ofReal C * μ Set.univ).toReal := by rw [lintegral_const]
    _ = C * (terminalValue A ω).toReal := by
      rw [hμuniv, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]

/-- Integrability of a bounded Stieltjes integral against an integrable increasing process. -/
private lemma integrable_stieltjesIntegral {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (hint : HasIntegrableLimit P A)
    {V : ℝ≥0 → Ω → ℝ} (hV : Measurable (Function.uncurry V)) {C : ℝ} (hC : 0 ≤ C)
    (hVb : ∀ t ω, |V t ω| ≤ C) :
    Integrable (fun ω => stieltjesIntegral V A ω) P := by
  have hterm : Measurable (terminalValue A) := measurable_terminalValue hA
  have h1 : Integrable (fun ω => (terminalValue A ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hterm.aemeasurable hint.ne
  have hg : Integrable (fun ω => C * (terminalValue A ω).toReal) P := h1.const_mul C
  refine hg.mono' (aestronglyMeasurable_stieltjesIntegral hA hint hV) ?_
  filter_upwards [ae_lt_top hterm hint.ne] with ω hω
  simpa [Real.norm_eq_abs] using norm_stieltjesIntegral_le hA hC hVb hω.ne

/-- A Stieltjes integral of a process supported on a singleton. -/
private lemma stieltjesIntegral_singleton {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (v : ℝ≥0) {V : ℝ≥0 → Ω → ℝ}
    (hV : ∀ t ω, t ≠ v → V t ω = 0) (ω : Ω) :
    stieltjesIntegral V A ω = V v ω * pathJump (fun s => A s ω) v := by
  let μ := pathMeasure (fun t => A t ω)
  have hfun : (fun t => V t ω) = ({v} : Set ℝ≥0).indicator (fun _ => V v ω) := by
    funext t
    by_cases htv : t = v
    · subst htv; simp
    · simp [htv, hV t ω htv]
  have hspec := pathMeasure_spec (hA.mono ω) (hA.isRightContinuous ω)
  have hnn : 0 ≤ pathJump (fun s => A s ω) v := by
    rw [pathJump]
    have hle : Function.leftLim (fun s => A s ω) v ≤ A v ω := by
      by_cases hv : v = 0
      · subst hv
        have hbot : IsBot (0 : ℝ≥0) := fun _ => zero_le
        rw [leftLim_eq_of_isBot hbot]
      · exact (hA.mono ω).leftLim_le le_rfl
    linarith
  calc
    stieltjesIntegral V A ω = ∫ t, ({v} : Set ℝ≥0).indicator (fun _ => V v ω) t ∂μ := by
      simp [stieltjesIntegral, μ, hfun]
    _ = μ.real {v} • (V v ω) := by
      rw [integral_indicator_const _ (measurableSet_singleton v)]
    _ = V v ω * pathJump (fun s => A s ω) v := by
      rw [smul_eq_mul]
      have hreal : μ.real {v} = pathJump (fun s => A s ω) v := by
        rw [Measure.real_def, hspec.2.1 v, ENNReal.toReal_ofReal hnn]
      rw [hreal, mul_comm]

end PathMeasureIntegral

section StoppedDifference

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-- Stopping a process at a constant time. -/
private lemma stoppedProcess_const_eq (N : ℝ≥0 → Ω → ℝ) (v t : ℝ≥0) (ω : Ω) :
    stoppedProcess N (fun _ => (v : WithTop ℝ≥0)) t ω = N (min t v) ω := by
  change N (min (t : WithTop ℝ≥0) (v : WithTop ℝ≥0)).untopA ω = N (min t v) ω
  rw [← WithTop.coe_min t v]
  have hne : ((min t v : ℝ≥0) : WithTop ℝ≥0) ≠ ⊤ := WithTop.coe_ne_top
  rw [WithTop.untopA_eq_untop hne, WithTop.untop_coe]

/-- The range of a constant stopping time is countable. -/
private lemma countable_range_const_top (v : WithTop ℝ≥0) :
    (Set.range (fun _ : Ω => v)).Countable := by
  refine (Set.countable_singleton v).mono ?_
  rintro y ⟨ω, rfl⟩
  rfl

/-- Stopping a càdlàg path at a constant time is càdlàg. -/
private lemma isCadlag_min_const {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (v : ℝ≥0) :
    IsCadlag (fun t => f (min t v)) := by
  constructor
  · intro t
    by_cases htv : t < v
    · have hmem : Set.Iio v ∈ 𝓝 t := isOpen_Iio.mem_nhds htv
      have heq : (fun s : ℝ≥0 => f s) =ᶠ[𝓝[>] t] (fun s : ℝ≥0 => f (min s v)) := by
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s hs _
        have hsv : s < v := hs
        simp [min_eq_left hsv.le]
      have hres : Tendsto (fun s => f (min s v)) (𝓝[>] t) (𝓝 (f t)) :=
        Filter.Tendsto.congr' heq (hf.isRightContinuous t)
      simpa [ContinuousWithinAt, min_eq_left htv.le] using hres
    · have htv' : v ≤ t := le_of_not_gt htv
      have heq : (fun _ : ℝ≥0 => f v) =ᶠ[𝓝[>] t] (fun s : ℝ≥0 => f (min s v)) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hvs : v ≤ s := htv'.trans hs.le
        simp [min_eq_right (a := s) (b := v) hvs]
      have hconst : Tendsto (fun _ : ℝ≥0 => f v) (𝓝[>] t) (𝓝 (f v)) := tendsto_const_nhds
      have hres : Tendsto (fun s => f (min s v)) (𝓝[>] t) (𝓝 (f v)) :=
        Filter.Tendsto.congr' heq hconst
      simpa [ContinuousWithinAt, min_eq_right htv'] using hres
  · intro t
    by_cases htv : t ≤ v
    · refine ⟨Function.leftLim f t, ?_⟩
      have heq : (fun s : ℝ≥0 => f s) =ᶠ[𝓝[<] t] (fun s : ℝ≥0 => f (min s v)) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hsv : s ≤ v := hs.le.trans htv
        simp [min_eq_left (a := s) (b := v) hsv]
      exact Filter.Tendsto.congr' heq (hf.tendsto_nhdsLT_leftLim t)
    · have hvt : v < t := lt_of_not_ge htv
      refine ⟨f v, ?_⟩
      have hmem : Set.Ioi v ∈ 𝓝 t := isOpen_Ioi.mem_nhds hvt
      have heq : (fun _ : ℝ≥0 => f v) =ᶠ[𝓝[<] t] (fun s : ℝ≥0 => f (min s v)) := by
        filter_upwards [nhdsWithin_le_nhds hmem] with s hs
        rw [min_eq_right (a := s) (b := v) hs.le]
      exact Filter.Tendsto.congr' heq tendsto_const_nhds

/-- The left limit of a càdlàg path stopped at a constant time. -/
private lemma leftLim_min_const {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (v t : ℝ≥0) :
    Function.leftLim (fun s => f (min s v)) t =
      if t ≤ v then Function.leftLim f t else f v := by
  have hg := isCadlag_min_const hf v
  by_cases htv : t ≤ v
  · rw [ite_eq_left htv]
    by_cases ht : t = 0
    · subst ht
      have hbot : IsBot (0 : ℝ≥0) := fun _ => zero_le
      rw [leftLim_eq_of_isBot hbot, leftLim_eq_of_isBot hbot]
      simp
    · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
      have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
      have heq : (fun s : ℝ≥0 => f s) =ᶠ[𝓝[<] t] (fun s : ℝ≥0 => f (min s v)) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [min_eq_left (a := s) (b := v) (hs.le.trans htv)]
      have hft : Tendsto f (𝓝[<] t) (𝓝 (Function.leftLim f t)) := hf.tendsto_nhdsLT_leftLim t
      have hgt : Tendsto (fun s => f (min s v)) (𝓝[<] t) (𝓝 (Function.leftLim f t)) :=
        Filter.Tendsto.congr' heq hft
      exact tendsto_nhds_unique (hg.tendsto_nhdsLT_leftLim t) hgt
  · have hvt : v < t := lt_of_not_ge htv
    rw [ite_eq_right htv]
    have hne : (𝓝[<] t).NeBot :=
      nhdsLT_neBot_of_exists_lt ⟨0, lt_of_le_of_lt zero_le hvt⟩
    have hmem : Set.Ioi v ∈ 𝓝 t := isOpen_Ioi.mem_nhds hvt
    have heq : (fun _ : ℝ≥0 => f v) =ᶠ[𝓝[<] t] (fun s : ℝ≥0 => f (min s v)) := by
      filter_upwards [nhdsWithin_le_nhds hmem] with s hs
      rw [min_eq_right (a := s) (b := v) hs.le]
    have hconst : Tendsto (fun _ : ℝ≥0 => f v) (𝓝[<] t) (𝓝 (f v)) := tendsto_const_nhds
    have hgt : Tendsto (fun s => f (min s v)) (𝓝[<] t) (𝓝 (f v)) :=
      Filter.Tendsto.congr' heq hconst
    exact tendsto_nhds_unique (hg.tendsto_nhdsLT_leftLim t) hgt

/-- Left limits commute with subtraction of càdlàg paths. -/
private lemma leftLim_sub_of_isCadlag {f g : ℝ≥0 → ℝ} (hf : IsCadlag f) (hg : IsCadlag g)
    (t : ℝ≥0) :
    Function.leftLim (fun s => f s - g s) t =
      Function.leftLim f t - Function.leftLim g t := by
  by_cases ht : t = 0
  · subst ht
    have hbot : IsBot (0 : ℝ≥0) := fun _ => zero_le
    rw [leftLim_eq_of_isBot hbot, leftLim_eq_of_isBot hbot, leftLim_eq_of_isBot hbot]
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
    have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
    have hfg : Tendsto (fun s => f s - g s) (𝓝[<] t)
        (𝓝 (Function.leftLim f t - Function.leftLim g t)) :=
      (hf.tendsto_nhdsLT_leftLim t).sub (hg.tendsto_nhdsLT_leftLim t)
    exact tendsto_nhds_unique ((hf.sub hg).tendsto_nhdsLT_leftLim t) hfg

/-- The jump of a stopped difference is the original jump on `(u, v]`. -/
private lemma pathJump_stoppedDifference {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {u v : ℝ≥0}
    (huv : u ≤ v) (t : ℝ≥0) :
    pathJump (fun s => f (min s v) - f (min s u)) t =
      if t ∈ Set.Ioc u v then pathJump f t else 0 := by
  have hgv := isCadlag_min_const hf v
  have hgu := isCadlag_min_const hf u
  have hleft := leftLim_sub_of_isCadlag hgv hgu t
  rw [pathJump, hleft, leftLim_min_const hf v t, leftLim_min_const hf u t]
  by_cases h1 : t ≤ u
  · have h2 : t ≤ v := h1.trans huv
    have hnot : t ∉ Set.Ioc u v := by simp [Set.mem_Ioc, not_lt.mpr h1]
    rw [ite_eq_right hnot, ite_eq_left h2, ite_eq_left h1, min_eq_left h2, min_eq_left h1]
    ring
  · have hu_lt : u < t := lt_of_not_ge h1
    by_cases h2 : t ≤ v
    · have hmem : t ∈ Set.Ioc u v := ⟨hu_lt, h2⟩
      rw [ite_eq_left hmem, ite_eq_left h2, ite_eq_right h1, min_eq_left h2, min_eq_right hu_lt.le, pathJump]
      ring
    · have hv_lt : v < t := lt_of_not_ge h2
      have hnot : t ∉ Set.Ioc u v := by simp [Set.mem_Ioc, not_le.mpr hv_lt]
      rw [ite_eq_right hnot, ite_eq_right h2, ite_eq_right h1, min_eq_right hv_lt.le, min_eq_right hu_lt.le]
      ring

/-- A càdlàg path bounded by `C` has left limits bounded by `C`. -/
private lemma abs_leftLim_le_of_bound {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {C : ℝ}
    (hfC : ∀ t, |f t| ≤ C) (t : ℝ≥0) : |Function.leftLim f t| ≤ C := by
  by_cases ht : t = 0
  · subst ht
    have hbot : IsBot (0 : ℝ≥0) := fun _ => zero_le
    rw [leftLim_eq_of_isBot hbot]
    exact hfC 0
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
    have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
    have hlim := hf.tendsto_nhdsLT_leftLim t
    have habs : Tendsto (fun s => |f s|) (𝓝[<] t) (𝓝 |Function.leftLim f t|) := hlim.abs
    exact le_of_tendsto habs (Eventually.of_forall hfC)

/-- A càdlàg path bounded by `C` has jumps bounded by `2C`. -/
private lemma abs_pathJump_le_of_bound {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {C : ℝ}
    (hfC : ∀ t, |f t| ≤ C) (t : ℝ≥0) : |pathJump f t| ≤ 2 * C := by
  have hleft := abs_leftLim_le_of_bound hf hfC t
  have htri : |f t - Function.leftLim f t| ≤ |f t| + |Function.leftLim f t| := abs_sub _ _
  have h' := hfC t
  rw [pathJump]
  linarith

end StoppedDifference

section StepOne

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-- Joint measurability of a path jump multiplied by the indicator of a measurable set of times. -/
private lemma measurable_uncurry_indicator_pathJump {N : ℝ≥0 → Ω → ℝ}
    (hNjoint : Measurable (Function.uncurry N)) (hNcad : ∀ ω, IsCadlag fun t => N t ω)
    {S : Set ℝ≥0} (hS : MeasurableSet S) [DecidablePred (· ∈ S)] :
    Measurable (Function.uncurry (fun t ω =>
      if t ∈ S then pathJump (fun s => N s ω) t else 0)) := by
  have hpath : Measurable fun p : ℝ≥0 × Ω => pathJump (fun s => N s p.2) p.1 :=
    measurable_pathJump_of_isCadlag hNjoint hNcad
  have hset : MeasurableSet {p : ℝ≥0 × Ω | p.1 ∈ S} := hS.preimage measurable_fst
  change Measurable fun p : ℝ≥0 × Ω =>
      if p.1 ∈ S then pathJump (fun s => N s p.2) p.1 else 0
  exact Measurable.ite hset hpath measurable_const

/-- Convergence of Stieltjes integrals in time from pointwise convergence of bounded integrands. -/
private lemma tendsto_stieltjesIntegral_of_tendsto {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) {K : ℝ} {V : ℕ → ℝ≥0 → Ω → ℝ} {W : ℝ≥0 → Ω → ℝ}
    {ω : Ω} (hfin : terminalValue A ω < ⊤)
    (hVmeas : ∀ n, Measurable fun t => V n t ω)
    (hVb : ∀ n t, |V n t ω| ≤ K)
    (hlim : ∀ t, Tendsto (fun n => V n t ω) atTop (𝓝 (W t ω))) :
    Tendsto (fun n => stieltjesIntegral (V n) A ω) atTop (𝓝 (stieltjesIntegral W A ω)) := by
  let μ := pathMeasure (fun t => A t ω)
  have : IsFiniteMeasure μ := by
    refine ⟨?huni⟩
    rw [show μ Set.univ = terminalValue A ω from pathMeasure_univ_eq_terminalValue hA ω]
    exact hfin
  have hbound : Integrable (fun _ : ℝ≥0 => K) μ := integrable_const K
  have hconv := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n t => V n t ω) (f := fun t => W t ω) (bound := fun _ => K)
    (fun n => (hVmeas n).aestronglyMeasurable) hbound
    (fun n => Eventually.of_forall fun t => by
      simpa [Real.norm_eq_abs] using hVb n t)
    (Eventually.of_forall hlim)
  simpa [stieltjesIntegral, μ] using hconv

/-- Step 1 for closed intervals: a bounded càdlàg martingale has zero expected jump integral on
`(u, v]` against a natural increasing process. -/
private lemma integral_Ioc_pathJump_eq_zero {A : ℝ≥0 → Ω → ℝ} (hA : IsNatural 𝓕 P A)
    {N : ℝ≥0 → Ω → ℝ} (hNmart : Martingale N 𝓕 P)
    (hNcad : ∀ ω, IsCadlag fun t => N t ω)
    {C : ℝ} (hNb : ∀ ω t, |N t ω| ≤ C)
    {u v : ℝ≥0} (huv : u ≤ v) :
    ∫ ω, stieltjesIntegral
      (fun t ω => if t ∈ Set.Ioc u v then pathJump (fun s => N s ω) t else 0) A ω ∂P = 0 := by
  let M : ℝ≥0 → Ω → ℝ := fun t ω => N (min t v) ω - N (min t u) ω
  have hτv : IsStoppingTime 𝓕 (fun _ : Ω => (v : WithTop ℝ≥0)) := isStoppingTime_const 𝓕 v
  have hτu : IsStoppingTime 𝓕 (fun _ : Ω => (u : WithTop ℝ≥0)) := isStoppingTime_const 𝓕 u
  have hmv : Martingale (stoppedProcess N (fun _ : Ω => (v : WithTop ℝ≥0))) 𝓕 P :=
    Kallenberg.martingale_stoppedProcess hNmart hτv (countable_range_const_top v)
  have hmu : Martingale (stoppedProcess N (fun _ : Ω => (u : WithTop ℝ≥0))) 𝓕 P :=
    Kallenberg.martingale_stoppedProcess hNmart hτu (countable_range_const_top u)
  have hmv_eq : stoppedProcess N (fun _ : Ω => (v : WithTop ℝ≥0)) =
      fun t ω => N (min t v) ω := by
    funext t ω
    exact stoppedProcess_const_eq N v t ω
  have hmu_eq : stoppedProcess N (fun _ : Ω => (u : WithTop ℝ≥0)) =
      fun t ω => N (min t u) ω := by
    funext t ω
    exact stoppedProcess_const_eq N u t ω
  rw [hmv_eq] at hmv
  rw [hmu_eq] at hmu
  have hMmart : Martingale M 𝓕 P := hmv.sub hmu
  have hMcad : ∀ ω, IsCadlag fun t => M t ω := fun ω =>
    (isCadlag_min_const (hNcad ω) v).sub (isCadlag_min_const (hNcad ω) u)
  have hMbdd : ∀ ω t, |M t ω| ≤ 2 * C := by
    intro ω t
    have h1 := hNb ω (min t v)
    have h2 := hNb ω (min t u)
    have htri : |N (min t v) ω - N (min t u) ω| ≤
        |N (min t v) ω| + |N (min t u) ω| := abs_sub _ _
    dsimp only [M]
    linarith
  have hM : IsBoundedCadlagMartingale 𝓕 P M :=
    ⟨hMmart, Eventually.of_forall hMcad, ⟨2 * C, Eventually.of_forall hMbdd⟩⟩
  have hzero := hA.integral_jump_eq_zero M hM
  have hfun : (fun t ω => pathJump (fun s => M s ω) t) =
      (fun t ω => if t ∈ Set.Ioc u v then pathJump (fun s => N s ω) t else 0) := by
    funext t ω
    exact pathJump_stoppedDifference (hNcad ω) huv t
  rw [hfun] at hzero
  exact hzero

/-- Step 1 at a point: a bounded càdlàg martingale has zero expected jump integral at a singleton
`{v}` with `v > 0`. -/
private lemma integral_singleton_pathJump_eq_zero {A : ℝ≥0 → Ω → ℝ} (hA : IsNatural 𝓕 P A)
    {N : ℝ≥0 → Ω → ℝ} (hNmart : Martingale N 𝓕 P)
    (hNadapt : StronglyAdapted 𝓕 N) (hNcad : ∀ ω, IsCadlag fun t => N t ω)
    {C : ℝ} (hC : 0 ≤ C) (hNb : ∀ ω t, |N t ω| ≤ C)
    {v : ℝ≥0} (hv : 0 < v) :
    ∫ ω, stieltjesIntegral
      (fun t ω => if t = v then pathJump (fun s => N s ω) t else 0) A ω ∂P = 0 := by
  have hNjoint : Measurable (Function.uncurry N) :=
    measurable_uncurry_of_rightContinuous hNadapt (fun ω => (hNcad ω).isRightContinuous)
  let u : ℕ → ℝ≥0 := fun n => v * ((n : ℝ≥0) / ((n : ℝ≥0) + 1))
  have hfrac_le (n : ℕ) : (n : ℝ≥0) / ((n : ℝ≥0) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.le_succ n
  have hfrac_lt (n : ℕ) : (n : ℝ≥0) / ((n : ℝ≥0) + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast Nat.lt_succ_self n
  have hu_le (n : ℕ) : u n ≤ v := by
    exact mul_le_of_le_one_right zero_le (hfrac_le n)
  have hu_lt (n : ℕ) : u n < v := by
    simpa [u] using mul_lt_mul_of_pos_left (hfrac_lt n) hv
  have hu_tend : Tendsto u atTop (𝓝 v) := by
    have hlim : Tendsto (fun n : ℕ => (n : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 1) := by
      simpa [add_comm] using tendsto_natCast_div_add_atTop (𝕜 := ℝ≥0) (1 : ℝ≥0)
    have := (tendsto_const_nhds (x := v)).mul hlim
    simpa [u, mul_comm, mul_one] using this
  let Vn : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω =>
    if t ∈ Set.Ioc (u n) v then pathJump (fun s => N s ω) t else 0
  let V : ℝ≥0 → Ω → ℝ := fun t ω =>
    if t = v then pathJump (fun s => N s ω) t else 0
  let F : ℕ → Ω → ℝ := fun n ω => stieltjesIntegral (Vn n) A ω
  let Ftop : Ω → ℝ := fun ω => stieltjesIntegral V A ω
  have hFzero : ∀ n, ∫ ω, F n ω ∂P = 0 := fun n =>
    integral_Ioc_pathJump_eq_zero hA hNmart hNcad hNb (hu_le n)
  have hVn_meas : ∀ n, Measurable (Function.uncurry (Vn n)) := fun n => by
    change Measurable (Function.uncurry fun t ω =>
      if t ∈ Set.Ioc (u n) v then pathJump (fun s => N s ω) t else 0)
    exact measurable_uncurry_indicator_pathJump hNjoint hNcad measurableSet_Ioc
  have hV_meas : Measurable (Function.uncurry V) := by
    change Measurable fun p : ℝ≥0 × Ω =>
      if p.1 = v then pathJump (fun s => N s p.2) p.1 else 0
    have hpath : Measurable fun p : ℝ≥0 × Ω => pathJump (fun s => N s p.2) p.1 :=
      measurable_pathJump_of_isCadlag hNjoint hNcad
    have hset : MeasurableSet {p : ℝ≥0 × Ω | p.1 = v} :=
      (measurableSet_singleton v).preimage measurable_fst
    exact Measurable.ite hset hpath measurable_const
  let K : ℝ := 2 * C
  have hK : 0 ≤ K := by positivity
  have hpathb : ∀ ω t, |pathJump (fun s => N s ω) t| ≤ K := fun ω t =>
    abs_pathJump_le_of_bound (hNcad ω) (hNb ω) t
  have hVn_b : ∀ n t ω, |Vn n t ω| ≤ K := by
    intro n t ω
    dsimp only [Vn]
    split_ifs
    · exact hpathb ω t
    · simpa using hK
  have hV_b : ∀ t ω, |V t ω| ≤ K := by
    intro t ω
    dsimp only [V]
    split_ifs
    · exact hpathb ω t
    · simpa using hK
  have hF_ae : ∀ n, AEStronglyMeasurable (F n) P := fun n =>
    aestronglyMeasurable_stieltjesIntegral hA.isIncreasingProcess hA.hasIntegrableLimit (hVn_meas n)
  have hterm : Measurable (terminalValue A) := measurable_terminalValue hA.isIncreasingProcess
  have hbound_int : Integrable (fun ω => K * (terminalValue A ω).toReal) P := by
    have h1 : Integrable (fun ω => (terminalValue A ω).toReal) P :=
      integrable_toReal_of_lintegral_ne_top hterm.aemeasurable hA.hasIntegrableLimit.ne
    exact h1.const_mul K
  have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (Ftop ω)) := by
    filter_upwards [ae_lt_top hterm hA.hasIntegrableLimit.ne] with ω hω
    have hsec : ∀ n, Measurable fun t => Vn n t ω := fun n =>
      (hVn_meas n).comp (measurable_id.prodMk measurable_const)
    have hlim_t : ∀ t, Tendsto (fun n => Vn n t ω) atTop (𝓝 (V t ω)) := by
      intro t
      rcases lt_trichotomy t v with htv | heq | hvt
      · have hev : ∀ᶠ n in atTop, t < u n := hu_tend.eventually (isOpen_Ioi.mem_nhds htv)
        have hne : t ≠ v := ne_of_lt htv
        have hV0 : V t ω = 0 := by simp [V, hne]
        rw [hV0]
        have heq : (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop] (fun n => Vn n t ω) := by
          filter_upwards [hev] with n hn
          have hnot : t ∉ Set.Ioc (u n) v := by
            intro ht
            exact not_lt.mpr hn.le ht.1
          dsimp only [Vn]
          rw [ite_eq_right hnot]
        exact Filter.Tendsto.congr' heq tendsto_const_nhds
      · subst t
        have hconst : ∀ n, Vn n v ω = V v ω := by
          intro n
          have hmem : v ∈ Set.Ioc (u n) v := ⟨hu_lt n, le_rfl⟩
          dsimp only [Vn, V]
          rw [ite_eq_left hmem, ite_eq_left rfl]
        have heq : (fun _ : ℕ => V v ω) =ᶠ[atTop] (fun n => Vn n v ω) :=
          Eventually.of_forall fun n => (hconst n).symm
        exact Filter.Tendsto.congr' heq tendsto_const_nhds
      · have hV0 : V t ω = 0 := by simp [V, ne_of_gt hvt]
        rw [hV0]
        have heq : (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop] (fun n => Vn n t ω) := by
          filter_upwards with n
          have hnot : t ∉ Set.Ioc (u n) v := by
            intro ht
            exact not_le.mpr hvt ht.2
          dsimp only [Vn]
          rw [ite_eq_right hnot]
        exact Filter.Tendsto.congr' heq tendsto_const_nhds
    exact tendsto_stieltjesIntegral_of_tendsto hA.isIncreasingProcess hω hsec
      (fun n t => hVn_b n t ω) hlim_t
  have hlim : Tendsto (fun n => ∫ ω, F n ω ∂P) atTop (𝓝 (∫ ω, Ftop ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (μ := P) (G := ℝ)
      (F := F) (f := Ftop) (bound := fun ω => K * (terminalValue A ω).toReal)
      hF_ae hbound_int ?_ hlim_ae
    intro n
    filter_upwards [ae_lt_top hterm hA.hasIntegrableLimit.ne] with ω hω
    have hnorm : ‖F n ω‖ = |stieltjesIntegral (Vn n) A ω| := by
      dsimp only [F]
      rw [Real.norm_eq_abs]
    rw [hnorm]
    exact norm_stieltjesIntegral_le hA.isIncreasingProcess hK (hVn_b n) hω.ne
  have hzero_tend : Tendsto (fun n => ∫ ω, F n ω ∂P) atTop (𝓝 0) := by
    simp [hFzero]
  exact tendsto_nhds_unique hlim hzero_tend

/-- Step 1 on open intervals: a bounded càdlàg martingale has zero expected jump integral on
`(u, v)` against a natural increasing process. -/
private lemma integral_Ioo_pathJump_eq_zero {A : ℝ≥0 → Ω → ℝ} (hA : IsNatural 𝓕 P A)
    {N : ℝ≥0 → Ω → ℝ} (hNmart : Martingale N 𝓕 P)
    (hNadapt : StronglyAdapted 𝓕 N) (hNcad : ∀ ω, IsCadlag fun t => N t ω)
    {C : ℝ} (hC : 0 ≤ C) (hNb : ∀ ω t, |N t ω| ≤ C)
    {u v : ℝ≥0} (huv : u < v) :
    ∫ ω, stieltjesIntegral
      (fun t ω => if t ∈ Set.Ioo u v then pathJump (fun s => N s ω) t else 0) A ω ∂P = 0 := by
  have hv : 0 < v := lt_of_le_of_lt zero_le huv
  have hNjoint : Measurable (Function.uncurry N) :=
    measurable_uncurry_of_rightContinuous hNadapt (fun ω => (hNcad ω).isRightContinuous)
  let V1 : ℝ≥0 → Ω → ℝ := fun t ω =>
    if t ∈ Set.Ioc u v then pathJump (fun s => N s ω) t else 0
  let V2 : ℝ≥0 → Ω → ℝ := fun t ω =>
    if t = v then pathJump (fun s => N s ω) t else 0
  let V3 : ℝ≥0 → Ω → ℝ := fun t ω =>
    if t ∈ Set.Ioo u v then pathJump (fun s => N s ω) t else 0
  have hzero1 : ∫ ω, stieltjesIntegral V1 A ω ∂P = 0 :=
    integral_Ioc_pathJump_eq_zero hA hNmart hNcad hNb huv.le
  have hzero2 : ∫ ω, stieltjesIntegral V2 A ω ∂P = 0 :=
    integral_singleton_pathJump_eq_zero hA hNmart hNadapt hNcad hC hNb hv
  have hpoint : ∀ t ω, V3 t ω = V1 t ω - V2 t ω := by
    intro t ω
    dsimp only [V1, V2, V3]
    by_cases h : t ∈ Set.Ioo u v
    · have hIoc : t ∈ Set.Ioc u v := ⟨h.1, h.2.le⟩
      have hne : t ≠ v := ne_of_lt h.2
      simp [h, hIoc, hne]
    · by_cases htv : t = v
      · subst t
        have hIoc : v ∈ Set.Ioc u v := ⟨huv, le_rfl⟩
        have hnotIoo : v ∉ Set.Ioo u v := by simp
        simp [hnotIoo, hIoc]
      · have hIoc_false : t ∉ Set.Ioc u v := by
          intro ht
          exact h ⟨ht.1, lt_of_le_of_ne ht.2 htv⟩
        simp [h, htv, hIoc_false]
  let K : ℝ := 2 * C
  have hK : 0 ≤ K := by positivity
  have hV1_meas : Measurable (Function.uncurry V1) := by
    change Measurable (Function.uncurry fun t ω =>
      if t ∈ Set.Ioc u v then pathJump (fun s => N s ω) t else 0)
    exact measurable_uncurry_indicator_pathJump hNjoint hNcad measurableSet_Ioc
  have hV2_meas : Measurable (Function.uncurry V2) := by
    change Measurable fun p : ℝ≥0 × Ω =>
      if p.1 = v then pathJump (fun s => N s p.2) p.1 else 0
    have hpath : Measurable fun p : ℝ≥0 × Ω => pathJump (fun s => N s p.2) p.1 :=
      measurable_pathJump_of_isCadlag hNjoint hNcad
    have hset : MeasurableSet {p : ℝ≥0 × Ω | p.1 = v} :=
      (measurableSet_singleton v).preimage measurable_fst
    exact Measurable.ite hset hpath measurable_const
  have hV3_meas : Measurable (Function.uncurry V3) := by
    change Measurable (Function.uncurry fun t ω =>
      if t ∈ Set.Ioo u v then pathJump (fun s => N s ω) t else 0)
    exact measurable_uncurry_indicator_pathJump hNjoint hNcad measurableSet_Ioo
  have hpathb : ∀ ω t, |pathJump (fun s => N s ω) t| ≤ K := fun ω t =>
    abs_pathJump_le_of_bound (hNcad ω) (hNb ω) t
  have hb1 : ∀ t ω, |V1 t ω| ≤ K := by
    intro t ω; dsimp only [V1]; split_ifs with h
    · exact hpathb ω t
    · simpa using hK
  have hb2 : ∀ t ω, |V2 t ω| ≤ K := by
    intro t ω; dsimp only [V2]; split_ifs with h
    · exact hpathb ω t
    · simpa using hK
  have hb3 : ∀ t ω, |V3 t ω| ≤ K := by
    intro t ω; dsimp only [V3]; split_ifs with h
    · exact hpathb ω t
    · simpa using hK
  have hterm : Measurable (terminalValue A) := measurable_terminalValue hA.isIncreasingProcess
  have hEq_ae : (fun ω => stieltjesIntegral V3 A ω) =ᵐ[P]
      fun ω => stieltjesIntegral V1 A ω - stieltjesIntegral V2 A ω := by
    filter_upwards [ae_lt_top hterm hA.hasIntegrableLimit.ne] with ω hω
    let μ := pathMeasure (fun t => A t ω)
    have : IsFiniteMeasure μ := by
      refine ⟨?huni⟩
      rw [show μ Set.univ = terminalValue A ω from pathMeasure_univ_eq_terminalValue hA.isIncreasingProcess ω]
      exact hω
    have hsec1 : Measurable fun t => V1 t ω :=
      hV1_meas.comp (measurable_id.prodMk measurable_const)
    have hsec2 : Measurable fun t => V2 t ω :=
      hV2_meas.comp (measurable_id.prodMk measurable_const)
    have hint1 : Integrable (fun t => V1 t ω) μ :=
      Integrable.of_bound hsec1.aestronglyMeasurable K
        (Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using hb1 t ω)
    have hint2 : Integrable (fun t => V2 t ω) μ :=
      Integrable.of_bound hsec2.aestronglyMeasurable K
        (Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using hb2 t ω)
    have hfun3 : (fun t => V3 t ω) = fun t => V1 t ω - V2 t ω :=
      funext fun t => hpoint t ω
    calc stieltjesIntegral V3 A ω = ∫ t, V1 t ω - V2 t ω ∂μ := by
          simp [stieltjesIntegral, μ, hfun3]
      _ = (∫ t, V1 t ω ∂μ) - (∫ t, V2 t ω ∂μ) := integral_sub hint1 hint2
      _ = stieltjesIntegral V1 A ω - stieltjesIntegral V2 A ω := by
          simp [stieltjesIntegral, μ]
  have hInt1 : Integrable (fun ω => stieltjesIntegral V1 A ω) P :=
    integrable_stieltjesIntegral hA.isIncreasingProcess hA.hasIntegrableLimit hV1_meas hK hb1
  have hInt2 : Integrable (fun ω => stieltjesIntegral V2 A ω) P :=
    integrable_stieltjesIntegral hA.isIncreasingProcess hA.hasIntegrableLimit hV2_meas hK hb2
  calc
    ∫ ω, stieltjesIntegral V3 A ω ∂P
        = ∫ ω, (stieltjesIntegral V1 A ω - stieltjesIntegral V2 A ω) ∂P :=
          integral_congr_ae hEq_ae
    _ = (∫ ω, stieltjesIntegral V1 A ω ∂P) - (∫ ω, stieltjesIntegral V2 A ω ∂P) :=
          integral_sub hInt1 hInt2
    _ = 0 := by rw [hzero1, hzero2, sub_zero]

end StepOne

section Grid

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-- The dyadic grid point `k / 2^n` of level `n`. -/
private noncomputable def gridPoint (n k : ℕ) : ℝ≥0 :=
  (k : ℝ≥0) / (2 : ℝ≥0) ^ n

/-- The set of all dyadic grid points of level `n`. -/
private def gridSet (n : ℕ) : Set ℝ≥0 := Set.range (gridPoint n)

/-- The set of all dyadic grid points. -/
private def gridAll : Set ℝ≥0 := ⋃ n : ℕ, gridSet n

private lemma gridSet_countable (n : ℕ) : (gridSet n).Countable :=
  Set.countable_range (gridPoint n)

private lemma gridAll_countable : gridAll.Countable :=
  Set.countable_iUnion fun n => gridSet_countable n

private lemma gridAll_measurableSet : MeasurableSet gridAll :=
  gridAll_countable.measurableSet

private lemma gridPoint_zero (n : ℕ) : gridPoint n 0 = 0 := by
  simp [gridPoint]

private lemma gridPoint_lt_succ (n k : ℕ) : gridPoint n k < gridPoint n (k + 1) := by
  have ha : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := by positivity
  rw [gridPoint, gridPoint, div_lt_div_iff₀ ha ha]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self k) ha

private lemma gridPoint_floor_le (n : ℕ) (t : ℝ≥0) :
    gridPoint n ⌊((2 : ℝ≥0) ^ n) * t⌋₊ ≤ t ∧
      t < gridPoint n (⌊((2 : ℝ≥0) ^ n) * t⌋₊ + 1) := by
  let a : ℝ≥0 := (2 : ℝ≥0) ^ n
  have ha : 0 < a := by positivity
  have hk_le : (⌊a * t⌋₊ : ℝ≥0) ≤ a * t := Nat.floor_le (by positivity : 0 ≤ a * t)
  have hlt : a * t < (⌊a * t⌋₊ : ℝ≥0) + 1 := Nat.lt_floor_add_one (a * t)
  constructor
  · rw [gridPoint, div_le_iff₀ ha]
    simpa [a, mul_comm] using hk_le
  · rw [gridPoint, lt_div_iff₀ ha]
    simpa [a, Nat.cast_add, Nat.cast_one, mul_comm] using hlt

/-- The dyadic floor of `τ` lies below `t` exactly when `τ` is below the next dyadic grid
point above `t`. -/
private lemma dyadicFloor_le_iff {τ : Ω → WithTop ℝ≥0} (n : ℕ) (t : ℝ≥0) :
    ∀ ω, dyadicFloor n τ ω ≤ (t : WithTop ℝ≥0) ↔
      τ ω < (gridPoint n (⌊((2 : ℝ≥0) ^ n) * t⌋₊ + 1) : WithTop ℝ≥0) := by
  intro ω
  let a : ℝ≥0 := (2 : ℝ≥0) ^ n
  let k : ℕ := ⌊a * t⌋₊
  have ha : 0 < a := by positivity
  have hk_le : (k : ℝ≥0) ≤ a * t := Nat.floor_le (by positivity : 0 ≤ a * t)
  have hlt_k : a * t < (k : ℝ≥0) + 1 := Nat.lt_floor_add_one (a * t)
  cases hτω : τ ω with
  | top =>
      rw [dyadicFloor, hτω, WithTop.map_top]
      exact ⟨fun h => absurd h (WithTop.not_top_le_coe t),
        fun h => absurd h (not_lt_of_ge le_top)⟩
  | coe s =>
      simp only [dyadicFloor, hτω, WithTop.map_coe, WithTop.coe_le_coe, WithTop.coe_lt_coe]
      have hL : ((⌊a * s⌋₊ : ℝ≥0) / a ≤ t) ↔ ⌊a * s⌋₊ ≤ k := by
        rw [div_le_iff₀ ha]
        constructor
        · intro h
          have h' : (⌊a * s⌋₊ : ℝ≥0) ≤ a * t := by simpa [a, mul_comm] using h
          have := Nat.le_floor h'
          simpa [k] using this
        · intro h
          have h' : (⌊a * s⌋₊ : ℝ≥0) ≤ (k : ℝ≥0) := by exact_mod_cast h
          exact h'.trans (by simpa [a, mul_comm] using hk_le)
      have hle : ⌊a * s⌋₊ ≤ k ↔ a * s < ((k + 1 : ℕ) : ℝ≥0) := by
        constructor
        · intro h
          have := (Nat.floor_lt (by positivity : 0 ≤ a * s)).mp (Nat.lt_succ_of_le h)
          simpa using this
        · intro h
          have : ⌊a * s⌋₊ < k + 1 := (Nat.floor_lt (by positivity : 0 ≤ a * s)).mpr (by simpa using h)
          exact Nat.lt_succ_iff.mp this
      have hdiv : a * s < ((k + 1 : ℕ) : ℝ≥0) ↔
          s < gridPoint n (k + 1) := by
        rw [gridPoint, lt_div_iff₀ ha]
        constructor <;> intro h <;> simpa [a, mul_comm] using h
      rw [hL, hle, hdiv]

private lemma floor_eq_of_mem_Ioo (n k : ℕ) {t : ℝ≥0}
    (ht : t ∈ Set.Ioo (gridPoint n k) (gridPoint n (k + 1))) :
    ⌊((2 : ℝ≥0) ^ n) * t⌋₊ = k := by
  let a : ℝ≥0 := (2 : ℝ≥0) ^ n
  have ha : 0 < a := by positivity
  have hmul_k : a * gridPoint n k = (k : ℝ≥0) := by
    dsimp only [a, gridPoint]
    field_simp [ne_of_gt (by positivity : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n)]
  have hmul_k1 : a * gridPoint n (k + 1) = ((k + 1 : ℕ) : ℝ≥0) := by
    dsimp only [a, gridPoint]
    field_simp [ne_of_gt (by positivity : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n)]
  have h1 : (k : ℝ≥0) < a * t := by
    have := mul_lt_mul_of_pos_left ht.1 ha
    rwa [hmul_k] at this
  have h2 : a * t < ((k + 1 : ℕ) : ℝ≥0) := by
    have := mul_lt_mul_of_pos_left ht.2 ha
    rwa [hmul_k1] at this
  change ⌊a * t⌋₊ = k
  exact (Nat.floor_eq_iff (by positivity : 0 ≤ a * t)).mpr ⟨h1.le, by simpa [Nat.cast_add, Nat.cast_one] using h2⟩

private lemma eventually_floor_mul_eq_right (n : ℕ) (t : ℝ≥0) :
    ∀ᶠ s in 𝓝[>] t,
      ⌊((2 : ℝ≥0) ^ n) * s⌋₊ = ⌊((2 : ℝ≥0) ^ n) * t⌋₊ := by
  let a : ℝ≥0 := (2 : ℝ≥0) ^ n
  let k : ℕ := ⌊a * t⌋₊
  have ha : 0 < a := by positivity
  have htk : a * t < (k : ℝ≥0) + 1 := Nat.lt_floor_add_one (a * t)
  have hcont : Continuous fun s : ℝ≥0 => a * s := continuous_const.mul continuous_id
  have hmem : {s : ℝ≥0 | a * s < (k : ℝ≥0) + 1} ∈ 𝓝 t :=
    (isOpen_Iio.preimage hcont).mem_nhds htk
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s hs_lt hs_gt
  change ⌊a * s⌋₊ = k
  have hk_le : (k : ℝ≥0) ≤ a * t := Nat.floor_le (by positivity : 0 ≤ a * t)
  have h1 : (k : ℝ≥0) ≤ a * s :=
    hk_le.trans (le_of_lt (mul_lt_mul_of_pos_left hs_gt ha))
  exact (Nat.floor_eq_iff (by positivity : 0 ≤ a * s)).mpr ⟨h1, hs_lt⟩

private lemma exists_eventually_floor_mul_eq_left (n : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    ∃ m : ℕ, ∀ᶠ s in 𝓝[<] t, ⌊((2 : ℝ≥0) ^ n) * s⌋₊ = m := by
  let a : ℝ≥0 := (2 : ℝ≥0) ^ n
  have ha : 0 < a := by positivity
  have hpos : 0 < a * t := mul_pos ha ht
  let m : ℕ := ⌈a * t⌉₊ - 1
  have hceil_pos : 0 < ⌈a * t⌉₊ := by
    refine Nat.lt_ceil.mpr ?_
    simpa using hpos
  have hceil_eq : ⌈a * t⌉₊ = m + 1 := by
    dsimp only [m]
    exact (Nat.sub_add_cancel (Nat.succ_le_of_lt hceil_pos)).symm
  have hm_lt : (m : ℝ≥0) < a * t := by
    have h : m < ⌈a * t⌉₊ := by rw [hceil_eq]; exact Nat.lt_succ_self m
    exact Nat.lt_ceil.mp h
  have hm_le : a * t ≤ (m : ℝ≥0) + 1 := by
    have h : ⌈a * t⌉₊ ≤ m + 1 := le_of_eq hceil_eq
    have hle : a * t ≤ ((m + 1 : ℕ) : ℝ≥0) := Nat.ceil_le.mp h
    simpa [Nat.cast_add, Nat.cast_one] using hle
  let δ : ℝ≥0 := (m : ℝ≥0) / a
  have hδt : δ < t := by
    dsimp only [δ]
    rw [div_lt_iff₀ ha]
    calc (m : ℝ≥0) < a * t := hm_lt
      _ = t * a := mul_comm _ _
  have hIoi : Set.Ioi δ ∈ 𝓝 t := isOpen_Ioi.mem_nhds hδt
  refine ⟨m, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hIoi, self_mem_nhdsWithin] with s hs_gt hs_lt
  change ⌊a * s⌋₊ = m
  have h1 : (m : ℝ≥0) ≤ a * s := by
    have hδs : δ < s := hs_gt
    have hmt : a * δ < a * s := mul_lt_mul_of_pos_left hδs ha
    have hcalc : a * δ = (m : ℝ≥0) := by
      dsimp only [δ]
      rw [mul_div_cancel₀ _ (ne_of_gt ha)]
    rw [hcalc] at hmt
    exact hmt.le
  have h2 : a * s < (m : ℝ≥0) + 1 := by
    have hlt : a * s < a * t := mul_lt_mul_of_pos_left hs_lt ha
    exact hlt.trans_le hm_le
  exact (Nat.floor_eq_iff (by positivity : 0 ≤ a * s)).mpr ⟨h1, h2⟩

private lemma eventually_floor_mul_eq_of_mem_Ioo (n k : ℕ) {t : ℝ≥0}
    (ht : t ∈ Set.Ioo (gridPoint n k) (gridPoint n (k + 1))) :
    ∀ᶠ s in 𝓝[<] t, ⌊((2 : ℝ≥0) ^ n) * s⌋₊ = k := by
  let a : ℝ≥0 := (2 : ℝ≥0) ^ n
  have ha : 0 < a := by positivity
  have hIoi : Set.Ioi (gridPoint n k) ∈ 𝓝 t := isOpen_Ioi.mem_nhds ht.1
  filter_upwards [nhdsWithin_le_nhds hIoi, self_mem_nhdsWithin] with s hs_gt hs_lt
  have hmem : s ∈ Set.Ioo (gridPoint n k) (gridPoint n (k + 1)) := ⟨hs_gt, hs_lt.trans ht.2⟩
  exact floor_eq_of_mem_Ioo n k hmem

/-- Clipping a real number to `[0, 1]`. -/
private noncomputable def nodeClip (x : ℝ) : ℝ := max 0 (min 1 x)

private lemma continuous_nodeClip : Continuous nodeClip :=
  continuous_const.max (continuous_const.min continuous_id)

/-- For every measurable event, the conditional probability process has a càdlàg version which is
a bounded martingale with values in `[0, 1]`. -/
private lemma exists_bounded_cadlag_condExp_version [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {E : Set Ω} (hE : MeasurableSet E) :
    ∃ Z : ℝ≥0 → Ω → ℝ,
      Martingale Z 𝓕 P ∧ StronglyAdapted 𝓕 Z ∧
      (∀ ω, IsCadlag fun t => Z t ω) ∧
      (∀ ω t, 0 ≤ Z t ω ∧ Z t ω ≤ 1) ∧
      (∀ t, Z t =ᵐ[P] P[E.indicator (fun _ => (1 : ℝ)) | 𝓕 t]) := by
  let f : Ω → ℝ := E.indicator (fun _ => (1 : ℝ))
  have hfmeas : Measurable f := measurable_const.indicator hE
  have hfint : Integrable f P :=
    Integrable.of_bound hfmeas.aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        by_cases hω : ω ∈ E <;> simp [f, hω])
  have hXmart : Martingale (fun t => P[f | 𝓕 t]) 𝓕 P := martingale_condExp f 𝓕 P
  obtain ⟨Z, -, hZcad, hZver, -⟩ := Kallenberg.martingale_exists_isCadlag_version hXmart
  have hZcond : ∀ t, Z t =ᵐ[P] P[f | 𝓕 t] := fun t => (hZver t).symm
  have hZstrong : StronglyAdapted 𝓕 Z := by
    intro t
    refine stronglyMeasurable_of_ae_eq_of_isCompleteFor h𝓕 ?_ (hZcond t).symm
    exact stronglyMeasurable_condExp (μ := P) (m := 𝓕 t) (m₀ := m) (f := f)
  have hZmart : Martingale Z 𝓕 P := hXmart.congr hZstrong hZver
  have hZ_bounds : ∀ t, ∀ᵐ ω ∂P, 0 ≤ Z t ω ∧ Z t ω ≤ 1 := by
    intro t
    have hnonneg : 0 ≤ᵐ[P] P[f | 𝓕 t] := by
      refine condExp_nonneg ?_
      exact Eventually.of_forall fun ω => by
        by_cases hω : ω ∈ E <;> simp [f, hω]
    have hleone : P[f | 𝓕 t] ≤ᵐ[P] fun _ => (1 : ℝ) := by
      have hfle : f ≤ᵐ[P] fun _ => (1 : ℝ) := Eventually.of_forall fun ω => by
        by_cases hω : ω ∈ E <;> simp [f, hω]
      have hmono := condExp_mono (m := 𝓕 t) hfint (integrable_const (1 : ℝ)) hfle
      have hb_eq : P[(fun _ : Ω => (1 : ℝ)) | 𝓕 t] = (fun _ => (1 : ℝ)) :=
        condExp_const (𝓕.le t) (1 : ℝ)
      simpa [hb_eq] using hmono
    filter_upwards [hZcond t, hnonneg, hleone] with ω hZω h0 h1
    constructor
    · rw [hZω]; exact h0
    · rw [hZω]; exact h1
  let N : ℝ≥0 → Ω → ℝ := fun t ω => nodeClip (Z t ω)
  have hN_eq_Z : ∀ t, N t =ᵐ[P] Z t := by
    intro t
    filter_upwards [hZ_bounds t] with ω hω
    dsimp only [N, nodeClip]
    have hmin : min 1 (Z t ω) = Z t ω := min_eq_right hω.2
    have hmax : max 0 (Z t ω) = Z t ω := max_eq_right hω.1
    simp [hmin, hmax]
  have hNstrong : StronglyAdapted 𝓕 N := fun t =>
    continuous_nodeClip.comp_stronglyMeasurable (hZstrong t)
  have hNmart : Martingale N 𝓕 P := hZmart.congr hNstrong (fun t => (hN_eq_Z t).symm)
  have hNcad : ∀ ω, IsCadlag fun t => N t ω := fun ω =>
    (hZcad ω).continuous_comp continuous_nodeClip
  have hNbounds : ∀ ω t, 0 ≤ N t ω ∧ N t ω ≤ 1 := by
    intro ω t
    dsimp only [N, nodeClip]
    constructor
    · exact le_max_left _ _
    · exact max_le zero_le_one (min_le_left _ _)
  have hNver : ∀ t, N t =ᵐ[P] P[f | 𝓕 t] := fun t => (hN_eq_Z t).trans (hZcond t)
  exact ⟨N, hNmart, hNstrong, hNcad, hNbounds, hNver⟩

/-- The event `{τ < (k+1)/2^n}` used to build the dyadic approximation. -/
private def gridExpectationSet (τ : Ω → WithTop ℝ≥0) (n k : ℕ) : Set Ω :=
  {ω | τ ω < (gridPoint n (k + 1) : WithTop ℝ≥0)}

/-- Existence of bounded càdlàg martingale versions of the conditional expectations of the events
`{τ < (k+1)/2^n}`. -/
private lemma exists_gridVersions [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsTotallyInaccessibleTime 𝓕 P τ) :
    ∃ N : ℕ → ℕ → ℝ≥0 → Ω → ℝ,
      (∀ n k, Martingale (N n k) 𝓕 P) ∧
      (∀ n k, StronglyAdapted 𝓕 (N n k)) ∧
      (∀ n k ω, IsCadlag fun t => N n k t ω) ∧
      (∀ n k ω t, 0 ≤ N n k t ω ∧ N n k t ω ≤ 1) ∧
      (∀ n k t, N n k t =ᵐ[P]
        P[(gridExpectationSet τ n k).indicator (fun _ => (1 : ℝ)) | 𝓕 t]) := by
  let Pvec : ∀ n k, ∃ Z : ℝ≥0 → Ω → ℝ,
      Martingale Z 𝓕 P ∧ StronglyAdapted 𝓕 Z ∧
      (∀ ω, IsCadlag fun t => Z t ω) ∧
      (∀ ω t, 0 ≤ Z t ω ∧ Z t ω ≤ 1) ∧
      (∀ t, Z t =ᵐ[P] P[(gridExpectationSet τ n k).indicator (fun _ => (1 : ℝ)) | 𝓕 t]) := by
    intro n k
    exact exists_bounded_cadlag_condExp_version h𝓕
      ((𝓕.le (gridPoint n (k + 1))) _ (hτ.isStoppingTime.measurableSet_lt (gridPoint n (k + 1))))
  let N : ℕ → ℕ → ℝ≥0 → Ω → ℝ := fun n k => Classical.choose (Pvec n k)
  have hspec : ∀ n k, Martingale (N n k) 𝓕 P ∧ StronglyAdapted 𝓕 (N n k) ∧
      (∀ ω, IsCadlag fun t => N n k t ω) ∧
      (∀ ω t, 0 ≤ N n k t ω ∧ N n k t ω ≤ 1) ∧
      (∀ t, N n k t =ᵐ[P]
        P[(gridExpectationSet τ n k).indicator (fun _ => (1 : ℝ)) | 𝓕 t]) :=
    fun n k => Classical.choose_spec (Pvec n k)
  exact ⟨N, fun n k => (hspec n k).1, fun n k => (hspec n k).2.1,
    fun n k => (hspec n k).2.2.1, fun n k => (hspec n k).2.2.2.1,
    fun n k => (hspec n k).2.2.2.2⟩

/-- The glued dyadic approximation process `X^n_t = N^{⌊2^n t⌋}_t`. -/
private noncomputable def gridProcess (N : ℕ → ℕ → ℝ≥0 → Ω → ℝ) (n : ℕ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => N n ⌊((2 : ℝ≥0) ^ n) * t⌋₊ t ω

private lemma gridProcess_condExp {τ : Ω → WithTop ℝ≥0} {N : ℕ → ℕ → ℝ≥0 → Ω → ℝ}
    (hNver : ∀ n k t, N n k t =ᵐ[P]
      P[(gridExpectationSet τ n k).indicator (fun _ => (1 : ℝ)) | 𝓕 t])
    (n : ℕ) (t : ℝ≥0) :
    gridProcess N n t =ᵐ[P]
      P[{ω | dyadicFloor n τ ω ≤ (t : WithTop ℝ≥0)}.indicator (fun _ => (1 : ℝ)) | 𝓕 t] := by
  have hset : {ω | dyadicFloor n τ ω ≤ (t : WithTop ℝ≥0)} =
      gridExpectationSet τ n ⌊((2 : ℝ≥0) ^ n) * t⌋₊ := by
    ext ω
    exact dyadicFloor_le_iff (τ := τ) n t ω
  rw [hset]
  change N n ⌊((2 : ℝ≥0) ^ n) * t⌋₊ t =ᵐ[P]
    P[(gridExpectationSet τ n ⌊((2 : ℝ≥0) ^ n) * t⌋₊).indicator (fun _ => (1 : ℝ)) | 𝓕 t]
  exact hNver _ _ t

private lemma gridProcess_stronglyAdapted {N : ℕ → ℕ → ℝ≥0 → Ω → ℝ}
    (hNstrong : ∀ n k, StronglyAdapted 𝓕 (N n k)) (n : ℕ) :
    StronglyAdapted 𝓕 (gridProcess N n) := by
  intro t
  change StronglyMeasurable[𝓕 t] (N n ⌊((2 : ℝ≥0) ^ n) * t⌋₊ t)
  exact hNstrong n ⌊((2 : ℝ≥0) ^ n) * t⌋₊ t

private lemma gridProcess_isCadlag {N : ℕ → ℕ → ℝ≥0 → Ω → ℝ}
    (hNcad : ∀ n k ω, IsCadlag fun t => N n k t ω) (n : ℕ) (ω : Ω) :
    IsCadlag fun t => gridProcess N n t ω := by
  constructor
  · intro t
    let k : ℕ := ⌊((2 : ℝ≥0) ^ n) * t⌋₊
    have hev : ∀ᶠ s in 𝓝[>] t, ⌊((2 : ℝ≥0) ^ n) * s⌋₊ = k :=
      eventually_floor_mul_eq_right n t
    have heq : (fun s => gridProcess N n s ω) =ᶠ[𝓝[>] t]
        (fun s => N n k s ω) := by
      filter_upwards [hev] with s hs
      dsimp only [gridProcess]
      rw [hs]
    have hbase : Tendsto (fun s => N n k s ω) (𝓝[>] t) (𝓝 (N n k t ω)) :=
      (hNcad n k ω).isRightContinuous t
    have hres : Tendsto (fun s => gridProcess N n s ω) (𝓝[>] t) (𝓝 (N n k t ω)) :=
      Filter.Tendsto.congr' heq.symm hbase
    simpa [ContinuousWithinAt, gridProcess, k] using hres
  · intro t
    by_cases ht : t = 0
    · subst ht
      refine ⟨0, ?_⟩
      have hbot : (𝓝[<] (0 : ℝ≥0)) = ⊥ :=
        nhdsLT_eq_bot_iff.mpr (Or.inl (show IsBot (0 : ℝ≥0) from fun _ => zero_le))
      rw [hbot]
      exact tendsto_bot
    · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
      obtain ⟨m, hm⟩ := exists_eventually_floor_mul_eq_left n htpos
      refine ⟨Function.leftLim (fun s => N n m s ω) t, ?_⟩
      have heq : (fun s => gridProcess N n s ω) =ᶠ[𝓝[<] t]
          (fun s => N n m s ω) := by
        filter_upwards [hm] with s hs
        dsimp only [gridProcess]
        rw [hs]
      have hbase : Tendsto (fun s => N n m s ω) (𝓝[<] t)
          (𝓝 (Function.leftLim (fun s => N n m s ω) t)) :=
        (hNcad n m ω).tendsto_nhdsLT_leftLim t
      exact Filter.Tendsto.congr' heq.symm hbase

private lemma pathJump_gridProcess_eq {N : ℕ → ℕ → ℝ≥0 → Ω → ℝ}
    (hNcad : ∀ n k ω, IsCadlag fun t => N n k t ω) (n k : ℕ) {t : ℝ≥0}
    (ht : t ∈ Set.Ioo (gridPoint n k) (gridPoint n (k + 1))) (ω : Ω) :
    pathJump (fun s => gridProcess N n s ω) t =
      pathJump (fun s => N n k s ω) t := by
  have htpos : 0 < t := lt_of_le_of_lt zero_le ht.1
  have heq : (fun s => gridProcess N n s ω) =ᶠ[𝓝[<] t]
      (fun s => N n k s ω) := by
    filter_upwards [eventually_floor_mul_eq_of_mem_Ioo n k ht] with s hs
    dsimp only [gridProcess]
    rw [hs]
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
  have hleft : Function.leftLim (fun s => gridProcess N n s ω) t =
      Function.leftLim (fun s => N n k s ω) t := by
    have hbase := (hNcad n k ω).tendsto_nhdsLT_leftLim t
    have hlim : Tendsto (fun s => gridProcess N n s ω) (𝓝[<] t)
        (𝓝 (Function.leftLim (fun s => N n k s ω) t)) :=
      Filter.Tendsto.congr' heq.symm hbase
    exact leftLim_eq_of_tendsto (h := hne) hlim
  have hfloor : ⌊((2 : ℝ≥0) ^ n) * t⌋₊ = k := floor_eq_of_mem_Ioo n k ht
  rw [pathJump, pathJump, hleft]
  dsimp only [gridProcess]
  rw [hfloor]

end Grid

section StepTwoHelpers

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

private lemma gridPoint_mono (n : ℕ) : Monotone (gridPoint n) :=
  monotone_nat_of_le_succ fun k => (gridPoint_lt_succ n k).le

private lemma floor_mul_gridPoint (n j : ℕ) :
    ⌊((2 : ℝ≥0) ^ n) * gridPoint n j⌋₊ = j := by
  let a : ℝ≥0 := (2 : ℝ≥0) ^ n
  have ha : 0 < a := by positivity
  have hmul : a * gridPoint n j = (j : ℝ≥0) := by
    dsimp only [a, gridPoint]
    field_simp [ne_of_gt ha]
  rw [hmul]
  exact Nat.floor_natCast j

private lemma tsum_Ioo_pathJump_eq {N : ℕ → ℕ → ℝ≥0 → Ω → ℝ}
    (hNcad : ∀ n k ω, IsCadlag fun t => N n k t ω) (n : ℕ) (ω : Ω) (t : ℝ≥0) :
    (∑' k, (if t ∈ Set.Ioo (gridPoint n k) (gridPoint n (k + 1)) then
      pathJump (fun s => N n k s ω) t else 0)) =
    if t ∉ gridSet n then pathJump (fun s => gridProcess N n s ω) t else 0 := by
  by_cases ht : t ∈ gridSet n
  · rw [ite_eq_right (by intro h; exact h ht)]
    have hzero : ∀ k, (if t ∈ Set.Ioo (gridPoint n k) (gridPoint n (k + 1)) then
        pathJump (fun s => N n k s ω) t else 0) = 0 := by
      intro k
      rcases ht with ⟨j, rfl⟩
      have hnot : ¬ gridPoint n j ∈ Set.Ioo (gridPoint n k) (gridPoint n (k + 1)) := by
        intro hmem
        have hfloor := floor_eq_of_mem_Ioo n k hmem
        have hj := floor_mul_gridPoint n j
        have hjk : j = k := by
          rw [hfloor] at hj
          exact hj.symm
        rw [hjk] at hmem
        exact lt_irrefl _ hmem.1
      rw [ite_eq_right hnot]
    have hfun : (fun k => (if t ∈ Set.Ioo (gridPoint n k) (gridPoint n (k + 1)) then
        pathJump (fun s => N n k s ω) t else 0)) = fun _ => 0 := funext hzero
    rw [hfun]
    simp
  · rw [ite_eq_left ht]
    let k0 : ℕ := ⌊((2 : ℝ≥0) ^ n) * t⌋₊
    have hmem : t ∈ Set.Ioo (gridPoint n k0) (gridPoint n (k0 + 1)) := by
      have hle : gridPoint n k0 ≤ t := (gridPoint_floor_le n t).1
      have hlt : t < gridPoint n (k0 + 1) := (gridPoint_floor_le n t).2
      have hne : gridPoint n k0 ≠ t := by
        intro heq
        exact ht ⟨k0, heq⟩
      exact ⟨lt_of_le_of_ne hle hne, hlt⟩
    have hsingle : ∀ k, k ≠ k0 →
        (if t ∈ Set.Ioo (gridPoint n k) (gridPoint n (k + 1)) then
          pathJump (fun s => N n k s ω) t else 0) = 0 := by
      intro k hk
      have hnot : ¬ t ∈ Set.Ioo (gridPoint n k) (gridPoint n (k + 1)) := by
        intro hmemk
        have hfloor := floor_eq_of_mem_Ioo n k hmemk
        have hfloor0 : ⌊((2 : ℝ≥0) ^ n) * t⌋₊ = k0 := rfl
        rw [hfloor0] at hfloor
        exact hk hfloor.symm
      rw [ite_eq_right hnot]
    rw [tsum_eq_single k0]
    · rw [ite_eq_left hmem, pathJump_gridProcess_eq hNcad n k0 hmem ω]
    · intro k hk
      exact hsingle k hk

/-- Bound of the `L¹` norm of the jump integrand on an open dyadic interval. -/
private lemma lintegral_ofReal_norm_Ioo_pathJump_le {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) {N : ℝ≥0 → Ω → ℝ}
    (hNcad : ∀ ω, IsCadlag fun t => N t ω) (hNb : ∀ ω t, |N t ω| ≤ 1)
    {u v : ℝ≥0} (ω : Ω) :
    ∫⁻ t, ENNReal.ofReal ‖(if t ∈ Set.Ioo u v then
        pathJump (fun s => N s ω) t else 0)‖
      ∂pathMeasure (fun t => A t ω) ≤ ENNReal.ofReal (2 * (A v ω - A u ω)) := by
  let V : ℝ≥0 → ℝ := fun t => if t ∈ Set.Ioo u v then pathJump (fun s => N s ω) t else 0
  let μ := pathMeasure (fun t => A t ω)
  have hspec := pathMeasure_spec (hA.mono ω) (hA.isRightContinuous ω)
  have hmass : μ (Set.Ioo u v) ≤ ENNReal.ofReal (A v ω - A u ω) := by
    calc μ (Set.Ioo u v) ≤ μ (Set.Ioc u v) :=
          measure_mono (fun t ht => ⟨ht.1, ht.2.le⟩)
      _ = ENNReal.ofReal (A v ω - A u ω) := hspec.1 u v
  have hVb : ∀ t, ENNReal.ofReal ‖V t‖ ≤
      (Set.Ioo u v).indicator (fun _ => ENNReal.ofReal 2) t := by
    intro t
    by_cases ht : t ∈ Set.Ioo u v
    · have h2 := abs_pathJump_le_of_bound (hNcad ω) (hNb ω) t
      have h2' : ‖V t‖ ≤ 2 := by
        dsimp only [V]
        rw [ite_eq_left ht, Real.norm_eq_abs]
        simpa using h2
      rw [Set.indicator_of_mem ht (fun _ => ENNReal.ofReal 2)]
      exact ENNReal.ofReal_le_ofReal h2'
    · have h0 : V t = 0 := by
        dsimp only [V]
        rw [ite_eq_right ht]
      rw [Set.indicator_of_notMem ht (fun _ => ENNReal.ofReal 2), h0]
      simp
  calc
    ∫⁻ t, ENNReal.ofReal ‖V t‖ ∂μ ≤
        ∫⁻ t, (Set.Ioo u v).indicator (fun _ => ENNReal.ofReal 2) t ∂μ :=
      lintegral_mono hVb
    _ = ENNReal.ofReal 2 * μ (Set.Ioo u v) := by
      rw [lintegral_indicator_const measurableSet_Ioo]
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (A v ω - A u ω) := by gcongr
    _ = ENNReal.ofReal (2 * (A v ω - A u ω)) := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]

/-- Bound of the Stieltjes integral of the jumps of a martingale with values in `[0, 1]` on an
open interval. -/
private lemma abs_stieltjesIntegral_Ioo_le {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) {N : ℝ≥0 → Ω → ℝ}
    (hNcad : ∀ ω, IsCadlag fun t => N t ω) (hNb : ∀ ω t, |N t ω| ≤ 1)
    {u v : ℝ≥0} (huv : u ≤ v) (ω : Ω) :
    |stieltjesIntegral (fun t ω => if t ∈ Set.Ioo u v then
        pathJump (fun s => N s ω) t else 0) A ω|
      ≤ 2 * (A v ω - A u ω) := by
  let μ := pathMeasure (fun t => A t ω)
  let Vsec : ℝ≥0 → ℝ := fun t => if t ∈ Set.Ioo u v then pathJump (fun s => N s ω) t else 0
  have hEq : stieltjesIntegral (fun t ω' => if t ∈ Set.Ioo u v then
      pathJump (fun s => N s ω') t else 0) A ω = ∫ t, Vsec t ∂μ := by
    simp [stieltjesIntegral, μ, Vsec]
  have hle := norm_integral_le_lintegral_norm (μ := μ) Vsec
  have hbound : ∫⁻ t, ENNReal.ofReal ‖Vsec t‖ ∂μ ≤
      ENNReal.ofReal (2 * (A v ω - A u ω)) := by
    simpa only [Vsec, μ] using lintegral_ofReal_norm_Ioo_pathJump_le hA hNcad hNb ω
  have hfin : ENNReal.ofReal (2 * (A v ω - A u ω)) ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : (∫⁻ t, ENNReal.ofReal ‖Vsec t‖ ∂μ).toReal ≤ 2 * (A v ω - A u ω) := by
    calc (∫⁻ t, ENNReal.ofReal ‖Vsec t‖ ∂μ).toReal
        ≤ (ENNReal.ofReal (2 * (A v ω - A u ω))).toReal :=
          ENNReal.toReal_mono hfin hbound
      _ = 2 * (A v ω - A u ω) := by
          have hnonneg : 0 ≤ A v ω - A u ω := sub_nonneg.mpr (hA.mono ω huv)
          exact ENNReal.toReal_ofReal (by positivity)
  calc
    |stieltjesIntegral (fun t ω => if t ∈ Set.Ioo u v then
        pathJump (fun s => N s ω) t else 0) A ω|
        = ‖∫ t, Vsec t ∂μ‖ := by rw [hEq, Real.norm_eq_abs]
    _ ≤ (∫⁻ t, ENNReal.ofReal ‖Vsec t‖ ∂μ).toReal := hle
    _ ≤ 2 * (A v ω - A u ω) := htoReal

/-- Any value of an increasing process with finite terminal value is bounded by the terminal value
in real numbers. -/
private lemma A_le_terminalValue_toReal {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A)
    {ω : Ω} (hfin : terminalValue A ω ≠ ⊤) (t : ℝ≥0) :
    A t ω ≤ (terminalValue A ω).toReal := by
  have hnonneg : 0 ≤ A t ω := by
    have h0 : A 0 ω = 0 := hA.zero ω
    have := hA.mono ω (zero_le : (0 : ℝ≥0) ≤ t)
    linarith
  have hle : ENNReal.ofReal (A t ω) ≤ terminalValue A ω :=
    le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A s ω)) t
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle

end StepTwoHelpers

section StepTwoMain

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-- Telescoping bound for the sums of dyadic increments of an increasing process. -/
private lemma tsum_ofReal_A_diff_le {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A)
    (n : ℕ) (ω : Ω) :
    ∑' k : ℕ, ENNReal.ofReal (2 * (A (gridPoint n (k + 1)) ω - A (gridPoint n k) ω))
      ≤ 2 * terminalValue A ω := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  have htele : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, ENNReal.ofReal
        (2 * (A (gridPoint n (k + 1)) ω - A (gridPoint n k) ω)) =
      ENNReal.ofReal (2 * (A (gridPoint n N) ω - A (gridPoint n 0) ω)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : 0 ≤ 2 * (A (gridPoint n N) ω - A (gridPoint n 0) ω) := by
          have hmono := hA.mono ω (gridPoint_mono n (Nat.zero_le N))
          have h0 : A (gridPoint n 0) ω = 0 := by
            rw [gridPoint_zero]
            exact hA.zero ω
          nlinarith
        have h2 : 0 ≤ 2 * (A (gridPoint n (N + 1)) ω - A (gridPoint n N) ω) := by
          have hmono := hA.mono ω (gridPoint_lt_succ n N).le
          nlinarith
        rw [← ENNReal.ofReal_add h1 h2]
        congr 1
        ring
  rw [htele N, gridPoint_zero, hA.zero ω, sub_zero]
  have hle : ENNReal.ofReal (A (gridPoint n N) ω) ≤ terminalValue A ω :=
    le_iSup (fun t : ℝ≥0 => ENNReal.ofReal (A t ω)) (gridPoint n N)
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hof2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  rw [hof2]
  gcongr

/-- Step 2: the expected jump integral of the dyadic approximation process, restricted to
non-dyadic times, vanishes. -/
private lemma integral_gridProcess_Ioo_eq_zero [𝓕.IsRightContinuous]
    {A : ℝ≥0 → Ω → ℝ} (hA : IsNatural 𝓕 P A) {N : ℕ → ℕ → ℝ≥0 → Ω → ℝ} (n : ℕ)
    (hNmart : ∀ n k, Martingale (N n k) 𝓕 P)
    (hNstrong : ∀ n k, StronglyAdapted 𝓕 (N n k))
    (hNcad : ∀ n k ω, IsCadlag fun t => N n k t ω)
    (hNbounds : ∀ n k ω t, 0 ≤ N n k t ω ∧ N n k t ω ≤ 1) :
    ∫ ω, stieltjesIntegral (fun t ω =>
      if t ∉ gridSet n then pathJump (fun s => gridProcess N n s ω) t else 0) A ω ∂P = 0 := by
  let Vk : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω =>
    if t ∈ Set.Ioo (gridPoint n k) (gridPoint n (k + 1)) then
      pathJump (fun s => N n k s ω) t else 0
  let V : ℝ≥0 → Ω → ℝ := fun t ω =>
    if t ∉ gridSet n then pathJump (fun s => gridProcess N n s ω) t else 0
  let Hk : ℕ → Ω → ℝ := fun k ω => stieltjesIntegral (Vk k) A ω
  let H : Ω → ℝ := fun ω => stieltjesIntegral V A ω
  have hAinc : IsIncreasingProcess 𝓕 A := hA.isIncreasingProcess
  have hAmeas (t : ℝ≥0) : Measurable (A t) := (hAinc.adapted t).mono (𝓕.le t) le_rfl
  have hNk (k : ℕ) (ω : Ω) (t : ℝ≥0) : |N n k t ω| ≤ 1 := by
    have h0 := (hNbounds n k ω t).1
    have h1 := (hNbounds n k ω t).2
    rw [abs_of_nonneg h0]
    exact h1
  have hXb (ω : Ω) (t : ℝ≥0) : |gridProcess N n t ω| ≤ 1 := by
    dsimp only [gridProcess]
    exact hNk ⌊((2 : ℝ≥0) ^ n) * t⌋₊ ω t
  have hHk_zero : ∀ k, ∫ ω, Hk k ω ∂P = 0 := by
    intro k
    have h := integral_Ioo_pathJump_eq_zero hA (hNmart n k) (hNstrong n k) (hNcad n k) (C := 1)
      (by norm_num) (hNk k) (gridPoint_lt_succ n k)
    simpa [Hk, Vk] using h
  have hVk_meas : ∀ k, Measurable (Function.uncurry (Vk k)) := by
    intro k
    change Measurable (Function.uncurry fun t ω =>
      if t ∈ Set.Ioo (gridPoint n k) (gridPoint n (k + 1)) then
        pathJump (fun s => N n k s ω) t else 0)
    have hNjoint : Measurable (Function.uncurry (N n k)) :=
      measurable_uncurry_of_rightContinuous (hNstrong n k)
        (fun ω => (hNcad n k ω).isRightContinuous)
    exact measurable_uncurry_indicator_pathJump hNjoint (hNcad n k) measurableSet_Ioo
  have hV_meas : Measurable (Function.uncurry V) := by
    change Measurable (Function.uncurry fun t ω =>
      if t ∈ (gridSet n)ᶜ then pathJump (fun s => gridProcess N n s ω) t else 0)
    have hXjoint : Measurable (Function.uncurry (gridProcess N n)) :=
      measurable_uncurry_of_rightContinuous (gridProcess_stronglyAdapted hNstrong n)
        (fun ω => (gridProcess_isCadlag hNcad n ω).isRightContinuous)
    exact measurable_uncurry_indicator_pathJump hXjoint (gridProcess_isCadlag hNcad n)
      (gridSet_countable n).measurableSet.compl
  have hVk_b : ∀ k t ω, |Vk k t ω| ≤ 2 := by
    intro k t ω
    dsimp only [Vk]
    by_cases ht : t ∈ Set.Ioo (gridPoint n k) (gridPoint n (k + 1))
    · rw [ite_eq_left ht]
      have := abs_pathJump_le_of_bound (hNcad n k ω) (hNk k ω) t
      simpa using this
    · rw [ite_eq_right ht]
      norm_num
  have hV_b : ∀ t ω, |V t ω| ≤ 2 := by
    intro t ω
    dsimp only [V]
    by_cases ht : t ∉ gridSet n
    · rw [ite_eq_left ht]
      have := abs_pathJump_le_of_bound (gridProcess_isCadlag hNcad n ω) (hXb ω) t
      simpa using this
    · rw [ite_eq_right ht]
      norm_num
  have hHk_int : ∀ k, Integrable (Hk k) P := fun k =>
    integrable_stieltjesIntegral hAinc hA.hasIntegrableLimit (hVk_meas k) (C := 2)
      (by norm_num) (hVk_b k)
  have hH_int : Integrable H P :=
    integrable_stieltjesIntegral hAinc hA.hasIntegrableLimit hV_meas (C := 2)
      (by norm_num) hV_b
  have hinner : ∀ᵐ ω ∂P, H ω = ∑' k, Hk k ω := by
    have hterm : Measurable (terminalValue A) := measurable_terminalValue hAinc
    filter_upwards [ae_lt_top hterm hA.hasIntegrableLimit.ne] with ω hω
    let μ := pathMeasure (fun t => A t ω)
    have : IsFiniteMeasure μ := by
      refine ⟨?huni⟩
      rw [show μ Set.univ = terminalValue A ω from pathMeasure_univ_eq_terminalValue hAinc ω]
      exact hω
    let f : ℕ → ℝ≥0 → ℝ := fun k t => Vk k t ω
    let g : ℝ≥0 → ℝ := fun t => V t ω
    have hf_meas : ∀ k, AEStronglyMeasurable (f k) μ := fun k =>
      ((hVk_meas k).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    have hsum_norm : ∑' k, ∫⁻ t, ‖f k t‖ₑ ∂μ ≠ ∞ := by
      refine (show ∑' k, ∫⁻ t, ‖f k t‖ₑ ∂μ < ∞ from ?_).ne
      have hbd (k : ℕ) : ∫⁻ t, ‖f k t‖ₑ ∂μ ≤
          ENNReal.ofReal (2 * (A (gridPoint n (k + 1)) ω - A (gridPoint n k) ω)) := by
        have h := lintegral_ofReal_norm_Ioo_pathJump_le hAinc (hNcad n k) (hNk k) (u := gridPoint n k) (v := gridPoint n (k + 1)) ω
        have hfun : (fun t => ‖f k t‖ₑ) = fun t => ENNReal.ofReal
            ‖(if t ∈ Set.Ioo (gridPoint n k) (gridPoint n (k + 1)) then
              pathJump (fun s => N n k s ω) t else 0)‖ := by
          funext t
          simp [f, Vk, Real.enorm_eq_ofReal_abs]
        rw [hfun]
        simpa [μ] using h
      calc ∑' k, ∫⁻ t, ‖f k t‖ₑ ∂μ
          ≤ ∑' k, ENNReal.ofReal (2 * (A (gridPoint n (k + 1)) ω - A (gridPoint n k) ω)) :=
            ENNReal.tsum_le_tsum hbd
        _ ≤ 2 * terminalValue A ω := tsum_ofReal_A_diff_le hAinc n ω
        _ < ∞ := ENNReal.mul_lt_top (by simp) hω
    have hinner_eq := integral_tsum (μ := μ) (f := f) hf_meas hsum_norm
    have h1 : ∫ a, g a ∂μ = ∫ a, ∑' k, f k a ∂μ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun a => ?_
      have hpt : (∑' k, f k a) = g a := by
        simpa [f, g, Vk, V] using tsum_Ioo_pathJump_eq hNcad n ω a
      exact hpt.symm
    have hg_eq : ∫ a, g a ∂μ = ∑' k, ∫ a, f k a ∂μ := by
      calc ∫ a, g a ∂μ = ∫ a, ∑' k, f k a ∂μ := h1
        _ = ∑' k, ∫ a, f k a ∂μ := hinner_eq
    simpa [H, Hk, stieltjesIntegral, μ, f, g] using hg_eq
  have hsum_norm_outer : ∑' k, ∫⁻ ω, ‖Hk k ω‖ₑ ∂P ≠ ∞ := by
    refine (show ∑' k, ∫⁻ ω, ‖Hk k ω‖ₑ ∂P < ∞ from ?_).ne
    have hbd_outer (k : ℕ) : ∫⁻ ω, ‖Hk k ω‖ₑ ∂P ≤
        ∫⁻ ω, ENNReal.ofReal (2 * (A (gridPoint n (k + 1)) ω - A (gridPoint n k) ω)) ∂P := by
      refine lintegral_mono fun ω => ?_
      rw [Real.enorm_eq_ofReal_abs]
      have hle : |Hk k ω| ≤ 2 * (A (gridPoint n (k + 1)) ω - A (gridPoint n k) ω) := by
        dsimp only [Hk]
        have h := abs_stieltjesIntegral_Ioo_le hAinc (hNcad n k) (hNk k) (gridPoint_lt_succ n k).le ω
        simpa [Vk] using h
      exact ENNReal.ofReal_le_ofReal hle
    have hmeas_term (k : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal
        (2 * (A (gridPoint n (k + 1)) ω - A (gridPoint n k) ω))) P :=
      (ENNReal.measurable_ofReal.comp
        (((hAmeas _).sub (hAmeas _)).const_mul 2)).aemeasurable
    calc ∑' k, ∫⁻ ω, ‖Hk k ω‖ₑ ∂P
        ≤ ∑' k, ∫⁻ ω, ENNReal.ofReal
            (2 * (A (gridPoint n (k + 1)) ω - A (gridPoint n k) ω)) ∂P :=
          ENNReal.tsum_le_tsum hbd_outer
      _ = ∫⁻ ω, ∑' k, ENNReal.ofReal
            (2 * (A (gridPoint n (k + 1)) ω - A (gridPoint n k) ω)) ∂P :=
          (lintegral_tsum hmeas_term).symm
      _ ≤ ∫⁻ ω, 2 * terminalValue A ω ∂P :=
          lintegral_mono fun ω => tsum_ofReal_A_diff_le hAinc n ω
      _ = 2 * ∫⁻ ω, terminalValue A ω ∂P := by
          rw [lintegral_const_mul _ (measurable_terminalValue hAinc)]
      _ < ∞ := ENNReal.mul_lt_top (by simp) hA.hasIntegrableLimit
  have houter := integral_tsum (μ := P) (f := Hk)
    (fun k => (hHk_int k).1) hsum_norm_outer
  calc ∫ ω, H ω ∂P
      = ∫ ω, (∑' k, Hk k ω) ∂P := integral_congr_ae hinner
    _ = ∑' k, ∫ ω, Hk k ω ∂P := houter
    _ = 0 := by simp [hHk_zero]

end StepTwoMain

section StepThreeHelpers

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

private lemma gridProcess_bounds {N : ℕ → ℕ → ℝ≥0 → Ω → ℝ}
    (hNbounds : ∀ n k ω t, 0 ≤ N n k t ω ∧ N n k t ω ≤ 1) (n : ℕ) (ω : Ω) (t : ℝ≥0) :
    0 ≤ gridProcess N n t ω ∧ gridProcess N n t ω ≤ 1 := by
  dsimp only [gridProcess]
  exact hNbounds n ⌊((2 : ℝ≥0) ^ n) * t⌋₊ ω t

private lemma tendsto_indicator_le_left {τ : Ω → WithTop ℝ≥0} {t : ℝ≥0} (ω : Ω) :
    Tendsto (fun s : ℝ≥0 => if τ ω ≤ (s : WithTop ℝ≥0) then (1 : ℝ) else 0) (𝓝[<] t)
      (𝓝 (if τ ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0)) := by
  rcases lt_trichotomy (τ ω) (t : WithTop ℝ≥0) with hlt | heq | hgt
  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hlt.trans_le le_top))
    have hrt : r < t := WithTop.coe_lt_coe.mp (by simpa [hr] using hlt)
    have hIoi : Set.Ioi r ∈ 𝓝 t := isOpen_Ioi.mem_nhds hrt
    have hev : (fun _ : ℝ≥0 => (1 : ℝ)) =ᶠ[𝓝[<] t]
        (fun s : ℝ≥0 => if τ ω ≤ (s : WithTop ℝ≥0) then (1 : ℝ) else 0) := by
      filter_upwards [nhdsWithin_le_nhds hIoi] with s hs
      have hτs : τ ω ≤ (s : WithTop ℝ≥0) := by rw [← hr]; exact WithTop.coe_le_coe.mpr hs.le
      rw [ite_eq_left hτs]
    have hlim : Tendsto (fun _ : ℝ≥0 => (1 : ℝ)) (𝓝[<] t) (𝓝 1) := tendsto_const_nhds
    have hlim' := Filter.Tendsto.congr' hev hlim
    rw [ite_eq_left hlt]
    exact hlim'
  · have hev : (fun _ : ℝ≥0 => (0 : ℝ)) =ᶠ[𝓝[<] t]
        (fun s : ℝ≥0 => if τ ω ≤ (s : WithTop ℝ≥0) then (1 : ℝ) else 0) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hns : ¬ τ ω ≤ (s : WithTop ℝ≥0) := by
        rw [heq]; exact not_le.mpr (WithTop.coe_lt_coe.mpr hs)
      rw [ite_eq_right hns]
    have hlim := Filter.Tendsto.congr' hev (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[<] t))
    rw [ite_eq_right (by rw [heq]; exact lt_irrefl _)]
    exact hlim
  · have hev : (fun _ : ℝ≥0 => (0 : ℝ)) =ᶠ[𝓝[<] t]
        (fun s : ℝ≥0 => if τ ω ≤ (s : WithTop ℝ≥0) then (1 : ℝ) else 0) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hst : (s : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := WithTop.coe_lt_coe.mpr hs
      have hns : ¬ τ ω ≤ (s : WithTop ℝ≥0) := not_le.mpr (hst.trans hgt)
      rw [ite_eq_right hns]
    have hlim := Filter.Tendsto.congr' hev (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[<] t))
    rw [ite_eq_right (not_lt.mpr hgt.le)]
    exact hlim

private lemma leftLim_indicator_le_time {τ : Ω → WithTop ℝ≥0} {t : ℝ≥0} (ht : 0 < t) (ω : Ω) :
    Function.leftLim (fun s : ℝ≥0 => if τ ω ≤ (s : WithTop ℝ≥0) then (1 : ℝ) else 0) t =
      if τ ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0 := by
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  exact leftLim_eq_of_tendsto (h := hne) (tendsto_indicator_le_left ω)

private lemma pathJump_indicator_le_time {τ : Ω → WithTop ℝ≥0} {t : ℝ≥0} (ht : 0 < t) (ω : Ω) :
    pathJump (fun s : ℝ≥0 => if τ ω ≤ (s : WithTop ℝ≥0) then (1 : ℝ) else 0) t =
      if τ ω = (t : WithTop ℝ≥0) then (1 : ℝ) else 0 := by
  rw [pathJump, leftLim_indicator_le_time ht ω]
  rcases lt_trichotomy (τ ω) (t : WithTop ℝ≥0) with hlt | heq | hgt
  · rw [ite_eq_left hlt.le, ite_eq_left hlt, ite_eq_right hlt.ne, sub_self]
  · rw [heq, ite_eq_left le_rfl, ite_eq_right (lt_irrefl _), ite_eq_left rfl, sub_zero]
  · rw [ite_eq_right (not_le.mpr hgt), ite_eq_right (not_lt.mpr hgt.le),
      ite_eq_right hgt.ne', sub_self]

private lemma abs_sub_le_of_tendsto_left {f g : ℝ≥0 → ℝ} {t : ℝ≥0} {lf lg S : ℝ}
    (hne : (𝓝[<] t).NeBot) (hf : Tendsto f (𝓝[<] t) (𝓝 lf))
    (hg : Tendsto g (𝓝[<] t) (𝓝 lg)) (hfg : ∀ s, |f s - g s| ≤ S) :
    |lf - lg| ≤ S := by
  have hlim : Tendsto (fun s => |f s - g s|) (𝓝[<] t) (𝓝 |lf - lg|) := (hf.sub hg).abs
  exact le_of_tendsto (hx := hne) hlim (Eventually.of_forall hfg)

private lemma abs_pathJump_sub_le_two_sup {f g : ℝ≥0 → ℝ} (hf : IsCadlag f) {t : ℝ≥0} {S : ℝ}
    (hS : 0 ≤ S) (hfg : ∀ s, |f s - g s| ≤ S)
    (hgl : ∀ t, 0 < t → Tendsto g (𝓝[<] t) (𝓝 (Function.leftLim g t))) :
    |pathJump f t - pathJump g t| ≤ 2 * S := by
  by_cases ht : t = 0
  · subst t
    rw [pathJump_zero, pathJump_zero, sub_self, abs_zero]
    linarith
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
    have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
    have h1 : |f t - g t| ≤ S := hfg t
    have h2 : |Function.leftLim f t - Function.leftLim g t| ≤ S := by
      exact abs_sub_le_of_tendsto_left hne (hf.tendsto_nhdsLT_leftLim t) (hgl t htpos) hfg
    have hdiff : pathJump f t - pathJump g t =
        (f t - g t) - (Function.leftLim f t - Function.leftLim g t) := by
      rw [pathJump, pathJump]; ring
    calc |pathJump f t - pathJump g t|
        = |(f t - g t) - (Function.leftLim f t - Function.leftLim g t)| := by rw [hdiff]
      _ ≤ |f t - g t| + |Function.leftLim f t - Function.leftLim g t| := abs_sub _ _
      _ ≤ 2 * S := by linarith

private lemma integral_pathMeasure_eq_singleton {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (v : ℝ≥0) {f : ℝ≥0 → ℝ}
    (hf : ∀ t, t ≠ v → f t = 0) (ω : Ω) :
    (∫ t, f t ∂pathMeasure (fun s => A s ω)) =
      f v * pathJump (fun s => A s ω) v := by
  have hfun : f = ({v} : Set ℝ≥0).indicator (fun _ => f v) := by
    funext t
    by_cases htv : t = v
    · subst htv; simp
    · simp [htv, hf t htv]
  have hspec := pathMeasure_spec (hA.mono ω) (hA.isRightContinuous ω)
  have hnn : 0 ≤ pathJump (fun s => A s ω) v := by
    rw [pathJump]
    have hle : Function.leftLim (fun s => A s ω) v ≤ A v ω := by
      by_cases hv : v = 0
      · subst hv
        have hbot : IsBot (0 : ℝ≥0) := fun _ => zero_le
        rw [leftLim_eq_of_isBot hbot]
      · exact (hA.mono ω).leftLim_le le_rfl
    linarith
  calc
    (∫ t, f t ∂pathMeasure (fun s => A s ω)) =
        ∫ t, ({v} : Set ℝ≥0).indicator (fun _ => f v) t ∂pathMeasure (fun s => A s ω) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => congrFun hfun t
    _ = (pathMeasure (fun s => A s ω)).real {v} • f v := by
      rw [integral_indicator_const _ (measurableSet_singleton v)]
    _ = f v * pathJump (fun s => A s ω) v := by
      rw [smul_eq_mul]
      have hreal : (pathMeasure (fun s => A s ω)).real {v} = pathJump (fun s => A s ω) v := by
        rw [Measure.real_def, hspec.2.1 v, ENNReal.toReal_ofReal hnn]
      rw [hreal, mul_comm]

private lemma measurable_untopD_of_isStoppingTime {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    Measurable fun ω => (τ ω).untopD 0 := by
  have hlt_set : MeasurableSet {ω | τ ω < (⊤ : WithTop ℝ≥0)} := by
    have hset : {ω | τ ω < (⊤ : WithTop ℝ≥0)} =
        ⋃ n : ℕ, {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h
        cases hω : τ ω with
        | top => exact absurd hω h.ne
        | coe s =>
            obtain ⟨n, hn⟩ := exists_nat_ge s
            exact ⟨n, WithTop.coe_le_coe.mpr hn⟩
      · rintro ⟨n, hn⟩
        cases hω : τ ω with
        | top => rw [hω] at hn; exact absurd hn (WithTop.not_top_le_coe (n : ℝ≥0))
        | coe s => exact WithTop.coe_lt_top s
    rw [hset]
    exact MeasurableSet.iUnion fun n => (𝓕.le ((n : ℝ≥0))) _ (hτ (n : ℝ≥0))
  refine measurable_of_Iic fun r : ℝ≥0 => ?_
  have hle : MeasurableSet {ω | τ ω ≤ (r : WithTop ℝ≥0)} :=
    (𝓕.le r) _ (hτ r)
  have htop : MeasurableSet {ω | τ ω = (⊤ : WithTop ℝ≥0)} := by
    have : {ω | τ ω = (⊤ : WithTop ℝ≥0)} = {ω | τ ω < (⊤ : WithTop ℝ≥0)}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      constructor
      · intro h; rw [h]; exact not_lt.mpr le_top
      · intro h; by_contra hne
        exact h (lt_top_iff_ne_top.mpr hne)
    rw [this]
    exact hlt_set.compl
  have hset : {ω | (τ ω).untopD 0 ≤ r} =
      {ω | τ ω ≤ (r : WithTop ℝ≥0)} ∪ {ω | τ ω = (⊤ : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    cases hω : τ ω with
    | top => simp
    | coe s =>
        rw [WithTop.untopD_coe]
        constructor
        · intro h; exact Or.inl (WithTop.coe_le_coe.mpr h)
        · rintro (h | h)
          · exact WithTop.coe_le_coe.mp h
          · exact absurd h (WithTop.coe_ne_top)
  change MeasurableSet {ω | WithTop.untopD 0 (τ ω) ≤ r}
  rw [hset]
  exact hle.union htop

private lemma gridPoint_succ (n k : ℕ) : gridPoint (n + 1) (2 * k) = gridPoint n k := by
  have ha : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := by positivity
  simp only [gridPoint, pow_succ]
  field_simp [ne_of_gt ha]
  push_cast
  ring

private lemma gridSet_subset_succ (n : ℕ) : gridSet n ⊆ gridSet (n + 1) := by
  rintro t ⟨k, rfl⟩
  exact ⟨2 * k, gridPoint_succ n k⟩

private lemma gridSet_mono : Monotone gridSet :=
  monotone_nat_of_le_succ gridSet_subset_succ

private lemma isCadlag_of_monotone_rightContinuous {f : ℝ≥0 → ℝ} (hmono : Monotone f)
    (hrc : IsRightContinuous f) : IsCadlag f :=
  ⟨hrc, fun x => ⟨sSup (f '' Set.Iio x), hmono.tendsto_nhdsLT x⟩⟩

/-- Right-continuity of the path `t ↦ 1{τ ≤ t}`. -/
private lemma isRightContinuous_indicator_le_time (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    IsRightContinuous fun t : ℝ≥0 => if τ ω ≤ (t : WithTop ℝ≥0) then (1 : ℝ) else 0 := by
  intro t
  by_cases h : τ ω ≤ (t : WithTop ℝ≥0)
  · have hev : (fun _ : ℝ≥0 => (1 : ℝ)) =ᶠ[𝓝[>] t]
        (fun s : ℝ≥0 => if τ ω ≤ (s : WithTop ℝ≥0) then (1 : ℝ) else 0) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hle : τ ω ≤ (s : WithTop ℝ≥0) := h.trans (WithTop.coe_le_coe.mpr hs.le)
      rw [ite_eq_left hle]
    have hres := Filter.Tendsto.congr' hev (tendsto_const_nhds (x := (1 : ℝ)) (f := 𝓝[>] t))
    rw [ContinuousWithinAt, ite_eq_left h]
    exact hres
  · have hgt : (t : WithTop ℝ≥0) < τ ω := lt_of_not_ge h
    have hev : (fun _ : ℝ≥0 => (0 : ℝ)) =ᶠ[𝓝[>] t]
        (fun s : ℝ≥0 => if τ ω ≤ (s : WithTop ℝ≥0) then (1 : ℝ) else 0) := by
      cases hτ : τ ω with
      | top =>
          filter_upwards with s
          rw [ite_eq_right (WithTop.not_top_le_coe s)]
      | coe u =>
          have htu : t < u := WithTop.coe_lt_coe.mp (by simpa [hτ] using hgt)
          have hmem : Set.Iio u ∈ 𝓝 t := isOpen_Iio.mem_nhds htu
          filter_upwards [nhdsWithin_le_nhds hmem] with s hs
          have hsu : (s : WithTop ℝ≥0) < (u : WithTop ℝ≥0) := WithTop.coe_lt_coe.mpr hs
          have hns : ¬ (u : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0) := not_le.mpr hsu
          rw [ite_eq_right hns]
    have hres := Filter.Tendsto.congr' hev (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[>] t))
    rw [ContinuousWithinAt, ite_eq_right h]
    exact hres

end StepThreeHelpers

section StepThreeMain

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

private lemma pathJump_nonneg_of_monotone {f : ℝ≥0 → ℝ} (hf : Monotone f) (t : ℝ≥0) :
    0 ≤ pathJump f t := by
  rw [pathJump]
  have hle : Function.leftLim f t ≤ f t := hf.leftLim_le le_rfl
  linarith

private lemma abs_pathJump_le_terminalValue {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A)
    {ω : Ω} (hfin : terminalValue A ω ≠ ⊤) (t : ℝ≥0) :
    |pathJump (fun s => A s ω) t| ≤ (terminalValue A ω).toReal := by
  have hnn : 0 ≤ pathJump (fun s => A s ω) t := pathJump_nonneg_of_monotone (hA.mono ω) t
  have hleft_nonneg : 0 ≤ Function.leftLim (fun s => A s ω) t := by
    by_cases ht : t = 0
    · subst ht
      have hbot : IsBot (0 : ℝ≥0) := fun _ => zero_le
      rw [leftLim_eq_of_isBot hbot, hA.zero ω]
    · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
      have h0 : A 0 ω = 0 := hA.zero ω
      have := (hA.mono ω).le_leftLim htpos
      simpa [h0] using this
  rw [abs_of_nonneg hnn]
  rw [pathJump]
  linarith [A_le_terminalValue_toReal hA hfin t]

private lemma stieltjesIntegral_indicator_time_eq {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (S : Set ℝ≥0) {τ : Ω → WithTop ℝ≥0} (ω : Ω) :
    stieltjesIntegral (fun t ω' =>
      if t ∉ S then (if τ ω' = (t : WithTop ℝ≥0) then (1 : ℝ) else 0) else 0) A ω =
      if τ ω < ⊤ ∧ (τ ω).untopD 0 ∉ S then
        pathJump (fun s => A s ω) ((τ ω).untopD 0) else 0 := by
  cases hτω : τ ω with
  | top =>
      have hf : (fun t : ℝ≥0 =>
          if t ∉ S then (if τ ω = (t : WithTop ℝ≥0) then (1 : ℝ) else 0) else 0) = fun _ => 0 := by
        funext t
        by_cases ht : t ∈ S
        · rw [ite_eq_right (by simpa using ht)]
        · rw [ite_eq_left ht, hτω, ite_eq_right (by exact WithTop.top_ne_coe (a := t))]
      simp only [stieltjesIntegral]
      rw [hf, integral_zero]
      simp
  | coe s =>
      let f : ℝ≥0 → ℝ := fun t =>
        if t ∉ S then (if τ ω = (t : WithTop ℝ≥0) then (1 : ℝ) else 0) else 0
      have hf0 : ∀ t, t ≠ s → f t = 0 := by
        intro t ht
        have hts : τ ω ≠ (t : WithTop ℝ≥0) := by
          rw [hτω]
          intro h
          exact ht (WithTop.coe_injective h).symm
        dsimp only [f]
        rw [ite_eq_right hts]
        split_ifs <;> rfl
      rw [show stieltjesIntegral (fun t ω' =>
          if t ∉ S then (if τ ω' = (t : WithTop ℝ≥0) then (1 : ℝ) else 0) else 0) A ω =
          ∫ t, f t ∂pathMeasure (fun s => A s ω) from by simp [stieltjesIntegral, f, hτω]]
      rw [integral_pathMeasure_eq_singleton hA s hf0 ω]
      have htop : ((s : WithTop ℝ≥0)) < ⊤ := WithTop.coe_lt_top s
      have hcoe : WithTop.untopD 0 ((s : WithTop ℝ≥0)) = s := WithTop.untopD_coe 0 s
      by_cases hs : s ∈ S
      · have hF : f s = 0 := by
          dsimp only [f]
          rw [ite_eq_right (by simpa using hs)]
        have hR : ¬ ((↑s : WithTop ℝ≥0) < ⊤ ∧
            WithTop.untopD 0 (↑s : WithTop ℝ≥0) ∉ S) := by
          intro h
          exact h.2 (by rwa [hcoe])
        rw [hF, ite_eq_right hR]
        simp
      · have hF : f s = 1 := by
          dsimp only [f]
          rw [ite_eq_left hs]
          rw [hτω, ite_eq_left rfl]
        have hR : ((↑s : WithTop ℝ≥0) < ⊤ ∧
            WithTop.untopD 0 (↑s : WithTop ℝ≥0) ∉ S) :=
          ⟨htop, by rwa [hcoe]⟩
        rw [hF, ite_eq_left hR, hcoe]
        simp

private lemma exists_nnrat_between {a b : ℝ≥0} (h : a < b) :
    ∃ q : ℚ≥0, a < (q : ℝ≥0) ∧ (q : ℝ≥0) < b := by
  obtain ⟨q, hq0, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn a b).1 h
  lift q to ℚ≥0 using hq0
  have hq : Real.toNNReal ((q : ℚ) : ℝ) = (q : ℝ≥0) := by
    ext
    have h3 : ((q : ℝ≥0) : ℝ) = (q : ℝ) := map_nnratCast NNReal.toRealHom q
    rw [Real.coe_toNNReal _ (Rat.cast_nonneg.2 q.coe_nonneg), h3]
    simp
  rw [hq] at h1 h2
  exact ⟨q, h1, h2⟩

private lemma exists_nnrat_gt_seq (t : ℝ≥0) :
    ∃ u : ℕ → ℚ≥0, (∀ n, t < (u n : ℝ≥0)) ∧ Tendsto (fun n => (u n : ℝ≥0)) atTop (𝓝 t) := by
  have hd : DenseRange fun q : ℚ≥0 => (q : ℝ≥0) :=
    dense_of_exists_between fun a b hab => by
      obtain ⟨q, h1, h2⟩ := exists_nnrat_between hab
      exact ⟨(q : ℝ≥0), ⟨q, rfl⟩, h1, h2⟩
  obtain ⟨u, -, htu, hut⟩ := hd.exists_seq_strictAnti_tendsto NNRat.cast_mono t
  exact ⟨u, fun n => htu n, by simpa [Function.comp_def] using hut⟩

/-- The supremum deviation of the dyadic approximation from the indicator process, as an extended
nonnegative real. -/
private noncomputable def devSup (N : ℕ → ℕ → ℝ≥0 → Ω → ℝ) (n : ℕ)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, ENNReal.ofReal |gridProcess N n t ω -
    (if τ ω ≤ (t : WithTop ℝ≥0) then (1 : ℝ) else 0)|

private lemma devSup_le_one {N : ℕ → ℕ → ℝ≥0 → Ω → ℝ}
    (hNbounds : ∀ n k ω t, 0 ≤ N n k t ω ∧ N n k t ω ≤ 1) (n : ℕ)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) : devSup N n τ ω ≤ 1 := by
  refine iSup_le fun t => ?_
  have hX := gridProcess_bounds hNbounds n ω t
  have hf : |gridProcess N n t ω -
      (if τ ω ≤ (t : WithTop ℝ≥0) then (1 : ℝ) else 0)| ≤ 1 := by
    by_cases ht : τ ω ≤ (t : WithTop ℝ≥0)
    · rw [ite_eq_left ht, abs_le]; constructor <;> linarith [hX.1, hX.2]
    · rw [ite_eq_right ht, abs_le]; constructor <;> linarith [hX.1, hX.2]
  exact (ENNReal.ofReal_le_ofReal hf).trans_eq (by norm_num)

private lemma devSup_ne_top {N : ℕ → ℕ → ℝ≥0 → Ω → ℝ}
    (hNbounds : ∀ n k ω t, 0 ≤ N n k t ω ∧ N n k t ω ≤ 1) (n : ℕ)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) : devSup N n τ ω ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (devSup_le_one hNbounds n τ ω)

private lemma abs_sub_le_devSup_toReal {N : ℕ → ℕ → ℝ≥0 → Ω → ℝ}
    (hNbounds : ∀ n k ω t, 0 ≤ N n k t ω ∧ N n k t ω ≤ 1) (n : ℕ)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) (t : ℝ≥0) :
    |gridProcess N n t ω - (if τ ω ≤ (t : WithTop ℝ≥0) then (1 : ℝ) else 0)| ≤
      (devSup N n τ ω).toReal := by
  have hle : ENNReal.ofReal |gridProcess N n t ω -
      (if τ ω ≤ (t : WithTop ℝ≥0) then (1 : ℝ) else 0)| ≤ devSup N n τ ω :=
    le_iSup (fun s : ℝ≥0 => ENNReal.ofReal |gridProcess N n s ω -
      (if τ ω ≤ (s : WithTop ℝ≥0) then (1 : ℝ) else 0)|) t
  exact (ENNReal.ofReal_le_iff_le_toReal (devSup_ne_top hNbounds n τ ω)).mp hle

private lemma devSup_eq_rat [𝓕.IsRightContinuous] {N : ℕ → ℕ → ℝ≥0 → Ω → ℝ}
    (hNcad : ∀ n k ω, IsCadlag fun t => N n k t ω) (n : ℕ)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    devSup N n τ ω = ⨆ q : ℚ≥0, ENNReal.ofReal |gridProcess N n (q : ℝ≥0) ω -
      (if τ ω ≤ ((q : ℝ≥0) : WithTop ℝ≥0) then (1 : ℝ) else 0)| := by
  apply le_antisymm
  · refine iSup_le fun t => ?_
    have hXrc : IsRightContinuous fun s : ℝ≥0 => gridProcess N n s ω :=
      (gridProcess_isCadlag hNcad n ω).isRightContinuous
    have hIrc : IsRightContinuous fun s : ℝ≥0 =>
        if τ ω ≤ (s : WithTop ℝ≥0) then (1 : ℝ) else 0 :=
      isRightContinuous_indicator_le_time τ ω
    have hrc : IsRightContinuous fun s : ℝ≥0 =>
        |gridProcess N n s ω - (if τ ω ≤ (s : WithTop ℝ≥0) then (1 : ℝ) else 0)| :=
      (hXrc.sub hIrc).continuous_comp continuous_abs
    obtain ⟨u, hu_gt, hu_tend⟩ := exists_nnrat_gt_seq t
    have hu_mem : Tendsto (fun k => (u k : ℝ≥0)) atTop (𝓝[>] t) :=
      tendsto_nhdsWithin_iff.2 ⟨hu_tend, Eventually.of_forall hu_gt⟩
    have hlim : Tendsto (fun k => |gridProcess N n (u k : ℝ≥0) ω -
        (if τ ω ≤ ((u k : ℝ≥0) : WithTop ℝ≥0) then (1 : ℝ) else 0)|) atTop
        (𝓝 |gridProcess N n t ω - (if τ ω ≤ (t : WithTop ℝ≥0) then (1 : ℝ) else 0)|) :=
      (show Tendsto (fun s : ℝ≥0 => |gridProcess N n s ω - (if τ ω ≤ (s : WithTop ℝ≥0) then (1 : ℝ) else 0)|) (𝓝[>] t) (𝓝 |gridProcess N n t ω - (if τ ω ≤ (t : WithTop ℝ≥0) then (1 : ℝ) else 0)|) from hrc t).comp hu_mem
    let B : ℝ≥0∞ := ⨆ q : ℚ≥0, ENNReal.ofReal |gridProcess N n (q : ℝ≥0) ω -
      (if τ ω ≤ ((q : ℝ≥0) : WithTop ℝ≥0) then (1 : ℝ) else 0)|
    by_cases hB : B = ⊤
    · change ENNReal.ofReal |gridProcess N n t ω -
          (if τ ω ≤ (t : WithTop ℝ≥0) then (1 : ℝ) else 0)| ≤ B
      rw [hB]
      exact le_top
    · have hbounds : ∀ k, |gridProcess N n (u k : ℝ≥0) ω -
          (if τ ω ≤ ((u k : ℝ≥0) : WithTop ℝ≥0) then (1 : ℝ) else 0)| ≤ B.toReal := by
        intro k
        have hle : ENNReal.ofReal |gridProcess N n (u k : ℝ≥0) ω -
            (if τ ω ≤ ((u k : ℝ≥0) : WithTop ℝ≥0) then (1 : ℝ) else 0)| ≤ B :=
          le_iSup (fun q : ℚ≥0 => ENNReal.ofReal |gridProcess N n (q : ℝ≥0) ω -
            (if τ ω ≤ ((q : ℝ≥0) : WithTop ℝ≥0) then (1 : ℝ) else 0)|) (u k)
        exact (ENNReal.ofReal_le_iff_le_toReal hB).mp hle
      have ht_le : |gridProcess N n t ω -
          (if τ ω ≤ (t : WithTop ℝ≥0) then (1 : ℝ) else 0)| ≤ B.toReal :=
        le_of_tendsto hlim (Eventually.of_forall hbounds)
      exact (ENNReal.ofReal_le_iff_le_toReal hB).mpr ht_le
  · refine iSup_le fun q => ?_
    exact le_iSup (fun t : ℝ≥0 => ENNReal.ofReal |gridProcess N n t ω -
      (if τ ω ≤ (t : WithTop ℝ≥0) then (1 : ℝ) else 0)|) (q : ℝ≥0)

private lemma measurable_devSup [𝓕.IsRightContinuous] {N : ℕ → ℕ → ℝ≥0 → Ω → ℝ}
    (hNstrong : ∀ n k, StronglyAdapted 𝓕 (N n k))
    (hNcad : ∀ n k ω, IsCadlag fun t => N n k t ω) (n : ℕ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    Measurable fun ω => devSup N n τ ω := by
  have hEq : (fun ω => devSup N n τ ω) = fun ω =>
      ⨆ q : ℚ≥0, ENNReal.ofReal |gridProcess N n (q : ℝ≥0) ω -
        (if τ ω ≤ ((q : ℝ≥0) : WithTop ℝ≥0) then (1 : ℝ) else 0)| := by
    funext ω
    exact devSup_eq_rat (𝓕 := 𝓕) hNcad n τ ω
  rw [hEq]
  refine Measurable.iSup fun q => ?_
  have hXq : Measurable (gridProcess N n (q : ℝ≥0)) :=
    ((gridProcess_stronglyAdapted hNstrong n (q : ℝ≥0)).mono (𝓕.le (q : ℝ≥0))).measurable
  have hE : MeasurableSet {ω | τ ω ≤ ((q : ℝ≥0) : WithTop ℝ≥0)} :=
    (𝓕.le (q : ℝ≥0)) _ (hτ (q : ℝ≥0))
  have hind : Measurable fun ω =>
      (if τ ω ≤ ((q : ℝ≥0) : WithTop ℝ≥0) then (1 : ℝ) else 0) :=
    Measurable.ite hE measurable_const measurable_const
  have hsub : Measurable fun ω => gridProcess N n (q : ℝ≥0) ω -
      (if τ ω ≤ ((q : ℝ≥0) : WithTop ℝ≥0) then (1 : ℝ) else 0) := hXq.sub hind
  exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hsub)

private lemma tendsto_devSup_toReal {N : ℕ → ℕ → ℝ≥0 → Ω → ℝ}
    (hNbounds : ∀ n k ω t, 0 ≤ N n k t ω ∧ N n k t ω ≤ 1) {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    (h : Tendsto (fun n => devSup N n τ ω) atTop (𝓝 0)) :
    Tendsto (fun n => (devSup N n τ ω).toReal) atTop (𝓝 0) := by
  have hne : ∀ n, devSup N n τ ω ≠ ⊤ := fun n => devSup_ne_top hNbounds n τ ω
  have hres := (ENNReal.tendsto_toReal_iff hne ENNReal.zero_ne_top).mpr h
  simpa using hres

private lemma abs_integral_sub_le {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A)
    {u v : ℝ≥0 → ℝ} {M K : ℝ}
    (hu_meas : Measurable u) (hv_meas : Measurable v)
    (hu_b : ∀ t, |u t| ≤ M) (hv_b : ∀ t, |v t| ≤ M)
    (huv : ∀ t, |u t - v t| ≤ K) {ω : Ω} (hfin : terminalValue A ω < ⊤) :
    |(∫ t, u t ∂pathMeasure (fun s => A s ω)) -
        (∫ t, v t ∂pathMeasure (fun s => A s ω))| ≤
      K * (terminalValue A ω).toReal := by
  let μ := pathMeasure (fun s => A s ω)
  have : IsFiniteMeasure μ := by
    refine ⟨?huni⟩
    rw [show μ Set.univ = terminalValue A ω from pathMeasure_univ_eq_terminalValue hA ω]
    exact hfin
  have hu_int : Integrable u μ :=
    Integrable.of_bound hu_meas.aestronglyMeasurable M
      (Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using hu_b t)
  have hv_int : Integrable v μ :=
    Integrable.of_bound hv_meas.aestronglyMeasurable M
      (Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using hv_b t)
  have hdiff_int : Integrable (fun t => u t - v t) μ :=
    Integrable.of_bound (hu_meas.sub hv_meas).aestronglyMeasurable K
      (Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using huv t)
  have hconst_int : Integrable (fun _ : ℝ≥0 => K) μ := integrable_const K
  have hsub : (∫ t, u t ∂μ) - (∫ t, v t ∂μ) = ∫ t, u t - v t ∂μ :=
    (integral_sub hu_int hv_int).symm
  rw [hsub]
  calc |∫ t, u t - v t ∂μ| = ‖∫ t, u t - v t ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t, ‖u t - v t‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℝ≥0, K ∂μ := by
        refine integral_mono hdiff_int.norm hconst_int (fun t => ?_)
        simpa [Real.norm_eq_abs] using huv t
    _ = K * (terminalValue A ω).toReal := by
        rw [integral_const, smul_eq_mul, Measure.real_def, pathMeasure_univ_eq_terminalValue hA ω]
        ring

end StepThreeMain

section FinalTheorem

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-- [kallenberg2021], Lemma 10.9: a natural increasing process has almost surely no jump at a
totally inaccessible time. This version takes the uniform convergence of the dyadic conditional
probability approximations as a hypothesis. -/
theorem ae_pathJump_eq_zero_of_isNatural_of_tendsto [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {A : ℝ≥0 → Ω → ℝ} (hA : IsNatural 𝓕 P A)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsTotallyInaccessibleTime 𝓕 P τ)
    (h108 : ∀ X : ℕ → ℝ≥0 → Ω → ℝ,
      (∀ n (t : ℝ≥0), X n t =ᵐ[P] P[{ω | dyadicFloor n τ ω ≤ t}.indicator (fun _ ↦ (1 : ℝ)) | 𝓕 t]) →
      (∀ n, ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X n t ω) →
      ∀ᵐ ω ∂P, Tendsto
        (fun n ↦ ⨆ t : ℝ≥0, ENNReal.ofReal |X n t ω - {ω | τ ω ≤ t}.indicator (fun _ ↦ (1 : ℝ)) ω|) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ ω = t → pathJump (fun s ↦ A s ω) t = 0 := by
  let hAinc : IsIncreasingProcess 𝓕 A := hA.isIncreasingProcess
  obtain ⟨N, hNmart, hNstrong, hNcad, hNbounds, hNver⟩ := exists_gridVersions h𝓕 hτ
  let τFin : Ω → ℝ≥0 := fun ω => (τ ω).untopD 0
  let Vn : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω =>
    if t ∉ gridSet n then pathJump (fun s => gridProcess N n s ω) t else 0
  let F : ℕ → Ω → ℝ := fun n ω => stieltjesIntegral (Vn n) A ω
  let G : ℕ → Ω → ℝ := fun n ω =>
    if τ ω < ⊤ ∧ τFin ω ∉ gridSet n then pathJump (fun s => A s ω) (τFin ω) else 0
  let Glim : Ω → ℝ := fun ω =>
    if τ ω < ⊤ ∧ τFin ω ∉ gridAll then pathJump (fun s => A s ω) (τFin ω) else 0
  have hτfin_meas : Measurable τFin := measurable_untopD_of_isStoppingTime hτ.isStoppingTime
  have hτlt : MeasurableSet {ω | τ ω < (⊤ : WithTop ℝ≥0)} := by
    have hset : {ω | τ ω < (⊤ : WithTop ℝ≥0)} =
        ⋃ n : ℕ, {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h
        cases hω : τ ω with
        | top => exact absurd hω h.ne
        | coe s =>
            obtain ⟨n, hn⟩ := exists_nat_ge s
            exact ⟨n, WithTop.coe_le_coe.mpr hn⟩
      · rintro ⟨n, hn⟩
        cases hω : τ ω with
        | top => rw [hω] at hn; exact absurd hn (WithTop.not_top_le_coe (n : ℝ≥0))
        | coe s => exact WithTop.coe_lt_top s
    rw [hset]
    exact MeasurableSet.iUnion fun n => (𝓕.le ((n : ℝ≥0))) _ (hτ.isStoppingTime (n : ℝ≥0))
  have hAjoint : Measurable (Function.uncurry A) :=
    measurable_uncurry_of_rightContinuous hAinc.adapted.stronglyAdapted hAinc.isRightContinuous
  have hAcad : ∀ ω, IsCadlag fun t => A t ω := fun ω =>
    isCadlag_of_monotone_rightContinuous (hAinc.mono ω) (hAinc.isRightContinuous ω)
  have hApath_meas : Measurable fun p : ℝ≥0 × Ω => pathJump (fun s => A s p.2) p.1 :=
    measurable_pathJump_of_isCadlag hAjoint hAcad
  have hPathτ_meas : Measurable fun ω => pathJump (fun s => A s ω) (τFin ω) :=
    hApath_meas.comp (hτfin_meas.prodMk measurable_id)
  have hG_meas : ∀ n, Measurable (G n) := by
    intro n
    have hcond : MeasurableSet {ω : Ω | τ ω < ⊤ ∧ τFin ω ∉ gridSet n} :=
      hτlt.inter ((gridSet_countable n).measurableSet.compl.preimage hτfin_meas)
    have hite : Measurable fun ω =>
        if τ ω < ⊤ ∧ τFin ω ∉ gridSet n then pathJump (fun s => A s ω) (τFin ω) else 0 :=
      Measurable.ite hcond hPathτ_meas measurable_const
    simpa [G] using hite
  have hGlim_meas : Measurable Glim := by
    have hcond : MeasurableSet {ω : Ω | τ ω < ⊤ ∧ τFin ω ∉ gridAll} :=
      hτlt.inter (gridAll_measurableSet.compl.preimage hτfin_meas)
    have hite : Measurable fun ω =>
        if τ ω < ⊤ ∧ τFin ω ∉ gridAll then pathJump (fun s => A s ω) (τFin ω) else 0 :=
      Measurable.ite hcond hPathτ_meas measurable_const
    simpa [Glim] using hite
  have hterm_meas : Measurable (terminalValue A) := measurable_terminalValue hAinc
  have hterm_int : Integrable (fun ω => (terminalValue A ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hterm_meas.aemeasurable hA.hasIntegrableLimit.ne
  have hG_bounds : ∀ n, ∀ᵐ ω ∂P, ‖G n ω‖ ≤ (terminalValue A ω).toReal := by
    intro n
    filter_upwards [ae_lt_top hterm_meas hA.hasIntegrableLimit.ne] with ω hω
    rw [Real.norm_eq_abs]
    by_cases hcond : τ ω < ⊤ ∧ τFin ω ∉ gridSet n
    · have hGval : G n ω = pathJump (fun s => A s ω) (τFin ω) := by
        dsimp only [G]; rw [ite_eq_left hcond]
      rw [hGval]
      exact abs_pathJump_le_terminalValue hAinc hω.ne (τFin ω)
    · have hGval : G n ω = 0 := by dsimp only [G]; rw [ite_eq_right hcond]
      rw [hGval, abs_zero]
      exact ENNReal.toReal_nonneg
  have hGlim_bounds : ∀ᵐ ω ∂P, ‖Glim ω‖ ≤ (terminalValue A ω).toReal := by
    filter_upwards [ae_lt_top hterm_meas hA.hasIntegrableLimit.ne] with ω hω
    rw [Real.norm_eq_abs]
    by_cases hcond : τ ω < ⊤ ∧ τFin ω ∉ gridAll
    · have hGval : Glim ω = pathJump (fun s => A s ω) (τFin ω) := by
        dsimp only [Glim]; rw [ite_eq_left hcond]
      rw [hGval]
      exact abs_pathJump_le_terminalValue hAinc hω.ne (τFin ω)
    · have hGval : Glim ω = 0 := by dsimp only [Glim]; rw [ite_eq_right hcond]
      rw [hGval, abs_zero]
      exact ENNReal.toReal_nonneg
  have hG_int : ∀ n, Integrable (G n) P := fun n =>
    hterm_int.mono' (hG_meas n).aestronglyMeasurable (hG_bounds n)
  have hGlim_int : Integrable Glim P :=
    hterm_int.mono' hGlim_meas.aestronglyMeasurable hGlim_bounds
  have hVn_meas : ∀ n, Measurable (Function.uncurry (Vn n)) := by
    intro n
    change Measurable (Function.uncurry fun t ω =>
      if t ∈ (gridSet n)ᶜ then pathJump (fun s => gridProcess N n s ω) t else 0)
    have hXjoint : Measurable (Function.uncurry (gridProcess N n)) :=
      measurable_uncurry_of_rightContinuous (gridProcess_stronglyAdapted hNstrong n)
        (fun ω => (gridProcess_isCadlag hNcad n ω).isRightContinuous)
    exact measurable_uncurry_indicator_pathJump hXjoint (gridProcess_isCadlag hNcad n)
      (gridSet_countable n).measurableSet.compl
  have hVn_b : ∀ n t ω, |Vn n t ω| ≤ 2 := by
    intro n t ω
    dsimp only [Vn]
    by_cases ht : t ∉ gridSet n
    · rw [ite_eq_left ht]
      have hX := gridProcess_bounds hNbounds n ω
      have hXb : ∀ s, |gridProcess N n s ω| ≤ 1 := fun s => by
        rw [abs_of_nonneg (hX s).1]; exact (hX s).2
      simpa using abs_pathJump_le_of_bound (gridProcess_isCadlag hNcad n ω) hXb t
    · rw [ite_eq_right ht]; norm_num
  have hF_int : ∀ n, Integrable (F n) P := fun n =>
    integrable_stieltjesIntegral hAinc hA.hasIntegrableLimit (hVn_meas n) (C := 2)
      (by norm_num) (hVn_b n)
  have hF_zero : ∀ n, ∫ ω, F n ω ∂P = 0 := fun n =>
    integral_gridProcess_Ioo_eq_zero hA (N := N) n hNmart hNstrong hNcad hNbounds
  have h108_ae : ∀ᵐ ω ∂P, Tendsto (fun n => devSup N n τ ω) atTop (𝓝 0) := by
    have h := h108 (gridProcess N)
      (fun n t => gridProcess_condExp hNver n t)
      (fun n => Eventually.of_forall fun ω => (gridProcess_isCadlag hNcad n ω).isRightContinuous)
    filter_upwards [h] with ω hω
    have hfun : (fun n : ℕ => devSup N n τ ω) = fun n =>
        ⨆ t : ℝ≥0, ENNReal.ofReal |gridProcess N n t ω -
          {ω' | τ ω' ≤ (t : WithTop ℝ≥0)}.indicator (fun _ => (1 : ℝ)) ω| := by
      funext n
      dsimp only [devSup]
      apply iSup_congr
      intro t
      have hterm : (if τ ω ≤ (t : WithTop ℝ≥0) then (1 : ℝ) else 0) =
          {ω' | τ ω' ≤ (t : WithTop ℝ≥0)}.indicator (fun _ => (1 : ℝ)) ω := by
        by_cases ht : τ ω ≤ (t : WithTop ℝ≥0)
        · rw [Set.indicator_of_mem (s := {ω' | τ ω' ≤ (t : WithTop ℝ≥0)}) ht (fun _ => (1 : ℝ)), ite_eq_left ht]
        · rw [Set.indicator_of_notMem (s := {ω' | τ ω' ≤ (t : WithTop ℝ≥0)}) ht (fun _ => (1 : ℝ)), ite_eq_right ht]
      rw [hterm]
    rw [hfun]
    exact hω
  have hdev_tend_ae : ∀ᵐ ω ∂P, Tendsto (fun n => (devSup N n τ ω).toReal) atTop (𝓝 0) :=
    h108_ae.mono fun ω hω => tendsto_devSup_toReal hNbounds hω
  have hD_meas : ∀ n, Measurable fun ω =>
      2 * (devSup N n τ ω).toReal * (terminalValue A ω).toReal := fun n =>
    ((measurable_const.mul (measurable_devSup hNstrong hNcad n hτ.isStoppingTime).ennreal_toReal).mul
      hterm_meas.ennreal_toReal)
  have hD_int : ∀ n, Integrable (fun ω =>
      2 * (devSup N n τ ω).toReal * (terminalValue A ω).toReal) P := by
    intro n
    refine (hterm_int.const_mul 2).mono' (hD_meas n).aestronglyMeasurable ?_
    filter_upwards [ae_lt_top hterm_meas hA.hasIntegrableLimit.ne] with ω hω
    have hle : (devSup N n τ ω).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (devSup_le_one hNbounds n τ ω)
    have hnonneg : 0 ≤ 2 * (devSup N n τ ω).toReal * (terminalValue A ω).toReal :=
      mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    nlinarith [hle, ENNReal.toReal_nonneg (a := terminalValue A ω)]
  have hFG_point : ∀ n, ∀ᵐ ω ∂P, |G n ω - F n ω| ≤
      2 * (devSup N n τ ω).toReal * (terminalValue A ω).toReal := by
    intro n
    filter_upwards [ae_lt_top hterm_meas hA.hasIntegrableLimit.ne] with ω hω
    let e : ℝ := (devSup N n τ ω).toReal
    have he0 : 0 ≤ e := ENNReal.toReal_nonneg
    let u : ℝ≥0 → ℝ := fun t => if t ∉ gridSet n then
      pathJump (fun s => gridProcess N n s ω) t else 0
    let v : ℝ≥0 → ℝ := fun t => if t ∉ gridSet n then
      (if τ ω = (t : WithTop ℝ≥0) then (1 : ℝ) else 0) else 0
    have hXjoint : Measurable (Function.uncurry (gridProcess N n)) :=
      measurable_uncurry_of_rightContinuous (gridProcess_stronglyAdapted hNstrong n)
        (fun ω => (gridProcess_isCadlag hNcad n ω).isRightContinuous)
    have hu_meas : Measurable u := by
      have hsecJP : Measurable fun t => pathJump (fun s => gridProcess N n s ω) t :=
        (measurable_pathJump_of_isCadlag hXjoint (gridProcess_isCadlag hNcad n)).comp
          (measurable_id.prodMk measurable_const)
      have hset : MeasurableSet {t : ℝ≥0 | t ∉ gridSet n} :=
        (gridSet_countable n).measurableSet.compl
      have h : Measurable fun t : ℝ≥0 =>
          if t ∉ gridSet n then pathJump (fun s => gridProcess N n s ω) t else 0 :=
        Measurable.ite hset hsecJP (measurable_const (a := (0 : ℝ)))
      simpa [u] using h
    have hv_meas : Measurable v := by
      by_cases htop : τ ω = ⊤
      · have hzero : v = fun _ => 0 := by
          funext t
          dsimp only [v]
          by_cases htn : t ∉ gridSet n
          · rw [ite_eq_left htn]
            have hne : τ ω ≠ (t : WithTop ℝ≥0) := by
              rw [htop]; exact WithTop.top_ne_coe
            rw [ite_eq_right hne]
          · rw [ite_eq_right htn]
        rw [hzero]
        exact measurable_const
      · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp htop
        have hsing : MeasurableSet {t : ℝ≥0 | τ ω = (t : WithTop ℝ≥0)} := by
          have hset : {t : ℝ≥0 | τ ω = (t : WithTop ℝ≥0)} = {s} := by
            ext t; constructor
            · intro h; exact WithTop.coe_injective (hs.trans h).symm
            · intro h; rw [h]; exact hs.symm
          rw [hset]; exact measurableSet_singleton s
        have hset : MeasurableSet {t : ℝ≥0 | t ∉ gridSet n} :=
          (gridSet_countable n).measurableSet.compl
        have h1 : Measurable fun t : ℝ≥0 =>
            (if τ ω = (t : WithTop ℝ≥0) then (1 : ℝ) else 0) :=
          Measurable.ite hsing measurable_const (measurable_const (a := (0 : ℝ)))
        have h2 : Measurable fun t : ℝ≥0 =>
            if t ∉ gridSet n then (if τ ω = (t : WithTop ℝ≥0) then (1 : ℝ) else 0) else 0 :=
          Measurable.ite hset h1 (measurable_const (a := (0 : ℝ)))
        simpa [v] using h2
    have hXcadω : IsCadlag fun t => gridProcess N n t ω := gridProcess_isCadlag hNcad n ω
    have hfg : ∀ t, |gridProcess N n t ω -
        (if τ ω ≤ (t : WithTop ℝ≥0) then (1 : ℝ) else 0)| ≤ e := fun t =>
      abs_sub_le_devSup_toReal hNbounds n τ ω t
    have hgl : ∀ t, 0 < t → Tendsto (fun s : ℝ≥0 =>
        if τ ω ≤ (s : WithTop ℝ≥0) then (1 : ℝ) else 0) (𝓝[<] t)
        (𝓝 (Function.leftLim (fun s : ℝ≥0 =>
          if τ ω ≤ (s : WithTop ℝ≥0) then (1 : ℝ) else 0) t)) := by
      intro t ht
      rw [leftLim_indicator_le_time ht ω]
      exact tendsto_indicator_le_left ω
    have hv_b : ∀ t, |v t| ≤ 1 + 2 * e := by
      intro t
      have hv1 : |v t| ≤ 1 := by
        dsimp only [v]
        by_cases ht : t ∉ gridSet n
        · rw [ite_eq_left ht]
          split_ifs <;> norm_num
        · rw [ite_eq_right ht]; norm_num
      linarith [he0]
    have huv : ∀ t, |u t - v t| ≤ 2 * e := by
      intro t
      by_cases ht : t ∉ gridSet n
      · dsimp only [u, v]
        rw [ite_eq_left ht, ite_eq_left ht]
        by_cases ht0 : t = 0
        · subst ht0
          have hmem : (0 : ℝ≥0) ∈ gridSet n := ⟨0, gridPoint_zero n⟩
          contradiction
        · have htpos : 0 < t := pos_iff_ne_zero.mpr ht0
          have hsub := abs_pathJump_sub_le_two_sup hXcadω he0 hfg hgl (t := t)
          rwa [pathJump_indicator_le_time htpos ω] at hsub
      · dsimp only [u, v]
        rw [ite_eq_right ht, ite_eq_right ht, sub_self, abs_zero]
        positivity
    have hv1' : ∀ t, |v t| ≤ 1 := by
      intro t
      dsimp only [v]
      by_cases ht : t ∉ gridSet n
      · rw [ite_eq_left ht]; split_ifs <;> norm_num
      · rw [ite_eq_right ht]; norm_num
    have hu_b : ∀ t, |u t| ≤ 1 + 4 * e := by
      intro t
      have hle : |u t| ≤ |v t| + |u t - v t| := by
        calc |u t| = |v t + (u t - v t)| := by ring_nf
          _ ≤ |v t| + |u t - v t| := abs_add_le _ _
      linarith [hv1' t, huv t]
    have hv_bM : ∀ t, |v t| ≤ 1 + 4 * e := by
      intro t; linarith [hv1' t, he0]
    have hbound := abs_integral_sub_le hAinc (u := u) (v := v) (M := 1 + 4 * e) (K := 2 * e)
      hu_meas hv_meas hu_b hv_bM huv hω
    have hGval : G n ω = ∫ t, v t ∂pathMeasure (fun s => A s ω) := by
      have h := stieltjesIntegral_indicator_time_eq hAinc (gridSet n) (τ := τ) ω
      simpa only [G, τFin, v, stieltjesIntegral] using h.symm
    have hFval : F n ω = ∫ t, u t ∂pathMeasure (fun s => A s ω) := rfl
    rw [hGval, hFval, abs_sub_comm]
    exact hbound
  have hG_abs_bound : ∀ n, |∫ ω, G n ω ∂P| ≤
      ∫ ω, 2 * (devSup N n τ ω).toReal * (terminalValue A ω).toReal ∂P := by
    intro n
    have hsub_eq : ∫ ω, G n ω ∂P = ∫ ω, (G n ω - F n ω) ∂P := by
      rw [integral_sub (hG_int n) (hF_int n), hF_zero n, sub_zero]
    rw [hsub_eq]
    have hle : ∫ ω, |G n ω - F n ω| ∂P ≤
        ∫ ω, 2 * (devSup N n τ ω).toReal * (terminalValue A ω).toReal ∂P :=
      integral_mono_ae ((hG_int n).sub (hF_int n)).norm (hD_int n) (hFG_point n)
    calc |∫ ω, (G n ω - F n ω) ∂P|
        = ‖∫ ω, (G n ω - F n ω) ∂P‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ ω, ‖G n ω - F n ω‖ ∂P := norm_integral_le_integral_norm _
      _ = ∫ ω, |G n ω - F n ω| ∂P := by simp [Real.norm_eq_abs]
      _ ≤ ∫ ω, 2 * (devSup N n τ ω).toReal * (terminalValue A ω).toReal ∂P := hle
  have hD_tend_lim : Tendsto (fun n => ∫ ω,
      2 * (devSup N n τ ω).toReal * (terminalValue A ω).toReal ∂P) atTop
      (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (μ := P) (G := ℝ)
      (F := fun n ω => 2 * (devSup N n τ ω).toReal * (terminalValue A ω).toReal)
      (f := fun _ => 0) (bound := fun ω => 2 * (terminalValue A ω).toReal)
      (fun n => (hD_meas n).aestronglyMeasurable) (hterm_int.const_mul 2) ?_ ?_
    · intro n
      filter_upwards [ae_lt_top hterm_meas hA.hasIntegrableLimit.ne] with ω hω
      have hle : (devSup N n τ ω).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (devSup_le_one hNbounds n τ ω)
      have hnonneg : 0 ≤ 2 * (devSup N n τ ω).toReal * (terminalValue A ω).toReal :=
        mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      nlinarith [hle, ENNReal.toReal_nonneg (a := terminalValue A ω)]
    · filter_upwards [hdev_tend_ae] with ω hω
      have h := (hω.const_mul 2).mul_const (terminalValue A ω).toReal
      simpa using h
  have hD_tend : Tendsto (fun n => ∫ ω,
      2 * (devSup N n τ ω).toReal * (terminalValue A ω).toReal ∂P) atTop (𝓝 0) := by
    simpa using hD_tend_lim
  have hG_tend_zero : Tendsto (fun n => ∫ ω, G n ω ∂P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hD_tend.neg) hD_tend ?_ ?_
    · intro n
      exact (abs_le.mp (hG_abs_bound n)).1
    · intro n
      exact (abs_le.mp (hG_abs_bound n)).2
  have hGlim_tend_point : ∀ ω, Tendsto (fun n => G n ω) atTop (𝓝 (Glim ω)) := by
    intro ω
    by_cases htop : τ ω = ⊤
    · have hG0 : ∀ n, G n ω = 0 := fun n => by
        dsimp only [G]; rw [ite_eq_right]; intro h; exact h.1.ne htop
      have hGlim0 : Glim ω = 0 := by
        dsimp only [Glim]; rw [ite_eq_right]; intro h; exact h.1.ne htop
      rw [hGlim0, show (fun n => G n ω) = fun _ => 0 from funext hG0]
      exact tendsto_const_nhds
    · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp htop
      have hτfin : τFin ω = s := by
        dsimp only [τFin]; rw [← hs, WithTop.untopD_coe]
      by_cases hsD : s ∈ gridAll
      · rcases Set.mem_iUnion.mp hsD with ⟨N0, hN0⟩
        have hev : ∀ᶠ n in atTop, G n ω = 0 := by
          filter_upwards [eventually_ge_atTop N0] with n hn
          have hmem : s ∈ gridSet n := gridSet_mono hn hN0
          dsimp only [G]
          rw [ite_eq_right]
          rintro ⟨_, hnot⟩
          rw [hτfin] at hnot
          exact hnot hmem
        have hGlim0 : Glim ω = 0 := by
          dsimp only [Glim]
          rw [ite_eq_right]
          rintro ⟨_, hnot⟩
          rw [hτfin] at hnot
          exact hnot hsD
        rw [hGlim0]
        exact tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
      · have hconst : ∀ n, G n ω = Glim ω := by
          intro n
          have hmem : s ∉ gridSet n := fun h => hsD (Set.mem_iUnion.mpr ⟨n, h⟩)
          have hcondG : τ ω < ⊤ ∧ τFin ω ∉ gridSet n :=
            ⟨by rw [← hs]; exact WithTop.coe_lt_top s, by rw [hτfin]; exact hmem⟩
          have hcondL : τ ω < ⊤ ∧ τFin ω ∉ gridAll :=
            ⟨by rw [← hs]; exact WithTop.coe_lt_top s, by rw [hτfin]; exact hsD⟩
          dsimp only [G, Glim]
          rw [ite_eq_left hcondG, ite_eq_left hcondL]
        rw [show (fun n => G n ω) = fun _ => Glim ω from funext hconst]
        exact tendsto_const_nhds
  have hGlim_tend : Tendsto (fun n => ∫ ω, G n ω ∂P) atTop (𝓝 (∫ ω, Glim ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (μ := P) (G := ℝ)
      (F := G) (f := Glim) (bound := fun ω => (terminalValue A ω).toReal)
      (fun n => (hG_meas n).aestronglyMeasurable) hterm_int hG_bounds
      (Eventually.of_forall hGlim_tend_point)
  have hGlim_zero_int : ∫ ω, Glim ω ∂P = 0 := tendsto_nhds_unique hGlim_tend hG_tend_zero
  have hGlim_nonneg : ∀ᵐ ω ∂P, 0 ≤ Glim ω := by
    filter_upwards with ω
    dsimp only [Glim]
    by_cases hcond : τ ω < ⊤ ∧ τFin ω ∉ gridAll
    · rw [ite_eq_left hcond]
      exact pathJump_nonneg_of_monotone (hAinc.mono ω) _
    · rw [ite_eq_right hcond]
  have hGlim_zero_ae : ∀ᵐ ω ∂P, Glim ω = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hGlim_nonneg hGlim_int).mp hGlim_zero_int
  have hD_null_each : ∀ d ∈ gridAll, P {ω | τ ω = (d : WithTop ℝ≥0)} = 0 := by
    intro d _
    have hpred : IsPredictableTime 𝓕 P (fun _ : Ω => (d : WithTop ℝ≥0)) :=
      isPredictableTime_const 𝓕 P (d : WithTop ℝ≥0)
    have hzero := hτ.measure_eq_zero (fun _ : Ω => (d : WithTop ℝ≥0)) hpred
    have hset : {ω | (fun _ : Ω => (d : WithTop ℝ≥0)) ω = τ ω ∧ τ ω < ⊤} =
        {ω | τ ω = (d : WithTop ℝ≥0)} := by
      ext ω; constructor
      · intro h; exact h.1.symm
      · intro h; exact ⟨h.symm, by rw [h]; exact WithTop.coe_lt_top d⟩
    rwa [hset] at hzero
  have hD_null : P {ω | τ ω < ⊤ ∧ τFin ω ∈ gridAll} = 0 := by
    have hset : {ω : Ω | τ ω < ⊤ ∧ τFin ω ∈ gridAll} =
        ⋃ d ∈ gridAll, {ω : Ω | τ ω = (d : WithTop ℝ≥0)} := by
      ext ω
      constructor
      · rintro ⟨hlt, hd⟩
        obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
        dsimp only [τFin] at hd
        rw [← hs, WithTop.untopD_coe] at hd
        exact Set.mem_iUnion₂.mpr ⟨s, hd, hs.symm⟩
      · intro hmem
        rcases Set.mem_iUnion₂.mp hmem with ⟨d, hd, hτd⟩
        refine ⟨?_, ?_⟩
        · rw [hτd]; exact WithTop.coe_lt_top d
        · dsimp only [τFin]; rw [hτd, WithTop.untopD_coe]; exact hd
    rw [hset, measure_biUnion_null_iff gridAll_countable]
    intro d hd
    exact hD_null_each d hd
  have hnotD_ae : ∀ᵐ ω ∂P, ¬ (τ ω < ⊤ ∧ τFin ω ∈ gridAll) := by
    rw [ae_iff]
    simpa using hD_null
  filter_upwards [hGlim_zero_ae, hnotD_ae] with ω hG0 hnotD t ht
  have hlt : τ ω < ⊤ := by rw [ht]; exact WithTop.coe_lt_top t
  have hτfin : τFin ω = t := by
    dsimp only [τFin]; rw [ht, WithTop.untopD_coe]
  have hnotmem : τFin ω ∉ gridAll := fun hmem => hnotD ⟨hlt, hmem⟩
  have hcond : τ ω < ⊤ ∧ τFin ω ∉ gridAll := ⟨hlt, hnotmem⟩
  have hGval : Glim ω = pathJump (fun s => A s ω) (τFin ω) := by
    dsimp only [Glim]; rw [ite_eq_left hcond]
  have hzero : pathJump (fun s => A s ω) (τFin ω) = 0 := by
    rw [← hGval, hG0]
  rwa [hτfin] at hzero

end FinalTheorem

end Kallenberg.Internal.Compensator
