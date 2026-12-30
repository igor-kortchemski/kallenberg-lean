/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticIntegrators.IntegratorIntervalMass
public import Kallenberg.Compensator.PredictableTimes
public import Kallenberg.Internal.Discounted.PointCompensator
public import Kallenberg.Internal.BrownianCalculus.MarkedCompensators

/-! # The exponential of the past of a point measure

For a measure `μ` on the half-line and a function `f`, the function `s ↦ exp(-∫_{(0,s)} f dμ)` is
decreasing, and it is a step function when `μ` is a simple point measure. The main results are the
telescoping identity
`exp(-∫_{(0,t]} f dμ) + ∫_{(0,t]} exp(-∫_{(0,s)} f dμ) (1 - e^{-f(s)}) μ(ds) = 1` and a comparison
of the integrals of this integrand with respect to two measures that are close on the intervals. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticIntegrators

/-! ### The past exponential -/

/-- The exponential `exp(-∫_{(0,s)} f dμ)` of the past before `s`. -/
noncomputable def expPast (f : ℝ≥0 → ℝ≥0∞) (μ : Measure ℝ≥0) (s : ℝ≥0) : ℝ :=
  ENNReal.expNeg (∫⁻ r in Set.Ioo 0 s, f r ∂μ)

/-- The past exponential is nonincreasing in time. -/
lemma expPast_antitone (f : ℝ≥0 → ℝ≥0∞) (μ : Measure ℝ≥0) : Antitone (expPast f μ) := by
  intro a b hab
  exact Kallenberg.Internal.PointProcesses.expNeg_anti (lintegral_mono_set (Set.Ioo_subset_Ioo_right hab))

/-- The past exponential is nonnegative. -/
lemma expPast_nonneg (f : ℝ≥0 → ℝ≥0∞) (μ : Measure ℝ≥0) (s : ℝ≥0) : 0 ≤ expPast f μ s :=
  Kallenberg.Internal.PointProcesses.expNeg_nonneg _

/-- The past exponential is at most `1`. -/
lemma expPast_le_one (f : ℝ≥0 → ℝ≥0∞) (μ : Measure ℝ≥0) (s : ℝ≥0) : expPast f μ s ≤ 1 :=
  Kallenberg.Internal.PointProcesses.expNeg_le_one _

/-- The past exponential is `1` at time `0`. -/
lemma expPast_zero (f : ℝ≥0 → ℝ≥0∞) (μ : Measure ℝ≥0) : expPast f μ 0 = 1 := by
  simp [expPast, ENNReal.expNeg]

/-- The past exponential is measurable in time. -/
lemma measurable_expPast (f : ℝ≥0 → ℝ≥0∞) (μ : Measure ℝ≥0) : Measurable (expPast f μ) :=
  (expPast_antitone f μ).measurable

/-- The past exponential with values in `[0, ∞]`. -/
lemma ofReal_expPast (f : ℝ≥0 → ℝ≥0∞) (μ : Measure ℝ≥0) (s : ℝ≥0) :
    ENNReal.ofReal (expPast f μ s) = Kallenberg.Internal.PointProcesses.expNegENN (∫⁻ r in Set.Ioo 0 s, f r ∂μ) :=
  (Kallenberg.Internal.PointProcesses.expNegENN_eq_ofReal_expNeg _).symm

/-- A boundedly finite measure on the half-line has countably many atoms. -/
lemma countable_atoms_of_isBoundedlyFinite {μ : Measure ℝ≥0} (hμ : μ.IsBoundedlyFinite) :
    μ.atoms.Countable := by
  have : SigmaFinite μ := Measure.sigmaFinite_of_isBoundedlyFinite μ
  exact Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) (As := fun x : ℝ≥0 => {x})
    (fun x => measurableSet_singleton x) fun x y hxy => Set.disjoint_singleton.2 hxy

/-- For Lebesgue almost every `s`, the integrals of `F` over `(0, s)` and `(0, s]` have the same
exponential. -/
lemma ae_expPast_eq_expNeg_setLIntegral_Ioc {μ : Measure ℝ≥0} (hμ : μ.IsBoundedlyFinite) (F : ℝ≥0 → ℝ≥0∞) :
    ∀ᵐ s ∂lebesgueNNReal, expPast F μ s = ENNReal.expNeg (∫⁻ r in Set.Ioc 0 s, F r ∂μ) := by
  have : NullSingletonClass lebesgueNNReal := ⟨fun x => Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton x⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1
    ((countable_atoms_of_isBoundedlyFinite hμ).measure_zero lebesgueNNReal)] with s hs
  have hμs : μ {s} = 0 := by_contra fun hne => hs (show s ∈ μ.atoms from pos_iff_ne_zero.2 hne)
  rw [expPast, setLIntegral_congr (Ioo_ae_eq_Ioc' hμs)]

/-! ### The telescoping identity -/

/-- The integrand `exp(-∫_{(0,s)} f dμ) (1 - e^{-f(s)})` of the telescoping identity: it is the drop
at `s` of the exponential `exp(-∫_{(0,s]} f dμ)` when `μ` has a unit atom at `s`. -/
noncomputable def expDrop (f : ℝ≥0 → ℝ≥0) (μ : Measure ℝ≥0) (s : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (expPast (fun r => (f r : ℝ≥0∞)) μ s) * ENNReal.oneSubExpNeg (f s : ℝ≥0∞)

/-- The integrand of the telescoping identity is at most `1`. -/
lemma expDrop_le_one (f : ℝ≥0 → ℝ≥0) (μ : Measure ℝ≥0) (s : ℝ≥0) : expDrop f μ s ≤ 1 :=
  mul_le_one' (ENNReal.ofReal_le_one.mpr (expPast_le_one _ μ s)) (Kallenberg.Internal.PointProcesses.oneSubExpNeg_le_one _)

/-- If `ξ` has a compensator, then the integrand of the telescoping identity is a predictable
process. -/
lemma measurable_predictable_expDrop {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
    {ξ η : Ω → Measure ℝ≥0} (h : IsTimeCompensator 𝓕 P ξ η) {f : ℝ≥0 → ℝ≥0}
    (hf : IsSimpleOver intervalSets f) :
    Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω => expDrop f (ξ p.2) p.1 := by
  simp only [expDrop, ofReal_expPast]
  exact (Kallenberg.Internal.BrownianCalculus.continuous_expNegENN.measurable.comp
    (measurable_predictable_setLIntegral_Ioo_of_isSimpleOver h hf)).mul
      ((Kallenberg.Internal.PointProcesses.measurable_oneSubExpNeg.comp
        (measurable_of_isSimpleOver_intervalSets hf).coe_nnreal_ennreal).comp
          (Kallenberg.Internal.Discounted.measurable_fst_predictable 𝓕))

/-- Telescoping identity for the exponential of the integral over `(0, t]` with respect to a simple
point measure. -/
private lemma expNegENN_add_setLIntegral_eq_one
    {μ : Measure ℝ≥0} (hμsimple : μ.IsSimplePointMeasure)
    {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) (t : ℝ≥0)
    (hfin_t : μ (Set.Ioc 0 t) < ∞) :
    Kallenberg.Internal.PointProcesses.expNegENN (∫⁻ s in Set.Ioc 0 t, f s ∂μ) +
      ∫⁻ s in Set.Ioc 0 t, Kallenberg.Internal.PointProcesses.expNegENN (∫⁻ r in Set.Ioo 0 s, f r ∂μ) *
        ENNReal.oneSubExpNeg (f s) ∂μ = 1 := by
  classical
  let μt : Measure ℝ≥0 := μ.restrict (Set.Ioc 0 t)
  have hμtsimple : μt.IsSimplePointMeasure := Kallenberg.Internal.PointProcesses.isSimplePointMeasure_restrict measurableSet_Ioc hμsimple
  have hμtfin : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr hfin_t.ne
  have hμtbf : μt.IsBoundedlyFinite := inferInstance
  obtain ⟨n, hn⟩ := hμsimple.1 (Set.Ioc 0 t) measurableSet_Ioc
    ((Metric.isBounded_Icc (0 : ℝ≥0) t).subset Set.Ioc_subset_Icc_self)
  have huniv : μt Set.univ = (n : ℝ≥0∞) := by simpa [μt] using hn
  obtain ⟨x, hxinj, hxsum⟩ :=
    Kallenberg.Internal.PointProcesses.exists_fin_sum_dirac_of_isSimplePointMeasure hμtbf hμtsimple huniv
  let F : ℝ≥0 × Unit → ℝ≥0∞ := fun p => if p.1 ∈ Set.Ioc 0 t then f p.1 else 0
  have hFm : Measurable F := by
    have h1 : Measurable fun p : ℝ≥0 × Unit => f p.1 := hf.comp measurable_fst
    have h2 : MeasurableSet {p : ℝ≥0 × Unit | p.1 ∈ Set.Ioc 0 t} :=
      measurable_fst measurableSet_Ioc
    exact Measurable.ite h2 h1 measurable_const
  let z : Fin n → ℝ≥0 × Unit := fun i => (x i, ())
  have hz : Function.Injective fun i => (z i).1 := hxinj
  let ξ' : Measure (ℝ≥0 × Unit) := Measure.sum fun i : Fin n => Measure.dirac (z i)
  have hξ'fin : IsFiniteMeasure ξ' := by
    refine ⟨?_⟩
    simp [ξ']
  have hfin : ∫⁻ p, ENNReal.oneSubExpNeg (F p) ∂ξ' ≠ ∞ := by
    have hle : ∫⁻ p, ENNReal.oneSubExpNeg (F p) ∂ξ' ≤ ξ' Set.univ := by
      calc ∫⁻ p, ENNReal.oneSubExpNeg (F p) ∂ξ'
          ≤ ∫⁻ p, (1 : ℝ≥0∞) ∂ξ' := lintegral_mono fun p => Kallenberg.Internal.PointProcesses.oneSubExpNeg_le_one _
        _ = ξ' Set.univ := lintegral_one
    exact ne_of_lt (lt_of_le_of_lt hle hξ'fin.measure_univ_lt_top)
  have hν : ∀ r : ℝ≥0, (0 : Measure (ℝ≥0 × Unit)) ({r} ×ˢ Set.univ) = 0 := by simp
  have hνfin : ∫⁻ p, ENNReal.oneSubExpNeg (F p) ∂(0 : Measure (ℝ≥0 × Unit)) ≠ ∞ := by simp
  have hmain := Kallenberg.Internal.BrownianCalculus.expNegENN_lintegral_mul_expENN_add_lintegral_eq
    (K := Unit) (ν := 0) hz hFm (ξ := ξ') rfl hfin hν hνfin
  simp [Kallenberg.Internal.BrownianCalculus.expENN] at hmain
  have hξ'eq : ξ' = μt.map (fun s : ℝ≥0 => (s, ())) := by
    rw [hxsum]
    simp only [ξ']
    rw [Measure.sum_fintype]
    ext B hB
    rw [Measure.map_apply measurable_prodMk_right hB]
    simp only [Measure.finsetSum_apply, Measure.dirac_apply, Set.indicator_apply, Set.mem_preimage]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : (x i, ()) ∈ B <;> simp [z, h]
  have hFint : ∫⁻ p, F p ∂ξ' = ∫⁻ s in Set.Ioc 0 t, f s ∂μ := by
    rw [hξ'eq, lintegral_map hFm measurable_prodMk_right]
    have hfun : (fun s : ℝ≥0 => F (s, ())) = (Set.Ioc 0 t).indicator f := by
      funext s
      by_cases hs : s ∈ Set.Ioc 0 t
      · rw [Set.indicator_of_mem hs]
        dsimp only [F]
        exact ite_eq_left hs
      · rw [Set.indicator_of_notMem hs]
        dsimp only [F]
        exact ite_eq_right hs
    rw [hfun]
    have hae : (fun s : ℝ≥0 => (Set.Ioc 0 t).indicator f s) =ᵐ[μt] f := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact Set.indicator_of_mem hs f
    rw [lintegral_congr_ae hae]
  have hinner : ∀ s ∈ Set.Ioc 0 t,
      ∫⁻ q in {q : ℝ≥0 × Unit | q.1 < s}, F q ∂ξ' = ∫⁻ r in Set.Ioo 0 s, f r ∂μ := by
    intro s hs
    rw [hξ'eq]
    rw [setLIntegral_map (s := {q : ℝ≥0 × Unit | q.1 < s})
      (measurable_fst measurableSet_Iio) hFm measurable_prodMk_right]
    have hset : (fun r : ℝ≥0 => (r, ())) ⁻¹' {q : ℝ≥0 × Unit | q.1 < s} = Set.Iio s := by
      ext r; simp
    rw [hset]
    have hfun : (fun r : ℝ≥0 => F (r, ())) = (Set.Ioc 0 t).indicator f := by
      funext r
      by_cases hr : r ∈ Set.Ioc 0 t
      · rw [Set.indicator_of_mem hr]
        dsimp only [F]
        exact ite_eq_left hr
      · rw [Set.indicator_of_notMem hr]
        dsimp only [F]
        exact ite_eq_right hr
    rw [hfun, setLIntegral_indicator measurableSet_Ioc]
    have hset_inter : Set.Ioc 0 t ∩ Set.Iio s = Set.Ioo 0 s := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
      constructor
      · rintro ⟨⟨h0, hrt⟩, hrs⟩; exact ⟨h0, hrs⟩
      · rintro ⟨h0, hrs⟩; exact ⟨⟨h0, le_trans hrs.le hs.2⟩, hrs⟩
    rw [hset_inter]
    change ∫⁻ r, f r ∂(μ.restrict (Set.Ioc 0 t)).restrict (Set.Ioo 0 s) =
      ∫⁻ r, f r ∂μ.restrict (Set.Ioo 0 s)
    rw [Measure.restrict_restrict (μ := μ) (s := Set.Ioo 0 s) (t := Set.Ioc 0 t) measurableSet_Ioo]
    have hsub : Set.Ioo (0 : ℝ≥0) s ⊆ Set.Ioc 0 t := by
      intro r hr; exact ⟨hr.1, le_trans hr.2.le hs.2⟩
    rw [Set.inter_eq_left.mpr hsub]

  have hcum_eq : ∀ p : ℝ≥0 × Unit,
      ∫⁻ q in {q : ℝ≥0 × Unit | q.1 < p.1}, F q ∂ξ' =
        ∑ i : Fin n, if (z i).1 < p.1 then F (z i) else 0 := by
    intro p
    simp only [ξ', Measure.sum_fintype]
    have hmeas_set : MeasurableSet {q : ℝ≥0 × Unit | q.1 < p.1} :=
      measurable_fst measurableSet_Iio
    rw [← lintegral_indicator hmeas_set]
    rw [lintegral_finsetSum_measure]
    apply Finset.sum_congr rfl
    intro i _
    rw [lintegral_dirac]
    by_cases h : (z i).1 < p.1 <;> simp [z, h]
  have hcum_meas : Measurable fun p : ℝ≥0 × Unit =>
      ∫⁻ q in {q : ℝ≥0 × Unit | q.1 < p.1}, F q ∂ξ' := by
    have heq : (fun p : ℝ≥0 × Unit => ∫⁻ q in {q : ℝ≥0 × Unit | q.1 < p.1}, F q ∂ξ') =
        fun p => ∑ i : Fin n, if (z i).1 < p.1 then F (z i) else 0 := funext hcum_eq
    rw [heq]
    refine Finset.measurable_sum _ fun i _ => ?_
    have hset : MeasurableSet {p : ℝ≥0 × Unit | (z i).1 < p.1} :=
      measurable_fst measurableSet_Ioi
    exact Measurable.ite hset measurable_const measurable_const
  have hGmeas : Measurable fun p : ℝ≥0 × Unit =>
      Kallenberg.Internal.PointProcesses.expNegENN (∫⁻ q in {q : ℝ≥0 × Unit | q.1 < p.1}, F q ∂ξ') *
        ENNReal.oneSubExpNeg (F p) :=
    (Kallenberg.Internal.BrownianCalculus.continuous_expNegENN.measurable.comp hcum_meas).mul
      (Kallenberg.Internal.PointProcesses.measurable_oneSubExpNeg.comp hFm)
  have hGmeas_map : Measurable fun p : ℝ≥0 × Unit =>
      Kallenberg.Internal.PointProcesses.expNegENN
        (∫⁻ q in {q : ℝ≥0 × Unit | q.1 < p.1}, F q ∂Measure.map (fun s : ℝ≥0 => (s, ())) μt) *
        ENNReal.oneSubExpNeg (F p) := by
    rw [← hξ'eq]
    exact hGmeas
  have hGint : ∫⁻ p, Kallenberg.Internal.PointProcesses.expNegENN
        (∫⁻ q in {q : ℝ≥0 × Unit | q.1 < p.1}, F q ∂ξ') * ENNReal.oneSubExpNeg (F p) ∂ξ' =
      ∫⁻ s in Set.Ioc 0 t, Kallenberg.Internal.PointProcesses.expNegENN (∫⁻ r in Set.Ioo 0 s, f r ∂μ) *
        ENNReal.oneSubExpNeg (f s) ∂μ := by
    rw [hξ'eq, lintegral_map hGmeas_map measurable_prodMk_right]
    have hae : (fun s : ℝ≥0 => Kallenberg.Internal.PointProcesses.expNegENN
          (∫⁻ q in {q : ℝ≥0 × Unit | q.1 < (s, ()).1},
            F q ∂Measure.map (fun r : ℝ≥0 => (r, ())) μt) *
          ENNReal.oneSubExpNeg (F (s, ()))) =ᵐ[μt]
        fun s => Kallenberg.Internal.PointProcesses.expNegENN (∫⁻ r in Set.Ioo 0 s, f r ∂μ) *
          ENNReal.oneSubExpNeg (f s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [← hξ'eq]
      rw [hinner s hs]
      have hFs : F (s, ()) = f s := by
        dsimp only [F]
        exact ite_eq_left hs
      rw [hFs]
    rw [lintegral_congr_ae hae]
  rw [hFint, hGint] at hmain
  exact hmain

/-- Telescoping identity:
`exp(-∫_{(0,t]} f dμ) + ∫_{(0,t]} exp(-∫_{(0,s)} f dμ) (1 - e^{-f(s)}) μ(ds) = 1` for a simple point
measure `μ`. -/
lemma expNegENN_add_setLIntegral_expDrop {μ : Measure ℝ≥0} (hμ : μ.IsSimplePointMeasure)
    (hbf : μ.IsBoundedlyFinite) {f : ℝ≥0 → ℝ≥0} (hf : Measurable f) (t : ℝ≥0) :
    Kallenberg.Internal.PointProcesses.expNegENN (∫⁻ s in Set.Ioc 0 t, (f s : ℝ≥0∞) ∂μ) +
      ∫⁻ s in Set.Ioc 0 t, expDrop f μ s ∂μ = 1 := by
  simpa only [expDrop, ofReal_expPast] using expNegENN_add_setLIntegral_eq_one hμ hf.coe_nnreal_ennreal t
    (hbf.measure_lt_top_of_isBounded (Metric.isBounded_Ioc 0 t))

/-! ### Superlevel sets of the past exponential -/

/-- The past exponential of a simple point measure is constant on an interval that ends at a given
time. -/
private lemma exists_forall_mem_Ioc_expPast_eq {μ : Measure ℝ≥0} (hμsimple : μ.IsSimplePointMeasure)
    (hμbf : μ.IsBoundedlyFinite) {f : ℝ≥0 → ℝ≥0∞} (u : ℝ≥0) (hu : 0 < u) :
    ∃ t < u, ∀ x ∈ Set.Ioc t u, expPast f μ x = expPast f μ u := by
  classical
  have hμeq : μ = Measure.count.restrict μ.atoms := by
    have hspec := Kallenberg.Internal.PointProcesses.simpleVersion_spec (S := ℝ≥0) hμsimple.1
    have hsv : μ.simpleVersion = μ := hspec.2.2.2 hμsimple
    exact hsv.symm.trans hspec.1
  let A : Set ℝ≥0 := μ.atoms ∩ Set.Ioo 0 u
  have hAfin : A.Finite := by
    have hfin_u : μ (Set.Ioo 0 u) < ∞ := by
      have hmono : μ (Set.Ioo 0 u) ≤ μ (Set.Ioc 0 u) :=
        measure_mono (fun y hy => ⟨hy.1, hy.2.le⟩)
      have hb : Bornology.IsBounded (Set.Ioc (0 : ℝ≥0) u) :=
        (Metric.isBounded_Icc (0 : ℝ≥0) u).subset Set.Ioc_subset_Icc_self
      exact lt_of_le_of_lt hmono (hμbf.measure_lt_top_of_isBounded hb)
    have hcnt : Measure.count A < ∞ := by
      have : Measure.count A = μ (Set.Ioo 0 u) := by
        conv_rhs => rw [hμeq]
        rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_comm]
      rw [this]; exact hfin_u
    exact Measure.count_apply_lt_top.mp hcnt
  have hnull_of_no_atom : ∀ t x : ℝ≥0, t < x → x ≤ u →
      (∀ y ∈ Set.Ioo t u, y ∉ μ.atoms) →
      expPast f μ x = expPast f μ u := by
    intro t x htx hxu hno
    have hdiff : μ (Set.Ioo 0 u \ Set.Ioo 0 x) = 0 := by
      rw [hμeq, Measure.restrict_apply (measurableSet_Ioo.diff measurableSet_Ioo)]
      have hempty : (Set.Ioo 0 u \ Set.Ioo 0 x) ∩ μ.atoms = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro y hy
        rw [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_Ioo] at hy
        rcases hy with ⟨⟨⟨h0, hyu⟩, hnotx⟩, hyatom⟩
        have hxy : x ≤ y := by
          by_contra hlt
          exact hnotx ⟨h0, lt_of_not_ge hlt⟩
        exact hno y ⟨lt_of_lt_of_le htx hxy, hyu⟩ hyatom
      rw [hempty]
      simp
    have hunion : Set.Ioo 0 u = Set.Ioo 0 x ∪ (Set.Ioo 0 u \ Set.Ioo 0 x) := by
      ext y
      simp only [Set.mem_union, Set.mem_sdiff]
      constructor
      · intro hy
        by_cases h : y ∈ Set.Ioo 0 x
        · exact Or.inl h
        · exact Or.inr ⟨hy, h⟩
      · rintro (h | ⟨hy, -⟩)
        · exact Set.Ioo_subset_Ioo_right hxu h
        · exact hy
    have hdisj : Disjoint (Set.Ioo (0:ℝ≥0) x) (Set.Ioo 0 u \ Set.Ioo 0 x) :=
      disjoint_sdiff_self_right
    have hmeas_diff : MeasurableSet (Set.Ioo (0:ℝ≥0) u \ Set.Ioo 0 x) :=
      measurableSet_Ioo.diff measurableSet_Ioo
    have hlin : ∫⁻ r in Set.Ioo 0 u, f r ∂μ =
        ∫⁻ r in Set.Ioo 0 x, f r ∂μ + ∫⁻ r in Set.Ioo 0 u \ Set.Ioo 0 x, f r ∂μ := by
      conv_lhs => rw [hunion]
      rw [lintegral_union hmeas_diff hdisj]
    have hzero_int : ∫⁻ r in Set.Ioo 0 u \ Set.Ioo 0 x, f r ∂μ = 0 :=
      setLIntegral_measure_zero _ _ hdiff
    rw [expPast, expPast, hlin, hzero_int, add_zero]
  by_cases hAne : A.Nonempty
  · obtain ⟨t0, ht0A, ht0max⟩ := hAfin.exists_maximal hAne
    have ht0u : t0 < u := ht0A.2.2
    refine ⟨t0, ht0u, fun x hx => ?_⟩
    refine hnull_of_no_atom t0 x hx.1 hx.2 ?_
    intro y hy hyatom
    have hyA : y ∈ A := ⟨hyatom, ⟨lt_of_le_of_lt (show (0:ℝ≥0) ≤ t0 from zero_le) hy.1, hy.2⟩⟩
    exact not_lt_of_ge (ht0max hyA hy.1.le) hy.1
  · refine ⟨0, hu, fun x hx => ?_⟩
    refine hnull_of_no_atom 0 x hx.1 hx.2 ?_
    intro y hy hyatom
    exact hAne ⟨y, ⟨hyatom, hy⟩⟩

/-- A superlevel set of the past exponential of a simple point measure, cut at `b`, is an interval
`[0, u]`. -/
private lemma exists_Iic_inter_superlevel_expPast_eq_Iic {μ : Measure ℝ≥0} (hμsimple : μ.IsSimplePointMeasure)
    (hμbf : μ.IsBoundedlyFinite) {f : ℝ≥0 → ℝ≥0∞} (b : ℝ≥0) {r : ℝ} (hr : r < 1) :
    ∃ u, Set.Iic b ∩ {s : ℝ≥0 | r < expPast f μ s} = Set.Iic u := by
  let E : Set ℝ≥0 := Set.Iic b ∩ {s : ℝ≥0 | r < expPast f μ s}
  have h0mem : (0 : ℝ≥0) ∈ E := by
    refine ⟨?_, ?_⟩
    · change (0 : ℝ≥0) ≤ b
      exact zero_le
    · change r < expPast f μ 0
      rw [expPast_zero]
      exact hr
  have hne : E.Nonempty := ⟨0, h0mem⟩
  have hbdd : BddAbove E := ⟨b, fun x hx => hx.1⟩
  let u := sSup E
  have hub : u ≤ b := by
    change sSup E ≤ b
    exact csSup_le hne (fun x hx => hx.1)
  have huE : u ∈ E := by
    by_cases hu0 : u = 0
    · rwa [hu0]
    · have hu_pos : 0 < u := pos_iff_ne_zero.mpr hu0
      have hbelow : ∀ x ∈ Set.Ioo 0 u, r < expPast f μ x := by
        intro x hx
        obtain ⟨y, hyE, hxy⟩ : ∃ y ∈ E, x < y := by
          by_contra h
          push Not at h
          have : u ≤ x := by
            change sSup E ≤ x
            exact csSup_le hne (fun y hy => h y hy)
          exact not_lt_of_ge this hx.2
        exact lt_of_lt_of_le hyE.2 (expPast_antitone f μ hxy.le)
      obtain ⟨t, htu, htconst⟩ := exists_forall_mem_Ioc_expPast_eq hμsimple hμbf (f := f) u hu_pos
      have hmax : max (0 : ℝ≥0) t < u := max_lt hu_pos htu
      obtain ⟨x, hxmax, hxu⟩ := exists_between hmax
      have hxE : r < expPast f μ x :=
        hbelow x ⟨lt_of_le_of_lt (le_max_left 0 t) hxmax, hxu⟩
      have hxconst : expPast f μ x = expPast f μ u :=
        htconst x ⟨lt_of_le_of_lt (le_max_right 0 t) hxmax, hxu.le⟩
      by_contra hnot
      have hle : expPast f μ u ≤ r := not_lt.mp (fun h => hnot ⟨hub, h⟩)
      rw [← hxconst] at hle
      exact not_lt_of_ge hle hxE
  refine ⟨u, ?_⟩
  apply Set.Subset.antisymm
  · intro x hx
    change x ≤ sSup E
    exact le_csSup hbdd hx
  · intro x hx
    by_cases hxu : x = u
    · rw [hxu]; exact huE
    · have hlt : x < u := lt_of_le_of_ne hx hxu
      obtain ⟨y, hyE, hxy⟩ : ∃ y ∈ E, x < y := by
        by_contra h
        push Not at h
        have : u ≤ x := by
          change sSup E ≤ x
          exact csSup_le hne (fun y hy => h y hy)
        exact not_lt_of_ge this hlt
      exact ⟨le_trans hx hub, lt_of_lt_of_le hyE.2 (expPast_antitone f μ hxy.le)⟩

/-! ### Comparison of the integrals with respect to two measures -/

/-- If the masses of the intervals contained in `[0, T]` for `ν₁` exceed those for `ν₂` by at most
`δ`, then the same holds for the integrals over these intervals of the past exponential of a simple
point measure. -/
lemma setLIntegral_expPast_le_add {μ : Measure ℝ≥0} (hμsimple : μ.IsSimplePointMeasure)
    (hμbf : μ.IsBoundedlyFinite) (F : ℝ≥0 → ℝ≥0∞) {ν₁ ν₂ : Measure ℝ≥0} {T : ℝ≥0} {δ : ℝ≥0∞}
    (hν : ∀ J ∈ intervalSets, J ⊆ Set.Iic T → ν₁ J ≤ ν₂ J + δ)
    {B : Set ℝ≥0} (hB : B ∈ intervalSets) (hBT : B ⊆ Set.Iic T) :
    (∫⁻ s in B, ENNReal.ofReal (expPast F μ s) ∂ν₁) ≤ (∫⁻ s in B, ENNReal.ofReal (expPast F μ s) ∂ν₂) + δ := by
  have hZ := measurable_expPast F μ
  have hlayer (ν : Measure ℝ≥0) : (∫⁻ s in B, ENNReal.ofReal (expPast F μ s) ∂ν) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ν ({s | r < expPast F μ s} ∩ B) := by
    rw [lintegral_eq_lintegral_meas_lt (ν.restrict B) (Eventually.of_forall (expPast_nonneg F μ)) hZ.aemeasurable]
    exact lintegral_congr fun r => Measure.restrict_apply (hZ measurableSet_Ioi)
  have hpoint (r : ℝ) (hr : r ∈ Set.Ioi (0 : ℝ)) : ν₁ ({s | r < expPast F μ s} ∩ B) ≤
      ν₂ ({s | r < expPast F μ s} ∩ B) + (Set.Ioo (0 : ℝ) 1).indicator (fun _ => δ) r := by
    rcases lt_or_ge r 1 with hr1 | hr1
    · rw [Set.indicator_of_mem (show r ∈ Set.Ioo (0 : ℝ) 1 from ⟨hr, hr1⟩)]
      obtain ⟨u, hu⟩ := exists_Iic_inter_superlevel_expPast_eq_Iic hμsimple hμbf (f := F) T hr1
      have hset : {s | r < expPast F μ s} ∩ B = Set.Iic u ∩ B := by
        rw [← hu, Set.inter_comm (Set.Iic T), Set.inter_assoc, Set.inter_eq_right.2 hBT]
      rw [hset]
      exact hν _ (isSetSemiring_intervalSets.inter_mem _ (mem_intervalSets_iff.2 (Or.inl ⟨u, rfl⟩)) _ hB)
        (Set.inter_subset_right.trans hBT)
    · have hset : {s | r < expPast F μ s} = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun s hs => not_lt_of_ge ((expPast_le_one F μ s).trans hr1) hs
      simp [hset]
  have hmeas : Measurable fun r : ℝ => ν₂ ({s | r < expPast F μ s} ∩ B) :=
    Antitone.measurable fun r r' hrr' => measure_mono (Set.inter_subset_inter_left B fun s hs => lt_of_le_of_lt hrr' hs)
  rw [hlayer ν₁, hlayer ν₂]
  refine (setLIntegral_mono' measurableSet_Ioi hpoint).trans ?_
  rw [lintegral_add_left hmeas, setLIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_left.2 (Set.Ioo_subset_Ioi_self), setLIntegral_const, Real.volume_Ioo]
  simp

/-- If the masses of the intervals contained in `[0, T]` for `ν₁` exceed those for `ν₂` by at most
`δ`, then the integral over `(0, t]`, `t ≤ T`, of the integrand of the telescoping identity for `ν₁`
exceeds the one for `ν₂` by at most `n δ`, where `n` is the number of terms in a decomposition of
`1 - e^{-f}` into indicators of intervals. -/
lemma setLIntegral_expDrop_le_add {μ : Measure ℝ≥0} (hμsimple : μ.IsSimplePointMeasure)
    (hμbf : μ.IsBoundedlyFinite) {f : ℝ≥0 → ℝ≥0} {D : Finset (Set ℝ≥0)} {γ : Set ℝ≥0 → ℝ≥0∞}
    (hD : ∀ J ∈ D, J ∈ intervalSets)
    (hdecomp : ∀ s, ENNReal.oneSubExpNeg (f s : ℝ≥0∞) = ∑ J ∈ D, J.indicator (fun _ => γ J) s)
    {ν₁ ν₂ : Measure ℝ≥0} {T : ℝ≥0} {δ : ℝ≥0∞}
    (hν : ∀ J ∈ intervalSets, J ⊆ Set.Iic T → ν₁ J ≤ ν₂ J + δ) {t : ℝ≥0} (htT : t ≤ T) :
    (∫⁻ s in Set.Ioc 0 t, expDrop f μ s ∂ν₁) ≤ (∫⁻ s in Set.Ioc 0 t, expDrop f μ s ∂ν₂) + D.card * δ := by
  have hsum (ν : Measure ℝ≥0) := setLIntegral_Ioc_mul_eq_sum (μ := ν)
    (measurable_expPast (fun r => (f r : ℝ≥0∞)) μ).ennreal_ofReal
    (fun J hJ => measurableSet_of_mem_intervalSets (hD J hJ)) hdecomp t
  simp only [expDrop, hsum]
  rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun J hJ => ?_
  rcases J.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · simp
  · have hγ : γ J ≤ 1 := by
      refine le_trans ?_ (Kallenberg.Internal.PointProcesses.oneSubExpNeg_le_one (f s : ℝ≥0∞))
      rw [hdecomp s, ← Set.indicator_of_mem hs fun _ => γ J]
      exact Finset.single_le_sum (f := fun K : Set ℝ≥0 => K.indicator (fun _ => γ K) s) (fun _ _ => zero_le) hJ
    have hle := setLIntegral_expPast_le_add hμsimple hμbf (fun r => (f r : ℝ≥0∞)) hν
      (isSetSemiring_intervalSets.inter_mem _ (mem_intervalSets_iff.2 (Or.inr ⟨0, t, rfl⟩)) J (hD J hJ))
      fun x hx => hx.1.2.trans htT
    refine (mul_le_mul_right hle (γ J)).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left' hγ)

/-- If a nondecreasing path `A` is at distance at most `ε` from the identity on `[0, T]`, then its
measure and the Lebesgue measure differ by at most `2 ε` on the intervals contained in `[0, T]`. -/
lemma pathMeasure_compare_lebesgueNNReal {A : ℝ≥0 → ℝ} (hAmono : Monotone A) (hArc : IsRightContinuous A)
    {T : ℝ≥0} {ε : ℝ} (hε : 0 ≤ ε) (hgood : ∀ s ≤ T, |A s - s| ≤ ε)
    {J : Set ℝ≥0} (hJ : J ∈ intervalSets) (hJT : J ⊆ Set.Iic T) :
    pathMeasure A J ≤ lebesgueNNReal J + ENNReal.ofReal (2 * ε) ∧
      lebesgueNNReal J ≤ pathMeasure A J + ENNReal.ofReal (2 * ε) := by
  have hspec := Kallenberg.Internal.Compensator.pathMeasure_spec hAmono hArc
  have key {x y : ℝ} (hy : 0 ≤ y) (h : x - y ≤ 2 * ε) :
      ENNReal.ofReal x ≤ ENNReal.ofReal y + ENNReal.ofReal (2 * ε) := by
    rw [← ENNReal.ofReal_add hy (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hIoc {a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) :
      pathMeasure A (Set.Ioc a b) ≤ lebesgueNNReal (Set.Ioc a b) + ENNReal.ofReal (2 * ε) ∧
        lebesgueNNReal (Set.Ioc a b) ≤ pathMeasure A (Set.Ioc a b) + ENNReal.ofReal (2 * ε) := by
    have hleb : lebesgueNNReal (Set.Ioc a b) = ENNReal.ofReal ((b : ℝ) - a) := by
      rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc, ← ENNReal.coe_sub, ← ENNReal.ofReal_coe_nnreal,
        NNReal.coe_sub hab]
    have h1 := abs_le.1 (hgood b hbT)
    have h2 := abs_le.1 (hgood a (hab.trans hbT))
    rw [hspec.1 a b, hleb]
    exact ⟨key (sub_nonneg.2 (NNReal.coe_le_coe.2 hab)) (by linarith),
      key (sub_nonneg.2 (hAmono hab)) (by linarith)⟩
  rcases mem_intervalSets_iff.1 hJ with ⟨b, rfl⟩ | ⟨a, b, rfl⟩
  · have hset {ν : Measure ℝ≥0} (h0 : ν {0} = 0) : ν (Set.Iic b) = ν (Set.Ioc 0 b) := by
      rw [← Set.Icc_bot, bot_eq_zero]
      exact (measure_congr (Ioc_ae_eq_Icc' h0)).symm
    have h0 : pathMeasure A {0} = 0 := by
      rw [hspec.2.1 0, Kallenberg.Internal.Compensator.pathJump_zero, ENNReal.ofReal_zero]
    rw [hset h0, hset (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0)]
    exact hIoc zero_le (hJT Set.self_mem_Iic)
  · rcases lt_or_ge a b with hab | hab
    · exact hIoc hab.le (hJT ⟨hab, le_rfl⟩)
    · simp [Set.Ioc_eq_empty (not_lt.2 hab)]

end Kallenberg.Internal.StochasticIntegrators
