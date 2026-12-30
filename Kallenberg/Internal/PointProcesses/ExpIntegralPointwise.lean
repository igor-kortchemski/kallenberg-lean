/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.Poisson
public import Kallenberg.Internal.Discounted.OrthogonalTimes
public import Kallenberg.Internal.PointProcesses.GoodVersionAndMassProcess
public import Kallenberg.Internal.PointProcesses.LocalIntegrableExpLeftLim
public import Kallenberg.Internal.PointProcesses.StationaryPoissonCriteria

/-! # ExpIntegralPointwise

Pointwise evaluation of the integral of the exponential of the left limit of the mass process of a
time random measure. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-- For a finite linearly ordered set `F`, the sum of `q^(#{a ∈ F : a < r})` over `r ∈ F` is the
geometric sum `∑_{i<|F|} q^i`. -/
private lemma sum_pow_filter_lt {α : Type*} [LinearOrder α] [DecidableEq α] (F : Finset α)
    (q : ℝ) :
    ∑ r ∈ F, q ^ (F.filter (fun a => a < r)).card =
      ∑ i ∈ Finset.range F.card, q ^ i := by
  induction F using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
      have ha_notin : a ∉ s := fun h => (lt_irrefl a) (hlt a h)
      have hfilter : ∀ r ∈ s, (insert a s).filter (fun x => x < r) =
          s.filter (fun x => x < r) := by
        intro r hr
        ext x
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hxa, hxr⟩
          rcases hxa with hxa | hxs
          · rw [hxa] at hxr
            exact absurd hxr (not_lt_of_ge (hlt r hr).le)
          · exact ⟨hxs, hxr⟩
        · rintro ⟨hxs, hxr⟩
          exact ⟨Or.inr hxs, hxr⟩
      have hfilter_a : (insert a s).filter (fun x => x < a) = s := by
        ext x
        rw [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hxa, hxlt⟩
          rcases hxa with hxa | hxs
          · rw [hxa] at hxlt
            exact absurd hxlt (lt_irrefl a)
          · exact hxs
        · intro hxs
          exact ⟨Or.inr hxs, hlt x hxs⟩
      rw [Finset.sum_insert ha_notin]
      rw [Finset.sum_congr rfl (fun r hr => by rw [hfilter r hr])]
      rw [hfilter_a, ih]
      rw [Finset.card_insert_of_notMem ha_notin, Finset.sum_range_succ, add_comm]

/-- Pointwise telescoping identity for a simple point measure: integrating `e^{-u X_{r-}}` with
respect to the jump measure gives the increment of `e^{-u X_r}`. -/
private lemma exp_leftLim_integral_eq_pointwise {Ω : Type*} {m : MeasurableSpace Ω}
    {η : Ω → Measure ℝ≥0} (hη : IsTimeRandomMeasure η)
    (hsimple : ∀ ω, (η ω).IsSimplePointMeasure) (ω : Ω)
    (s t : ℝ≥0) (hst : s ≤ t) (u : ℝ) :
    (Real.exp (-u) - 1) * (∫ r in Set.Ioc s t,
        Real.exp (-u * Function.leftLim (fun q : ℝ≥0 => massProcess η q ω) r) ∂η ω)
      = Real.exp (-u * massProcess η t ω) - Real.exp (-u * massProcess η s ω) := by
  classical
  let μ : Measure ℝ≥0 := η ω
  have hμsimple : μ.IsSimplePointMeasure := hsimple ω
  have hμpoint : μ.IsPointMeasure := hμsimple.1
  have hμeq : μ = Measure.count.restrict μ.atoms := by
    have hspec := Kallenberg.Internal.PointProcesses.simpleVersion_spec (S := ℝ≥0) hμpoint
    have hsv : μ.simpleVersion = μ := hspec.2.2.2 hμsimple
    exact hsv.symm.trans hspec.1
  have hfin (a b : ℝ≥0) : (μ.atoms ∩ Set.Ioc a b).Finite := by
    obtain ⟨n, hn⟩ := hμpoint (Set.Ioc a b) measurableSet_Ioc (Metric.isBounded_Ioc a b)
    have hcnt : Measure.count (μ.atoms ∩ Set.Ioc a b) < ∞ := by
      have hc : Measure.count (μ.atoms ∩ Set.Ioc a b) = μ (Set.Ioc a b) := by
        conv_rhs => rw [hμeq]
        rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_comm]
      rw [hc, hn]
      exact ENNReal.natCast_lt_top n
    exact Measure.count_apply_lt_top.mp hcnt
  let AsFin : Finset ℝ≥0 := (hfin 0 s).toFinset
  let FFin : Finset ℝ≥0 := (hfin s t).toFinset
  have hAs_coe : (AsFin : Set ℝ≥0) = μ.atoms ∩ Set.Ioc 0 s :=
    (hfin 0 s).coe_toFinset
  have hF_coe : (FFin : Set ℝ≥0) = μ.atoms ∩ Set.Ioc s t :=
    (hfin s t).coe_toFinset
  have hμIoc_s : μ (Set.Ioc 0 s) = (AsFin.card : ℝ≥0∞) := by
    conv_lhs => rw [hμeq]
    rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_comm, ← hAs_coe]
    exact Measure.count_apply_finset AsFin
  have hμIoc_t : μ (Set.Ioc 0 t) = ((AsFin.card + FFin.card : ℕ) : ℝ≥0∞) := by
    have hset : μ.atoms ∩ Set.Ioc 0 t = (AsFin : Set ℝ≥0) ∪ (FFin : Set ℝ≥0) := by
      rw [hAs_coe, hF_coe]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ioc]
      constructor
      · rintro ⟨hxat, hx0, hxt⟩
        by_cases hxs : x ≤ s
        · exact Or.inl ⟨hxat, hx0, hxs⟩
        · exact Or.inr ⟨hxat, lt_of_not_ge hxs, hxt⟩
      · rintro (⟨hxat, hx0, hxs⟩ | ⟨hxat, hxs, hxt⟩)
        · exact ⟨hxat, hx0, hxs.trans hst⟩
        · exact ⟨hxat, lt_of_le_of_lt zero_le hxs, hxt⟩
    have hdisj : Disjoint (AsFin : Set ℝ≥0) (FFin : Set ℝ≥0) := by
      rw [hAs_coe, hF_coe, Set.disjoint_left]
      rintro x ⟨_, _, hxs⟩ ⟨_, hsx, _⟩
      exact not_lt_of_ge hxs hsx
    have hmeas_FFin : MeasurableSet (FFin : Set ℝ≥0) :=
      (Finset.finite_toSet FFin).measurableSet
    conv_lhs => rw [hμeq]
    rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_comm, hset,
      measure_union hdisj hmeas_FFin, Measure.count_apply_finset,
      Measure.count_apply_finset, Nat.cast_add]
  have hpos_of_mem (r : ℝ≥0) (hr : r ∈ FFin) : 0 < r := by
    have h' : r ∈ (FFin : Set ℝ≥0) := Finset.mem_coe.mpr hr
    rw [hF_coe] at h'
    exact lt_of_le_of_lt zero_le h'.2.1
  have hgt_s_of_mem (r : ℝ≥0) (hr : r ∈ FFin) : s < r := by
    have h' : r ∈ (FFin : Set ℝ≥0) := Finset.mem_coe.mpr hr
    rw [hF_coe] at h'
    exact h'.2.1
  have hle_t_of_mem (r : ℝ≥0) (hr : r ∈ FFin) : r ≤ t := by
    have h' : r ∈ (FFin : Set ℝ≥0) := Finset.mem_coe.mpr hr
    rw [hF_coe] at h'
    exact h'.2.2
  have hmem_atoms_of_mem (r : ℝ≥0) (hr : r ∈ FFin) : r ∈ μ.atoms := by
    have h' : r ∈ (FFin : Set ℝ≥0) := Finset.mem_coe.mpr hr
    rw [hF_coe] at h'
    exact h'.1
  have hleft_atoms (r : ℝ≥0) (hr : r ∈ FFin) :
      μ.atoms ∩ Set.Ioo 0 r =
        (AsFin : Set ℝ≥0) ∪
          ((FFin.filter (fun a => a < r) : Finset ℝ≥0) : Set ℝ≥0) := by
    rw [hAs_coe]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ioo, Finset.mem_coe,
      Finset.mem_filter]
    constructor
    · rintro ⟨hxat, hx0, hxr⟩
      by_cases hxs : x ≤ s
      · exact Or.inl ⟨hxat, hx0, hxs⟩
      · have hxmemF : x ∈ FFin := by
          rw [← Finset.mem_coe, hF_coe]
          exact ⟨hxat, lt_of_not_ge hxs, hxr.le.trans (hle_t_of_mem r hr)⟩
        exact Or.inr ⟨hxmemF, hxr⟩
    · rintro (⟨hxat, hx0, hxs⟩ | ⟨hxmemF, hxr⟩)
      · exact ⟨hxat, hx0, hxs.trans_lt (hgt_s_of_mem r hr)⟩
      · have hxF : x ∈ μ.atoms ∩ Set.Ioc s t := by
          have h' : x ∈ (FFin : Set ℝ≥0) := Finset.mem_coe.mpr hxmemF
          rwa [hF_coe] at h'
        exact ⟨hxF.1, lt_of_le_of_lt zero_le hxF.2.1, hxr⟩
  have hμIoo_r (r : ℝ≥0) (hr : r ∈ FFin) :
      μ (Set.Ioo 0 r) =
        ((AsFin.card + (FFin.filter (fun a => a < r)).card : ℕ) : ℝ≥0∞) := by
    have hset := hleft_atoms r hr
    have hdisj : Disjoint (AsFin : Set ℝ≥0)
        ((FFin.filter (fun a => a < r) : Finset ℝ≥0) : Set ℝ≥0) := by
      rw [hAs_coe, Set.disjoint_left]
      rintro x hx1 hx2
      have hx2' : x ∈ (FFin : Set ℝ≥0) := by
        have hf := Finset.mem_filter.mp (Finset.mem_coe.mp hx2)
        exact Finset.mem_coe.mpr hf.1
      rw [hF_coe] at hx2'
      exact not_lt_of_ge hx1.2.2 hx2'.2.1
    have hmeas_fin : MeasurableSet
        ((FFin.filter (fun a => a < r) : Finset ℝ≥0) : Set ℝ≥0) :=
      (Finset.finite_toSet _).measurableSet
    conv_lhs => rw [hμeq]
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_comm, hset,
      measure_union hdisj hmeas_fin, Measure.count_apply_finset,
      Measure.count_apply_finset, Nat.cast_add]
  have hleft_r (r : ℝ≥0) (hr : r ∈ FFin) :
      Function.leftLim (fun q : ℝ≥0 => massProcess η q ω) r =
        massProcess η s ω + ((FFin.filter (fun a => a < r)).card : ℝ) := by
    rw [leftLim_massProcess hη (hpos_of_mem r hr) ω]
    have hXs : massProcess η s ω = (μ (Set.Ioc 0 s)).toReal := rfl
    rw [hXs, hμIoo_r r hr, hμIoc_s, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    push_cast
    ring
  have hXt_eq : massProcess η t ω = massProcess η s ω + (FFin.card : ℝ) := by
    have hXs : massProcess η s ω = (μ (Set.Ioc 0 s)).toReal := rfl
    have hXt : massProcess η t ω = (μ (Set.Ioc 0 t)).toReal := rfl
    rw [hXs, hXt, hμIoc_s, hμIoc_t, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    push_cast
    ring
  have hμIoc_sum : μ.restrict (Set.Ioc s t) = ∑ r ∈ FFin, Measure.dirac r := by
    conv_lhs => rw [hμeq]
    rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_comm,
      show μ.atoms ∩ Set.Ioc s t = (FFin : Set ℝ≥0) from hF_coe.symm]
    ext B hB
    rw [Measure.restrict_apply hB, Measure.finsetSum_apply]
    have hBs : B ∩ (FFin : Set ℝ≥0) =
        ((FFin.filter (fun r => r ∈ B) : Finset ℝ≥0) : Set ℝ≥0) := by
      ext x
      simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_filter]
      tauto
    rw [hBs, Measure.count_apply_finset]
    symm
    calc ∑ r ∈ FFin, (Measure.dirac r) B
        = ∑ r ∈ FFin, (if r ∈ B then (1 : ℝ≥0∞) else 0) := by
          apply Finset.sum_congr rfl
          intro r _
          rw [Measure.dirac_apply' r hB]
          rfl
      _ = ((FFin.filter (fun r => r ∈ B)).card : ℝ≥0∞) := by
          rw [← Finset.sum_filter]
          simp
  have hintegral_sum : (∫ r in Set.Ioc s t,
      Real.exp (-u * Function.leftLim (fun q : ℝ≥0 => massProcess η q ω) r) ∂μ) =
      ∑ r ∈ FFin, Real.exp (-u * Function.leftLim
        (fun q : ℝ≥0 => massProcess η q ω) r) := by
    rw [hμIoc_sum, integral_finsetSum_measure]
    · simp [integral_dirac]
    · intro r _hr
      exact integrable_dirac (by simp)
  rw [show η ω = μ from rfl, hintegral_sum]
  have hsum1 : ∑ r ∈ FFin, Real.exp (-u * Function.leftLim
      (fun q : ℝ≥0 => massProcess η q ω) r) =
      ∑ r ∈ FFin, Real.exp (-u * massProcess η s ω) *
        (Real.exp (-u)) ^ (FFin.filter (fun a => a < r)).card := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [hleft_r r hr]
    have harg : -u * (massProcess η s ω + ((FFin.filter (fun a => a < r)).card : ℝ)) =
        -u * massProcess η s ω + ((FFin.filter (fun a => a < r)).card : ℝ) * (-u) := by
      ring
    rw [harg, Real.exp_add, Real.exp_nat_mul]
  rw [hsum1, ← Finset.mul_sum, sum_pow_filter_lt FFin (Real.exp (-u))]
  have hgeom : (Real.exp (-u) - 1) *
      ∑ i ∈ Finset.range FFin.card, (Real.exp (-u)) ^ i =
      (Real.exp (-u)) ^ FFin.card - 1 := by
    rw [mul_comm, geom_sum_mul]
  rw [show (Real.exp (-u) - 1) *
        (Real.exp (-u * massProcess η s ω) *
          ∑ i ∈ Finset.range FFin.card, (Real.exp (-u)) ^ i) =
      Real.exp (-u * massProcess η s ω) *
        ((Real.exp (-u) - 1) * ∑ i ∈ Finset.range FFin.card, (Real.exp (-u)) ^ i) by ring,
    hgeom]
  have hpow : (Real.exp (-u)) ^ FFin.card = Real.exp (-u * (FFin.card : ℝ)) := by
    have h := (Real.exp_nat_mul (-u) FFin.card).symm
    rw [h]
    congr 1
    ring
  rw [hpow]
  calc Real.exp (-u * massProcess η s ω) * (Real.exp (-u * (FFin.card : ℝ)) - 1)
      = Real.exp (-u * massProcess η s ω) * Real.exp (-u * (FFin.card : ℝ)) -
          Real.exp (-u * massProcess η s ω) := by ring
    _ = Real.exp (-u * (massProcess η s ω + (FFin.card : ℝ))) -
          Real.exp (-u * massProcess η s ω) := by
          have harg : -u * massProcess η s ω + -u * (FFin.card : ℝ) =
              -u * (massProcess η s ω + (FFin.card : ℝ)) := by ring
          rw [← Real.exp_add, harg]
    _ = Real.exp (-u * massProcess η t ω) - Real.exp (-u * massProcess η s ω) := by
          rw [hXt_eq]

/-- Fubini for the exponential of the left-limit mass process against Lebesgue measure. -/
private lemma integral_exp_leftLim_lebesgue_swap {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (X Xleft : ℝ≥0 → Ω → ℝ)
    (hXleft_prod : Measurable (Function.uncurry Xleft))
    (hXleft_nonneg : ∀ (r : ℝ≥0) (ω : Ω), 0 ≤ Xleft r ω)
    (hXleft_eq_X_ae : ∀ r : ℝ≥0, ∀ᵐ ω ∂P, Xleft r ω = X r ω)
    (u : ℝ) (hu : 0 ≤ u) (s t : ℝ≥0) (A : Set Ω) :
    ∫ ω in A, (∫ r in Set.Ioc s t, Real.exp (-u * Xleft r ω) ∂lebesgueNNReal) ∂P
      = ∫ r in Set.Ioc s t, (∫ ω in A, Real.exp (-u * X r ω) ∂P) ∂lebesgueNNReal := by
  classical
  have : IsFiniteMeasure (P.restrict A) :=
    isFiniteMeasure_restrict.mpr (by exact measure_ne_top P A)
  have hle_fin : lebesgueNNReal (Set.Ioc s t) ≠ ⊤ := by
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    exact ENNReal.coe_ne_top
  have : IsFiniteMeasure (lebesgueNNReal.restrict (Set.Ioc s t)) :=
    isFiniteMeasure_restrict.mpr hle_fin
  let f : Ω → ℝ≥0 → ℝ := fun ω r => Real.exp (-u * Xleft r ω)
  have hf_meas : Measurable (Function.uncurry f) := by
    have hprod : Measurable (fun p : Ω × ℝ≥0 => Xleft p.2 p.1) :=
      hXleft_prod.comp measurable_swap
    exact Real.measurable_exp.comp ((measurable_const (a := -u)).mul hprod)
  have hint : Integrable (Function.uncurry f)
      ((P.restrict A).prod (lebesgueNNReal.restrict (Set.Ioc s t))) := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 ?_
    filter_upwards [] with p
    change |Real.exp (-u * Xleft p.2 p.1)| ≤ 1
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by
      have hnn := hXleft_nonneg p.2 p.1
      nlinarith [hu, hnn])
  have hswap := integral_integral_swap hint
  have hinner : ∀ r : ℝ≥0,
      ∫ ω, f ω r ∂(P.restrict A) =
        ∫ ω in A, Real.exp (-u * X r ω) ∂P := by
    intro r
    have hae : (fun ω => f ω r) =ᵐ[P.restrict A] fun ω => Real.exp (-u * X r ω) := by
      filter_upwards [ae_restrict_of_ae (hXleft_eq_X_ae r)] with ω hω
      simp only [f, hω]
    rw [integral_congr_ae hae]
  simp_rw [hinner] at hswap
  simpa [f] using hswap

/-- The left limit of the mass process is nonnegative. -/
private lemma leftLim_massProcess_nonneg {Ω : Type*} {m : MeasurableSpace Ω}
    {η : Ω → Measure ℝ≥0} (hη : IsTimeRandomMeasure η) (r : ℝ≥0) (ω : Ω) :
    0 ≤ Function.leftLim (fun q : ℝ≥0 => massProcess η q ω) r := by
  by_cases hr : r = 0
  · subst r
    have hbot : IsBot (0 : ℝ≥0) := fun _ => zero_le
    rw [leftLim_eq_of_isBot hbot]
    simp [massProcess]
  · rw [leftLim_massProcess hη (pos_iff_ne_zero.mpr hr) ω]
    exact ENNReal.toReal_nonneg

/-- If the random measure has no fixed atom at `r`, the left limit of the mass process at `r`
equals its value at `r` almost surely. -/
private lemma leftLim_massProcess_eq_ae {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {η : Ω → Measure ℝ≥0} (hη : IsTimeRandomMeasure η)
    (hnoatom : ∀ r : ℝ≥0, ∀ᵐ ω ∂P, η ω {r} = 0) (r : ℝ≥0) :
    ∀ᵐ ω ∂P, Function.leftLim (fun q : ℝ≥0 => massProcess η q ω) r = massProcess η r ω := by
  by_cases hr : r = 0
  · subst r
    filter_upwards [] with ω
    have hbot : IsBot (0 : ℝ≥0) := fun _ => zero_le
    rw [leftLim_eq_of_isBot hbot]
  · have hrpos : 0 < r := pos_iff_ne_zero.mpr hr
    filter_upwards [hnoatom r] with ω h0
    have hleft : Function.leftLim (fun q : ℝ≥0 => massProcess η q ω) r =
        (η ω (Set.Ioo 0 r)).toReal := leftLim_massProcess hη hrpos ω
    have hXr : massProcess η r ω = (η ω (Set.Ioc 0 r)).toReal := rfl
    rw [hleft, hXr]
    have hsplit : Set.Ioc 0 r = Set.Ioo 0 r ∪ {r} := by
      ext x
      constructor
      · rintro ⟨hx0, hxr⟩
        rcases lt_or_eq_of_le hxr with hlt | h_eq
        · exact Or.inl ⟨hx0, hlt⟩
        · exact Or.inr h_eq
      · rintro (⟨hx0, hxr⟩ | rfl)
        · exact ⟨hx0, hxr.le⟩
        · exact ⟨hrpos, le_rfl⟩
    have hdisj : Disjoint (Set.Ioo 0 r) ({r} : Set ℝ≥0) := by
      rw [Set.disjoint_singleton_right]
      exact fun h => (lt_irrefl r) h.2
    rw [hsplit, measure_union hdisj (measurableSet_singleton r), h0, add_zero]

/-- The integral equation for the exponential of the mass process, obtained from the compensator
formula. -/
lemma exp_integral_eq_of_isCompensator {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    (hright : 𝓕.IsRightContinuous) (hcomplete : 𝓕.IsCompleteFor P)
    {η : Ω → Measure ℝ≥0} (hη : IsTimeRandomMeasure η)
    (hsimple : ∀ ω, (η ω).IsSimplePointMeasure)
    (hadapt : Adapted 𝓕 (massProcess η)) (c : ℝ≥0)
    (hcomp : IsCompensator 𝓕 P (massProcess η) (fun t (_ : Ω) => (c : ℝ) * (t : ℝ)))
    (hnoatom : ∀ r : ℝ≥0, ∀ᵐ ω ∂P, η ω {r} = 0)
    (u : ℝ) (hu : 0 < u) (s t : ℝ≥0) (hst : s ≤ t) (A : Set Ω)
    (hA : MeasurableSet[𝓕 s] A) :
    (∫ ω in A, Real.exp (-u * massProcess η t ω) ∂P) -
        (∫ ω in A, Real.exp (-u * massProcess η s ω) ∂P)
      = (Real.exp (-u) - 1) * (c : ℝ) * (∫ r in Set.Ioc s t,
          (∫ ω in A, Real.exp (-u * massProcess η r ω) ∂P) ∂lebesgueNNReal) := by
  classical
  have : IsFiniteMeasure (P.restrict A) :=
    isFiniteMeasure_restrict.mpr (by exact measure_ne_top P A)
  let X : ℝ≥0 → Ω → ℝ := massProcess η
  let Xleft : ℝ≥0 → Ω → ℝ := fun r ω => Function.leftLim (fun q => X q ω) r
  have hXinc : IsIncreasingProcess 𝓕 X :=
    (isTimeRandomMeasure_pathMeasure_and_massProcess.2 η hη hadapt).1
  have hXcad : ∀ ω, IsCadlag (fun r => X r ω) := fun ω =>
    isCadlag_of_monotone_isRightContinuous (hXinc.mono ω) (hXinc.isRightContinuous ω)
  have hXleft_pred : IsStronglyPredictable 𝓕 Xleft :=
    Kallenberg.Internal.Discounted.isStronglyPredictable_leftLim_of_adapted hadapt hXcad
  have hXleft_prod : Measurable (Function.uncurry Xleft) :=
    hXleft_pred.measurable.mono predictable_le_prod le_rfl
  have hXleft_nonneg : ∀ (r : ℝ≥0) (ω : Ω), 0 ≤ Xleft r ω := fun r ω =>
    leftLim_massProcess_nonneg hη r ω
  have hXleft_eq_X_ae : ∀ r : ℝ≥0, ∀ᵐ ω ∂P, Xleft r ω = X r ω := fun r =>
    leftLim_massProcess_eq_ae hη hnoatom r
  have hlaplace := integral_exp_leftLim_eq_of_isCompensator hright hcomplete hη hadapt c hcomp
    u hu.le s t hst A hA
  have hswap := integral_exp_leftLim_lebesgue_swap X Xleft hXleft_prod hXleft_nonneg
    hXleft_eq_X_ae u hu.le s t A
  have hpt : ∀ ω : Ω, (Real.exp (-u) - 1) *
        (∫ r in Set.Ioc s t, Real.exp (-u * Xleft r ω) ∂η ω) =
      Real.exp (-u * X t ω) - Real.exp (-u * X s ω) := by
    intro ω
    simpa [X, Xleft] using
      exp_leftLim_integral_eq_pointwise hη hsimple ω s t hst u
  have hpt_int : (∫ ω in A, (Real.exp (-u) - 1) *
        (∫ r in Set.Ioc s t, Real.exp (-u * Xleft r ω) ∂η ω) ∂P) =
      ∫ ω in A, (Real.exp (-u * X t ω) - Real.exp (-u * X s ω)) ∂P := by
    apply integral_congr_ae
    filter_upwards [] with ω
    exact hpt ω
  have hXnn : ∀ r ω, 0 ≤ X r ω := fun r ω => by simp [X, massProcess]
  have hXmeas : ∀ r : ℝ≥0, Measurable (X r) := fun r =>
    (hXinc.adapted r).mono (𝓕.le r) le_rfl
  have hint_bound (r : ℝ≥0) : Integrable (fun ω => Real.exp (-u * X r ω)) (P.restrict A) := by
    refine Integrable.of_bound ?_ 1 ?_
    · exact (Real.measurable_exp.comp
        ((measurable_const (a := -u)).mul (hXmeas r))).aestronglyMeasurable
    · filter_upwards [] with ω
      change |Real.exp (-u * X r ω)| ≤ 1
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by have hnn := hXnn r ω; nlinarith [hu.le, hnn])
  have h_int_diff : (∫ ω in A, (Real.exp (-u * X t ω) - Real.exp (-u * X s ω)) ∂P) =
      (∫ ω in A, Real.exp (-u * X t ω) ∂P) -
        ∫ ω in A, Real.exp (-u * X s ω) ∂P :=
    integral_sub (hint_bound t) (hint_bound s)
  have hLHS : (∫ ω in A, (Real.exp (-u) - 1) *
        (∫ r in Set.Ioc s t, Real.exp (-u * Xleft r ω) ∂η ω) ∂P) =
      (Real.exp (-u) - 1) * (c : ℝ) * (∫ r in Set.Ioc s t,
        (∫ ω in A, Real.exp (-u * X r ω) ∂P) ∂lebesgueNNReal) := by
    rw [integral_const_mul]
    rw [hlaplace, hswap]
    ring
  calc (∫ ω in A, Real.exp (-u * X t ω) ∂P) -
        (∫ ω in A, Real.exp (-u * X s ω) ∂P)
      = ∫ ω in A, (Real.exp (-u * X t ω) - Real.exp (-u * X s ω)) ∂P :=
        h_int_diff.symm
    _ = ∫ ω in A, (Real.exp (-u) - 1) *
          (∫ r in Set.Ioc s t, Real.exp (-u * Xleft r ω) ∂η ω) ∂P := hpt_int.symm
    _ = _ := hLHS

end Kallenberg.Internal.PointProcesses
