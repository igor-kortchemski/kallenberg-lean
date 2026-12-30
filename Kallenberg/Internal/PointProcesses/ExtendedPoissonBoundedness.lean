/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.FibreBounds
public import Kallenberg.Internal.PointProcesses.FixedSitesCountable
public import Kallenberg.Internal.PointProcesses.IdentDistribExtendedPoisson

/-! # ExtendedPoissonBoundedness

Boundedness properties of extended Poisson processes: the intensity is finite on bounded sets and
has fibre mass at most one. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

variable {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
  [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]

omit [StandardBorelSpace T] in
/-- For an extended Poisson process, the total intensity over the fixed sites inside a bounded
measurable set is finite. The proof uses the exponential moments of the independent site indicators.
-/
private lemma tsum_bind_fixedSites_measure_ne_top {ξ : Ω → Measure (S × T)}
    (hξ : IsExtendedPoissonProcess ξ P)
    (hfibre : ∀ s : S, (P.bind ξ) ({s} ×ˢ Set.univ) ≤ 1)
    {A : Set (S × T)} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    ∑' s : (P.bind ξ).fixedSites, (P.bind ξ) (A ∩ ({s.1} ×ˢ Set.univ)) ≠ ∞ := by
  classical
  let D := (P.bind ξ).fixedSites
  let X : D → Ω → ℝ≥0∞ := fun s ω => ξ ω (A ∩ ({s.1} ×ˢ Set.univ))
  let x : D → Ω → ℝ := fun s ω => (X s ω).toReal
  let p : D → ℝ≥0∞ := fun s => (P.bind ξ) (A ∩ ({s.1} ×ˢ Set.univ))
  let r : D → ℝ := fun s => ∫ ω, x s ω ∂P
  let a : ℝ := 1 - Real.exp (-1)
  have ha_pos : 0 < a := by
    dsimp [a]
    have hlt : Real.exp (-1) < 1 := by
      rw [Real.exp_lt_one_iff]
      norm_num
    linarith
  have ha_lt_one : a < 1 := by
    dsimp [a]
    have hpos : 0 < Real.exp (-1) := Real.exp_pos _
    linarith
  have hA_fibre_meas (s : D) : MeasurableSet (A ∩ ({s.1} ×ˢ Set.univ)) :=
    hA.inter ((measurableSet_singleton s.1).prod MeasurableSet.univ)
  have hξmeas : Measurable ξ := hξ.isMarkedPointProcess.measurable
  have hXmeas (s : D) : Measurable (X s) :=
    (Measure.measurable_coe (hA_fibre_meas s)).comp hξmeas
  have hX_le_one (s : D) : ∀ᵐ ω ∂P, X s ω ≤ 1 := by
    filter_upwards [hξ.isMarkedPointProcess.ae_le_one] with ω hω
    exact (measure_mono Set.inter_subset_right).trans (hω s.1)
  have hX_fin (s : D) : ∀ᵐ ω ∂P, X s ω < ∞ := by
    filter_upwards [hX_le_one s] with ω hω
    exact lt_of_le_of_lt hω ENNReal.one_lt_top
  have hX01 (s : D) : ∀ᵐ ω ∂P, X s ω = 0 ∨ X s ω = 1 := by
    filter_upwards [ae_eq_zero_or_one_restrict_fibre hξ.isMarkedPointProcess s.1 A hA]
      with ω hω
    rw [Measure.restrict_apply hA] at hω
    exact hω
  have hx01 (s : D) : ∀ᵐ ω ∂P, x s ω = 0 ∨ x s ω = 1 := by
    filter_upwards [hX01 s] with ω hω
    rcases hω with h | h <;> simp [x, h]
  have hxmeas (s : D) : Measurable (x s) :=
    ENNReal.measurable_toReal.comp (hXmeas s)
  let Afun : Option D → Set (S × T) := fun o =>
    o.elim Dᶜ (fun s => {s.1}) ×ˢ Set.univ
  let parts : Option D → Ω → Measure (S × T) := fun o ω => (ξ ω).restrict (Afun o)
  have hparts_indep : iIndepFun parts P := by
    simpa [parts, Afun, D] using hξ.iIndepFun_parts
  have hparts_some : iIndepFun (fun s : D => parts (some s)) P :=
    hparts_indep.precomp (g := fun s : D => some s) (fun _ _ h => Option.some.inj h)
  have heval_indep : iIndepFun (fun (s : D) (ω : Ω) => parts (some s) ω A) P :=
    hparts_some.comp (fun _ (ν : Measure (S × T)) => ν A)
      (fun _ => Measure.measurable_coe hA)
  have hX_indep : iIndepFun X P := by
    refine iIndepFun.congr (f := fun (s : D) (ω : Ω) => parts (some s) ω A) ?_ heval_indep
    intro s
    filter_upwards with ω
    dsimp [parts, Afun, X, D]
    rw [Measure.restrict_apply hA]
  have hx_indep : iIndepFun x P :=
    hX_indep.comp (fun _ => ENNReal.toReal) (fun _ => ENNReal.measurable_toReal)
  have hp_eq_int (s : D) : ∫⁻ ω, X s ω ∂P = p s := by
    dsimp [X, p, D]
    exact (Measure.bind_apply (hA_fibre_meas s) hξmeas.aemeasurable).symm
  have hr_eq (s : D) : r s = (p s).toReal := by
    dsimp [r, x]
    rw [integral_toReal (hXmeas s).aemeasurable (hX_fin s), hp_eq_int s]
  have hp_le_one (s : D) : p s ≤ 1 :=
    (measure_mono Set.inter_subset_right).trans (hfibre s.1)
  have hξA_fin : ∀ᵐ ω ∂P, ξ ω A < ∞ := by
    filter_upwards [hξ.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure.ae_isBoundedlyFinite]
      with ω hbf
    exact hbf.measure_lt_top_of_isBounded hAb
  have hsumX_le (J : Finset D) (ω : Ω) : ∑ s ∈ J, X s ω ≤ ξ ω A := by
    have hdisj : (↑J : Set D).PairwiseDisjoint (fun s : D => A ∩ ({s.1} ×ˢ Set.univ)) := by
      intro s _ t _ hst
      apply Set.disjoint_left.mpr
      rintro z ⟨_, hzs⟩ ⟨_, hzt⟩
      have h1 : z.1 = s.1 := by simpa using hzs.1
      have h2 : z.1 = t.1 := by simpa using hzt.1
      exact hst (Subtype.ext (h1.symm.trans h2))
    have heq : ξ ω (⋃ s ∈ J, (A ∩ ({s.1} ×ˢ Set.univ))) =
        ∑ s ∈ J, ξ ω (A ∩ ({s.1} ×ˢ Set.univ)) :=
      measure_biUnion_finset hdisj (fun s _ => hA_fibre_meas s)
    rw [← heq]
    apply measure_mono
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨s, hs, hzs⟩ := hz
    exact hzs.1
  have hx_sum_le (J : Finset D) :
      ∀ᵐ ω ∂P, ∑ s ∈ J, x s ω ≤ (ξ ω A).toReal := by
    filter_upwards [hξA_fin] with ω hωfin
    have hsum_enn : ∑ s ∈ J, X s ω ≤ ξ ω A := hsumX_le J ω
    have hsum_fin : ∑ s ∈ J, X s ω ≠ ∞ :=
      ne_top_of_le_ne_top hωfin.ne hsum_enn
    calc
      ∑ s ∈ J, x s ω = ∑ s ∈ J, (X s ω).toReal := rfl
      _ = (∑ s ∈ J, X s ω).toReal :=
        (ENNReal.toReal_sum (fun s hs => (ENNReal.sum_ne_top.mp hsum_fin) s hs)).symm
      _ ≤ (ξ ω A).toReal := ENNReal.toReal_mono hωfin.ne hsum_enn
  have hx_int (s : D) : Integrable (x s) P := by
    refine Integrable.of_bound (hxmeas s).aestronglyMeasurable 1 ?_
    filter_upwards [hx01 s] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    change x s ω ≤ 1
    rcases hω with h | h
    · simp [h]
    · simp [h]
  let Z : D → Ω → ℝ := fun s ω => Real.exp (-(x s ω))
  have hZmeas (s : D) : Measurable (Z s) :=
    Real.measurable_exp.comp (measurable_neg.comp (hxmeas s))
  have hZ_int (s : D) : Integrable (Z s) P := by
    refine Integrable.of_bound (hZmeas s).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
  have hZ_int_eq (s : D) : ∫ ω, Z s ω ∂P = 1 - a * (p s).toReal := by
    have hpoint : ∀ᵐ ω ∂P, Z s ω = 1 - a * x s ω := by
      filter_upwards [hx01 s] with ω hω
      rcases hω with h | h
      · simp [Z, h, a]
      · simp [Z, h, a]
    calc
      ∫ ω, Z s ω ∂P = ∫ ω, (1 - a * x s ω) ∂P := integral_congr_ae hpoint
      _ = ∫ ω, (1 : ℝ) ∂P - ∫ ω, a * x s ω ∂P := by
        rw [integral_sub (integrable_const 1) ((hx_int s).const_mul a)]
      _ = 1 - a * ∫ ω, x s ω ∂P := by
        rw [integral_const, integral_const_mul]
        simp [measureReal_def]
      _ = 1 - a * r s := rfl
      _ = 1 - a * (p s).toReal := by rw [hr_eq s]
  let F : Ω → ℝ := fun ω => Real.exp (-((ξ ω A).toReal))
  have hFmeas : Measurable F :=
    Real.measurable_exp.comp (measurable_neg.comp
      (ENNReal.measurable_toReal.comp ((Measure.measurable_coe hA).comp hξmeas)))
  have hF_int : Integrable F P := by
    refine Integrable.of_bound hFmeas.aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
  let L : ℝ := ∫ ω, F ω ∂P
  have hL_bound (J : Finset D) : L ≤ Real.exp (-(a * ∑ s ∈ J, r s)) := by
    let ZJ : (s : J) → Ω → ℝ := fun s => Z s.1
    have hZJ_indep : iIndepFun ZJ P := by
      have hxJ : iIndepFun (fun s : J => x s.1) P :=
        hx_indep.precomp (g := Subtype.val) Subtype.val_injective
      exact hxJ.comp (fun _ => fun t : ℝ => Real.exp (-t))
        (fun _ => Real.measurable_exp.comp measurable_neg)
    have hZJ_meas (s : J) : Measurable (ZJ s) := hZmeas s.1
    have hprod_int_eq :
        ∫ ω, (∏ s ∈ J, Z s ω) ∂P = ∏ s ∈ J, ∫ ω, Z s ω ∂P := by
      have h := iIndepFun.integral_fun_prod_eq_prod_integral hZJ_indep
        (fun s : J => (hZJ_meas s).aestronglyMeasurable)
      have hleft : (fun ω => ∏ s : J, ZJ s ω) = fun ω => ∏ s ∈ J, Z s ω := by
        funext ω
        exact Finset.prod_coe_sort J (fun s => Z s ω)
      rw [hleft] at h
      have hright : (∏ s : J, ∫ ω, ZJ s ω ∂P) =
          ∏ s ∈ J, ∫ ω, Z s ω ∂P :=
        Finset.prod_coe_sort J (fun s => ∫ ω, Z s ω ∂P)
      rwa [hright] at h
    have hprod_J_int : Integrable (fun ω => ∏ s ∈ J, Z s ω) P := by
      have hmeas : Measurable (fun ω => ∏ s ∈ J, Z s ω) :=
        Finset.measurable_fun_prod J (fun s _ => hZmeas s)
      refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
      filter_upwards with ω
      have hnn : 0 ≤ ∏ s ∈ J, Z s ω := Finset.prod_nonneg (fun s _ => (Real.exp_pos _).le)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc
        ∏ s ∈ J, Z s ω ≤ ∏ _s ∈ J, (1 : ℝ) := by
          apply Finset.prod_le_prod₀
          · intro s _; exact (Real.exp_pos _).le
          · intro s _
            dsimp [Z]
            exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
        _ = 1 := by simp
    have hle_ae : F ≤ᵐ[P] fun ω => ∏ s ∈ J, Z s ω := by
      filter_upwards [hx_sum_le J] with ω hsum
      dsimp [F, Z]
      rw [← Real.exp_sum J (fun s => -(x s ω))]
      apply Real.exp_le_exp.mpr
      have hsum' : ∑ s ∈ J, -(x s ω) = -(∑ s ∈ J, x s ω) := by
        rw [Finset.sum_neg_distrib]
      rw [hsum']
      linarith
    calc
      L = ∫ ω, F ω ∂P := rfl
      _ ≤ ∫ ω, (∏ s ∈ J, Z s ω) ∂P := integral_mono_ae hF_int hprod_J_int hle_ae
      _ = ∏ s ∈ J, ∫ ω, Z s ω ∂P := hprod_int_eq
      _ = ∏ s ∈ J, (1 - a * (p s).toReal) := by
        apply Finset.prod_congr rfl
        intro s _
        exact hZ_int_eq s
      _ ≤ ∏ s ∈ J, Real.exp (-(a * r s)) := by
        apply Finset.prod_le_prod₀
        · intro s _
          have hp1 : (p s).toReal ≤ 1 := by
            rw [← ENNReal.toReal_one]
            exact ENNReal.toReal_mono ENNReal.one_ne_top (hp_le_one s)
          have hmul : a * (p s).toReal ≤ 1 := by
            calc
              a * (p s).toReal ≤ a * 1 := by gcongr
              _ ≤ 1 := by simpa using ha_lt_one.le
          linarith
        · intro s _
          rw [hr_eq s]
          have h := Real.add_one_le_exp (-(a * (p s).toReal))
          linarith
      _ = Real.exp (-(a * ∑ s ∈ J, r s)) := by
        rw [← Real.exp_sum J (fun s => -(a * r s))]
        congr 1
        rw [Finset.sum_neg_distrib, Finset.mul_sum]
  by_contra htop
  have hbound_n (n : ℕ) : L ≤ Real.exp (-(a * (n : ℝ))) := by
    have hlt : ((n : ℝ≥0∞) < ⨆ J : Finset D, ∑ s ∈ J, p s) := by
      rw [← ENNReal.tsum_eq_iSup_sum, htop]
      exact ENNReal.natCast_lt_top n
    obtain ⟨J, hJgt⟩ := lt_iSup_iff.mp hlt
    have hsumP_fin : (∑ s ∈ J, p s) ≠ ∞ := by
      rw [ENNReal.sum_ne_top]
      intro s _
      exact ne_of_lt (lt_of_le_of_lt (hp_le_one s) ENNReal.one_lt_top)
    have hsumP_lt : (n : ℝ) < (∑ s ∈ J, p s).toReal := by
      rw [← ENNReal.toReal_natCast]
      exact (ENNReal.toReal_lt_toReal (ENNReal.natCast_ne_top n) hsumP_fin).mpr hJgt
    have hsumR_eq : (∑ s ∈ J, p s).toReal = ∑ s ∈ J, r s := by
      rw [ENNReal.toReal_sum (fun s _ =>
        ne_of_lt (lt_of_le_of_lt (hp_le_one s) ENNReal.one_lt_top))]
      apply Finset.sum_congr rfl
      intro s _
      exact (hr_eq s).symm
    have hsumR_lt : (n : ℝ) < ∑ s ∈ J, r s := by
      rwa [hsumR_eq] at hsumP_lt
    calc
      L ≤ Real.exp (-(a * ∑ s ∈ J, r s)) := hL_bound J
      _ ≤ Real.exp (-(a * (n : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have hle : a * (n : ℝ) ≤ a * ∑ s ∈ J, r s := by gcongr
        linarith
  have htend : Tendsto (fun n : ℕ => Real.exp (-(a * (n : ℝ)))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun n : ℕ => -a * (n : ℝ)) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (show -a < 0 by linarith [ha_pos])).mpr
        tendsto_natCast_atTop_atTop
    have hlin' : Tendsto (fun n : ℕ => -(a * (n : ℝ))) atTop atBot := by
      convert hlin using 1
      ext n
      ring
    exact Real.tendsto_exp_atBot.comp hlin'
  have hLnonpos : L ≤ 0 :=
    ge_of_tendsto htend (Filter.Eventually.of_forall hbound_n)
  have hLpos : 0 < L := by
    dsimp [L]
    exact integral_exp_pos hF_int
  linarith

omit [LocalizedSpace S] [StandardBorelSpace T] [LocalizedSpace T] in
/-- The intensity of an extended Poisson process is at most one on every fibre `{s} × T`. -/
private lemma bind_fibre_le_one_of_isExtendedPoissonProcess {ξ : Ω → Measure (S × T)}
    (hξ : IsExtendedPoissonProcess ξ P) (s : S) :
    (P.bind ξ) ({s} ×ˢ Set.univ) ≤ 1 := by
  have hmeas : MeasurableSet ({s} ×ˢ (Set.univ : Set T)) :=
    (measurableSet_singleton s).prod MeasurableSet.univ
  rw [Measure.bind_apply hmeas hξ.isMarkedPointProcess.measurable.aemeasurable]
  calc
    ∫⁻ ω, ξ ω ({s} ×ˢ Set.univ) ∂P ≤ ∫⁻ ω, (1 : ℝ≥0∞) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hξ.isMarkedPointProcess.ae_le_one] with ω hω
      exact hω s
    _ = 1 := by simp

omit [StandardBorelSpace T] in
/-- The intensity of an extended Poisson process is finite on bounded sets. -/
private lemma isBoundedlyFinite_of_isExtendedPoissonProcess {ξ : Ω → Measure (S × T)}
    (hξ : IsExtendedPoissonProcess ξ P) : (P.bind ξ).IsBoundedlyFinite := by
  classical
  rw [Measure.isBoundedlyFinite_iff_measurable]
  intro A hA hAb
  let D := (P.bind ξ).fixedSites
  let _ : Countable D :=
    (countable_fixedSites hξ.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure).to_subtype
  have hfibre : ∀ s : S, (P.bind ξ) ({s} ×ˢ Set.univ) ≤ 1 :=
    bind_fibre_le_one_of_isExtendedPoissonProcess hξ
  have hDcount : D.Countable :=
    countable_fixedSites hξ.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure
  have hDmeas : MeasurableSet D := hDcount.measurableSet
  let E : Set (S × T) := Dᶜ ×ˢ Set.univ
  have hEmeas : MeasurableSet E := hDmeas.compl.prod MeasurableSet.univ
  have hrest_bf : ∀ᵐ ω ∂P, ((ξ ω).restrict E).IsBoundedlyFinite := by
    filter_upwards
      [hξ.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure.ae_isBoundedlyFinite]
      with ω hbf
    rw [Measure.isBoundedlyFinite_iff_measurable]
    intro C hC hCb
    rw [Measure.restrict_apply hC]
    exact hbf.measure_lt_top_of_isBounded (hCb.subset Set.inter_subset_left)
  have hμrest_bf : ((P.bind ξ).restrict E).IsBoundedlyFinite :=
    isBoundedlyFinite_of_isPoissonProcess_of_ae_isBoundedlyFinite
      hξ.isPoissonProcess_compl hrest_bf
  have hfirst_fin : (P.bind ξ) (A ∩ E) < ∞ := by
    have h := hμrest_bf.measure_lt_top_of_isBounded hAb
    rwa [Measure.restrict_apply hA] at h
  let f : S → Set (S × T) := fun s => A ∩ ({s} ×ˢ Set.univ)
  have hf_meas (s : S) : MeasurableSet (f s) :=
    hA.inter ((measurableSet_singleton s).prod MeasurableSet.univ)
  have hdisjD : D.PairwiseDisjoint f := by
    intro s _ t _ hst
    apply Set.disjoint_left.mpr
    rintro z ⟨_, hzs⟩ ⟨_, hzt⟩
    have h1 : z.1 = s := by simpa using hzs.1
    have h2 : z.1 = t := by simpa using hzt.1
    exact hst (h1.symm.trans h2)
  let U : Set (S × T) := ⋃ s : D, f s.1
  have hdisjD' : Pairwise (Function.onFun Disjoint fun s : D => f s.1) := by
    intro s t hst
    exact hdisjD s.2 t.2 (fun h => hst (Subtype.ext h))
  have hUmeas : MeasurableSet U := MeasurableSet.iUnion (fun s : D => hf_meas s.1)
  have hU_eq_sum : (P.bind ξ) U = ∑' s : D, (P.bind ξ) (f s.1) :=
    measure_iUnion hdisjD' (fun s : D => hf_meas s.1)
  have hdisj_UE : Disjoint (A ∩ E) U := by
    apply Set.disjoint_left.mpr
    intro z hz1 hzU
    have hz1' := (show z ∈ A ∩ E from hz1)
    have hzD : z.1 ∉ D := by simpa [E] using hz1'.2
    simp only [U, Set.mem_iUnion] at hzU
    obtain ⟨s, hzs⟩ := hzU
    have hzmem := (show z ∈ A ∩ ({s.1} ×ˢ Set.univ) from hzs)
    have hzx : z.1 = s.1 := (Set.mem_prod.mp hzmem.2).1
    exact hzD (hzx ▸ s.2)
  have hA_union : A = (A ∩ E) ∪ U := by
    apply Set.Subset.antisymm
    · intro z hz
      by_cases hxD : z.1 ∈ D
      · right
        refine Set.mem_iUnion.mpr ⟨⟨z.1, hxD⟩, ?_⟩
        exact ⟨hz, by simp⟩
      · left
        exact ⟨hz, by simp [E, hxD]⟩
    · intro z hz
      rcases hz with hz | hz
      · exact (show z ∈ A from hz.1)
      · simp only [U, Set.mem_iUnion] at hz
        obtain ⟨s, hzs⟩ := hz
        exact (show z ∈ A from (show z ∈ A ∩ ({s.1} ×ˢ Set.univ) from hzs).1)
  have hsum_ne_top : ∑' s : D, (P.bind ξ) (f s.1) ≠ ∞ := by
    have h := tsum_bind_fixedSites_measure_ne_top hξ hfibre hA hAb
    simpa [D, f] using h
  have hμA_eq : (P.bind ξ) A = (P.bind ξ) (A ∩ E) +
      ∑' s : D, (P.bind ξ) (f s.1) := by
    calc
      (P.bind ξ) A = (P.bind ξ) ((A ∩ E) ∪ U) := congrArg (P.bind ξ) hA_union
      _ = (P.bind ξ) (A ∩ E) + (P.bind ξ) U := measure_union hdisj_UE hUmeas
      _ = (P.bind ξ) (A ∩ E) + ∑' s : D, (P.bind ξ) (f s.1) := by rw [hU_eq_sum]
  rw [hμA_eq]
  exact ENNReal.add_lt_top.mpr ⟨hfirst_fin, lt_top_iff_ne_top.mpr hsum_ne_top⟩

omit [StandardBorelSpace T] in
/-- The intensity of an extended Poisson process is boundedly finite and at most one on every
fibre. -/
lemma isBoundedlyFinite_and_fibre_le_one_of_isExtendedPoissonProcess
    {ξ : Ω → Measure (S × T)} (hξ : IsExtendedPoissonProcess ξ P) :
    (P.bind ξ).IsBoundedlyFinite ∧ ∀ s : S, (P.bind ξ) ({s} ×ˢ Set.univ) ≤ 1 :=
  ⟨isBoundedlyFinite_of_isExtendedPoissonProcess hξ,
    bind_fibre_le_one_of_isExtendedPoissonProcess hξ⟩

end Kallenberg.Internal.PointProcesses
