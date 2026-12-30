/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions
public import Kallenberg.Internal.LargeDeviations.EnergyLevelCompactness
public import Kallenberg.Internal.LargeDeviations.StrassenSetScaling
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Order.Compact

/-! # Auxiliary results: Limit points of the rescaled path: the deterministic part

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.StrassenTheorem`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory InformationTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

namespace Kallenberg.Internal.LargeDeviations

/-- The rescaled path `t ↦ iteratedLogScaling x t` is continuous on `[3, ∞)`. -/
theorem continuousOn_iteratedLogScaling {d : ℕ} (x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    ContinuousOn (fun t : ℝ≥0 => iteratedLogScaling x t) (Set.Ici 3) := by
  have hlog_t : ContinuousOn (fun t : ℝ≥0 => Real.log (t : ℝ)) (Set.Ici 3) := by
    refine Real.continuousOn_log.comp (by fun_prop) ?_
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hlog_log : ContinuousOn (fun t : ℝ≥0 => Real.log (Real.log (t : ℝ))) (Set.Ici 3) := by
    refine Real.continuousOn_log.comp hlog_t ?_
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hlog_gt_one : (1 : ℝ) < Real.log (t : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      linarith [Real.exp_one_lt_three]
    exact (lt_trans zero_lt_one hlog_gt_one).ne'
  have harg : ContinuousOn (fun t : ℝ≥0 => 2 * (t : ℝ) * Real.log (Real.log (t : ℝ))) (Set.Ici 3) := by
    have h2t : ContinuousOn (fun t : ℝ≥0 => 2 * (t : ℝ)) (Set.Ici 3) := by fun_prop
    exact h2t.mul hlog_log
  have hsqrt : ContinuousOn (fun t : ℝ≥0 => Real.sqrt (2 * (t : ℝ) * Real.log (Real.log (t : ℝ)))) (Set.Ici 3) := by
    exact Real.continuous_sqrt.comp_continuousOn harg
  have hne : ∀ t ∈ Set.Ici (3 : ℝ≥0),
      Real.sqrt (2 * (t : ℝ) * Real.log (Real.log (t : ℝ))) ≠ 0 := by
    intro t ht
    have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hlog_gt_one : (1 : ℝ) < Real.log (t : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      linarith [Real.exp_one_lt_three]
    have hloglog_pos : 0 < Real.log (Real.log (t : ℝ)) := Real.log_pos hlog_gt_one
    have ht_pos : 0 < (t : ℝ) := by linarith
    have hpos : 0 < 2 * (t : ℝ) * Real.log (Real.log (t : ℝ)) := by positivity
    exact (Real.sqrt_pos.mpr hpos).ne'
  have hcoef : ContinuousOn (fun t : ℝ≥0 =>
      (Real.sqrt (2 * (t : ℝ) * Real.log (Real.log (t : ℝ))))⁻¹) (Set.Ici 3) :=
    hsqrt.inv₀ hne
  have hcoef_prod : ContinuousOn (fun p : ℝ≥0 × ℝ≥0 =>
      (Real.sqrt (2 * (p.1 : ℝ) * Real.log (Real.log (p.1 : ℝ))))⁻¹)
      (Set.Ici 3 ×ˢ Set.univ) :=
    hcoef.comp continuousOn_fst (by intro p hp; exact hp.1)
  have hx_prod : ContinuousOn (fun p : ℝ≥0 × ℝ≥0 =>
      x ((p.2 : ℝ≥0) * (p.1 : ℝ≥0))) (Set.Ici 3 ×ˢ Set.univ) := by
    have hcont : Continuous (fun p : ℝ≥0 × ℝ≥0 => x (p.2 * p.1)) :=
      x.continuous.comp (by fun_prop)
    exact hcont.continuousOn
  have hsmul : ContinuousOn (fun p : ℝ≥0 × ℝ≥0 =>
      (Real.sqrt (2 * (p.1 : ℝ) * Real.log (Real.log (p.1 : ℝ))))⁻¹ •
        x ((p.2 : ℝ≥0) * (p.1 : ℝ≥0))) (Set.Ici 3 ×ˢ Set.univ) :=
    hcoef_prod.smul hx_prod
  refine ContinuousMap.continuousOn_of_continuousOn_uncurry _ ?_
  change ContinuousOn (fun p : ℝ≥0 × ℝ≥0 =>
      (Real.sqrt (2 * (p.1 : ℝ) * Real.log (Real.log (p.1 : ℝ))))⁻¹ •
        x ((p.2 : ℝ≥0) * (p.1 : ℝ≥0))) (Set.Ici 3 ×ˢ Set.univ)
  exact hsmul

/-- If a path `f t` approaches a nonempty closed set `s` in distance as `t → ∞`, every cluster
point of `f` at infinity lies in `s`. -/
theorem mapClusterPt_subset_of_tendsto_infDist {X : Type*} [PseudoMetricSpace X] {s : Set X}
    (hs : IsClosed s) (hsne : s.Nonempty) {f : ℝ≥0 → X}
    (hf : Tendsto (fun t : ℝ≥0 => Metric.infDist (f t) s) atTop (𝓝 0)) :
    {y | MapClusterPt y atTop f} ⊆ s := by
  intro y hy
  rw [hs.mem_iff_infDist_zero hsne]
  refine le_antisymm ?_ Metric.infDist_nonneg
  by_contra hle
  push Not at hle
  set ε : ℝ := Metric.infDist y s / 2 with hεdef
  have hε : 0 < ε := half_pos hle
  have hUo : IsOpen {z : X | ε < Metric.infDist z s} :=
    (Metric.continuous_infDist_pt s).isOpen_preimage _ isOpen_Ioi
  have hyU : y ∈ {z : X | ε < Metric.infDist z s} := by
    simp only [Set.mem_ofPred_eq]
    rw [hεdef]
    linarith
  have hfreq : ∃ᶠ t : ℝ≥0 in atTop, f t ∈ {z : X | ε < Metric.infDist z s} :=
    (mapClusterPt_iff_frequently.mp hy) _ (hUo.mem_nhds hyU)
  have hev : ∀ᶠ t : ℝ≥0 in atTop, Metric.infDist (f t) s < ε :=
    hf.eventually (isOpen_Iio.mem_nhds hε)
  obtain ⟨t, hmem, hlt⟩ := (hfreq.and_eventually hev).exists
  exact (lt_asymm hmem hlt)

/-- If a path `f t` approaches a nonempty compact set `K` in distance as `t → ∞`, and `f` is
continuous on `[3, ∞)`, then the closure of `{f t : t ≥ 3}` is compact. -/
theorem isCompact_closure_image_Ici_of_tendsto_infDist {X : Type*} [MetricSpace X]
    (f : ℝ≥0 → X) (K : Set X)
    (hcont : ContinuousOn f (Set.Ici 3))
    (hK : IsCompact K) (hKne : K.Nonempty)
    (hd : Tendsto (fun t : ℝ≥0 => Metric.infDist (f t) K) atTop (𝓝 0)) :
    IsCompact (closure (f '' Set.Ici 3)) := by
  have hA : IsCompact (f '' Set.Ici 3 ∪ K) := by
    classical
    refine isCompact_of_finite_subcover fun U hUo hcover => ?_
    obtain ⟨tK, htKcov⟩ := hK.elim_finite_subcover U hUo (fun y hy => hcover (Or.inr hy))
    let G : Set X := ⋃ i ∈ tK, U i
    have hGo : IsOpen G := isOpen_biUnion fun i _ => hUo i
    have hKG : K ⊆ G := htKcov
    obtain ⟨δ, hδpos, hδsub⟩ := hK.exists_cthickening_subset_open hGo hKG
    have hev : ∀ᶠ t : ℝ≥0 in atTop, Metric.infDist (f t) K < δ :=
      hd.eventually (isOpen_Iio.mem_nhds hδpos)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨T₀, hT₀⟩ := hev
    let T : ℝ≥0 := max 3 T₀
    have hcompIcc : IsCompact (f '' Set.Icc (3 : ℝ≥0) T) :=
      isCompact_Icc.image_of_continuousOn (hcont.mono Set.Icc_subset_Ici_self)
    obtain ⟨tT, htTcov⟩ := hcompIcc.elim_finite_subcover U hUo
      (fun y hy => by
        obtain ⟨t, ht, rfl⟩ := hy
        exact hcover (Or.inl ⟨t, ht.1, rfl⟩))
    refine ⟨tK ∪ tT, ?_⟩
    intro y hy
    rcases hy with hy | hy
    · obtain ⟨t, ht, rfl⟩ := hy
      by_cases htT : t ≤ T
      · obtain ⟨i, hi, hmem⟩ := Set.mem_iUnion₂.mp (htTcov ⟨t, ⟨ht, htT⟩, rfl⟩)
        exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_union_right tK hi, hmem⟩
      · have htT' : T < t := lt_of_not_ge htT
        have hT₀t : T₀ ≤ t := (le_max_right 3 T₀).trans (le_of_lt htT')
        have hdist : Metric.infDist (f t) K < δ := hT₀ t hT₀t
        have hmem_thick : f t ∈ Metric.thickening δ K :=
          (Metric.mem_thickening_iff_infDist_lt hKne).mpr hdist
        have hmem_cthick := Metric.thickening_subset_cthickening δ K hmem_thick
        have hmemG : f t ∈ G := hδsub hmem_cthick
        obtain ⟨i, hi, hmem⟩ := Set.mem_iUnion₂.mp hmemG
        exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_union_left tT hi, hmem⟩
    · obtain ⟨i, hi, hmem⟩ := Set.mem_iUnion₂.mp (htKcov hy)
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_union_left tT hi, hmem⟩
  have hsub : closure (f '' Set.Ici 3) ⊆ f '' Set.Ici 3 ∪ K :=
    closure_minimal Set.subset_union_left hA.isClosed
  exact IsCompact.of_isClosed_subset hA isClosed_closure hsub

private noncomputable def logLogScale (t : ℝ≥0) : ℝ :=
  Real.sqrt (2 * (t : ℝ) * Real.log (Real.log (t : ℝ)))

private lemma logLogScale_sq {t : ℝ≥0} (ht : 3 ≤ t) :
    logLogScale t ^ 2 = 2 * (t : ℝ) * Real.log (Real.log (t : ℝ)) := by
  have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hlog_gt_one : (1 : ℝ) < Real.log (t : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_three]
  have hloglog_pos : 0 < Real.log (Real.log (t : ℝ)) := Real.log_pos hlog_gt_one
  have hpos : 0 ≤ 2 * (t : ℝ) * Real.log (Real.log (t : ℝ)) := by positivity
  exact Real.sq_sqrt hpos

private lemma logLogScale_pos {t : ℝ≥0} (ht : 3 ≤ t) : 0 < logLogScale t := by
  have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hlog_gt_one : (1 : ℝ) < Real.log (t : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_three]
  have hloglog_pos : 0 < Real.log (Real.log (t : ℝ)) := Real.log_pos hlog_gt_one
  have hpos : 0 < 2 * (t : ℝ) * Real.log (Real.log (t : ℝ)) := by positivity
  exact Real.sqrt_pos.mpr hpos

private lemma logLogScale_sq_le {b t : ℝ≥0} (hb : 4 ≤ b) (hbt : b ≤ t) :
    Real.log (Real.log (b : ℝ)) ≤ Real.log (Real.log (t : ℝ)) := by
  have hb3 : (3 : ℝ) ≤ (b : ℝ) := by
    have : (4 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  have hbt' : (b : ℝ) ≤ (t : ℝ) := by exact_mod_cast hbt
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  have hlogb_gt_one : (1 : ℝ) < Real.log (b : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hbpos]
    linarith [Real.exp_one_lt_three]
  have hlog_mono : Real.log (b : ℝ) ≤ Real.log (t : ℝ) := Real.log_le_log hbpos hbt'
  have hlogb_pos : 0 < Real.log (b : ℝ) := by linarith
  exact Real.log_le_log hlogb_pos hlog_mono

private lemma scale_factor_le_one {a b : ℝ≥0} (ha1 : 1 ≤ a) (hb : 4 ≤ b) :
    (logLogScale b / logLogScale (a * b)) ^ 2 * (a : ℝ) ≤ 1 := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hb_pos : 0 < b := lt_of_lt_of_le (by norm_num : (0 : ℝ≥0) < 4) hb
  have hb_ge3 : (3 : ℝ≥0) ≤ b := le_trans (by norm_num) hb
  have ht_ge3 : (3 : ℝ≥0) ≤ a * b := by
    calc (3 : ℝ≥0) ≤ 4 := by norm_num
      _ ≤ b := hb
      _ ≤ a * b := le_mul_of_one_le_left hb_pos.le ha1
  have hφt_pos : 0 < logLogScale (a * b) := logLogScale_pos ht_ge3
  have hφt_ne : logLogScale (a * b) ≠ 0 := hφt_pos.ne'
  have hb_sq := logLogScale_sq hb_ge3
  have ht_sq := logLogScale_sq ht_ge3
  have hab : ((a * b : ℝ≥0) : ℝ) = (a : ℝ) * (b : ℝ) := by push_cast; rfl
  have hden_pos : 0 < (logLogScale (a * b)) ^ 2 := sq_pos_of_ne_zero hφt_ne
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ hden_pos, one_mul, hb_sq, ht_sq]
  have hlog_le := logLogScale_sq_le hb (le_mul_of_one_le_left hb_pos.le ha1)
  have hcoef_nonneg : 0 ≤ 2 * (b : ℝ) * (a : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hlog_le hcoef_nonneg
  rw [hab] at hmul ⊢
  nlinarith [hmul]

private lemma iteratedLogScaling_eq_smul_comp {d : ℕ}
    (x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) {a b : ℝ≥0}
    (hφb : logLogScale b ≠ 0) :
    iteratedLogScaling x (a * b) =
      (logLogScale b / logLogScale (a * b)) •
        (⟨fun s : ℝ≥0 => iteratedLogScaling x b (a * s), by fun_prop⟩ :
          C(ℝ≥0, EuclideanSpace ℝ (Fin d))) := by
  apply ContinuousMap.ext
  intro s
  simp only [ContinuousMap.smul_apply, ContinuousMap.coe_mk]
  change (logLogScale (a * b))⁻¹ • x (s * (a * b)) =
    (logLogScale b / logLogScale (a * b)) • ((logLogScale b)⁻¹ • x ((a * s) * b))
  rw [smul_smul]
  have hscal : (logLogScale b / logLogScale (a * b)) * (logLogScale b)⁻¹ =
      (logLogScale (a * b))⁻¹ := by
    rw [div_eq_mul_inv]
    calc logLogScale b * (logLogScale (a * b))⁻¹ * (logLogScale b)⁻¹
        = (logLogScale b * (logLogScale b)⁻¹) * (logLogScale (a * b))⁻¹ := by ring
      _ = 1 * (logLogScale (a * b))⁻¹ := by rw [mul_inv_cancel₀ hφb]
      _ = (logLogScale (a * b))⁻¹ := one_mul _
  rw [hscal]
  congr 1
  rw [mul_comm a s, mul_assoc]

private noncomputable def paramMap {d : ℕ} :
    (ℝ≥0 × ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
  fun p => p.1.2 • (⟨fun s : ℝ≥0 => p.2 (p.1.1 * s), by fun_prop⟩ :
    C(ℝ≥0, EuclideanSpace ℝ (Fin d)))

private lemma continuous_paramMap {d : ℕ} : Continuous (paramMap (d := d)) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hcont : Continuous (fun q :
      ((ℝ≥0 × ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin d))) × ℝ≥0 =>
      q.1.1.2 • q.1.2 (q.1.1.1 * q.2)) := by fun_prop
  convert hcont using 1
  ext q
  rfl

private def scaleParamSet : Set (ℝ≥0 × ℝ) :=
  {p | 1 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ p.2 ^ 2 * (p.1 : ℝ) ≤ 1}

private lemma isCompact_scaleParamSet : IsCompact scaleParamSet := by
  have hbase : IsCompact (Set.Icc (1 : ℝ≥0) 2 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hclosed_ineq : IsClosed {p : ℝ≥0 × ℝ | p.2 ^ 2 * (p.1 : ℝ) ≤ 1} := by
    refine isClosed_le ?_ continuous_const
    fun_prop
  have hclosed : IsClosed (Set.Icc (1 : ℝ≥0) 2 ×ˢ Set.Icc (0 : ℝ) 1 ∩
      {p : ℝ≥0 × ℝ | p.2 ^ 2 * (p.1 : ℝ) ≤ 1}) :=
    IsClosed.inter (isClosed_Icc.prod isClosed_Icc) hclosed_ineq
  have heq : scaleParamSet =
      Set.Icc (1 : ℝ≥0) 2 ×ˢ Set.Icc (0 : ℝ) 1 ∩
        {p : ℝ≥0 × ℝ | p.2 ^ 2 * (p.1 : ℝ) ≤ 1} := by
    ext p
    simp only [scaleParamSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod,
      Set.mem_Icc]
    tauto
  rw [heq]
  exact IsCompact.of_isClosed_subset hbase hclosed Set.inter_subset_left

private lemma paramMap_eq_smul_comp {d : ℕ} (p : ℝ≥0 × ℝ)
    (y : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    paramMap (p, y) =
      (⟨fun s : ℝ≥0 => p.2 • y (p.1 * s), by fun_prop⟩ :
        C(ℝ≥0, EuclideanSpace ℝ (Fin d))) := by
  apply ContinuousMap.ext
  intro s
  simp [paramMap]

private lemma exists_open_mem_paramMap {d : ℕ}
    {G : Set C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hGo : IsOpen G)
    (hKG : strassenSet d ⊆ G) :
    ∃ V : Set C(ℝ≥0, EuclideanSpace ℝ (Fin d)), IsOpen V ∧ strassenSet d ⊆ V ∧
      ∀ p ∈ scaleParamSet, ∀ y ∈ V, paramMap (p, y) ∈ G := by
  let N : Set ((ℝ≥0 × ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin d))) := paramMap ⁻¹' G
  have hNopen : IsOpen N := hGo.preimage continuous_paramMap
  have hsub : scaleParamSet ×ˢ strassenSet d ⊆ N := by
    rintro ⟨p, y⟩ ⟨hp, hy⟩
    change paramMap (p, y) ∈ G
    have ha : 0 < p.1 := lt_of_lt_of_le zero_lt_one hp.1
    have hmem : paramMap (p, y) ∈ strassenSet d := by
      rw [paramMap_eq_smul_comp]
      exact smul_comp_mul_mem_strassenSet (d := d) ha p.2 hp.2.2.2.2 hy
    exact hKG hmem
  obtain ⟨U, V, -, hVo, hPU, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_scaleParamSet isCompact_strassenSet hNopen hsub
  refine ⟨V, hVo, hKV, ?_⟩
  intro p hp y hy
  exact hUV (Set.mem_prod.mpr ⟨hPU hp, hy⟩)

private lemma exists_pow_two_interval_real {t : ℝ} (ht : 4 ≤ t) :
    ∃ n : ℕ, 2 ≤ n ∧ (4 : ℝ) ≤ (2 : ℝ) ^ n ∧ (2 : ℝ) ^ n ≤ t ∧ t < (2 : ℝ) ^ (n + 1) := by
  obtain ⟨k, hk1, hk2⟩ :=
    exists_mem_Ico_zpow (K := ℝ) (by linarith : (0 : ℝ) < t) (by norm_num : (1 : ℝ) < 2)
  have hk_ge : (2 : ℤ) ≤ k := by
    by_contra h
    push Not at h
    have hle : k + 1 ≤ 2 := by omega
    have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (2 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) hle
    have hpow2 : (2 : ℝ) ^ (2 : ℤ) = 4 := by norm_num
    rw [hpow2] at hpow
    linarith
  let n : ℕ := k.toNat
  have hk_eq : (n : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hn2 : 2 ≤ n := by omega
  have hpow_eq : (2 : ℝ) ^ k = (2 : ℝ) ^ n := by
    rw [← hk_eq, zpow_natCast]
  have hpow_succ : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (n + 1) := by
    rw [← hk_eq, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  refine ⟨n, hn2, ?_, ?_, ?_⟩
  · rw [← hpow_eq]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
      _ ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ (by norm_num) hk_ge
  · rwa [hpow_eq] at hk1
  · rwa [hpow_succ] at hk2

private lemma exists_pow_two_interval {t : ℝ≥0} (ht : 4 ≤ t) :
    ∃ n : ℕ, 2 ≤ n ∧ (2 ^ n : ℝ≥0) ≤ t ∧ t < (2 ^ (n + 1) : ℝ≥0) := by
  have ht4 : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  obtain ⟨n, hn2, -, h1, h2⟩ := exists_pow_two_interval_real ht4
  refine ⟨n, hn2, ?_, ?_⟩
  · exact_mod_cast h1
  · exact_mod_cast h2

/-- Step for [kallenberg2021], Theorem 24.18: if the rescaled paths `X^{2^n}` of a continuous path
are eventually in every open set that contains the Strassen set, then so are the rescaled paths
`X^t` as `t → ∞`. -/
theorem tendsto_iteratedLogScaling_nhdsSet_strassenSet_of_two_pow {d : ℕ}
    (x : C(ℝ≥0, EuclideanSpace ℝ (Fin d)))
    (h : ∀ G : Set C(ℝ≥0, EuclideanSpace ℝ (Fin d)), IsOpen G → strassenSet d ⊆ G →
      ∀ᶠ n : ℕ in atTop, iteratedLogScaling x ((2 : ℝ≥0) ^ n) ∈ G) :
    Tendsto (iteratedLogScaling x) atTop (𝓝ˢ (strassenSet d)) := by
  rw [Filter.tendsto_def]
  intro U hU
  obtain ⟨G, hGo, hKG, hGU⟩ := mem_nhdsSet_iff_exists.mp hU
  obtain ⟨V, hVo, hKV, hVG⟩ := exists_open_mem_paramMap (d := d) hGo hKG
  have hev_n := h V hVo hKV
  rw [Filter.eventually_atTop] at hev_n
  obtain ⟨n₀, hn₀V⟩ := hev_n
  let N : ℕ := max n₀ 2
  have hNge : 2 ≤ N := le_max_right n₀ 2
  change ∀ᶠ t : ℝ≥0 in atTop, iteratedLogScaling x t ∈ U
  rw [Filter.eventually_atTop]
  refine ⟨(2 : ℝ≥0) ^ N, fun t ht => hGU ?_⟩
  have hpowN4 : (4 : ℝ≥0) ≤ (2 : ℝ≥0) ^ N := by
    calc (4 : ℝ≥0) = (2 : ℝ≥0) ^ 2 := by norm_num
      _ ≤ (2 : ℝ≥0) ^ N := pow_le_pow_right₀ (by norm_num) hNge
  have ht4 : (4 : ℝ≥0) ≤ t := le_trans hpowN4 ht
  obtain ⟨n, hn2, hpow_le, hpow_lt⟩ := exists_pow_two_interval ht4
  have hnN : N ≤ n := by
    by_contra hlt
    push Not at hlt
    have hsucc : n + 1 ≤ N := Nat.succ_le_of_lt hlt
    have hle : (2 : ℝ≥0) ^ (n + 1) ≤ (2 : ℝ≥0) ^ N :=
      pow_le_pow_right₀ (by norm_num) hsucc
    exact (not_lt_of_ge (le_trans hle ht)) hpow_lt
  have hn₀ : n₀ ≤ n := le_trans (le_max_left n₀ 2) hnN
  let b : ℝ≥0 := (2 : ℝ≥0) ^ n
  have hb_ge4 : 4 ≤ b := by
    calc (4 : ℝ≥0) = (2 : ℝ≥0) ^ 2 := by norm_num
      _ ≤ b := pow_le_pow_right₀ (by norm_num) hn2
  have hb_pos : 0 < b := lt_of_lt_of_le (by norm_num : (0 : ℝ≥0) < 4) hb_ge4
  have hb_ne : b ≠ 0 := hb_pos.ne'
  let a : ℝ≥0 := t / b
  have ha_mul : a * b = t := div_mul_cancel₀ t hb_ne
  have ha1 : 1 ≤ a := by
    rw [le_div_iff₀ hb_pos]
    simpa using hpow_le
  have hb_le_t : b ≤ t := by
    rw [← ha_mul]
    exact le_mul_of_one_le_left hb_pos.le ha1
  have ha2 : a ≤ 2 := by
    rw [div_le_iff₀ hb_pos]
    have h2b : (2 : ℝ≥0) ^ (n + 1) = 2 * b := by rw [pow_succ']
    exact le_of_lt (h2b ▸ hpow_lt)
  let c : ℝ := logLogScale b / logLogScale t
  have hb_ge3 : (3 : ℝ≥0) ≤ b := le_trans (by norm_num) hb_ge4
  have ht_ge3 : (3 : ℝ≥0) ≤ t := le_trans hb_ge3 hb_le_t
  have hc_nonneg : 0 ≤ c :=
    div_nonneg (logLogScale_pos hb_ge3).le (logLogScale_pos ht_ge3).le
  have hca : c ^ 2 * (a : ℝ) ≤ 1 := by
    have h := scale_factor_le_one (a := a) (b := b) ha1 hb_ge4
    rw [ha_mul] at h
    exact h
  have hc_le_one : c ≤ 1 := by
    have ha1_r : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    have hc_sq_le : c ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hp : (a, c) ∈ scaleParamSet := ⟨ha1, ha2, hc_nonneg, hc_le_one, hca⟩
  have hVb : iteratedLogScaling x b ∈ V := hn₀V n hn₀
  have hmemG : paramMap ((a, c), iteratedLogScaling x b) ∈ G := hVG (a, c) hp _ hVb
  have hscale : iteratedLogScaling x t =
      (logLogScale b / logLogScale t) •
        (⟨fun s : ℝ≥0 => iteratedLogScaling x b (a * s), by fun_prop⟩ :
          C(ℝ≥0, EuclideanSpace ℝ (Fin d))) := by
    have hφb_ne : logLogScale b ≠ 0 := (logLogScale_pos hb_ge3).ne'
    have h := iteratedLogScaling_eq_smul_comp (d := d) x (a := a) (b := b) hφb_ne
    rw [ha_mul] at h
    exact h
  have hparam : paramMap ((a, c), iteratedLogScaling x b) = iteratedLogScaling x t := by
    rw [paramMap_eq_smul_comp]
    rw [hscale]
    apply ContinuousMap.ext
    intro s
    simp [c]
  rwa [hparam] at hmemG

/-- [kallenberg2021], Theorem 24.18, the equivalence of (i) and (ii), for a fixed continuous path
`x` and its rescalings `X^t_s = x_{st} / √(2 t log log t)`: the set of the `X^t` with `t ≥ 3` is
relatively compact, with `K` as set of limit points as `t → ∞`, iff
`limsup_{t → ∞} F(X^t) = sup_K F` for every continuous real function `F` on the path space. The
upper limit is taken in `[-∞, ∞]`. -/
theorem isCompact_closure_and_mapClusterPt_eq_strassenSet_iff_limsup_eq {d : ℕ}
    (x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    (IsCompact (closure (iteratedLogScaling x '' Set.Ici 3)) ∧
        {y | MapClusterPt y atTop (iteratedLogScaling x)} = strassenSet d) ↔
      ∀ F : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → ℝ, Continuous F →
        limsup (fun t : ℝ≥0 ↦ (F (iteratedLogScaling x t) : EReal)) atTop =
          ⨆ y ∈ strassenSet d, (F y : EReal) := by
  constructor
  · rintro ⟨hcomp, hcl⟩
    intro F hF
    apply le_antisymm
    · by_contra h
      push Not at h
      obtain ⟨c, hM_lt_c, hc_lt_limsup⟩ := EReal.exists_between_coe_real h
      have hfreq : ∃ᶠ t : ℝ≥0 in atTop, (c : EReal) < (F (iteratedLogScaling x t) : EReal) :=
        frequently_lt_of_lt_limsup (by isBoundedDefault) hc_lt_limsup
      let S : Set (C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :=
        closure (iteratedLogScaling x '' Set.Ici 3) ∩ {z | c ≤ F z}
      have hclosedF : IsClosed {z : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) | c ≤ F z} :=
        isClosed_le continuous_const hF
      have hScomp : IsCompact S :=
        IsCompact.of_isClosed_subset hcomp (IsClosed.inter isClosed_closure hclosedF)
          Set.inter_subset_left
      have hfreqS : ∃ᶠ t : ℝ≥0 in atTop, iteratedLogScaling x t ∈ S := by
        refine (hfreq.and_eventually (eventually_ge_atTop (3 : ℝ≥0))).mono ?_
        rintro t ⟨ht_gt, ht3⟩
        refine ⟨subset_closure ⟨t, ht3, rfl⟩, ?_⟩
        exact (EReal.coe_lt_coe_iff.mp ht_gt).le
      obtain ⟨y, hyS, hy_cl⟩ := hScomp.exists_mapClusterPt_of_frequently hfreqS
      have hyK : y ∈ strassenSet d := by
        have hy' : y ∈ {y | MapClusterPt y atTop (iteratedLogScaling x)} := hy_cl
        rwa [hcl] at hy'
      have hc_le_Fy : c ≤ F y := hyS.2
      have hle : (c : EReal) ≤ ⨆ y ∈ strassenSet d, (F y : EReal) := by
        calc (c : EReal) ≤ (F y : EReal) := EReal.coe_le_coe_iff.mpr hc_le_Fy
          _ ≤ ⨆ y ∈ strassenSet d, (F y : EReal) :=
              le_iSup₂ (f := fun y (_ : y ∈ strassenSet d) => (F y : EReal)) y hyK
      exact (not_lt_of_ge hle) hM_lt_c
    · refine iSup₂_le fun y hy => ?_
      by_contra h
      push Not at h
      obtain ⟨c, hlim_lt_c, hc_lt_Fy⟩ := EReal.exists_between_coe_real h
      have hy_cl : MapClusterPt y atTop (iteratedLogScaling x) := by
        have hy' : y ∈ {y | MapClusterPt y atTop (iteratedLogScaling x)} := by rwa [hcl]
        exact hy'
      have hUo : IsOpen (F ⁻¹' Set.Ioi c) := hF.isOpen_preimage _ isOpen_Ioi
      have hyU : y ∈ F ⁻¹' Set.Ioi c := EReal.coe_lt_coe_iff.mp hc_lt_Fy
      have hfreq : ∃ᶠ t : ℝ≥0 in atTop, (c : EReal) < (F (iteratedLogScaling x t) : EReal) := by
        have hfreq' : ∃ᶠ t : ℝ≥0 in atTop, F (iteratedLogScaling x t) ∈ Set.Ioi c :=
          (mapClusterPt_iff_frequently.mp hy_cl) _ (hUo.mem_nhds hyU)
        exact hfreq'.mono fun t ht => EReal.coe_lt_coe_iff.mpr ht
      have hle : (c : EReal) ≤ limsup
          (fun t : ℝ≥0 ↦ (F (iteratedLogScaling x t) : EReal)) atTop := by
        refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
        exact hfreq.mono fun t ht => le_of_lt ht
      exact (not_lt_of_ge hle) hlim_lt_c
  · intro hlim
    let dC : MetricSpace (C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :=
      TopologicalSpace.metrizableSpaceMetric _
    have hcont : ContinuousOn (fun t : ℝ≥0 => iteratedLogScaling x t) (Set.Ici 3) :=
      continuousOn_iteratedLogScaling x
    have hK : IsCompact (strassenSet d) := isCompact_strassenSet
    have hKne : (strassenSet d).Nonempty := strassenSet_nonempty
    have hKclosed : IsClosed (strassenSet d) := hK.isClosed
    have hG : Continuous (fun z : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) => Metric.infDist z (strassenSet d)) :=
      Metric.continuous_infDist_pt (strassenSet d)
    have hlimG := hlim (fun z : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) => Metric.infDist z (strassenSet d)) hG
    have hsupG : (⨆ z ∈ strassenSet d, ((Metric.infDist z (strassenSet d) : ℝ) : EReal)) = 0 := by
      apply le_antisymm
      · refine iSup₂_le fun z hz => ?_
        rw [Metric.infDist_zero_of_mem hz, EReal.coe_zero]
      · obtain ⟨z, hz⟩ := hKne
        have hle := le_iSup₂ (f := fun z (_ : z ∈ strassenSet d) =>
          ((Metric.infDist z (strassenSet d) : ℝ) : EReal)) z hz
        simpa [Metric.infDist_zero_of_mem hz] using hle
    have hlimG0 : limsup (fun t : ℝ≥0 => ((Metric.infDist (iteratedLogScaling x t) (strassenSet d) : ℝ) : EReal)) atTop = 0 := by
      rw [hlimG, hsupG]
    have hdist_tendsto : Tendsto (fun t : ℝ≥0 => Metric.infDist (iteratedLogScaling x t) (strassenSet d)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hlt : limsup (fun t : ℝ≥0 => ((Metric.infDist (iteratedLogScaling x t) (strassenSet d) : ℝ) : EReal)) atTop < (ε : EReal) := by
        rw [hlimG0]
        exact EReal.coe_lt_coe_iff.mpr hε
      filter_upwards [eventually_lt_of_limsup_lt hlt] with t ht
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
      exact EReal.coe_lt_coe_iff.mp ht
    have hcomp : IsCompact (closure (iteratedLogScaling x '' Set.Ici 3)) :=
      isCompact_closure_image_Ici_of_tendsto_infDist (fun t => iteratedLogScaling x t) (strassenSet d)
        hcont hK hKne hdist_tendsto
    have hsub : {y | MapClusterPt y atTop (iteratedLogScaling x)} ⊆ strassenSet d :=
      mapClusterPt_subset_of_tendsto_infDist hKclosed hKne hdist_tendsto
    have hsup : strassenSet d ⊆ {y | MapClusterPt y atTop (iteratedLogScaling x)} := by
      intro y hy
      change MapClusterPt y atTop (iteratedLogScaling x)
      rw [mapClusterPt_iff_frequently]
      intro U hU
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
      have hFcont : Continuous (fun z : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) => -dist z y) := by fun_prop
      have hlimF := hlim (fun z : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) => -dist z y) hFcont
      have hsupF : (⨆ z ∈ strassenSet d, ((-dist z y : ℝ) : EReal)) = 0 := by
        apply le_antisymm
        · refine iSup₂_le fun z hz => ?_
          rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
          linarith [dist_nonneg (x := z) (y := y)]
        · have hle := le_iSup₂ (f := fun z (_ : z ∈ strassenSet d) => ((-dist z y : ℝ) : EReal)) y hy
          simpa using hle
      have hlimF0 : limsup (fun t : ℝ≥0 => ((-dist (iteratedLogScaling x t) y : ℝ) : EReal)) atTop = 0 := by
        rw [hlimF, hsupF]
      have hneg_lt : ((-ε : ℝ) : EReal) < limsup
          (fun t : ℝ≥0 => ((-dist (iteratedLogScaling x t) y : ℝ) : EReal)) atTop := by
        rw [hlimF0]
        exact EReal.coe_lt_coe_iff.mpr (neg_lt_zero.mpr hε)
      have hfreq := frequently_lt_of_lt_limsup (by isBoundedDefault) hneg_lt
      refine hfreq.mono fun t ht => ?_
      have hlt : -ε < -dist (iteratedLogScaling x t) y := EReal.coe_lt_coe_iff.mp ht
      have hdist : dist (iteratedLogScaling x t) y < ε := by linarith
      exact hball (Metric.mem_ball.mpr hdist)
    exact ⟨hcomp, Set.Subset.antisymm hsub hsup⟩

end Kallenberg.Internal.LargeDeviations
