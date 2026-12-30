/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Independence.Process.Basic
public import Kallenberg.LimitTheorems.StrongLaws
public import Kallenberg.Conditioning.Disintegration
public import Kallenberg.Internal.Supplements.BrownianBridge
public import Kallenberg.Internal.Supplements.BridgePathProperties
public import Kallenberg.Internal.JumpProcess.Bateman
public import Kallenberg.Internal.JumpProcess.Yaglom
public import Kallenberg.Internal.Renewal.InitialLaws
public import Kallenberg.Internal.PointProcesses.FinitePoissonModel
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.PointProcesses.PoissonIntegralMoments
public import Kallenberg.Internal.PointProcesses.LocalizedPoissonProcesses
public import Kallenberg.Internal.StochasticCalculus.RunningSupremum
public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.Internal.FunctionalConvergence.TransferSequenceGluing
public import Kallenberg.Internal.FunctionalConvergence.RenewalBrownianApproximation
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure

/-! # Auxiliary results: approximation of empirical distribution functions by Brownian bridges

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.RenewalApproximation`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.FunctionalConvergence

/-! ### The unit exponential law -/

private lemma integral_pow_expMeasure_one (k : ℕ) : ∫ x : ℝ, x ^ k ∂(expMeasure 1) = Real.Gamma (k + 1) := by
  have h1 : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  have hm : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  rw [h1, integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top)]
  have h2 : (fun x : ℝ ↦ (exponentialPDF 1 x).toReal • x ^ k) = (Set.Ici (0 : ℝ)).indicator fun x ↦ x ^ k * Real.exp (-x) := by
    funext x
    rw [exponentialPDF_eq, ENNReal.toReal_ofReal (by split_ifs <;> positivity)]
    by_cases hx : 0 ≤ x
    · rw [ite_eq_left hx, Set.indicator_of_mem (show x ∈ Set.Ici 0 from hx), smul_eq_mul]
      simp only [one_mul]
      ring
    · rw [ite_eq_right hx, Set.indicator_of_notMem (show x ∉ Set.Ici 0 from hx), zero_smul]
  rw [h2, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have h3 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := k + 1) (r := 1) (by positivity) one_pos
  simp only [one_mul, div_one, Real.one_rpow, add_sub_cancel_right, Real.rpow_natCast] at h3
  exact h3

private lemma integral_id_expMeasure_one : ∫ x : ℝ, x ∂(expMeasure 1) = 1 := by
  have h := integral_pow_expMeasure_one 1
  simpa [one_add_one_eq_two] using h

private lemma variance_id_expMeasure_one : Var[fun x ↦ x; expMeasure 1] = 1 ^ 2 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h2 : ∫ x : ℝ, x ^ 2 ∂(expMeasure 1) = 2 := by
    rw [integral_pow_expMeasure_one 2]
    have h := Real.Gamma_nat_eq_factorial 2
    push_cast at h
    rw [Nat.cast_ofNat, h]
    norm_num [Nat.factorial]
  have hL : MemLp (fun x : ℝ ↦ x) 2 (expMeasure 1) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 (.of_integral_ne_zero (by simp only [id]; rw [h2]; norm_num))
  rw [variance_eq_sub hL]
  have h3 : ∫ x : ℝ, ((fun x : ℝ ↦ x) ^ 2) x ∂(expMeasure 1) = 2 := h2
  rw [h3, integral_id_expMeasure_one]
  norm_num

private lemma expMeasure_one_Iio_zero : expMeasure 1 (Set.Iio 0) = 0 := by
  have h := Kallenberg.Internal.JumpProcess.ae_nonneg_expMeasure 1
  rw [ae_iff] at h
  simp only [not_le] at h
  exact h

/-! ### The Poisson process as a renewal process -/

/-- The points of a Poisson process of rate `1` form a random walk with unit exponential steps, and
the counting process of this walk is that of the process. -/
private lemma exists_isRandomWalkFrom_of_isPoissonProcess {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure ℝ≥0} (hξ : IsPoissonProcess ξ ((1 : ℝ≥0) • lebesgueNNReal) P) :
    ∃ X : ℕ → Ω → ℝ, IsRandomWalkFrom X (expMeasure 1) (expMeasure 1) P ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, renewalCountingProcess X t ω = (ξ ω (Set.Iic t)).toReal := by
  obtain ⟨hfin, hlaw, hind⟩ := Kallenberg.Internal.JumpProcess.iid_pointSpacing_of_isPoissonProcess one_pos hξ
  rw [NNReal.coe_one] at hlaw
  let X : ℕ → Ω → ℝ := fun n ω ↦ ∑ i ∈ Finset.range (n + 1), pointSpacing (ξ ω) i
  refine ⟨X, ?_, ?_⟩
  · rw [Kallenberg.Internal.Renewal.isRandomWalkFrom_iff_exists_iid_sum]
    have h0 : X 0 = fun ω ↦ pointSpacing (ξ ω) 0 := by
      funext ω
      simp [X]
    refine ⟨by rw [h0]; exact hlaw 0, fun n ω ↦ pointSpacing (ξ ω) (n + 1), hind.precomp (add_left_injective 1), fun n ↦ hlaw _, ?_,
      ae_of_all _ fun ω n ↦ ?_⟩
    · rw [h0]
      have h := iIndepFun.indepFun_set₀ (I := {0}) (J := Set.Ici 1) (by simp) hind fun n ↦ (hlaw n).aemeasurable
      have hφ : Measurable fun x : ({0} : Set ℕ) → ℝ ↦ x ⟨0, rfl⟩ := measurable_pi_apply _
      have hψ : Measurable fun (x : Set.Ici 1 → ℝ) (n : ℕ) ↦ x ⟨n + 1, Nat.le_add_left 1 n⟩ :=
        measurable_pi_iff.2 fun n ↦ measurable_pi_apply _
      exact h.comp hφ hψ
    · simp only [X]
      rw [Finset.sum_range_succ', Finset.sum_range_one, add_comm]
  · filter_upwards [hfin, Kallenberg.Internal.JumpProcess.ae_isSimplePointMeasure_of_isPoissonProcess hξ] with ω h1 h2 t
    have hX (n : ℕ) : X n ω = ((pointTime (ξ ω) (n + 1)).untopD 0 : ℝ≥0) := by
      simp only [X, pointSpacing]
      rw [Finset.sum_range_sub (fun i ↦ (((pointTime (ξ ω) i).untopD 0 : ℝ≥0) : ℝ)), Kallenberg.Internal.JumpProcess.pointTime_zero]
      simp
    rw [renewalCountingProcess, Measure.real_def]
    congr 1
    rw [Kallenberg.Internal.Renewal.occupationMeasure_apply_eq_tsum_indicator ω measurableSet_Iic,
      ← Kallenberg.Internal.JumpProcess.isSimplePointMeasure_coe_pointCount h2, ← Kallenberg.Internal.JumpProcess.tsum_ite_succ_le]
    refine tsum_congr fun n ↦ ?_
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (h1 (n + 1))
    have h3 : n + 1 ≤ Kallenberg.Internal.JumpProcess.pointCount (ξ ω) t ↔ X n ω ∈ Set.Iic (t : ℝ) := by
      rw [← Kallenberg.Internal.JumpProcess.pointTime_le_iff_of_simple h2, hX, ← hs, WithTop.untopD_coe, Set.mem_Iic, NNReal.coe_le_coe]
      exact WithTop.coe_le_coe
    simp only [h3, Set.indicator_apply]

/-! ### Suprema over the unit interval -/

/-- A dense sequence in `[0, 1]` that contains the point `1`. -/
private noncomputable def timeSeq : ℕ → unitInterval
  | 0 => 1
  | n + 1 => TopologicalSpace.denseSeq unitInterval n

private lemma iSup_enorm_eq_iSup_timeSeq {f : unitInterval → ℝ} (hf : ∀ t, ContinuousWithinAt f (Set.Ici t) t) :
    ⨆ t, ‖f t‖ₑ = ⨆ j, ‖f (timeSeq j)‖ₑ := by
  refine le_antisymm (iSup_le fun t ↦ ?_) (iSup_le fun j ↦ le_iSup (fun t ↦ ‖f t‖ₑ) (timeSeq j))
  rcases eq_or_ne t 1 with rfl | ht
  · exact le_iSup (fun j ↦ ‖f (timeSeq j)‖ₑ) 0
  have hlt : t < 1 := lt_of_le_of_ne unitInterval.le_one' ht
  let D : Set unitInterval := Set.Ioi t ∩ Set.range (TopologicalSpace.denseSeq unitInterval)
  have h1 : t ∈ closure D := by
    have h2 := closure_minimal ((TopologicalSpace.denseRange_denseSeq unitInterval).open_subset_closure_inter (isOpen_Ioi (a := t)))
      isClosed_closure
    rw [closure_Ioi' (a := t) ⟨1, hlt⟩] at h2
    exact h2 Set.self_mem_Ici
  have h3 := ((hf t).mono (fun s hs ↦ (Set.mem_Ioi.1 hs.1).le : D ⊆ Set.Ici t)).mem_closure_image h1
  have h4 : IsClosed {y : ℝ | ‖y‖ₑ ≤ ⨆ j, ‖f (timeSeq j)‖ₑ} := isClosed_le continuous_enorm continuous_const
  refine closure_minimal ?_ h4 h3
  rintro _ ⟨_, ⟨-, n, rfl⟩, rfl⟩
  exact le_iSup (fun j ↦ ‖f (timeSeq j)‖ₑ) (n + 1)

/-! ### Centered empirical counts -/

/-- The number of the first `n` points that are at most `t`, minus its mean `n t` for uniform
points. -/
private noncomputable def centeredCount (u : ℕ → unitInterval) (n : ℕ) (t : unitInterval) : ℝ :=
  ∑ k ∈ Finset.range n, ((if u k ≤ t then 1 else 0) - (t : ℝ))

private lemma continuousWithinAt_centeredCount (u : ℕ → unitInterval) (n : ℕ) (t : unitInterval) :
    ContinuousWithinAt (centeredCount u n) (Set.Ici t) t := by
  have h (k : ℕ) : ContinuousWithinAt (fun s : unitInterval ↦ (if u k ≤ s then (1 : ℝ) else 0) - (s : ℝ)) (Set.Ici t) t := by
    refine ContinuousWithinAt.sub ?_ continuous_subtype_val.continuousWithinAt
    by_cases hk : u k ≤ t
    · refine (continuousWithinAt_const (b := (1 : ℝ))).congr (fun s hs ↦ ?_) (ite_eq_left hk)
      exact ite_eq_left (hk.trans hs)
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ (ite_eq_right hk)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (not_le.1 hk))] with s hs
      exact ite_eq_right (not_le.2 hs)
  unfold centeredCount
  exact tendsto_finsetSum _ fun k _ ↦ h k

private lemma measurable_centeredCount (n : ℕ) (t : unitInterval) : Measurable fun u ↦ centeredCount u n t :=
  Finset.measurable_sum _ fun k _ ↦
    (Measurable.ite (measurableSet_le (measurable_pi_apply k) measurable_const) measurable_const measurable_const).sub measurable_const

/-- The largest centered count of the first `n` points. -/
private noncomputable def supCount (u : ℕ → unitInterval) (n : ℕ) : ℝ≥0∞ := ⨆ t, ‖centeredCount u n t‖ₑ

private lemma measurable_supCount (n : ℕ) : Measurable fun u ↦ supCount u n := by
  have h : (fun u ↦ supCount u n) = fun u ↦ ⨆ j, ‖centeredCount u n (timeSeq j)‖ₑ :=
    funext fun u ↦ iSup_enorm_eq_iSup_timeSeq (continuousWithinAt_centeredCount u n)
  rw [h]
  exact Measurable.iSup fun j ↦ (measurable_centeredCount n _).enorm

private lemma supCount_le (u : ℕ → unitInterval) (n : ℕ) : supCount u n ≤ n := by
  refine iSup_le fun t ↦ ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  have h : ∀ k ∈ Finset.range n, |(if u k ≤ t then (1 : ℝ) else 0) - (t : ℝ)| ≤ 1 := fun k _ ↦ by
    have h0 := t.2.1
    have h1 := t.2.2
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  simpa using Finset.sum_le_sum h

private lemma centeredCount_add (u : ℕ → unitInterval) (m l : ℕ) (t : unitInterval) :
    centeredCount u (m + l) t = centeredCount u m t + centeredCount (fun i ↦ u (m + i)) l t :=
  Finset.sum_range_add _ _ _

/-- The increments of the centered counts between two times of `[m, m + L]` are controlled by the
points after `m`. -/
private lemma enorm_centeredCount_sub_le (u : ℕ → unitInterval) {m L i j : ℕ} (hi : m ≤ i) (hi' : i ≤ m + L) (hj : m ≤ j)
    (hj' : j ≤ m + L) (t : unitInterval) :
    ‖centeredCount u i t - centeredCount u j t‖ₑ ≤ 2 * ⨆ l ≤ L, supCount (fun k ↦ u (m + k)) l := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h (a : ℕ) (ha : m + a ≤ m + L) : ‖centeredCount (fun k ↦ u (m + k)) a t‖ₑ ≤ ⨆ l ≤ L, supCount (fun k ↦ u (m + k)) l :=
    (le_iSup (fun t ↦ ‖centeredCount (fun k ↦ u (m + k)) a t‖ₑ) t).trans
      (le_iSup₂ (f := fun (l : ℕ) (_ : l ≤ L) ↦ supCount (fun k ↦ u (m + k)) l) a (by omega))
  rw [centeredCount_add, centeredCount_add, add_sub_add_left_eq_sub, two_mul]
  exact enorm_sub_le.trans (add_le_add (h a hi') (h b hj'))

/-- A sequence with `a l ≤ l` that is negligible with respect to `l` has negligible running maxima.
-/
private lemma tendsto_iSup_div {a : ℕ → ℝ≥0∞} (ha : ∀ l, a l ≤ l) (h : Tendsto (fun l : ℕ ↦ a l / l) atTop (𝓝 0)) :
    Tendsto (fun L : ℕ ↦ (⨆ l ≤ L, a l) / L) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero] at h ⊢
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h (ε / 2) hε2)
  have hlim : Tendsto (fun L : ℕ ↦ (N : ℝ≥0∞) / L) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_div ENNReal.tendsto_nat_nhds_top (Or.inr (ENNReal.natCast_ne_top N))
    rwa [ENNReal.div_top] at h
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hlim (ε / 2) hε2, eventually_gt_atTop 0] with L h1 h2
  have hL0 : (L : ℝ≥0∞) ≠ 0 := by exact_mod_cast h2.ne'
  have h3 : ⨆ l ≤ L, a l ≤ N + ε / 2 * L := by
    refine iSup₂_le fun l hl ↦ ?_
    rcases lt_or_ge l N with hlN | hlN
    · exact (ha l).trans ((Nat.cast_le.2 hlN.le).trans le_self_add)
    · rcases Nat.eq_zero_or_pos l with rfl | hl0
      · exact (ha 0).trans (by simp)
      · have h4 := (ENNReal.div_le_iff (by exact_mod_cast hl0.ne') (ENNReal.natCast_ne_top l)).1 (hN l hlN)
        refine h4.trans (le_trans ?_ le_add_self)
        gcongr
  calc (⨆ l ≤ L, a l) / L ≤ (N + ε / 2 * L) / L := ENNReal.div_le_div_right h3 _
    _ = N / L + ε / 2 := by rw [ENNReal.add_div, ENNReal.mul_div_cancel_right hL0 (ENNReal.natCast_ne_top L)]
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 le_rfl
    _ = ε := ENNReal.add_halves ε

/-- The law of a sequence of independent uniform variables. -/
private noncomputable abbrev uniformSeq : Measure (ℕ → unitInterval) := Measure.infinitePi fun _ ↦ volume

private lemma cdf_map_coe_volume (t : unitInterval) : cdf ((volume : Measure unitInterval).map (↑)) (t : ℝ) = t := by
  have : IsProbabilityMeasure ((volume : Measure unitInterval).map ((↑) : unitInterval → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance
  rw [cdf_eq_real, map_measureReal_apply measurable_subtype_coe measurableSet_Iic]
  have h : ((↑) : unitInterval → ℝ) ⁻¹' Set.Iic (t : ℝ) = Set.Iic t := rfl
  rw [h, Measure.real_def, unitInterval.volume_Iic, ENNReal.toReal_ofReal t.2.1]

/-- Step for [kallenberg2021], Theorem 22.15, from Proposition 5.24: for independent uniform
variables, the largest centered count of the first `n` points is `o(n)` almost surely. -/
private lemma ae_tendsto_supCount_div : ∀ᵐ u ∂uniformSeq, Tendsto (fun n : ℕ ↦ supCount u n / n) atTop (𝓝 0) := by
  have hind : iIndepFun (fun (k : ℕ) (u : ℕ → unitInterval) ↦ (u k : ℝ)) uniformSeq :=
    iIndepFun_infinitePi (X := fun _ (x : unitInterval) ↦ (x : ℝ)) fun _ ↦ measurable_subtype_coe
  have hmap (k : ℕ) : uniformSeq.map (fun u ↦ (u k : ℝ)) = (volume : Measure unitInterval).map (↑) := by
    have h := Measure.map_map (μ := uniformSeq) measurable_subtype_coe (measurable_pi_apply k)
    rw [Measure.infinitePi_map_eval] at h
    exact h.symm
  have hm (k : ℕ) : Measurable fun u : ℕ → unitInterval ↦ (u k : ℝ) := measurable_subtype_coe.comp (measurable_pi_apply k)
  have hGC := Kallenberg.glivenkoCantelli (P := uniformSeq) (fun k u ↦ (u k : ℝ)) hm hind
    fun k ↦ ⟨(hm k).aemeasurable, (hm 0).aemeasurable, by rw [hmap, hmap]⟩
  filter_upwards [hGC] with u hu
  have h0 := ENNReal.tendsto_ofReal hu
  rw [ENNReal.ofReal_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [ENNReal.div_le_iff (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)]
  refine iSup_le fun t ↦ ?_
  have h1 : centeredCount u n t = (empiricalCDF (fun k ↦ (u k : ℝ)) n t - cdf (uniformSeq.map fun u ↦ (u 0 : ℝ)) t) * n := by
    rw [hmap, cdf_map_coe_volume, centeredCount, Finset.sum_sub_distrib, empiricalCDF]
    simp only [Subtype.coe_le_coe, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  rw [h1, enorm_mul, Real.enorm_natCast, Real.enorm_eq_ofReal_abs]
  gcongr
  refine le_ciSup (f := fun x : ℝ ↦ |empiricalCDF (fun k ↦ (u k : ℝ)) n x - cdf (uniformSeq.map fun u ↦ (u 0 : ℝ)) x|) ⟨1 + 1, ?_⟩ (t : ℝ)
  rintro _ ⟨x, rfl⟩
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [empiricalCDF, abs_mul, abs_of_pos (inv_pos.2 hn0), inv_mul_le_iff₀ hn0, mul_one]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h : ∀ k ∈ Finset.range n, |(if (u k : ℝ) ≤ x then (1 : ℝ) else 0)| ≤ 1 := fun k _ ↦ by split_ifs <;> simp
    simpa using Finset.sum_le_sum h
  · rw [abs_of_nonneg (cdf_nonneg _ _)]
    exact cdf_le_one _ _

private lemma tendstoInMeasure_iSup_supCount_div :
    TendstoInMeasure uniformSeq (fun (L : ℕ) u ↦ (⨆ l ≤ L, supCount u l) / L) atTop fun _ ↦ 0 := by
  refine Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_of_ae
    (fun L ↦ ((Measurable.iSup fun l ↦ Measurable.iSup fun _ ↦ measurable_supCount l).div_const _).aemeasurable) ?_
  filter_upwards [ae_tendsto_supCount_div] with u hu using tendsto_iSup_div (supCount_le u) hu

/-! ### A Poisson number of uniform points -/

/-- The point measure of the first `k` points of a sequence. -/
private noncomputable def pointMeasure (u : ℕ → unitInterval) (k : ℕ) : Measure unitInterval :=
  ∑ i ∈ Finset.range k, Measure.dirac (u i)

private lemma measurable_pointMeasure : Measurable fun p : (ℕ → unitInterval) × ℕ ↦ pointMeasure p.1 p.2 :=
  Kallenberg.Internal.PointProcesses.FiniteModel.finEta_measurable.comp measurable_inr

private lemma pointMeasure_univ (u : ℕ → unitInterval) (k : ℕ) : pointMeasure u k Set.univ = k := by
  simp [pointMeasure]

private lemma toReal_pointMeasure_Iic (u : ℕ → unitInterval) (k : ℕ) (t : unitInterval) :
    (pointMeasure u k (Set.Iic t)).toReal = centeredCount u k t + t * k := by
  rw [pointMeasure, Measure.finsetSum_apply, ENNReal.toReal_sum fun i _ ↦ measure_ne_top _ _, centeredCount,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (k : ℝ), sub_add_cancel]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply]
  by_cases h : u i ≤ t
  · rw [ite_eq_left (show u i ∈ Set.Iic t from h), ite_eq_left h]
    simp
  · rw [ite_eq_right (show u i ∉ Set.Iic t from h), ite_eq_right h]
    simp

private lemma isPoissonProcess_pointMeasure {r : ℝ≥0} (hr : r ≠ 0) :
    IsPoissonProcess (fun p : (ℕ → unitInterval) × ℕ ↦ pointMeasure p.1 p.2) (r • (volume : Measure unitInterval))
      (uniformSeq.prod (poissonMeasure r)) := by
  let ν : Measure unitInterval := r • volume
  have huniv : ν Set.univ = r := by simp [ν]
  have hν : ν ≠ 0 := fun h ↦ hr (by simpa [h] using huniv.symm)
  have h1 : Kallenberg.Internal.PointProcesses.FiniteModel.finProbNonzero ν = volume := by
    rw [Kallenberg.Internal.PointProcesses.FiniteModel.finProbNonzero, huniv]
    ext s _
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, ENNReal.smul_def, smul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (by exact_mod_cast hr) ENNReal.coe_ne_top, one_mul]
  have h2 : (ν Set.univ).toNNReal = r := by rw [huniv, ENNReal.toNNReal_coe]
  have hP : Kallenberg.Internal.PointProcesses.FiniteModel.finP ν = (uniformSeq.prod (poissonMeasure r)).map Sum.inr := by
    rw [Kallenberg.Internal.PointProcesses.FiniteModel.finP, dite_eq_right hν, Kallenberg.Internal.PointProcesses.FiniteModel.finBaseProb]
    simp only [h1, h2]
  have := Kallenberg.Internal.PointProcesses.FiniteModel.isProbabilityMeasure_finP ν
  have h := Kallenberg.Internal.PointProcesses.FiniteModel.finite_isPoissonProcess ν
  refine Kallenberg.Internal.JumpProcess.isPoissonProcess_of_identDistrib measurable_pointMeasure
    ⟨measurable_pointMeasure.aemeasurable, h.measurable.aemeasurable, ?_⟩ h
  rw [hP, Measure.map_map h.measurable measurable_inr]
  rfl

/-- A Poisson number of independent uniform points, on any probability space, forms a Poisson
process. -/
private lemma isPoissonProcess_pointMeasure_comp {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {r : ℝ≥0}
    (hr : r ≠ 0) {U : Ω → ℕ → unitInterval} {κ : Ω → ℕ}
    (h : MeasurePreserving (fun ω ↦ (U ω, κ ω)) P (uniformSeq.prod (poissonMeasure r))) :
    IsPoissonProcess (fun ω ↦ pointMeasure (U ω) (κ ω)) (r • (volume : Measure unitInterval)) P := by
  have hm : Measurable fun ω ↦ pointMeasure (U ω) (κ ω) :=
    Measurable.comp (g := fun p : (ℕ → unitInterval) × ℕ ↦ pointMeasure p.1 p.2) (f := fun ω ↦ (U ω, κ ω)) measurable_pointMeasure h.measurable
  refine Kallenberg.Internal.JumpProcess.isPoissonProcess_of_identDistrib hm
    ⟨hm.aemeasurable, measurable_pointMeasure.aemeasurable, ?_⟩ (isPoissonProcess_pointMeasure hr)
  rw [← h.map_eq, Measure.map_map measurable_pointMeasure h.measurable]
  rfl

/-- Chebyshev's inequality for the Poisson law. -/
private lemma poissonMeasure_le_abs_sub {r : ℝ≥0} (hr : r ≠ 0) {L : ℝ} (hL : 0 < L) :
    poissonMeasure r {k : ℕ | L ≤ |(k : ℝ) - r|} ≤ ENNReal.ofReal (r / L ^ 2) := by
  have h1 : ∫⁻ k : ℕ, (k : ℝ≥0∞) ^ 2 ∂poissonMeasure r = r + (r : ℝ≥0∞) ^ 2 := by
    have h := Kallenberg.Internal.PointProcesses.lintegral_sq_poisson (isPoissonProcess_pointMeasure hr) (f := fun _ ↦ 1) measurable_const
    simp only [lintegral_const, one_mul, one_pow, pointMeasure_univ, Measure.smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul,
      mul_one] at h
    rw [← h]
    exact ((measurePreserving_snd (μ := uniformSeq) (ν := poissonMeasure r)).lintegral_comp
      (f := fun k : ℕ ↦ (k : ℝ≥0∞) ^ 2) measurable_from_nat).symm
  have h2 : ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂poissonMeasure r = r := Kallenberg.Internal.PointProcesses.lintegral_natCast_poissonMeasure r
  have h3 : ∫⁻ k : ℕ, ENNReal.ofReal (((k : ℝ) - r) ^ 2) ∂poissonMeasure r = r := by
    have h4 (k : ℕ) : ENNReal.ofReal (((k : ℝ) - r) ^ 2) + 2 * r * k = (k : ℝ≥0∞) ^ 2 + (r : ℝ≥0∞) ^ 2 := by
      have h5 : (2 * r * k : ℝ≥0∞) = ENNReal.ofReal (2 * r * k) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        simp
      have h6 : (k : ℝ≥0∞) ^ 2 + (r : ℝ≥0∞) ^ 2 = ENNReal.ofReal ((k : ℝ) ^ 2 + (r : ℝ) ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity)]
        simp
      rw [h5, h6, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    have h7 := lintegral_congr (μ := poissonMeasure r) h4
    rw [lintegral_add_right _ measurable_from_nat, lintegral_add_right _ measurable_const, lintegral_const_mul _ measurable_from_nat, h1, h2,
      lintegral_const, measure_univ, mul_one] at h7
    refine (ENNReal.add_left_inj (a := (r : ℝ≥0∞) ^ 2 + (r : ℝ≥0∞) ^ 2) (by finiteness)).1 ?_
    rw [← add_assoc (r : ℝ≥0∞), ← h7]
    ring
  have h4 := mul_meas_ge_le_lintegral (μ := poissonMeasure r) (f := fun k : ℕ ↦ ENNReal.ofReal (((k : ℝ) - r) ^ 2)) measurable_from_nat
    (ENNReal.ofReal (L ^ 2))
  rw [h3] at h4
  have hL2 : 0 < L ^ 2 := by positivity
  rw [ENNReal.ofReal_div_of_pos hL2, ENNReal.ofReal_coe_nnreal,
    ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hL2).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  refine le_trans ?_ h4
  gcongr
  intro hk
  exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ hL.le hk 2).trans_eq (sq_abs _))

/-! ### Removing the Poisson number of points -/

/-- Step for [kallenberg2021], Theorem 22.15, the change from a Poisson number of points of mean
`n + 1` to `n + 1` points: the centered counts differ by `o(√n)` in probability, uniformly. No
independence between the points and their number is needed. -/
private lemma tendstoInMeasure_iSup_centeredCount_sub {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {U : Ω → ℕ → unitInterval} (hU : HasLaw U uniformSeq P) {κ : ℕ → Ω → ℕ}
    (hκ : ∀ n, HasLaw (κ n) (poissonMeasure ((n + 1 : ℕ) : ℝ≥0)) P) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (⨆ t, ‖centeredCount (U ω) (κ n ω) t - centeredCount (U ω) (n + 1) t‖ₑ) /
      ENNReal.ofReal √((n + 1 : ℕ) : ℝ)) atTop fun _ ↦ 0 := by
  refine tendstoInMeasure_of_ne_top fun ε hε hεt ↦ ?_
  simp_rw [ENNReal.edist_zero_right]
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨A, hA1, hA⟩ := ((eventually_ge_atTop 1).and (ENNReal.tendsto_nhds_zero.1 ENNReal.tendsto_inv_nat_nhds_zero (δ / 2) hδ2)).exists
  let L : ℕ → ℕ := fun n ↦ A * (Nat.sqrt (n + 1) + 1)
  have hsq : Tendsto (fun n ↦ Nat.sqrt (n + 1)) atTop atTop :=
    tendsto_atTop.2 fun b ↦ by
      filter_upwards [eventually_ge_atTop (b * b)] with n hn using Nat.le_sqrt.2 (hn.trans (Nat.le_succ n))
  have hL : Tendsto (fun n ↦ 2 * L n) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) hsq
    simp only [L]
    nlinarith
  let e : ℝ≥0∞ := ε / (8 * A)
  have hA0 : (A : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hA1)
  have h8 : (8 * A : ℝ≥0∞) ≠ 0 := mul_ne_zero (by norm_num) hA0
  have he : 0 < e := ENNReal.div_pos hε.ne' (by finiteness)
  have hsmall := (Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_iff _).1 tendstoInMeasure_iSup_supCount_div e he
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (hsmall.comp hL) (δ / 2) hδ2, hsq.eventually_ge_atTop (2 * A)] with n hn hn2
  let B : Set (ℕ → unitInterval) := {u | e ≤ (⨆ l ≤ 2 * L n, supCount u l) / ((2 * L n : ℕ) : ℝ≥0∞)}
  have hB : MeasurableSet B :=
    measurableSet_le measurable_const ((Measurable.iSup fun l ↦ Measurable.iSup fun _ ↦ measurable_supCount l).div_const _)
  have hs0 : 1 ≤ Nat.sqrt (n + 1) := Nat.le_sqrt.2 (by omega)
  have hs1 : Nat.sqrt (n + 1) * Nat.sqrt (n + 1) ≤ n + 1 := Nat.sqrt_le (n + 1)
  have hLn : L n ≤ n + 1 := by
    simp only [L]
    nlinarith
  have hL0 : 0 < L n := by simp only [L]; positivity
  have hshift : Measurable fun (u : ℕ → unitInterval) (i : ℕ) ↦ u (n + 1 - L n + i) := measurable_pi_iff.2 fun i ↦ measurable_pi_apply _
  have hsub : {ω | ε ≤ (⨆ t, ‖centeredCount (U ω) (κ n ω) t - centeredCount (U ω) (n + 1) t‖ₑ) / ENNReal.ofReal √((n + 1 : ℕ) : ℝ)} ⊆
      κ n ⁻¹' {k : ℕ | (L n : ℝ) ≤ |(k : ℝ) - (((n + 1 : ℕ) : ℝ≥0) : ℝ)|} ∪ U ⁻¹' ((fun u i ↦ u (n + 1 - L n + i)) ⁻¹' B) := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    by_cases hk : (L n : ℝ) ≤ |(κ n ω : ℝ) - (((n + 1 : ℕ) : ℝ≥0) : ℝ)|
    · exact Or.inl hk
    refine Or.inr ?_
    rw [not_le, abs_lt, NNReal.coe_natCast] at hk
    have hk1 : n + 1 < κ n ω + L n := by
      have := hk.1
      have h : ((n + 1 : ℕ) : ℝ) < ((κ n ω + L n : ℕ) : ℝ) := by push_cast at this ⊢; linarith
      exact_mod_cast h
    have hk2 : κ n ω < n + 1 + L n := by
      have := hk.2
      have h : (κ n ω : ℝ) < ((n + 1 + L n : ℕ) : ℝ) := by push_cast at this ⊢; linarith
      exact_mod_cast h
    set S : ℝ≥0∞ := ⨆ l ≤ 2 * L n, supCount (fun i ↦ U ω (n + 1 - L n + i)) l with hS
    change e ≤ S / ((2 * L n : ℕ) : ℝ≥0∞)
    have h1 : (⨆ t, ‖centeredCount (U ω) (κ n ω) t - centeredCount (U ω) (n + 1) t‖ₑ) ≤ 2 * S :=
      iSup_le fun t ↦ enorm_centeredCount_sub_le (U ω) (by omega) (by omega) (by omega) (by omega) t
    have hr1 : 1 ≤ √((n + 1 : ℕ) : ℝ) := Real.one_le_sqrt.2 (by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have ha0 : ENNReal.ofReal √((n + 1 : ℕ) : ℝ) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
    have h2 : ε * ENNReal.ofReal √((n + 1 : ℕ) : ℝ) ≤ 2 * S :=
      ((ENNReal.le_div_iff_mul_le (Or.inl ha0) (Or.inl ENNReal.ofReal_ne_top)).1 hω).trans h1
    have h3 : ((2 * L n : ℕ) : ℝ≥0∞) ≤ 4 * A * ENNReal.ofReal √((n + 1 : ℕ) : ℝ) := by
      have h4 : (4 * A : ℝ≥0∞) = ENNReal.ofReal (4 * A) := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        simp
      rw [h4, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 := Real.nat_sqrt_le_real_sqrt (a := n + 1)
      simp only [L]
      push_cast at h5 hr1 ⊢
      have hA' : (0 : ℝ) ≤ A := Nat.cast_nonneg A
      nlinarith [mul_le_mul_of_nonneg_left h5 hA', mul_le_mul_of_nonneg_left hr1 hA']
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast (by omega : 2 * L n ≠ 0))) (Or.inl (ENNReal.natCast_ne_top _))]
    refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 (le_trans ?_ h2)
    have h6 : e * (8 * A) = ε := ENNReal.div_mul_cancel h8 (by finiteness)
    calc 2 * (e * ((2 * L n : ℕ) : ℝ≥0∞)) ≤ 2 * (e * (4 * A * ENNReal.ofReal √((n + 1 : ℕ) : ℝ))) := by gcongr
      _ = e * (8 * A) * ENNReal.ofReal √((n + 1 : ℕ) : ℝ) := by ring
      _ = _ := by rw [h6]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [← ENNReal.add_halves δ]
  refine add_le_add ?_ ?_
  · rw [← Measure.map_apply_of_aemeasurable (hκ n).aemeasurable MeasurableSet.of_discrete, (hκ n).map_eq]
    refine (poissonMeasure_le_abs_sub (by positivity) (Nat.cast_pos.2 hL0)).trans (le_trans ?_ hA)
    have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA1
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : √((n + 1 : ℕ) : ℝ) ≤ Nat.sqrt (n + 1) + 1 := (Real.real_sqrt_lt_nat_sqrt_succ (a := n + 1)).le
    have h6 : ((n + 1 : ℕ) : ℝ) ≤ (Nat.sqrt (n + 1) + 1) ^ 2 := (Real.sqrt_le_left (by positivity)).1 h5
    have h7 : (L n : ℝ) = A * (Nat.sqrt (n + 1) + 1) := by simp only [L]; push_cast; ring
    rw [NNReal.coe_natCast, h7, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by linarith), mul_pow, one_mul]
    have h8 : ((n + 1 : ℕ) : ℝ) * A ≤ (Nat.sqrt (n + 1) + 1) ^ 2 * A := mul_le_mul_of_nonneg_right h6 (by linarith)
    nlinarith [mul_nonneg (sq_nonneg ((Nat.sqrt (n + 1) : ℝ) + 1)) (mul_nonneg (by linarith : (0 : ℝ) ≤ A) (by linarith : (0 : ℝ) ≤ A - 1))]
  · rw [← Measure.map_apply_of_aemeasurable hU.aemeasurable (hshift hB), hU.map_eq, ← Measure.map_apply hshift hB,
      Kallenberg.Internal.Renewal.infinitePi_map_shift]
    exact hn

/-! ### The points of a measure on `[0, N]`, carried to the unit interval -/

/-- The map `s ↦ s / N` from `[0, N]` to the unit interval. -/
private noncomputable def scaleMap (N s : ℝ≥0) : unitInterval :=
  ⟨((min (s / N) 1 : ℝ≥0) : ℝ), NNReal.coe_nonneg _, by exact_mod_cast min_le_right (s / N) 1⟩

private lemma measurable_scaleMap (N : ℝ≥0) : Measurable (scaleMap N) := by
  refine Measurable.subtype_mk ?_
  fun_prop

private lemma preimage_scaleMap_Iic {N : ℝ≥0} (hN : N ≠ 0) (t : unitInterval) :
    scaleMap N ⁻¹' Set.Iic t ∩ Set.Iic N = Set.Iic (N * unitInterval.toNNReal t) := by
  have hN0 : 0 < N := pos_iff_ne_zero.2 hN
  have ht1 : unitInterval.toNNReal t ≤ 1 := t.2.2
  ext s
  have h1 : scaleMap N s ≤ t ↔ min (s / N) 1 ≤ unitInterval.toNNReal t := Iff.rfl
  rw [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Iic, Set.mem_Iic, h1]
  constructor
  · rintro ⟨h2, h3⟩
    rw [min_eq_left ((div_le_one hN0).2 h3), div_le_iff₀ hN0, mul_comm] at h2
    exact h2
  · intro h2
    refine ⟨(min_le_left _ _).trans ?_, h2.trans (mul_le_of_le_one_right zero_le ht1)⟩
    rwa [div_le_iff₀ hN0, mul_comm]

/-- The trace on `[0, N]` of a measure on the half-line, carried to the unit interval by
`s ↦ s / N`. -/
private noncomputable def scaledMeasure (N : ℝ≥0) (η : Measure ℝ≥0) : Measure unitInterval :=
  (η.restrict (Set.Iic N)).map (scaleMap N)

private lemma scaledMeasure_Iic {N : ℝ≥0} (hN : N ≠ 0) (η : Measure ℝ≥0) (t : unitInterval) :
    scaledMeasure N η (Set.Iic t) = η (Set.Iic (N * unitInterval.toNNReal t)) := by
  rw [scaledMeasure, Measure.map_apply (measurable_scaleMap N) measurableSet_Iic,
    Measure.restrict_apply (measurable_scaleMap N measurableSet_Iic), preimage_scaleMap_Iic hN]

private lemma scaledMeasure_univ {N : ℝ≥0} (hN : N ≠ 0) (η : Measure ℝ≥0) :
    scaledMeasure N η Set.univ = η (Set.Iic N) := by
  have h1 : (Set.univ : Set unitInterval) = Set.Iic 1 := by
    ext x
    simpa using unitInterval.le_one' (t := x)
  have h2 : unitInterval.toNNReal 1 = 1 := rfl
  rw [h1, scaledMeasure_Iic hN, h2, mul_one]

private lemma isPoissonProcess_scaledMeasure {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : Ω → Measure ℝ≥0}
    (hξ : IsPoissonProcess ξ ((1 : ℝ≥0) • lebesgueNNReal) P) {N : ℝ≥0} (hN : N ≠ 0) :
    IsPoissonProcess (fun ω ↦ scaledMeasure N (ξ ω)) (N • (volume : Measure unitInterval)) P := by
  have h1 : scaledMeasure N ((1 : ℝ≥0) • lebesgueNNReal) = N • (volume : Measure unitInterval) := by
    refine (Measure.ext_of_Iic _ _ fun t ↦ ?_).symm
    rw [scaledMeasure_Iic hN, one_smul, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic, Measure.smul_apply, unitInterval.volume_Iic, ENNReal.coe_mul,
      ENNReal.smul_def, smul_eq_mul]
    congr 1
    exact ENNReal.ofReal_coe_nnreal (p := unitInterval.toNNReal t)
  have h2 := Kallenberg.Internal.PointProcesses.isPoissonProcess_restrict hξ (measurableSet_Iic (a := N))
  have : SigmaFinite ((((1 : ℝ≥0) • lebesgueNNReal).restrict (Set.Iic N)).map (scaleMap N)) := by
    change SigmaFinite (scaledMeasure N ((1 : ℝ≥0) • lebesgueNNReal))
    rw [h1]
    infer_instance
  have h3 := Kallenberg.Internal.PointProcesses.isPoissonProcess_map_of_measurable (measurable_scaleMap N) h2
  rw [← h1]
  exact h3

/-! ### Brownian bridges as random continuous functions -/

/-- A Brownian bridge is almost surely equal to a random variable with values in the continuous
functions, which is a Brownian bridge. -/
private lemma exists_continuousMap_version {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : unitInterval → Ω → ℝ}
    (hX : IsBrownianBridgeReal X P) :
    ∃ F : Ω → C(unitInterval, ℝ), Measurable F ∧ (∀ᵐ ω ∂P, ∀ t, F ω t = X t ω) ∧ IsBrownianBridgeReal (fun t ω ↦ F ω t) P := by
  obtain ⟨Y, hYm, hYc, hYX⟩ :=
    Kallenberg.Internal.Supplements.exists_measurable_continuous_version hX.isGaussianProcess.aemeasurable hX.cont
  have h (t : unitInterval) : X t =ᵐ[P] Y t := by
    filter_upwards [hYX] with ω hω using (hω t).symm
  refine ⟨fun ω ↦ ⟨(Y · ω), hYc ω⟩, ContinuousMap.measurable_iff_eval.2 hYm, hYX,
    ⟨⟨hX.isGaussianProcess.congr h, fun t ↦ ?_, fun s t ↦ ?_⟩, ae_of_all _ hYc⟩⟩
  · exact (integral_congr_ae (h t)).symm.trans (hX.integral_eval t)
  · rw [← hX.covariance_eval s t]
    change cov[Y s, Y t; P] = _
    rw [covariance, covariance, integral_congr_ae (h s), integral_congr_ae (h t)]
    refine integral_congr_ae ?_
    filter_upwards [h s, h t] with ω h1 h2
    rw [h1, h2]

/-- A random continuous function with the law of a Brownian bridge is a Brownian bridge. -/
private lemma isBrownianBridgeReal_of_identDistrib {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω}
    {P' : Measure Ω'} {F : Ω → C(unitInterval, ℝ)} {G : Ω' → C(unitInterval, ℝ)} (h : IdentDistrib F G P P')
    (hG : IsBrownianBridgeReal (fun t ω ↦ G ω t) P') : IsBrownianBridgeReal (fun t ω ↦ F ω t) P := by
  have hev (t : unitInterval) : Measurable fun f : C(unitInterval, ℝ) ↦ f t := ContinuousMap.measurable_iff_eval.1 measurable_id t
  refine ⟨⟨⟨fun J ↦ ?_⟩, fun t ↦ ?_, fun s t ↦ ?_⟩, ae_of_all _ fun ω ↦ (F ω).continuous⟩
  · have hJ := h.comp (u := fun f : C(unitInterval, ℝ) ↦ J.restrict fun t ↦ f t) (measurable_pi_iff.2 fun t ↦ hev t)
    refine ⟨hJ.aemeasurable_fst, ?_⟩
    have h1 := (hG.isGaussianProcess.hasGaussianLaw J).isGaussian_map
    have h2 := hJ.map_eq
    change IsGaussian (P.map fun ω ↦ J.restrict fun t ↦ F ω t)
    change P.map (fun ω ↦ J.restrict fun t ↦ F ω t) = P'.map (fun ω ↦ J.restrict fun t ↦ G ω t) at h2
    rw [h2]
    exact h1
  · exact (h.comp (hev t)).integral_eq.trans (hG.integral_eval t)
  · rw [← hG.covariance_eval s t]
    have hl : HasLaw F (P'.map G) P := ⟨h.aemeasurable_fst, h.map_eq⟩
    have hl' : HasLaw G (P'.map G) P' := ⟨h.aemeasurable_snd, rfl⟩
    exact (hl.covariance_fun_comp (hev s).aemeasurable (hev t).aemeasurable).trans
      (hl'.covariance_fun_comp (hev s).aemeasurable (hev t).aemeasurable).symm

/-- The error of the approximation of a centered point measure on `[0, 1]`, divided by `√(n + 1)`,
by a continuous function. -/
private noncomputable def bridgeError (n : ℕ) (p : Measure unitInterval × C(unitInterval, ℝ)) : ℝ≥0∞ :=
  ⨆ j, ‖(√((n + 1 : ℕ) : ℝ))⁻¹ * ((p.1 (Set.Iic (timeSeq j))).toReal - timeSeq j * (p.1 Set.univ).toReal) - p.2 (timeSeq j)‖ₑ

private lemma measurable_bridgeError (n : ℕ) : Measurable (bridgeError n) := by
  refine Measurable.iSup fun j ↦ Measurable.enorm (Measurable.sub (Measurable.const_mul (Measurable.sub ?_ (Measurable.const_mul ?_ _)) _) ?_)
  · exact ((Measure.measurable_coe measurableSet_Iic).comp measurable_fst).ennreal_toReal
  · exact ((Measure.measurable_coe MeasurableSet.univ).comp measurable_fst).ennreal_toReal
  · exact (ContinuousMap.measurable_iff_eval.1 measurable_id (timeSeq j)).comp measurable_snd

private lemma bridgeError_pointMeasure (n : ℕ) (u : ℕ → unitInterval) (k : ℕ) (b : C(unitInterval, ℝ)) :
    bridgeError n (pointMeasure u k, b) = ⨆ t, ‖(√((n + 1 : ℕ) : ℝ))⁻¹ * centeredCount u k t - b t‖ₑ := by
  have h (t : unitInterval) :
      ContinuousWithinAt (fun t ↦ (√((n + 1 : ℕ) : ℝ))⁻¹ * centeredCount u k t - b t) (Set.Ici t) t :=
    (continuousWithinAt_const.mul (continuousWithinAt_centeredCount u k t)).sub b.continuous.continuousWithinAt
  rw [iSup_enorm_eq_iSup_timeSeq h]
  refine iSup_congr fun j ↦ ?_
  dsimp only
  rw [toReal_pointMeasure_Iic, pointMeasure_univ, ENNReal.toReal_natCast, add_sub_cancel_right]

/-! ### The approximation for Poisson processes -/

/-- Step for [kallenberg2021], Theorem 22.15, the case of a Poisson number of points: there are
Poisson processes on `[0, 1]` with intensity `n + 1` times Lebesgue measure, and Brownian bridges
close to them. It follows from Theorem 22.13 for unit exponential waiting times. -/
private lemma exists_isPoissonProcess_tendstoInMeasure_bridgeError :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (M : ℕ → Ω → Measure unitInterval) (β : ℕ → Ω → C(unitInterval, ℝ)),
      IsProbabilityMeasure P ∧ (∀ n, IsPoissonProcess (M n) (((n + 1 : ℕ) : ℝ≥0) • (volume : Measure unitInterval)) P) ∧
        (∀ n, Measurable (β n)) ∧ (∀ n, IsBrownianBridgeReal (fun t ω ↦ β n ω t) P) ∧
          TendstoInMeasure P (fun n ω ↦ bridgeError n (M n ω, β n ω)) atTop fun _ ↦ 0 := by
  have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  obtain ⟨Ω₀, _, P₀, ξ, _, hξ⟩ := Kallenberg.Internal.InfinitelyDivisible.exists_isPoissonProcess ((1 : ℝ≥0) • lebesgueNNReal)
  obtain ⟨X, hX, hXξ⟩ := exists_isRandomWalkFrom_of_isPoissonProcess hξ
  obtain ⟨Ω, _, P, π, W, hP, hπ, -, hW, hlim, -⟩ := exists_isBrownianReal_tendstoInMeasure_and_ae_tendsto_renewalCountingProcess hX
    expMeasure_one_Iio_zero expMeasure_one_Iio_zero integral_id_expMeasure_one one_pos variance_id_expMeasure_one
  let N : ℕ → ℝ≥0 := fun n ↦ ((n + 1 : ℕ) : ℝ≥0)
  have hN (n : ℕ) : N n ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
  have hbridge (n : ℕ) := exists_continuousMap_version (Kallenberg.Internal.Supplements.isBrownianBridgeReal_sub_mul (hW.smul (hN n)))
  choose β hβm hβeq hβ using hbridge
  refine ⟨Ω, inferInstance, P, fun n ω ↦ scaledMeasure (N n) (ξ (π ω)), β, hP, fun n ↦ ?_, hβm, hβ, ?_⟩
  · refine Kallenberg.Internal.JumpProcess.isPoissonProcess_of_identDistrib
      ((isPoissonProcess_scaledMeasure hξ (hN n)).measurable.comp hπ.measurable) ?_ (isPoissonProcess_scaledMeasure hξ (hN n))
    have hm := (isPoissonProcess_scaledMeasure hξ (hN n)).measurable
    refine ⟨(hm.comp hπ.measurable).aemeasurable, hm.aemeasurable, ?_⟩
    have h := Measure.map_map (μ := P) hm hπ.measurable
    rw [hπ.map_eq] at h
    exact h.symm
  · have hNt : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have h1 := hlim.comp hNt
    refine Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_of_le (fun n ↦ ?_)
      (Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_add h1 h1)
    filter_upwards [hβeq n, hπ.quasiMeasurePreserving.ae hXξ] with ω h2 h3
    let D : ℝ≥0 → Ω → ℝ := fun s ω ↦ renewalCountingProcess X s (π ω) - s - 1 * W s ω
    have hN0 : (0 : ℝ) < N n := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (hN n))
    have hs0 : 0 < √(N n : ℝ) := Real.sqrt_pos.2 hN0
    have hcast : ((n + 1 : ℕ) : ℝ) = (N n : ℝ) := (NNReal.coe_natCast _).symm
    change bridgeError n _ ≤ runningSup D (N n) ω / ENNReal.ofReal √(N n) + runningSup D (N n) ω / ENNReal.ofReal √(N n)
    refine iSup_le fun j ↦ ?_
    generalize timeSeq j = t
    dsimp only
    have ht : unitInterval.toNNReal t ≤ 1 := t.2.2
    have hD (s : ℝ≥0) (hs : s ≤ N n) : ‖(√(N n : ℝ))⁻¹ * D s ω‖ₑ ≤ runningSup D (N n) ω / ENNReal.ofReal √(N n) := by
      rw [enorm_mul, Real.enorm_eq_ofReal (inv_pos.2 hs0).le, ENNReal.ofReal_inv_of_pos hs0, mul_comm, div_eq_mul_inv]
      gcongr
      exact le_iSup₂ (f := fun (s : ℝ≥0) (_ : s ≤ N n) ↦ ‖D s ω‖ₑ) s hs
    have key : (√((n + 1 : ℕ) : ℝ))⁻¹ * ((scaledMeasure (N n) (ξ (π ω)) (Set.Iic t)).toReal -
        t * (scaledMeasure (N n) (ξ (π ω)) Set.univ).toReal) - β n ω t =
          (√(N n : ℝ))⁻¹ * D (N n * unitInterval.toNNReal t) ω - t * ((√(N n : ℝ))⁻¹ * D (N n) ω) := by
      have h4 : ((unitInterval.toNNReal t : ℝ≥0) : ℝ) = t := rfl
      rw [h2 t, scaledMeasure_Iic (hN n), scaledMeasure_univ (hN n), ← h3, ← h3, hcast]
      simp only [D, NNReal.coe_mul, h4, mul_one]
      ring
    rw [key]
    refine enorm_sub_le.trans (add_le_add (hD _ (mul_le_of_le_one_right zero_le ht)) ?_)
    rw [enorm_mul]
    refine (mul_le_of_le_one_left zero_le ?_).trans (hD _ le_rfl)
    rw [Real.enorm_eq_ofReal t.2.1]
    exact ENNReal.ofReal_le_one.2 t.2.2

/-! ### The quantile function -/

/-- A quantile function `q` of a law with distribution function `F`: for almost every `u`, the
inequalities `q u ≤ x` and `u ≤ F x` are equivalent for all `x` at once, and `q` carries the uniform
law to the given law. -/
private lemma exists_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ q : unitInterval → ℝ, Measurable q ∧ (volume : Measure unitInterval).map q = μ ∧
      ∀ᵐ u ∂(volume : Measure unitInterval), ∀ x, q u ≤ x ↔ (u : ℝ) ≤ cdf μ x := by
  classical
  let q : unitInterval → ℝ := fun u ↦ if u ∈ Set.Ioo (0 : unitInterval) 1 then sInf {x | (u : ℝ) ≤ cdf μ x} else 0
  have hq (u : unitInterval) (hu : u ∈ Set.Ioo (0 : unitInterval) 1) (x : ℝ) : q u ≤ x ↔ (u : ℝ) ≤ cdf μ x := by
    have hu0 : (0 : ℝ) < u := hu.1
    have hu1 : (u : ℝ) < 1 := hu.2
    have hne : {x | (u : ℝ) ≤ cdf μ x}.Nonempty := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hu1)).exists.imp fun _ h ↦ h.le
    have hbdd : BddBelow {x | (u : ℝ) ≤ cdf μ x} := by
      obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hu0)).exists
      exact ⟨a, fun y hy ↦ (not_lt.1 fun hlt ↦ (ha.trans_le hy).not_ge (monotone_cdf μ hlt.le))⟩
    have hqu : q u = sInf {x | (u : ℝ) ≤ cdf μ x} := ite_eq_left hu
    rw [hqu]
    refine ⟨fun h ↦ le_trans ?_ (monotone_cdf μ h), fun h ↦ csInf_le hbdd h⟩
    have hrc : Tendsto (cdf μ) (𝓝[>] sInf {x | (u : ℝ) ≤ cdf μ x}) (𝓝 (cdf μ (sInf {x | (u : ℝ) ≤ cdf μ x}))) :=
      ((cdf μ).right_continuous _).mono Set.Ioi_subset_Ici_self
    refine ge_of_tendsto hrc ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt hne hy
    exact le_trans hz (monotone_cdf μ hzy.le)
  have hae : ∀ᵐ u ∂(volume : Measure unitInterval), u ∈ Set.Ioo (0 : unitInterval) 1 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := (volume : Measure unitInterval)) 0),
      compl_mem_ae_iff.2 (measure_singleton (μ := (volume : Measure unitInterval)) 1)] with u h0 h1
    exact ⟨lt_of_le_of_ne unitInterval.nonneg' (Ne.symm h0), lt_of_le_of_ne unitInterval.le_one' h1⟩
  have hqae : ∀ᵐ u ∂(volume : Measure unitInterval), ∀ x, q u ≤ x ↔ (u : ℝ) ≤ cdf μ x := by
    filter_upwards [hae] with u hu using hq u hu
  have hqm : Measurable q := by
    refine measurable_of_Iic fun x ↦ ?_
    have h : q ⁻¹' Set.Iic x = (Set.Ioo 0 1 ∩ {u : unitInterval | (u : ℝ) ≤ cdf μ x}) ∪ ((Set.Ioo 0 1)ᶜ ∩ {_u : unitInterval | 0 ≤ x}) := by
      ext u
      by_cases hu : u ∈ Set.Ioo (0 : unitInterval) 1
      · have h1 := hq u hu x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, hu, not_true_eq_false, true_and,
          false_and, or_false, h1]
        rfl
      · have h1 : q u = 0 := ite_eq_right hu
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, hu, not_false_eq_true, true_and,
          false_and, false_or, h1]
        rfl
    rw [h]
    exact (measurableSet_Ioo.inter (measurableSet_le measurable_subtype_coe measurable_const)).union
      (measurableSet_Ioo.compl.inter (MeasurableSet.const _))
  refine ⟨q, hqm, ?_, hqae⟩
  have : IsProbabilityMeasure ((volume : Measure unitInterval).map q) :=
    (Measure.isProbabilityMeasure_map_iff hqm.aemeasurable).2 inferInstance
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [Measure.map_apply hqm measurableSet_Iic, ← ofReal_cdf μ x]
  have h : q ⁻¹' Set.Iic x =ᵐ[volume] Set.Iic (⟨cdf μ x, cdf_nonneg μ x, cdf_le_one μ x⟩ : unitInterval) := by
    filter_upwards [hqae] with u hu using propext (hu x)
  rw [measure_congr h, unitInterval.volume_Iic]

/-! ### The approximation of empirical distribution functions -/

/-- Step for [kallenberg2021], Theorem 22.15, reduction to uniform variables: on an extension, an
i.i.d. sequence `ξ` with distribution function `F` comes with independent uniform variables `U k`
such that, almost surely, `ξ k ≤ x` iff `U k ≤ F x`, for all `k` and `x`. -/
private lemma exists_extension_uniform {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hind : iIndepFun ξ P) (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (U : Ω' → ℕ → unitInterval),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ MeasurePreserving U P' uniformSeq ∧
        ∀ᵐ ω ∂P', ∀ k x, ξ k (π ω) ≤ x ↔ (U ω k : ℝ) ≤ cdf (P.map (ξ 0)) x := by
  have hP : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hm (n : ℕ) : AEMeasurable (ξ n) P := (hid n).aemeasurable_fst
  set μ : Measure ℝ := P.map (ξ 0) with hμ
  have hμP : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff (hm 0)).2 hP
  obtain ⟨q, hqm, hqμ, hq⟩ := exists_quantile μ
  let V : Ω → ℕ → ℝ := fun ω n ↦ (hm n).mk (ξ n) ω
  have hV : Measurable V := measurable_pi_iff.2 fun n ↦ (hm n).measurable_mk
  have hVξ : ∀ᵐ ω ∂P, ∀ n, ξ n ω = V ω n := ae_all_iff.2 fun n ↦ (hm n).ae_eq_mk
  have hf : Measurable fun (u : ℕ → unitInterval) (k : ℕ) ↦ q (u k) := measurable_pi_iff.2 fun k ↦ hqm.comp (measurable_pi_apply k)
  have hVlaw : IdentDistrib V ((fun (u : ℕ → unitInterval) (k : ℕ) ↦ q (u k)) ∘ id) P uniformSeq := by
    refine ⟨hV.aemeasurable, (hf.comp measurable_id).aemeasurable, ?_⟩
    have h1 := (hind.hasLaw_infinitePi (μ := fun _ ↦ μ) (fun n ↦ ⟨hm n, (hid n).map_eq⟩) (aemeasurable_pi_iff.2 hm)).map_eq
    have h2 : P.map V = P.map fun ω n ↦ ξ n ω := by
      refine Measure.map_congr ?_
      filter_upwards [hVξ] with ω hω using funext fun n ↦ (hω n).symm
    have h3 := Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ (volume : Measure unitInterval)) (f := fun _ ↦ q) fun _ ↦ hqm
    simp only [hqμ] at h3
    rw [h2, h1, Function.comp_id, h3]
  obtain ⟨Ω₁, _, P₁, π₁, U, _, hπ₁, hπ₁s, hU, hUlaw, hVU⟩ := Kallenberg.exists_extension_eq_comp hV measurable_id hf hVlaw
  have hUmp : MeasurePreserving U P₁ uniformSeq := ⟨hU, hUlaw.map_eq.trans Measure.map_id⟩
  refine ⟨Ω₁, inferInstance, P₁, π₁, U, inferInstance, hπ₁, hπ₁s, hUmp, ?_⟩
  have hq' : ∀ᵐ u ∂uniformSeq, ∀ k, ∀ x, q (u k) ≤ x ↔ (u k : ℝ) ≤ cdf μ x :=
    ae_all_iff.2 fun k ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (volume : Measure unitInterval)) k).quasiMeasurePreserving.ae hq
  filter_upwards [hπ₁.quasiMeasurePreserving.ae hVξ, hVU, hUmp.quasiMeasurePreserving.ae hq'] with ω h4 h5 h6 k x
  rw [h4 k, h5]
  exact h6 k x

/-- Step for [kallenberg2021], Theorem 22.15, the case of uniform variables, in terms of the
centered counts of the first `n + 1` points. -/
private lemma exists_extension_bridges {Ω₁ : Type u} {m : MeasurableSpace Ω₁} {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {U : Ω₁ → ℕ → unitInterval} (hUmp : MeasurePreserving U P₁ uniformSeq) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω₁) (η : ℕ → Ω' → C(unitInterval, ℝ)),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P₁ ∧ Function.Surjective π ∧ (∀ n, IsBrownianBridgeReal (fun t ω ↦ η n ω t) P') ∧
        TendstoInMeasure P' (fun (n : ℕ) ω ↦ ⨆ t, ‖(√((n + 1 : ℕ) : ℝ))⁻¹ * centeredCount (U (π ω)) (n + 1) t - η n ω t‖ₑ) atTop
          fun _ ↦ 0 := by
  let K : Measure (ℕ → ℕ) := Measure.infinitePi fun n ↦ poissonMeasure ((n + 1 : ℕ) : ℝ≥0)
  have hpair (n : ℕ) : MeasurePreserving (fun p : Ω₁ × (ℕ → ℕ) ↦ (U p.1, p.2 n)) (P₁.prod K)
      (uniformSeq.prod (poissonMeasure ((n + 1 : ℕ) : ℝ≥0))) :=
    hUmp.prod (measurePreserving_eval_infinitePi (fun n ↦ poissonMeasure ((n + 1 : ℕ) : ℝ≥0)) n)
  let ζ : ℕ → Ω₁ × (ℕ → ℕ) → Measure unitInterval := fun n p ↦ pointMeasure (U p.1) (p.2 n)
  have hζ (n : ℕ) : IsPoissonProcess (ζ n) (((n + 1 : ℕ) : ℝ≥0) • (volume : Measure unitInterval)) (P₁.prod K) :=
    isPoissonProcess_pointMeasure_comp (Nat.cast_ne_zero.2 n.succ_ne_zero) (hpair n)
  have hζm (n : ℕ) : Measurable (ζ n) := (hζ n).measurable
  obtain ⟨Ω₀, _, P₀, M, β, _, hM, hβm, hβ, hlim⟩ := exists_isPoissonProcess_tendstoInMeasure_bridgeError
  have : StandardBorelSpace C(unitInterval, ℝ) := standardBorelSpace_continuousMap
  obtain ⟨Ω₂, _, P₂, π₂, η, hP₂, hπ₂, hπ₂s, -, hηlaw⟩ := exists_extension_transfer_seq (P := P₁.prod K) (P₀ := fun _ : ℕ ↦ P₀)
    (T := fun _ ↦ C(unitInterval, ℝ)) hζm (fun n ↦ (hM n).measurable) hβm
    fun n ↦ Kallenberg.Internal.PointProcesses.identDistrib_of_isPoissonProcess (hζ n) (hM n)
  have hfst : MeasurePreserving (fun ω ↦ (π₂ ω).1) P₂ P₁ := measurePreserving_fst.comp hπ₂
  refine ⟨Ω₂, inferInstance, P₂, fun ω ↦ (π₂ ω).1, η, hP₂, hfst, Prod.fst_surjective.comp hπ₂s,
    fun n ↦ isBrownianBridgeReal_of_identDistrib ((hηlaw n).comp measurable_snd) (hβ n), ?_⟩
  have h1 : TendstoInMeasure P₂ (fun n ω ↦ bridgeError n (ζ n (π₂ ω), η n ω)) atTop fun _ ↦ 0 := by
    rw [Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_iff] at hlim ⊢
    intro ε hε
    refine (hlim ε hε).congr fun n ↦ ?_
    exact ((hηlaw n).measure_mem_eq (measurableSet_le measurable_const (measurable_bridgeError n))).symm
  have hκ (n : ℕ) : HasLaw (fun ω ↦ (π₂ ω).2 n) (poissonMeasure ((n + 1 : ℕ) : ℝ≥0)) P₂ := by
    have h := (measurePreserving_snd.comp (hpair n)).comp hπ₂
    exact ⟨h.measurable.aemeasurable, h.map_eq⟩
  have hU₂ := hUmp.comp hfst
  have h2 := tendstoInMeasure_iSup_centeredCount_sub (P := P₂) (U := fun ω ↦ U (π₂ ω).1) ⟨hU₂.measurable.aemeasurable, hU₂.map_eq⟩ hκ
  refine Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_of_le (fun n ↦ ae_of_all _ fun ω ↦ iSup_le fun t ↦ ?_)
    (Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_add h1 h2)
  have hs0 : 0 < √((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  simp only [ζ]
  generalize U (π₂ ω).1 = u
  have h10 : (√((n + 1 : ℕ) : ℝ))⁻¹ * centeredCount u (n + 1) t - η n ω t =
      ((√((n + 1 : ℕ) : ℝ))⁻¹ * centeredCount u ((π₂ ω).2 n) t - η n ω t) -
        (√((n + 1 : ℕ) : ℝ))⁻¹ * (centeredCount u ((π₂ ω).2 n) t - centeredCount u (n + 1) t) := by ring
  rw [h10, bridgeError_pointMeasure]
  refine enorm_sub_le.trans (add_le_add ?_ ?_)
  · exact le_iSup (fun t ↦ ‖(√((n + 1 : ℕ) : ℝ))⁻¹ * centeredCount u ((π₂ ω).2 n) t - η n ω t‖ₑ) t
  · rw [enorm_mul, Real.enorm_eq_ofReal (inv_pos.2 hs0).le, ENNReal.ofReal_inv_of_pos hs0, mul_comm, div_eq_mul_inv]
    gcongr
    exact le_iSup (fun t ↦ ‖centeredCount u ((π₂ ω).2 n) t - centeredCount u (n + 1) t‖ₑ) t

/-- The normalized error of the empirical distribution function is a normalized centered count of
uniform variables. -/
private lemma sqrt_mul_empiricalCDF_sub {y : ℕ → ℝ} {u : ℕ → unitInterval} {x : ℝ} {t : unitInterval} (h : ∀ k, y k ≤ x ↔ u k ≤ t) (n : ℕ) :
    √((n + 1 : ℕ) : ℝ) * (empiricalCDF y (n + 1) x - t) = (√((n + 1 : ℕ) : ℝ))⁻¹ * centeredCount u (n + 1) t := by
  have hN0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h9 : empiricalCDF y (n + 1) x - t = (((n + 1 : ℕ) : ℝ))⁻¹ * centeredCount u (n + 1) t := by
    rw [centeredCount, Finset.sum_sub_distrib, empiricalCDF, mul_sub]
    simp only [h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ hN0.ne']
  rw [h9, ← mul_assoc]
  congr 1
  rw [← div_eq_mul_inv, Real.sqrt_div_self]

/-- [kallenberg2021], Theorem 22.15: let `ξ 0, ξ 1, …` be i.i.d. real variables with distribution
function `F`, and let `F̂_n` be the empirical distribution function of the first `n` variables. On
one extension of the probability space there are Brownian bridges `B n` such that
`sup_x |√n (F̂_n(x) - F(x)) - B^n(F(x))| → 0` in probability. Nothing is said of the joint law of
the bridges, and `F` need not be continuous. -/
theorem exists_isBrownianBridgeReal_tendstoInMeasure_iSup_empiricalCDF_sub {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hind : iIndepFun ξ P) (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (B : ℕ → unitInterval → Ω' → ℝ),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ n, IsBrownianBridgeReal (B n) P') ∧
        TendstoInMeasure P' (fun (n : ℕ) ω ↦ ⨆ x : ℝ,
          ‖√n * (empiricalCDF (fun k ↦ ξ k (π ω)) n x - cdf (P.map (ξ 0)) x) -
            B n ⟨cdf (P.map (ξ 0)) x, cdf_nonneg _ x, cdf_le_one _ x⟩ ω‖ₑ) atTop fun _ ↦ 0 := by
  obtain ⟨Ω₁, _, P₁, π₁, U, _, hπ₁, hπ₁s, hU, hξU⟩ := exists_extension_uniform hind hid
  obtain ⟨Ω₂, _, P₂, π₂, η, hP₂, hπ₂, hπ₂s, hη, hlim⟩ := exists_extension_bridges hU
  refine ⟨Ω₂, inferInstance, P₂, fun ω ↦ π₁ (π₂ ω), fun n t ω ↦ η (n - 1) ω t, hP₂, hπ₁.comp hπ₂, hπ₁s.comp hπ₂s,
    fun n ↦ hη (n - 1), ?_⟩
  rw [Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_iff]
  intro ε hε
  rw [← tendsto_add_atTop_iff_nat 1]
  refine (Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_iff _).1
    (Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_of_le (fun n ↦ ?_) hlim) ε hε
  filter_upwards [hπ₂.quasiMeasurePreserving.ae hξU] with ω h1
  refine iSup_le fun x ↦ ?_
  let t : unitInterval := ⟨cdf (P.map (ξ 0)) x, cdf_nonneg _ x, cdf_le_one _ x⟩
  have h2 := sqrt_mul_empiricalCDF_sub (y := fun k ↦ ξ k (π₁ (π₂ ω))) (u := U (π₂ ω)) (x := x) (t := t) (fun k ↦ h1 k x) n
  refine le_trans (le_of_eq ?_)
    (le_iSup (fun t ↦ ‖(√((n + 1 : ℕ) : ℝ))⁻¹ * centeredCount (U (π₂ ω)) (n + 1) t - η n ω t‖ₑ) t)
  rw [← h2, Nat.add_sub_cancel]

end Kallenberg.Internal.FunctionalConvergence
