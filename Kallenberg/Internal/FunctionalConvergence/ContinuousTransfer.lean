/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.PathCompactness
import Kallenberg.Internal.FunctionalConvergence.CadlagPathStandardBorel
import Kallenberg.Internal.FunctionalConvergence.ModulusContinuityChecks
import Mathlib.Topology.Bases
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # Auxiliary results: Continuity forced by finite-dimensional tails

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.PathTightness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence.ContinuousTransfer

private noncomputable abbrev scale (j : ℕ) : ℝ≥0 := (1 : ℝ≥0) / (j + 1 : ℝ≥0)

private lemma scale_pos (j : ℕ) : 0 < scale j := by
  unfold scale
  positivity

private noncomputable abbrev bOf (m : ℕ) : ℝ≥0 := (1 : ℝ≥0) / (m + 2 : ℝ≥0)

private lemma frequently_range_d_lt {d : ℕ → ℝ≥0} (hd : DenseRange d) {s m0 : ℝ≥0} (hsm : s < m0) :
    ∃ᶠ x in 𝓝[>] s, x ∈ Set.range d ∧ x < m0 := by
  rw [(nhdsGT_basis s).frequently_iff]
  intro u hu
  have hmin : s < min u m0 := lt_min hu hsm
  have hdense : Dense (Set.range d) := hd
  obtain ⟨x, hxrange, hxIoo⟩ := hdense.exists_between hmin
  refine ⟨x, ⟨hxIoo.1, ?_⟩, hxrange, ?_⟩
  · exact hxIoo.2.trans_le (min_le_left _ _)
  · exact hxIoo.2.trans_le (min_le_right _ _)

private lemma edist_le_of_dense_rightContinuous {S : Type*} [MetricSpace S]
    {d : ℕ → ℝ≥0} (hd : DenseRange d) {f : ℝ≥0 → S}
    (hright : ∀ a : ℝ≥0, ContinuousWithinAt f (Set.Ioi a) a)
    {T b δ0 : ℝ≥0} (hδ0 : 0 < δ0)
    (hgood : ∀ i l : ℕ, d i ≤ T → d l ≤ T → dist (d i) (d l) < (δ0 : ℝ) →
      edist (f (d i)) (f (d l)) ≤ (b : ℝ≥0∞))
    {r s : ℝ≥0} (hrT : r < T) (hsT : s < T) (hrs : dist r s < (δ0 : ℝ) / 2) :
    edist (f r) (f s) ≤ (b : ℝ≥0∞) := by
  have hthree : ∀ {a a' c c' : ℝ≥0}, a < a' → a' < min T (a + δ0 / 4) →
      c < c' → c' < min T (c + δ0 / 4) → dist a c < (δ0 : ℝ) / 2 →
      dist a' c' < (δ0 : ℝ) := by
    intro a a' c c' ha' ha'1 hc' hc'1 hac
    have h1 : dist a' a < (δ0 : ℝ) / 4 := by
      rw [NNReal.dist_eq]
      have h2 : (a' : ℝ) < (a : ℝ) + (δ0 : ℝ) / 4 := by
        exact lt_of_lt_of_le ha'1 (min_le_right _ _)
      have h3 : (a : ℝ) ≤ (a' : ℝ) := by exact_mod_cast le_of_lt ha'
      rw [abs_of_nonneg (by linarith)]
      linarith
    have h2 : dist c c' < (δ0 : ℝ) / 4 := by
      rw [NNReal.dist_eq, abs_sub_comm]
      have h3 : (c' : ℝ) < (c : ℝ) + (δ0 : ℝ) / 4 := by
        exact lt_of_lt_of_le hc'1 (min_le_right _ _)
      have h4 : (c : ℝ) ≤ (c' : ℝ) := by exact_mod_cast le_of_lt hc'
      rw [abs_of_nonneg (by linarith)]
      linarith
    have htri : dist a' c' ≤ dist a' a + dist a c + dist c c' := by
      have h1 := dist_triangle a' a c
      have h2 := dist_triangle a' c c'
      linarith
    calc
      dist a' c' ≤ dist a' a + dist a c + dist c c' := htri
      _ < (δ0 : ℝ) / 4 + (δ0 : ℝ) / 2 + (δ0 : ℝ) / 4 := by linarith
      _ = (δ0 : ℝ) := by ring
  have hstep : ∀ r' : ℝ≥0, r' ∈ Set.range d → r < r' → r' < min T (r + δ0 / 4) →
      edist (f r') (f s) ≤ (b : ℝ≥0∞) := by
    intro r' hr'range hr'r hr'T
    rcases hr'range with ⟨i0, rfl⟩
    have hlim : Tendsto (fun s' : ℝ≥0 => edist (f (d i0)) (f s')) (𝓝[>] s)
        (𝓝 (edist (f (d i0)) (f s))) := by
      have hcont : Continuous fun y : S => edist (f (d i0)) y :=
        continuous_const.edist continuous_id
      exact (hcont.tendsto (f s)).comp (hright s)
    have hsm : s < min T (s + δ0 / 4) := by
      refine lt_min hsT ?_
      simpa using add_lt_add_left (show (0 : ℝ≥0) < δ0 / 4 by positivity) s
    have hfreq : ∃ᶠ s' in 𝓝[>] s, edist (f (d i0)) (f s') ≤ (b : ℝ≥0∞) := by
      have hf : ∃ᶠ s' in 𝓝[>] s, s' ∈ Set.range d ∧ s' < min T (s + δ0 / 4) :=
        frequently_range_d_lt hd hsm
      have hf2 : ∃ᶠ s' in 𝓝[>] s, (s' ∈ Set.range d ∧ s' < min T (s + δ0 / 4)) ∧ s < s' :=
        hf.and_eventually self_mem_nhdsWithin
      refine hf2.mono ?_
      rintro s' ⟨⟨⟨l, rfl⟩, hs'lt⟩, hs's⟩
      have hs'T : d l ≤ T := le_of_lt (lt_of_lt_of_le hs'lt (min_le_left _ _))
      have hr'le : d i0 ≤ T := le_of_lt (lt_of_lt_of_le hr'T (min_le_left _ _))
      have hdist : dist (d i0) (d l) < (δ0 : ℝ) :=
        hthree hr'r hr'T hs's hs'lt hrs
      exact hgood i0 l hr'le hs'T hdist
    exact le_of_tendsto_of_frequently hlim hfreq
  have hlim_r : Tendsto (fun r' : ℝ≥0 => edist (f r') (f s)) (𝓝[>] r)
      (𝓝 (edist (f r) (f s))) := by
    have hcont : Continuous fun y : S => edist y (f s) :=
      continuous_id.edist continuous_const
    exact (hcont.tendsto (f r)).comp (hright r)
  have hrT' : r < min T (r + δ0 / 4) := by
    refine lt_min hrT ?_
    simpa using add_lt_add_left (show (0 : ℝ≥0) < δ0 / 4 by positivity) r
  have hfreq_r : ∃ᶠ r' in 𝓝[>] r, edist (f r') (f s) ≤ (b : ℝ≥0∞) := by
    have hf : ∃ᶠ r' in 𝓝[>] r, r' ∈ Set.range d ∧ r' < min T (r + δ0 / 4) :=
      frequently_range_d_lt hd hrT'
    have hf2 : ∃ᶠ r' in 𝓝[>] r, (r' ∈ Set.range d ∧ r' < min T (r + δ0 / 4)) ∧ r < r' :=
      hf.and_eventually self_mem_nhdsWithin
    refine hf2.mono ?_
    rintro r' ⟨⟨hr'range, hr'lt⟩, hrr'⟩
    exact hstep r' hr'range hrr' hr'lt
  exact le_of_tendsto_of_frequently hlim_r hfreq_r

private lemma continuous_of_good {S : Type*} [MetricSpace S] {d : ℕ → ℝ≥0} (hd : DenseRange d)
    {f : CadlagMap ℝ≥0 S}
    (hgood : ∀ T : ℕ, 1 ≤ T → ∀ m : ℕ, ∃ j : ℕ,
      ∀ i l : ℕ, d i ≤ (T : ℝ≥0) → d l ≤ (T : ℝ≥0) → dist (d i) (d l) < (scale j : ℝ) →
        edist (f (d i)) (f (d l)) ≤ ((bOf m : ℝ≥0) : ℝ≥0∞)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (s : ℝ) < (n : ℝ) := exists_nat_gt (s : ℝ)
  have hsT : s < (n : ℝ≥0) := by exact_mod_cast hn
  have hT1 : 1 ≤ n := by
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.coe_nonneg
    have : (0 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  have hlim_m : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 2)) atTop (𝓝 0) := by
    have h : Tendsto (fun m : ℕ => (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have hfun : (fun m : ℕ => (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)) =
        (fun m : ℕ => (1 : ℝ) / (m + 2)) := by
      funext m
      push_cast
      ring
    rwa [hfun] at h
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (1 : ℝ) / (m + 2) < ε :=
    (hlim_m.eventually (Iio_mem_nhds hε)).exists
  have hm' : ((bOf m : ℝ≥0) : ℝ) < ε := by
    have h : ((bOf m : ℝ≥0) : ℝ) = (1 : ℝ) / (m + 2) := by
      unfold bOf
      rw [NNReal.coe_div]
      norm_num
    rwa [h]
  obtain ⟨j, hj⟩ := hgood n hT1 m
  let δ0 : ℝ≥0 := scale j
  have hδ0 : 0 < δ0 := scale_pos j
  let δ : ℝ := min ((δ0 : ℝ) / 2) ((n : ℝ) - (s : ℝ))
  have hδpos : 0 < δ := by
    refine lt_min ?_ ?_
    · positivity
    · have : (s : ℝ) < (n : ℝ) := hn
      linarith
  refine ⟨δ, hδpos, ?_⟩
  intro r hrs
  have hrδ : dist r s < (δ0 : ℝ) / 2 := lt_of_lt_of_le hrs (min_le_left _ _)
  have hrT : r < (n : ℝ≥0) := by
    have h1 : dist r s < (n : ℝ) - (s : ℝ) := lt_of_lt_of_le hrs (min_le_right _ _)
    have h2 : (r : ℝ) - (s : ℝ) ≤ dist r s := by
      rw [NNReal.dist_eq]
      exact le_abs_self _
    have h3 : (r : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast h3
  have hed : edist (f r) (f s) ≤ ((bOf m : ℝ≥0) : ℝ≥0∞) :=
    edist_le_of_dense_rightContinuous hd f.isCadlag.isRightContinuous hδ0 hj hrT hsT hrδ
  have hdist_le : dist (f r) (f s) ≤ ((bOf m : ℝ≥0) : ℝ) := by
    have h_enn : ENNReal.ofReal (dist (f r) (f s)) ≤ ENNReal.ofReal ((bOf m : ℝ≥0) : ℝ) := by
      simpa [edist_dist, ENNReal.coe_nnreal_eq] using hed
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_enn
  linarith

private def evalVec {Ω S : Type*} [TopologicalSpace S]
    (Y : Ω → CadlagMap ℝ≥0 S) (d : ℕ → ℝ≥0) (k : ℕ) :
    Ω → (Fin k → S) :=
  fun ω j => Y ω (d (j : ℕ))

private lemma measurable_evalVec {Ω S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [MeasurableSpace Ω] {Y : Ω → CadlagMap ℝ≥0 S} (hY : Measurable Y)
    (d : ℕ → ℝ≥0) (k : ℕ) : Measurable (evalVec Y d k) := by
  rw [measurable_pi_iff]
  intro j
  exact (measurable_cadlagMap_eval (d (j : ℕ))).comp hY

private def badPairs {S : Type*} [PseudoEMetricSpace S] (d : ℕ → ℝ≥0) (T : ℝ≥0) (b : ℝ≥0) (δ : ℝ≥0)
    (k : ℕ) : Set (Fin k → S) :=
  ⋃ i : Fin k, ⋃ j : Fin k,
    ⋃ (_ : d (i : ℕ) ≤ T ∧ d (j : ℕ) ≤ T ∧ dist (d (i : ℕ)) (d (j : ℕ)) < (δ : ℝ)),
      {v : Fin k → S | (b : ℝ≥0∞) < edist (v i) (v j)}

private lemma isOpen_badPairs {S : Type*} [PseudoEMetricSpace S] (d : ℕ → ℝ≥0) (T : ℝ≥0)
    (b : ℝ≥0) (δ : ℝ≥0) (k : ℕ) : IsOpen (badPairs (S := S) d T b δ k) := by
  unfold badPairs
  refine isOpen_iUnion fun i => isOpen_iUnion fun j => isOpen_iUnion fun _ => ?_
  have hcont : Continuous fun v : Fin k → S => edist (v i) (v j) :=
    (continuous_apply (A := fun _ : Fin k => S) i).edist
      (continuous_apply (A := fun _ : Fin k => S) j)
  exact isOpen_lt continuous_const hcont

private lemma measure_badPairs_le_lintegral {Ω S : Type*} [PseudoEMetricSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [OpensMeasurableSpace S] [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ → ℝ≥0} {T : ℝ≥0} {b : ℝ≥0}
    (hb : 0 < b) (hb1 : b ≤ 1) {δ : ℝ≥0} {k : ℕ}
    {Y : Ω → CadlagMap ℝ≥0 S} (hY : Measurable Y) :
    μ (evalVec Y d k ⁻¹' badPairs (S := S) d T b δ k) ≤
      (∫⁻ ω, min (modulusOfContinuityOn (Set.Iic T) (Y ω) (δ : ℝ)) 1 ∂μ) / (b : ℝ≥0∞) := by
  let bad : Set Ω := evalVec Y d k ⁻¹' badPairs (S := S) d T b δ k
  have hbad_meas : MeasurableSet bad :=
    (isOpen_badPairs (S := S) d T b δ k).measurableSet.preimage (measurable_evalVec hY d k)
  have hpt : ∀ ω, bad.indicator (fun _ => (b : ℝ≥0∞)) ω ≤
      min (modulusOfContinuityOn (Set.Iic T) (Y ω) (δ : ℝ)) 1 := by
    intro ω
    by_cases hω : ω ∈ bad
    · rw [Set.indicator_of_mem hω]
      change evalVec Y d k ω ∈ badPairs (S := S) d T b δ k at hω
      simp only [badPairs, Set.mem_iUnion, Set.mem_ofPred_eq] at hω
      obtain ⟨i, j, hij, hlt⟩ := hω
      have hmem_i : d (i : ℕ) ∈ Set.Iic T := hij.1
      have hmem_j : d (j : ℕ) ∈ Set.Iic T := hij.2.1
      have hdist : dist (d (i : ℕ)) (d (j : ℕ)) ≤ (δ : ℝ) := le_of_lt hij.2.2
      have hmod := edist_le_modulusOfContinuityOn (K := Set.Iic T) (x := (Y ω : ℝ≥0 → S))
        hmem_i hmem_j hdist
      have hlt' : (b : ℝ≥0∞) < edist (Y ω (d (i : ℕ))) (Y ω (d (j : ℕ))) := by
        simpa [evalVec] using hlt
      refine le_min (le_of_lt (lt_of_lt_of_le hlt' hmod)) ?_
      simpa using hb1
    · rw [Set.indicator_of_notMem hω]
      exact zero_le
  have hlint : ∫⁻ ω, bad.indicator (fun _ => (b : ℝ≥0∞)) ω ∂μ ≤
      ∫⁻ ω, min (modulusOfContinuityOn (Set.Iic T) (Y ω) (δ : ℝ)) 1 ∂μ :=
    lintegral_mono hpt
  rw [lintegral_indicator_const hbad_meas (b : ℝ≥0∞)] at hlint
  have hb_ne0 : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb.ne'
  have hb_netop : (b : ℝ≥0∞) ≠ ⊤ := by simp
  have hmul : μ bad * (b : ℝ≥0∞) ≤
      ∫⁻ ω, min (modulusOfContinuityOn (Set.Iic T) (Y ω) (δ : ℝ)) 1 ∂μ := by
    rw [mul_comm]
    exact hlint
  exact (ENNReal.le_div_iff_mul_le (Or.inl hb_ne0) (Or.inl hb_netop)).mpr hmul

private def Good {Ω' S : Type*} [PseudoEMetricSpace S] (d : ℕ → ℝ≥0)
    (Z : Ω' → CadlagMap ℝ≥0 S) (T : ℝ≥0) (m : ℕ) (ω : Ω') : Prop :=
  ∃ j : ℕ, ∀ i l : ℕ, d i ≤ T → d l ≤ T → dist (d i) (d l) < (scale j : ℝ) →
    edist (Z ω (d i)) (Z ω (d l)) ≤ ((bOf m : ℝ≥0) : ℝ≥0∞)

private lemma mem_badPairs_iff {S : Type*} [PseudoEMetricSpace S] {d : ℕ → ℝ≥0} {T : ℝ≥0}
    {b : ℝ≥0} {δ : ℝ≥0} {k : ℕ} {v : Fin k → S} :
    v ∈ badPairs (S := S) d T b δ k ↔
      ∃ i j : Fin k, d (i : ℕ) ≤ T ∧ d (j : ℕ) ≤ T ∧
        dist (d (i : ℕ)) (d (j : ℕ)) < (δ : ℝ) ∧ (b : ℝ≥0∞) < edist (v i) (v j) := by
  unfold badPairs
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, j, hcond, hlt⟩
    exact ⟨i, j, hcond.1, hcond.2.1, hcond.2.2, hlt⟩
  · rintro ⟨i, j, h1, h2, h3, hlt⟩
    exact ⟨i, j, ⟨h1, h2, h3⟩, hlt⟩

private theorem limit_of_measurable {Ω : ℕ → Type*} {Ω' : Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {m' : MeasurableSpace Ω'} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {S : Type*} [MetricSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {X : ∀ n, Ω n → CadlagMap ℝ≥0 S} {Z : Ω' → CadlagMap ℝ≥0 S} {A : Set ℝ≥0}
    (ha : Dense A) (hx : ∀ n, Measurable (X n)) (hz : Measurable Z)
    (hf : TendstoInFiniteDimDistribution (fun n t ω => X n ω t) atTop (fun t ω => Z ω t) A P P')
    (hw : ∀ t : ℝ≥0, 0 < t → Tendsto (fun h => limsup (fun n => ∫⁻ ω,
      min (modulusOfContinuityOn (Set.Iic t) (X n ω) h) 1 ∂P n) atTop) (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ ω ∂P', Continuous (Z ω) := by
  obtain ⟨D, hDA, hDc, hDd⟩ := ha.exists_countable_dense_subset
  have hDne : D.Nonempty := hDd.nonempty
  obtain ⟨d, hd_range⟩ := hDc.exists_eq_range hDne
  have hd_dense : DenseRange d := by
    change Dense (Set.range d)
    rw [← hd_range]
    exact hDd
  have hd_mem : ∀ j : ℕ, d j ∈ A := by
    intro j
    apply hDA
    rw [hd_range]
    exact Set.mem_range_self j
  have hgood_ae : ∀ T : ℕ, 1 ≤ T → ∀ m : ℕ, ∀ᵐ ω ∂P', Good d Z (T : ℝ≥0) m ω := by
    intro T hT m
    let b : ℝ≥0 := bOf m
    have hb_pos : 0 < b := by
      unfold b bOf
      positivity
    have hb_lt_one : b < 1 := by
      unfold b bOf
      rw [div_lt_one (by positivity : (0 : ℝ≥0) < (m + 2 : ℝ≥0))]
      exact_mod_cast (show 1 < m + 2 by omega)
    have hb_le_one : b ≤ 1 := le_of_lt hb_lt_one
    have hbound : ∀ η : ℝ≥0, 0 < η →
        P' {ω : Ω' | ¬ Good d Z (T : ℝ≥0) m ω} ≤ (η : ℝ≥0∞) := by
      intro η hη
      have hbη_pos : (0 : ℝ≥0∞) < (b : ℝ≥0∞) * (η : ℝ≥0∞) := by
        rw [← ENNReal.coe_mul]
        exact ENNReal.coe_pos.mpr (mul_pos hb_pos hη)
      have hTpos : (0 : ℝ≥0) < (T : ℝ≥0) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT)
      obtain ⟨δ, hδpos, hδ⟩ := ((nhdsGT_basis (0 : ℝ)).eventually_iff).mp
        ((hw (T : ℝ≥0) hTpos).eventually (Iio_mem_nhds hbη_pos))
      have hscale_coe : ∀ j : ℕ, (scale j : ℝ) = (1 : ℝ) / ((j : ℝ) + 1) := by
        intro j
        unfold scale
        rw [NNReal.coe_div]
        norm_num
      have hlim_scale : Tendsto (fun j : ℕ => (scale j : ℝ)) atTop (𝓝 0) := by
        simpa [hscale_coe] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      obtain ⟨j, hjlt⟩ : ∃ j : ℕ, (scale j : ℝ) < δ :=
        (hlim_scale.eventually (Iio_mem_nhds hδpos)).exists
      have hjpos : (0 : ℝ) < (scale j : ℝ) := by exact_mod_cast scale_pos j
      have hLlt : atTop.limsup (fun n : ℕ => ∫⁻ ω,
          min (modulusOfContinuityOn (Set.Iic (T : ℝ≥0)) (X n ω) (scale j : ℝ)) 1 ∂P n) <
          (b : ℝ≥0∞) * (η : ℝ≥0∞) :=
        hδ (x := (scale j : ℝ)) ⟨hjpos, hjlt⟩
      have hsubset : {ω : Ω' | ¬ Good d Z (T : ℝ≥0) m ω} ⊆
          ⋃ k : ℕ, evalVec Z d k ⁻¹' badPairs (S := S) d (T : ℝ≥0) b (scale j) k := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, Good, not_exists, not_forall, not_le] at hω
        obtain ⟨i, l, hiT, hlT, hdist, hb_lt⟩ := hω j
        let k : ℕ := max i l + 1
        have hi : i < k := Nat.lt_succ_of_le (le_max_left i l)
        have hl : l < k := Nat.lt_succ_of_le (le_max_right i l)
        rw [Set.mem_iUnion]
        refine ⟨k, ?_⟩
        rw [Set.mem_preimage, mem_badPairs_iff]
        refine ⟨⟨i, hi⟩, ⟨l, hl⟩, ?_, ?_, ?_, ?_⟩
        · simpa [Fin.val_mk] using hiT
        · simpa [Fin.val_mk] using hlT
        · simpa [Fin.val_mk] using hdist
        · change (b : ℝ≥0∞) < edist (Z ω (d i)) (Z ω (d l)) at hb_lt
          simpa [evalVec, Fin.val_mk] using hb_lt
      have hmono : Monotone (fun k : ℕ =>
          evalVec Z d k ⁻¹' badPairs (S := S) d (T : ℝ≥0) b (scale j) k) := by
        intro k k' hkk' ω hω
        rw [Set.mem_preimage, mem_badPairs_iff] at hω ⊢
        obtain ⟨i, l, hiT, hlT, hdist, hlt⟩ := hω
        refine ⟨Fin.castLE hkk' i, Fin.castLE hkk' l, ?_, ?_, ?_, ?_⟩
        · simpa [Fin.val_castLE] using hiT
        · simpa [Fin.val_castLE] using hlT
        · simpa [Fin.val_castLE] using hdist
        · simpa [evalVec, Fin.val_castLE] using hlt
      have hbound_k : ∀ k : ℕ,
          P' (evalVec Z d k ⁻¹' badPairs (S := S) d (T : ℝ≥0) b (scale j) k) ≤ (η : ℝ≥0∞) := by
        intro k
        let G : Set (Fin k → S) := badPairs (S := S) d (T : ℝ≥0) b (scale j) k
        have hGopen : IsOpen G := isOpen_badPairs (S := S) d (T : ℝ≥0) b (scale j) k
        have hfd := hf k (fun j' : Fin k => d (j' : ℕ)) (fun j' => hd_mem (j' : ℕ))
        change TendstoInDistribution (fun n => evalVec (X n) d k) atTop (evalVec Z d k) P P' at hfd
        have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hfd.tendsto hGopen
        have hmapZ : (P'.map (evalVec Z d k)) G = P' (evalVec Z d k ⁻¹' G) :=
          Measure.map_apply (measurable_evalVec hz d k) hGopen.measurableSet
        have hmapX : ∀ n, ((P n).map (evalVec (X n) d k)) G =
            P n (evalVec (X n) d k ⁻¹' G) := fun n =>
          Measure.map_apply (measurable_evalVec (hx n) d k) hGopen.measurableSet
        have hport' : P' (evalVec Z d k ⁻¹' G) ≤
            atTop.liminf (fun n => P n (evalVec (X n) d k ⁻¹' G)) := by
          change (P'.map (evalVec Z d k)) G ≤
            atTop.liminf (fun n => ((P n).map (evalVec (X n) d k)) G) at hport
          rw [hmapZ] at hport
          simp_rw [hmapX] at hport
          exact hport
        let I : ℕ → ℝ≥0∞ := fun n => ∫⁻ ω,
          min (modulusOfContinuityOn (Set.Iic (T : ℝ≥0)) (X n ω) (scale j : ℝ)) 1 ∂P n
        have hI_lt : ∀ᶠ n in atTop, I n < (b : ℝ≥0∞) * (η : ℝ≥0∞) :=
          eventually_lt_of_limsup_lt hLlt Filter.isBounded_le_of_top
        have hlimsup_le : atTop.limsup (fun n => P n (evalVec (X n) d k ⁻¹' G)) ≤ (η : ℝ≥0∞) := by
          refine limsup_le_of_le Filter.isCobounded_le_of_bot ?_
          filter_upwards [hI_lt] with n hn
          have hle := measure_badPairs_le_lintegral (S := S) (μ := P n) (Y := X n)
            (d := d) (T := (T : ℝ≥0)) (b := b) (δ := scale j) (k := k) hb_pos hb_le_one (hx n)
          change P n (evalVec (X n) d k ⁻¹' badPairs (S := S) d (T : ℝ≥0) b (scale j) k) ≤ (η : ℝ≥0∞)
          have hdiv_lt : I n / (b : ℝ≥0∞) < (η : ℝ≥0∞) := by
            rw [ENNReal.div_lt_iff]
            · simpa [mul_comm] using hn
            · left
              exact ENNReal.coe_ne_zero.mpr hb_pos.ne'
            · left
              exact ENNReal.coe_ne_top
          exact le_trans hle (le_of_lt hdiv_lt)
        have hliminf_le : atTop.liminf (fun n => P n (evalVec (X n) d k ⁻¹' G)) ≤ (η : ℝ≥0∞) :=
          le_trans (liminf_le_limsup Filter.isBounded_le_of_top Filter.isBounded_ge_of_bot) hlimsup_le
        exact le_trans hport' hliminf_le
      calc
        P' {ω : Ω' | ¬ Good d Z (T : ℝ≥0) m ω} ≤
            P' (⋃ k : ℕ, evalVec Z d k ⁻¹' badPairs (S := S) d (T : ℝ≥0) b (scale j) k) :=
          measure_mono hsubset
        _ = ⨆ k : ℕ, P' (evalVec Z d k ⁻¹' badPairs (S := S) d (T : ℝ≥0) b (scale j) k) :=
          hmono.measure_iUnion
        _ ≤ (η : ℝ≥0∞) := iSup_le hbound_k
    rw [MeasureTheory.ae_iff]
    apply le_antisymm _ zero_le
    refine ENNReal.le_of_forall_pos_le_add ?_
    intro η hη _
    simpa using hbound η hη
  have hall_ae : ∀ᵐ ω ∂P', ∀ T : ℕ, 1 ≤ T → ∀ m : ℕ, Good d Z (T : ℝ≥0) m ω := by
    rw [MeasureTheory.ae_all_iff]
    intro T
    by_cases hT : 1 ≤ T
    · simp only [hT, true_implies]
      rw [MeasureTheory.ae_all_iff]
      exact fun m => hgood_ae T hT m
    · exact Filter.Eventually.of_forall fun _ h => absurd h hT
  filter_upwards [hall_ae] with ω hω
  exact continuous_of_good hd_dense (fun T hT m => hω T hT m)

/-- A helper for [kallenberg2021], Theorem 23.9 (ii): if the finite-dimensional distributions of
càdlàg processes `X n` converge to those of `Z` along a dense set of times, and the truncated moduli
of continuity have uniformly vanishing limsup expectation, then the paths of `Z` are almost surely
continuous. -/
theorem ae_continuous_of_tendstoInFiniteDimDistribution_of_tendsto_limsup_lintegral_modulusOfContinuityOn {Ω : ℕ → Type*} {Ω' : Type*}
    {m : ∀ n, MeasurableSpace (Ω n)}
    {m' : MeasurableSpace Ω'} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {S : Type*} [MetricSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {X : ∀ n, Ω n → CadlagMap ℝ≥0 S} {Z : Ω' → CadlagMap ℝ≥0 S} {A : Set ℝ≥0}
    (ha : Dense A) (hx : ∀ n, AEMeasurable (X n) (P n)) (hz : AEMeasurable Z P')
    (hf : TendstoInFiniteDimDistribution (fun n t ω => X n ω t) atTop (fun t ω => Z ω t) A P P')
    (hw : ∀ t : ℝ≥0, 0 < t → Tendsto (fun h => limsup (fun n => ∫⁻ ω,
      min (modulusOfContinuityOn (Set.Iic t) (X n ω) h) 1 ∂P n) atTop) (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ ω ∂P', Continuous (Z ω) := by
  let X' : ∀ n, Ω n → CadlagMap ℝ≥0 S := fun n => (hx n).mk (X n)
  let Z' : Ω' → CadlagMap ℝ≥0 S := hz.mk Z
  have hX'_meas : ∀ n, Measurable (X' n) := fun n => (hx n).measurable_mk
  have hZ'_meas : Measurable Z' := hz.measurable_mk
  have hX_ae : ∀ n, X n =ᵐ[P n] X' n := fun n => (hx n).ae_eq_mk
  have hZ_ae : Z =ᵐ[P'] Z' := hz.ae_eq_mk
  have hf' : TendstoInFiniteDimDistribution (fun n t ω => X' n ω t) atTop
      (fun t ω => Z' ω t) A P P' := by
    intro k t ht
    refine (hf k t ht).congr ?_ ?_
    · intro n
      exact (hX_ae n).fun_comp (fun x : CadlagMap ℝ≥0 S => fun j : Fin k => x (t j))
    · exact hZ_ae.fun_comp (fun x : CadlagMap ℝ≥0 S => fun j : Fin k => x (t j))
  have hw' : ∀ t : ℝ≥0, 0 < t → Tendsto (fun h => limsup (fun n => ∫⁻ ω,
      min (modulusOfContinuityOn (Set.Iic t) (X' n ω) h) 1 ∂P n) atTop) (𝓝[>] 0) (𝓝 0) := by
    intro t ht
    have hcongr : (fun h => limsup (fun n => ∫⁻ ω,
        min (modulusOfContinuityOn (Set.Iic t) (X' n ω) h) 1 ∂P n) atTop) =
        (fun h => limsup (fun n => ∫⁻ ω,
        min (modulusOfContinuityOn (Set.Iic t) (X n ω) h) 1 ∂P n) atTop) := by
      funext h
      congr 1
      funext n
      apply lintegral_congr_ae
      exact (hX_ae n).symm.fun_comp
        (fun x : CadlagMap ℝ≥0 S => min (modulusOfContinuityOn (Set.Iic t) x h) 1)
    rw [hcongr]
    exact hw t ht
  have hcont' : ∀ᵐ ω ∂P', Continuous (Z' ω) :=
    limit_of_measurable ha hX'_meas hZ'_meas hf' hw'
  filter_upwards [hcont', hZ_ae] with ω hc hze
  simpa [hze] using hc

end Kallenberg.Internal.FunctionalConvergence.ContinuousTransfer
