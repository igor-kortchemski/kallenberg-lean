/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.Internal.LocalTime.RayKnight
public import Kallenberg.LocalTime.LevelRegularity
public import Kallenberg.LocalTime.SpatialApproximation
public import Kallenberg.BrownianCalculus.PlanarMaps
public import Kallenberg.Internal.BrownianCalculus.BrownianPaths
public import Kallenberg.Internal.BrownianCalculus.Covariation
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.StochasticCalculus.IntegrationByParts
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Probability.IdentDistrib

/-! # Auxiliary results: Simultaneous positivity for Brownian motion

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.MartingaleRange`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.LocalTime

/-- Negating a process preserves independence of future increments from the past. -/
private lemma hasIndepFutureIncrements_neg {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → ℝ}
    (hB : HasIndepFutureIncrements B 𝓕 P) :
    HasIndepFutureIncrements (fun t ω ↦ -B t ω) 𝓕 P := by
  refine ⟨fun t ↦ (hB.adapted t).neg, fun s ↦ ?_⟩
  let F : Ω → (ℝ≥0 → ℝ) := fun ω t ↦ B (s + t) ω - B s ω
  let G : Ω → (ℝ≥0 → ℝ) := fun ω t ↦ (-B (s + t) ω) - (-B s ω)
  have hG : G = (fun f : ℝ≥0 → ℝ ↦ -f) ∘ F := by
    funext ω t
    simp [F, G]
    ring
  have hneg : MeasurableSpace.comap (fun f : ℝ≥0 → ℝ ↦ -f)
      (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)) ≤ (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)) :=
    measurable_neg.comap_le
  have hle : MeasurableSpace.comap G (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)) ≤
      MeasurableSpace.comap F (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)) := by
    simpa [hG, MeasurableSpace.comap_comp] using
      MeasurableSpace.comap_mono (g := F) hneg
  exact fun t1 t2 ht1 ht2 ↦ hB.indep s t1 t2 (hle t1 ht1) ht2

/-- A continuous function on `[0, 1]` that is at least `r` at all rational points of
`[a, 1]` is at least `r` on `[a, 1]`. -/
private lemma le_of_continuous_of_rat_ge {f : I → ℝ} (hf : Continuous f) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) {r : ℝ}
    (hq : ∀ (q : ℚ) (hqa : a ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1),
      r ≤ f ⟨(q : ℝ), le_trans ha0.le hqa, hq1⟩)
    {s : I} (hs : a ≤ (s : ℝ)) : r ≤ f s := by
  have hclosed : IsClosed {t : I | r ≤ f t} := isClosed_le continuous_const hf
  have hmem : s ∈ closure {t : I | r ≤ f t} := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hmax_lt : max a ((s : ℝ) - ε) < min 1 ((s : ℝ) + ε) := by
      rw [lt_min_iff]
      constructor
      · rw [max_lt_iff]
        exact ⟨ha1, by linarith [s.2.2, hε]⟩
      · rw [max_lt_iff]
        exact ⟨by linarith [hs, hε], by linarith [hε]⟩
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hmax_lt
    have hqa : a ≤ (q : ℝ) := (le_max_left _ _).trans hq_lo.le
    have hq1 : (q : ℝ) ≤ 1 := (le_of_lt hq_hi).trans (min_le_left _ _)
    let t : I := ⟨(q : ℝ), le_trans ha0.le hqa, hq1⟩
    refine ⟨t, hq q hqa hq1, ?_⟩
    rw [dist_comm]
    change dist (q : ℝ) (s : ℝ) < ε
    rw [Real.dist_eq]
    exact abs_lt.2 ⟨by linarith [(le_max_right a ((s : ℝ) - ε)).trans_lt hq_lo],
      by linarith [hq_hi.trans_le (min_le_right 1 ((s : ℝ) + ε))]⟩
  exact hclosed.closure_subset hmem

/-- The measurable set of functions on `[0, 1]` that admit a positive rational lower bound on
the rational points of `[1 / (n + 1), 1]`. -/
private def lowerBoundSet (n : ℕ) : Set (I → ℝ) :=
  {f | ∃ r : ℚ, (0 : ℝ) < (r : ℝ) ∧ ∀ q : {q : ℚ // (1 : ℝ) / (n + 1) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1},
    (r : ℝ) ≤ f ⟨(q.1 : ℝ),
      le_trans (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (n + 1)) q.2.1,
      q.2.2⟩}

private lemma measurableSet_lowerBoundSet (n : ℕ) : MeasurableSet (lowerBoundSet n) := by
  classical
  have hEq : lowerBoundSet n =
      ⋃ r : {r : ℚ // (0 : ℝ) < (r : ℝ)}, ⋂ q : {q : ℚ // (1 : ℝ) / (n + 1) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1},
        (fun f : I → ℝ ↦ f ⟨(q.1 : ℝ),
          le_trans (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (n + 1)) q.2.1,
          q.2.2⟩) ⁻¹' Set.Ici (r.1 : ℝ) := by
    ext f
    simp only [lowerBoundSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_preimage, Set.mem_Ici]
    constructor
    · rintro ⟨r, hr, hf⟩
      exact ⟨⟨r, hr⟩, fun q ↦ hf q⟩
    · rintro ⟨r, hr⟩
      exact ⟨r.1, r.2, fun q ↦ hr q⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun r => MeasurableSet.iInter fun q =>
    measurable_pi_apply _ measurableSet_Ici

/-- A continuous function that is strictly positive at all positive points of `[0, 1]`
belongs to `lowerBoundSet n`. -/
private lemma mem_lowerBoundSet_of_continuous_pos {f : I → ℝ} (hf : Continuous f)
    (hpos : ∀ t : I, 0 < (t : ℝ) → 0 < f t) (n : ℕ) : f ∈ lowerBoundSet n := by
  classical
  let K : Set I := {t : I | (1 : ℝ) / (n + 1) ≤ (t : ℝ)}
  have hKclosed : IsClosed K := isClosed_le continuous_const continuous_subtype_val
  have hKcompact : IsCompact K := isCompact_univ.of_isClosed_subset hKclosed (Set.subset_univ _)
  have hKne : K.Nonempty := by
    refine ⟨⟨1, zero_le_one, le_rfl⟩, ?_⟩
    have hden : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    exact (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr hden
  obtain ⟨t₀, ht₀K, ht₀min⟩ := hKcompact.exists_isMinOn hKne hf.continuousOn
  have ht₀pos : 0 < (t₀ : ℝ) := lt_of_lt_of_le (by positivity) ht₀K
  have hft₀pos : 0 < f t₀ := hpos t₀ ht₀pos
  obtain ⟨r, hr0, hrf⟩ := exists_rat_btwn hft₀pos
  refine ⟨r, hr0, ?_⟩
  intro q
  have hqK : (⟨(q.1 : ℝ),
      le_trans (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (n + 1)) q.2.1,
      q.2.2⟩ : I) ∈ K := q.2.1
  have hle : f t₀ ≤ f _ := ht₀min hqK
  linarith

/-- At the first positive hitting time of `H > 0`, the local time is strictly positive at every
level in `[0, H)`. -/
private lemma ae_pos_at_hitting_of_field {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (hc : 𝓕.IsCompleteFor P) {B : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hB : IsFiltrationBrownianReal 𝓕 P B) (hL : IsSemimartingaleLocalTimeField 𝓕 P B L)
    {H : ℝ} (hH : 0 < H) :
    ∀ᵐ ω ∂P, hittingPos B {H} ω ≠ ⊤ ∧
      ∀ x : ℝ, 0 ≤ x → x < H →
        0 < L x ((hittingPos B {H} ω).untopD 0) ω := by
  classical
  obtain ⟨hfin, Ω', m', P', W, hP', hW, hident⟩ :=
    RayKnight.ray_height hc hB hL hH
  let Xfun : Ω → I → ℝ := fun ω t ↦
    L (H * (1 - (t : ℝ))) ((hittingPos B {H} ω).untopD 0) ω
  let Yfun : Ω' → I → ℝ := fun ω t ↦
    ‖W (H.toNNReal * unitInterval.toNNReal t) ω‖ ^ 2
  have hWcont : ∀ᵐ ω ∂P', Continuous fun t : ℝ≥0 ↦ W t ω :=
    Kallenberg.Internal.BrownianCalculus.ae_continuous_brownianVec_fin_two hW
  have hWavoid : ∀ᵐ ω ∂P', ∀ t : ℝ≥0, 0 < t → W t ω ≠ 0 := by
    filter_upwards [Kallenberg.ae_hittingPos_singleton_eq_top (by norm_num : 2 ≤ 2) hW
      (0 : EuclideanSpace ℝ (Fin 2))] with ω hhitω
    intro t ht
    have hnot := (Kallenberg.Internal.BrownianCalculus.hittingPos_eq_top_iff.mp hhitω) t ht
    simpa using hnot
  have hYgood : ∀ᵐ ω ∂P', ∀ n : ℕ, Yfun ω ∈ lowerBoundSet n := by
    filter_upwards [hWcont, hWavoid] with ω hcontω hWavoidω
    intro n
    refine mem_lowerBoundSet_of_continuous_pos ?_ ?_ n
    · have hcomp : Continuous fun t : I ↦ H.toNNReal * unitInterval.toNNReal t :=
        continuous_const.mul unitInterval.toNNReal_continuous
      exact ((hcontω.comp hcomp).norm).pow 2
    · intro t ht
      have hHnn : 0 < H.toNNReal := Real.toNNReal_pos.mpr hH
      have htNN : 0 < unitInterval.toNNReal t := by
        rw [← NNReal.coe_pos]
        simpa using ht
      have hargpos : 0 < H.toNNReal * unitInterval.toNNReal t := mul_pos hHnn htNN
      have hne := hWavoidω (H.toNNReal * unitInterval.toNNReal t) hargpos
      exact pow_pos (norm_pos_iff.mpr hne) 2
  have hXbound : ∀ᵐ ω ∂P, ∀ n : ℕ, Xfun ω ∈ lowerBoundSet n := by
    have hbound_seq : ∀ n : ℕ, ∀ᵐ ω ∂P, Xfun ω ∈ lowerBoundSet n := fun n ↦
      hident.symm.ae_snd (measurableSet_lowerBoundSet n) (by
        filter_upwards [hYgood] with ω hω
        exact hω n)
    exact ae_all_iff.2 hbound_seq
  have hBM : IsContinuousLocalMartingale 𝓕 P B :=
    (Kallenberg.isCovariation_brownian hB.1 hB.2).1
  have hLcont := Kallenberg.ae_continuous_uncurry_of_isSemimartingaleLocalTimeField hc hBM hL
  have hXcont : ∀ᵐ ω ∂P, Continuous fun t : I ↦ Xfun ω t := by
    filter_upwards [hLcont] with ω hcontω
    have hφc : Continuous fun t : I ↦ H * (1 - (t : ℝ)) := by fun_prop
    have hpair : Continuous fun t : I ↦
        (H * (1 - (t : ℝ)), ((hittingPos B {H} ω).untopD 0 : ℝ≥0)) :=
      hφc.prodMk continuous_const
    exact hcontω.comp hpair
  have hXpos : ∀ᵐ ω ∂P, ∀ t : I, 0 < (t : ℝ) → 0 < Xfun ω t := by
    filter_upwards [hXbound, hXcont] with ω hboundω hcontω t ht
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (t : ℝ))
    have hNgt1 : (1 : ℝ) < (N : ℝ) := by
      have hinv : (1 : ℝ) ≤ 1 / (t : ℝ) := (one_le_div ht).mpr t.2.2
      exact lt_of_le_of_lt hinv hN
    have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hstart : (1 : ℝ) / ((N : ℝ) + 1) < (t : ℝ) := by
      have htN : (1 : ℝ) < (N : ℝ) * (t : ℝ) := (div_lt_iff₀ ht).mp hN
      have hNlt : (N : ℝ) < (N : ℝ) + 1 := by linarith
      have hprod : (1 : ℝ) < ((N : ℝ) + 1) * (t : ℝ) := by
        nlinarith [htN, hNlt, show 0 < (t : ℝ) from ht]
      exact (div_lt_iff₀ hN1pos).mpr (by simpa [mul_comm] using hprod)
    have ha1 : (1 : ℝ) / ((N : ℝ) + 1) < 1 := by
      rw [div_lt_one hN1pos]
      linarith
    obtain ⟨r, hrpos, hqr⟩ := hboundω N
    have hqr' : ∀ (q : ℚ) (hqa : (1 : ℝ) / ((N : ℝ) + 1) ≤ (q : ℝ))
        (hq1 : (q : ℝ) ≤ 1),
        (r : ℝ) ≤ Xfun ω ⟨(q : ℝ),
          le_trans (by positivity : (0 : ℝ) ≤ (1 : ℝ) / ((N : ℝ) + 1)) hqa, hq1⟩ := by
      intro q hqa hq1
      exact hqr ⟨q, hqa, hq1⟩
    have hle : (r : ℝ) ≤ Xfun ω t :=
      le_of_continuous_of_rat_ge hcontω (by positivity) ha1 hqr' hstart.le
    exact lt_of_lt_of_le hrpos hle
  filter_upwards [hfin, hXpos] with ω hfinω hXposω
  refine ⟨hfinω, ?_⟩
  intro x hx0 hxH
  have hs0 : 0 ≤ 1 - x / H := by
    have hxdiv : x / H < 1 := (div_lt_one hH).mpr hxH
    linarith
  have hs1 : 1 - x / H ≤ 1 := by
    have hxdiv : 0 ≤ x / H := div_nonneg hx0 hH.le
    linarith
  let s : I := ⟨1 - x / H, hs0, hs1⟩
  have hspos : 0 < (s : ℝ) := by
    change 0 < 1 - x / H
    have hxdiv : x / H < 1 := (div_lt_one hH).mpr hxH
    linarith
  have hX := hXposω s hspos
  have heq : H * (1 - (s : ℝ)) = x := by
    change H * (1 - (1 - x / H)) = x
    field_simp [ne_of_gt hH]
    ring
  simpa [Xfun, heq] using hX

/-- Simultaneous positivity of the local time at nonnegative levels strictly between the running
minimum and maximum. -/
private lemma ae_pos_of_field_nonneg {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (hc : 𝓕.IsCompleteFor P) {B : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hB : IsFiltrationBrownianReal 𝓕 P B) (hL : IsSemimartingaleLocalTimeField 𝓕 P B L) :
    ∀ᵐ ω ∂P, ∀ (x : ℝ) (t : ℝ≥0), 0 ≤ x →
      (∃ u ≤ t, B u ω < x) → (∃ v ≤ t, x < B v ω) → 0 < L x t ω := by
  classical
  have hhit : ∀ᵐ ω ∂P, ∀ q : {q : ℚ // (0 : ℝ) < (q : ℝ)},
      hittingPos B {(q.1 : ℝ)} ω ≠ ⊤ ∧
        ∀ x : ℝ, 0 ≤ x → x < (q.1 : ℝ) →
          0 < L x ((hittingPos B {(q.1 : ℝ)} ω).untopD 0) ω :=
    ae_all_iff.2 fun q ↦ ae_pos_at_hitting_of_field hc hB hL q.2
  have hBcont : ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 ↦ B t ω := hB.1.cont
  have hB0 : ∀ᵐ ω ∂P, B 0 ω = 0 := hB.1.eval_zero_ae_eq_zero
  have hmono :=
    Kallenberg.ae_monotone_continuous_hasCompactSupport_of_isSemimartingaleLocalTimeField hc hL
  filter_upwards [hhit, hBcont, hB0, hmono] with ω hhitω hBcontω hB0ω hmonoω
  intro x t hx0 hu hv
  obtain ⟨v, hvt, hxv⟩ := hv
  obtain ⟨q, hxq, hqv⟩ := exists_rat_btwn hxv
  have hqpos : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt hx0 hxq
  obtain ⟨hfinq, hposq⟩ := hhitω ⟨q, hqpos⟩
  have hmem : (q : ℝ) ∈ Set.Icc (B 0 ω) (B v ω) := by
    refine ⟨?_, hqv.le⟩
    linarith [hB0ω, hqpos]
  obtain ⟨s, hsIcc, hsB⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ v)
    hBcontω.continuousOn hmem
  have hsne : s ≠ 0 := by
    intro hs0
    have hsB0 : B 0 ω = (q : ℝ) := by simpa [hs0] using hsB
    rw [hB0ω] at hsB0
    linarith [hqpos]
  have hspos : 0 < s := lt_of_le_of_ne hsIcc.1 (Ne.symm hsne)
  have hhit_le_s : hittingPos B {(q : ℝ)} ω ≤ (s : WithTop ℝ≥0) :=
    sInf_le ⟨s, ⟨hspos, by simp [hsB]⟩, rfl⟩
  have hhit_le_v : hittingPos B {(q : ℝ)} ω ≤ (v : WithTop ℝ≥0) :=
    hhit_le_s.trans (WithTop.coe_le_coe.mpr hsIcc.2)
  have htau_le_v : (hittingPos B {(q : ℝ)} ω).untopD 0 ≤ v := by
    cases hτ : hittingPos B {(q : ℝ)} ω with
    | top => exact (hfinq hτ).elim
    | coe r =>
        have hle : r ≤ v := WithTop.coe_le_coe.mp (by simpa [hτ] using hhit_le_v)
        rw [WithTop.untopD_coe]
        exact hle
  have hposτ : 0 < L x ((hittingPos B {(q : ℝ)} ω).untopD 0) ω :=
    hposq x hx0 hxq
  have htime : Monotone fun s : ℝ≥0 ↦ L x s ω := (hmonoω.1 x).2.1
  exact lt_of_lt_of_le hposτ (htime (htau_le_v.trans hvt))

/-- The occupation measures of `B` and `-B` coincide on opposite symmetric open intervals. -/
private lemma clockOccupationMeasure_neg_Ioo {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hBpath : Measurable fun s : ℝ≥0 ↦ B s ω) (x h : ℝ) (t : ℝ≥0) :
    clockOccupationMeasure (fun t ω ↦ -B t ω) (fun t _ ↦ (t : ℝ)) t ω
        (Set.Ioo (-x - h) (-x + h)) =
      clockOccupationMeasure B (fun t _ ↦ (t : ℝ)) t ω (Set.Ioo (x - h) (x + h)) := by
  classical
  have hnegpath : Measurable fun s : ℝ≥0 ↦ -B s ω := measurable_neg.comp hBpath
  have hind : (fun (s : ℝ≥0) (ω' : Ω) ↦
        (Set.Ioo (-x - h) (-x + h)).indicator (1 : ℝ → ℝ≥0∞) (-B s ω')) =
      (fun (s : ℝ≥0) (ω' : Ω) ↦
        (Set.Ioo (x - h) (x + h)).indicator (1 : ℝ → ℝ≥0∞) (B s ω')) := by
    funext s ω'
    have hmem : (-B s ω' ∈ Set.Ioo (-x - h) (-x + h)) ↔
        (B s ω' ∈ Set.Ioo (x - h) (x + h)) := by
      simp only [Set.mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases hm : B s ω' ∈ Set.Ioo (x - h) (x + h)
    · simp [hm, hmem.mpr hm]
    · have hm' : -B s ω' ∉ Set.Ioo (-x - h) (-x + h) := fun hh ↦ hm (hmem.mp hh)
      simp [hm, hm']
  rw [(Kallenberg.Internal.LocalTime.clockOccupationMeasure_apply_and_lintegral
      (X := fun t ω ↦ -B t ω) (Q := fun t _ ↦ (t : ℝ)) hnegpath t).1 _
        measurableSet_Ioo,
    (Kallenberg.Internal.LocalTime.clockOccupationMeasure_apply_and_lintegral
      (X := B) (Q := fun t _ ↦ (t : ℝ)) hBpath t).1 _ measurableSet_Ioo]
  rw [hind]

/-- The local-time fields of `B` and `-B` satisfy `L'_{-x} = L_x` simultaneously. -/
private lemma ae_localTime_neg_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (hc : 𝓕.IsCompleteFor P) {B : ℝ≥0 → Ω → ℝ} {L L' : ℝ → ℝ≥0 → Ω → ℝ}
    (hB : IsFiltrationBrownianReal 𝓕 P B)
    (hnegB : IsFiltrationBrownianReal 𝓕 P (fun t ω ↦ -B t ω))
    (hL : IsSemimartingaleLocalTimeField 𝓕 P B L)
    (hL' : IsSemimartingaleLocalTimeField 𝓕 P (fun t ω ↦ -B t ω) L') :
    ∀ᵐ ω ∂P, ∀ (x : ℝ) (t : ℝ≥0), L' (-x) t ω = L x t ω := by
  classical
  let Q : ℝ≥0 → Ω → ℝ := fun t _ ↦ (t : ℝ)
  have hcovB := Kallenberg.isCovariation_brownian hB.1 hB.2
  have hdecB := Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hcovB.1
  have hQB : IsSemimartingaleCovariation 𝓕 P B B Q :=
    (Kallenberg.isSemimartingaleCovariation_iff hc hdecB hdecB Q).mpr hcovB.2
  have hcovNeg := Kallenberg.isCovariation_brownian hnegB.1 hnegB.2
  have hdecNeg :=
    Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hcovNeg.1
  have hQNeg : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ -B t ω)
      (fun t ω ↦ -B t ω) Q :=
    (Kallenberg.isSemimartingaleCovariation_iff hc hdecNeg hdecNeg Q).mpr hcovNeg.2
  have hLcont := Kallenberg.ae_continuous_uncurry_of_isSemimartingaleLocalTimeField hc hcovB.1 hL
  have hL'cont :=
    Kallenberg.ae_continuous_uncurry_of_isSemimartingaleLocalTimeField hc hcovNeg.1 hL'
  have hlimB :=
    Kallenberg.ae_tendstoUniformlyOn_clockOccupationMeasure_Ico_and_Ioo_nhdsGT hc hL hQB
  have hlimNeg :=
    Kallenberg.ae_tendstoUniformlyOn_clockOccupationMeasure_Ico_and_Ioo_nhdsGT hc hL' hQNeg
  filter_upwards [hB.1.cont, hLcont, hL'cont, hlimB, hlimNeg]
    with ω hBpath hcontB hcontNeg hlimBω hlimNegω
  intro x t
  let fB : ℝ → ℝ := fun h ↦
    (2 * h)⁻¹ * (clockOccupationMeasure B Q t ω).real (Set.Ioo (x - h) (x + h))
  let fNeg : ℝ → ℝ := fun h ↦
    (2 * h)⁻¹ * (clockOccupationMeasure (fun t ω ↦ -B t ω) Q t ω).real
      (Set.Ioo (-x - h) (-x + h))
  have hf_eq : fNeg = fB := by
    funext h
    dsimp only [fNeg, fB, Q]
    rw [Measure.real_def, Measure.real_def,
      clockOccupationMeasure_neg_Ioo hBpath.measurable x h t]
  have hBlim : Tendsto fB (𝓝[>] 0)
      (𝓝 ((L x t ω + Function.leftLim (fun y ↦ L y t ω) x) / 2)) :=
    (hlimBω x t).2.tendsto_at (Set.mem_Iic.mpr le_rfl)
  have hNeglim : Tendsto fB (𝓝[>] 0)
      (𝓝 ((L' (-x) t ω + Function.leftLim (fun y ↦ L' y t ω) (-x)) / 2)) := by
    have h := (hlimNegω (-x) t).2.tendsto_at (Set.mem_Iic.mpr le_rfl)
    change Tendsto fNeg (𝓝[>] 0)
      (𝓝 ((L' (-x) t ω + Function.leftLim (fun y ↦ L' y t ω) (-x)) / 2)) at h
    rwa [hf_eq] at h
  have hlim_eq :
      (L' (-x) t ω + Function.leftLim (fun y ↦ L' y t ω) (-x)) / 2 =
        (L x t ω + Function.leftLim (fun y ↦ L y t ω) x) / 2 :=
    tendsto_nhds_unique hNeglim hBlim
  have hLlevel : Continuous fun y : ℝ ↦ L y t ω := by
    have hpair : Continuous fun y : ℝ ↦ (y, t) := continuous_id.prodMk continuous_const
    exact hcontB.comp hpair
  have hL'level : Continuous fun y : ℝ ↦ L' y t ω := by
    have hpair : Continuous fun y : ℝ ↦ (y, t) := continuous_id.prodMk continuous_const
    exact hcontNeg.comp hpair
  have hleftB : Function.leftLim (fun y ↦ L y t ω) x = L x t ω :=
    (hLlevel.continuousAt.continuousWithinAt (s := Set.Iic x)).leftLim_eq
  have hleftNeg : Function.leftLim (fun y ↦ L' y t ω) (-x) = L' (-x) t ω :=
    (hL'level.continuousAt.continuousWithinAt (s := Set.Iic (-x))).leftLim_eq
  rw [hleftB, hleftNeg] at hlim_eq
  linarith

/-- [kallenberg2021], Corollary 29.18 (simultaneous positivity for Brownian motion): almost
surely, at all levels `x` and all times `t` together, if the Brownian motion takes a value below
`x` and a value above `x` before `t`, then its local time at `x` up to `t` is strictly positive. -/
theorem BrownianRange.interior {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (hc : 𝓕.IsCompleteFor P)
    {B : ℝ≥0 → Ω → ℝ}
    {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hB : IsFiltrationBrownianReal 𝓕 P B)
    (hL : IsSemimartingaleLocalTimeField 𝓕 P B L) :
    ∀ᵐ ω ∂P, ∀ (x : ℝ) (t : ℝ≥0), (∃ u ≤ t, B u ω < x) → (∃ v ≤ t, x < B v ω) → 0 < L x t ω := by
  classical
  let Bneg : ℝ≥0 → Ω → ℝ := fun t ω ↦ -B t ω
  have hBneg : IsFiltrationBrownianReal 𝓕 P Bneg :=
    ⟨hB.1.neg, hasIndepFutureIncrements_neg hB.2⟩
  have hBneg_clm : IsContinuousLocalMartingale 𝓕 P Bneg :=
    (Kallenberg.isCovariation_brownian hBneg.1 hBneg.2).1
  have hBneg_sm : IsContinuousSemimartingale 𝓕 P Bneg :=
    Kallenberg.isContinuousSemimartingale_examples.1 Bneg hBneg_clm
  obtain ⟨L', hL'⟩ := Kallenberg.exists_isSemimartingaleLocalTimeField hc hBneg_sm
  have hpos := ae_pos_of_field_nonneg hc hB hL
  have hposNeg := ae_pos_of_field_nonneg hc hBneg hL'
  have hsymm := ae_localTime_neg_eq hc hB hBneg hL hL'
  filter_upwards [hpos, hposNeg, hsymm] with ω hposω hposNegω hsymmω
  intro x t hu hv
  by_cases hx : 0 ≤ x
  · exact hposω x t hx hu hv
  · have hxneg : x < 0 := lt_of_not_ge hx
    have hypos : 0 ≤ -x := (neg_pos.mpr hxneg).le
    have huNeg : ∃ u ≤ t, Bneg u ω < -x := by
      obtain ⟨v, hvt, hxv⟩ := hv
      refine ⟨v, hvt, ?_⟩
      dsimp [Bneg]
      linarith
    have hvNeg : ∃ v ≤ t, -x < Bneg v ω := by
      obtain ⟨u, hut, hux⟩ := hu
      refine ⟨u, hut, ?_⟩
      dsimp [Bneg]
      linarith
    have hL'pos : 0 < L' (-x) t ω := hposNegω (-x) t hypos huNeg hvNeg
    have heq : L' (-x) t ω = L x t ω := hsymmω x t
    simpa [heq] using hL'pos

end Kallenberg.Internal.LocalTime
