/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LargeDeviations.ExponentialRateCalculus

/-! # Auxiliary results: Good rates and exponential tightness

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.LargeDeviationChecks`. -/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LargeDeviations

section GoodRates

variable {S : Type*} [TopologicalSpace S] {I : S → ℝ≥0∞}

/-- A good rate function on a Hausdorff space is lower semicontinuous. -/
theorem lowerSemicontinuous_of_isGoodRateFunction [T2Space S] (hI : IsGoodRateFunction I) : LowerSemicontinuous I := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  by_cases hy : y = ⊤
  · subst hy
    simp
  · obtain ⟨r, hry, -⟩ := ENNReal.lt_iff_exists_coe.1 (lt_top_iff_ne_top.2 hy)
    rw [hry]
    exact (hI r).isClosed

/-- Step for [kallenberg2021], Lemma 24.9: a good rate attains its infimum on every nonempty closed
set of a Hausdorff space. -/
theorem exists_mem_eq_iInf_of_isGoodRateFunction [T2Space S] (hI : IsGoodRateFunction I) {F : Set S} (hF : IsClosed F)
    (hF' : F.Nonempty) : ∃ x ∈ F, I x = ⨅ y ∈ F, I y := by
  let m : ℝ≥0∞ := ⨅ y ∈ F, I y
  by_cases hm : m = ⊤
  · obtain ⟨x, hx⟩ := hF'
    refine ⟨x, hx, ?_⟩
    have hle : m ≤ I x := iInf₂_le x hx
    change I x = m
    rw [hm] at hle ⊢
    exact le_antisymm le_top hle
  · obtain ⟨r, hmr, -⟩ := ENNReal.lt_iff_exists_coe.1 (lt_top_iff_ne_top.2 hm)
    have hm_lt : m < m + 1 := ENNReal.lt_add_right hm one_ne_zero
    have hlt : (⨅ y, ⨅ (_ : y ∈ F), I y) < m + 1 := by
      change m < m + 1
      exact hm_lt
    obtain ⟨x₀, hx₀_mem, hx₀_lt⟩ : ∃ x ∈ F, I x < m + 1 := by
      obtain ⟨x, hx⟩ := iInf_lt_iff.1 hlt
      by_cases hxF : x ∈ F
      · refine ⟨x, hxF, ?_⟩
        simpa [hxF] using hx
      · have : (⨅ (_ : x ∈ F), I x) = ⊤ := iInf_eq_top.2 fun hxmem => absurd hxmem hxF
        rw [this] at hx
        exact absurd hx (not_lt_of_ge le_top)
    let L : Set S := {x | I x ≤ m + 1}
    let K : Set S := F ∩ L
    have hL_compact : IsCompact L := by
      have hco : m + 1 = ((r + 1 : ℝ≥0) : ℝ≥0∞) := by
        rw [hmr]
        exact (ENNReal.coe_add r 1).symm
      have hcomp := hI (r + 1)
      rw [← hco] at hcomp
      exact hcomp
    have hK_compact : IsCompact K := hL_compact.inter_left hF
    have hK_nonempty : K.Nonempty := ⟨x₀, hx₀_mem, le_of_lt hx₀_lt⟩
    have hK_lsc : LowerSemicontinuousOn I K :=
      (lowerSemicontinuous_of_isGoodRateFunction hI).lowerSemicontinuousOn K
    obtain ⟨x, hxK, hx_min⟩ := LowerSemicontinuousOn.exists_isMinOn hK_nonempty hK_compact hK_lsc
    have hx_mem : x ∈ F := hxK.1
    have hxL : I x ≤ m + 1 := hxK.2
    refine ⟨x, hx_mem, ?_⟩
    apply le_antisymm
    · refine le_iInf₂ fun y hy => ?_
      by_cases hyL : I y ≤ m + 1
      · exact hx_min ⟨hy, hyL⟩
      · exact hxL.trans (lt_of_not_ge hyL).le
    · exact iInf₂_le x hx_mem

end GoodRates

section ExponentialTightness

variable {ι S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : ι → Measure S} {ε : ι → ℝ} {l : Filter ι}

/-- Check of `IsExponentiallyTight`: it means that for every real `r` there is a compact set `K`
with `limsup ε log μ(Kᶜ) < -r`. -/
theorem isExponentiallyTight_iff :
    IsExponentiallyTight μ ε l ↔
      ∀ r : ℝ, ∃ K : Set S, IsCompact K ∧
        limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i Kᶜ)) l < ((-r : ℝ) : EReal) := by
  constructor
  · intro h r
    rw [IsExponentiallyTight] at h
    obtain ⟨K, hK⟩ := (iInf_eq_bot.1 h) ((-r : ℝ) : EReal) (EReal.bot_lt_coe (-r))
    obtain ⟨hKc, hrate⟩ := iInf_lt_iff.1 hK
    exact ⟨K, hKc, hrate⟩
  · intro h
    rw [IsExponentiallyTight, iInf_eq_bot]
    intro b hb
    obtain ⟨y, -, hyb⟩ := EReal.exists_between_coe_real hb
    obtain ⟨K, hKc, hrate⟩ := h (-y)
    refine ⟨K, ?_⟩
    refine lt_of_le_of_lt (iInf_le _ hKc) ?_
    calc
      limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i Kᶜ)) l
          < ((-(-y) : ℝ) : EReal) := hrate
      _ = (y : EReal) := by rw [neg_neg]
      _ < b := hyb

/-- Exponential tightness implies its sequential version. -/
theorem isSequentiallyExponentiallyTight_of_isExponentiallyTight (h : IsExponentiallyTight μ ε l) :
    IsSequentiallyExponentiallyTight μ ε l := by
  intro u hu
  refine le_antisymm ?_ bot_le
  calc
    (⨅ (K : Set S) (_ : IsCompact K),
        limsup (fun n ↦ (ε (u n) : EReal) * ENNReal.log (μ (u n) Kᶜ)) atTop)
        ≤ (⨅ (K : Set S) (_ : IsCompact K),
          limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i Kᶜ)) l) := by
          refine iInf_mono fun K ↦ iInf_mono fun hK ↦ ?_
          change limsup ((fun i ↦ (ε i : EReal) * ENNReal.log (μ i Kᶜ)) ∘ u) atTop ≤
            limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i Kᶜ)) l
          rw [Filter.limsup_comp]
          exact limsup_le_limsup_of_le hu
    _ = ⊥ := h

/-- For a sequence of laws, the two notions of exponential tightness agree. -/
theorem isSequentiallyExponentiallyTight_atTop_iff {μ : ℕ → Measure S} {ε : ℕ → ℝ} :
    IsSequentiallyExponentiallyTight μ ε atTop ↔ IsExponentiallyTight μ ε atTop := by
  constructor
  · intro h
    exact h id tendsto_id
  · intro h
    exact isSequentiallyExponentiallyTight_of_isExponentiallyTight h

end ExponentialTightness

section ExponentialEquivalence

variable {ι S : Type*} [PseudoMetricSpace S] {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  {P : ∀ i, Measure (Ω i)} {ξ η : ∀ i, Ω i → S} {ε : ι → ℝ} {l : Filter ι}

/-- Families that are almost surely equal are exponentially equivalent. -/
theorem areExponentiallyEquivalent_of_ae_eq (hε : Tendsto ε l (𝓝[>] 0))
    (h : ∀ i, ξ i =ᵐ[P i] η i) : AreExponentiallyEquivalent ξ η P ε l := by
  intro hd hdh
  have hnull : ∀ i, P i {ω | hd < dist (ξ i ω) (η i ω)} = 0 := by
    intro i
    have hzero' : ∀ᵐ ω ∂(P i), ξ i ω = η i ω := h i
    rw [ae_iff] at hzero'
    have hzero : P i {ω | ξ i ω ≠ η i ω} = 0 := by
      simpa [ne_eq] using hzero'
    refine measure_mono_null ?_ hzero
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro heq
    rw [heq, dist_self] at hω
    exact absurd hω (not_lt_of_ge hdh.le)
  have hevent : ∀ᶠ i in l,
      (ε i : EReal) * ENNReal.log (P i {ω | hd < dist (ξ i ω) (η i ω)}) = ⊥ := by
    filter_upwards [eventually_speed_pos hε] with i hi
    rw [hnull i, ENNReal.log_zero]
    exact EReal.mul_bot_of_pos (EReal.coe_pos.2 hi)
  exact Filter.Tendsto.congr' (hevent.mono fun _ hi => hi.symm) tendsto_const_nhds

end ExponentialEquivalence

section Principle

variable {ι S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : ι → Measure S} {ε : ι → ℝ} {l : Filter ι}
  {I : S → ℝ≥0∞}

/-- Step for [kallenberg2021], Lemma 24.9 (ii): under exponential tightness, a lower semicontinuous
rate for the weak large deviation principle is good, and it is a rate for the full principle. -/
theorem isGoodRateFunction_and_hasLargeDeviationPrinciple_of_weak_of_isExponentiallyTight [T2Space S] [NeBot l]
    (hI : LowerSemicontinuous I) (h : HasWeakLargeDeviationPrinciple μ ε l I) (htight : IsExponentiallyTight μ ε l) :
    IsGoodRateFunction I ∧ HasLargeDeviationPrinciple μ ε l I := by
  have hgood : IsGoodRateFunction I := by
    intro r
    obtain ⟨K, hK, hrate⟩ := (isExponentiallyTight_iff.1 htight) (r : ℝ)
    have hsub : {x | I x ≤ (r : ℝ≥0∞)} ⊆ K := by
      intro x hx
      by_contra hxK
      have hlow := h.le_liminf_of_isOpen Kᶜ hK.isClosed.isOpen_compl
      have hlim : liminf (fun i ↦ (ε i : EReal) * ENNReal.log (μ i Kᶜ)) l ≤
          limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i Kᶜ)) l :=
        liminf_le_limsup
      have hrate' : limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i Kᶜ)) l < -((r : ℝ) : EReal) := by
        rw [← EReal.coe_neg]
        exact hrate
      have hneg : -((⨅ y ∈ Kᶜ, I y : ℝ≥0∞) : EReal) < -((r : ℝ) : EReal) :=
        lt_of_le_of_lt (hlow.trans hlim) hrate'
      have hlt : ((r : ℝ) : EReal) < ((⨅ y ∈ Kᶜ, I y : ℝ≥0∞) : EReal) := EReal.neg_lt_neg_iff.1 hneg
      have hle : ((⨅ y ∈ Kᶜ, I y : ℝ≥0∞) : EReal) ≤ ((r : ℝ) : EReal) := by
        refine (EReal.coe_ennreal_le_coe_ennreal_iff.2 (iInf₂_le x hxK)).trans ?_
        have hx' : (I x : EReal) ≤ ((r : ℝ≥0∞) : EReal) := EReal.coe_ennreal_le_coe_ennreal_iff.2 hx
        have hcast : ((r : ℝ≥0∞) : EReal) = ((r : ℝ) : EReal) := by
          rw [ENNReal.coe_nnreal_eq, EReal.coe_ennreal_ofReal, max_eq_left (NNReal.coe_nonneg r)]
        simpa [hcast] using hx'
      exact (not_lt_of_ge hle hlt).elim
    exact hK.of_isClosed_subset (hI.isClosed_preimage (r : ℝ≥0∞)) hsub
  have hfull : HasLargeDeviationPrinciple μ ε l I := by
    refine ⟨h.tendsto_speed, h.le_liminf_of_isOpen, ?_⟩
    intro F hF
    refine le_of_forall_gt fun c hc => ?_
    have hbotc : (⊥ : EReal) < c := lt_of_le_of_lt bot_le hc
    obtain ⟨y, -, hyc⟩ := EReal.exists_between_coe_real hbotc
    obtain ⟨K, hK, hrate⟩ := (isExponentiallyTight_iff.1 htight) (-y)
    have hrate' : limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i Kᶜ)) l < ((-(-y) : ℝ) : EReal) := hrate
    have hratey : limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i Kᶜ)) l < c := by
      have h1 : limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i Kᶜ)) l < (y : EReal) := by
        simpa using hrate'
      exact h1.trans hyc
    have hF_sub : F ⊆ (F ∩ K) ∪ Kᶜ := by
      intro x hx
      by_cases hxK : x ∈ K
      · exact Or.inl ⟨hx, hxK⟩
      · exact Or.inr hxK
    have hmono := limsup_mul_log_measure_mono (μ := μ) h.tendsto_speed hF_sub
    have hunion := limsup_mul_log_measure_union_le (μ := μ) h.tendsto_speed (F ∩ K) Kᶜ
    have hFK := h.limsup_le_of_isCompact (F ∩ K) (hK.inter_left hF)
    have hnegx := neg_iInf_mem_mono (I := I) (Set.inter_subset_left (s := F) (t := K))
    have hrateFK : limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i (F ∩ K))) l ≤
        -((⨅ x ∈ F, I x : ℝ≥0∞) : EReal) := hFK.trans hnegx
    have hmax : max (limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i (F ∩ K))) l)
        (limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i Kᶜ)) l) < c :=
      max_lt (lt_of_le_of_lt hrateFK hc) hratey
    exact lt_of_le_of_lt (hmono.trans hunion) hmax
  exact ⟨hgood, hfull⟩

omit [MeasurableSpace S] in
/-- Step for [kallenberg2021], Lemma 24.9: if an open set `U` contains the level set `{I ≤ max r 0}`
of a good rate `I`, then the infimum of `I` on `Uᶜ` is larger than `r`. This infimum is `∞` if `Uᶜ`
is empty. -/
theorem lt_iInf_compl_of_isGoodRateFunction [T2Space S] (hI : IsGoodRateFunction I) {U : Set S} (hU : IsOpen U)
    {r : ℝ} (hsub : {x | I x ≤ ENNReal.ofReal r} ⊆ U) :
    (r : EReal) < ((⨅ x ∈ Uᶜ, I x : ℝ≥0∞) : EReal) := by
  have aux : ∀ a : ℝ≥0∞, a ≠ ⊤ → {x | I x ≤ a} ⊆ U → a < ⨅ x ∈ Uᶜ, I x := by
    intro a ha haU
    by_cases hF : (Uᶜ).Nonempty
    · obtain ⟨x, hxU, hx_min⟩ := exists_mem_eq_iInf_of_isGoodRateFunction hI hU.isClosed_compl hF
      have hx_not : x ∉ {x | I x ≤ a} := fun hx ↦ hxU (haU hx)
      have hgt : a < I x := lt_of_not_ge hx_not
      rwa [← hx_min]
    · have hUeq : Uᶜ = ∅ := Set.not_nonempty_iff_eq_empty.1 hF
      rw [hUeq]
      simpa using lt_top_iff_ne_top.2 ha
  by_cases hrneg : r < 0
  · exact (EReal.coe_neg'.2 hrneg).trans_le (EReal.coe_ennreal_nonneg _)
  · have hr0 : 0 ≤ r := le_of_not_gt hrneg
    have hlt := aux (ENNReal.ofReal r) ENNReal.ofReal_ne_top hsub
    have hra : ((ENNReal.ofReal r : ℝ≥0∞) : EReal) = (r : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hr0]
    rw [← hra]
    exact EReal.coe_ennreal_lt_coe_ennreal_iff.2 hlt

/-- Under the large deviation principle, for laws of mass `1` and a nontrivial filter, the infimum
of the rate is `0`. -/
theorem iInf_eq_zero_of_hasLargeDeviationPrinciple [NeBot l] (hμ : ∀ i, μ i Set.univ = 1)
    (h : HasLargeDeviationPrinciple μ ε l I) : ⨅ x, I x = 0 := by
  have hclosed := h.limsup_le_of_isClosed Set.univ isClosed_univ
  have hrate : (fun i ↦ (ε i : EReal) * ENNReal.log (μ i Set.univ)) = fun _ ↦ (0 : EReal) := by
    funext i
    rw [hμ i, ENNReal.log_one, mul_zero]
  have hlim : limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i Set.univ)) l = 0 := by
    rw [hrate]
    exact limsup_const 0
  have hineq : ((⨅ x, I x : ℝ≥0∞) : EReal) ≤ 0 := by
    have h0 : (0 : EReal) ≤ -((⨅ x ∈ Set.univ, I x : ℝ≥0∞) : EReal) := by
      simpa [hlim] using hclosed
    have h0' : -(0 : EReal) ≤ -((⨅ x, I x : ℝ≥0∞) : EReal) := by
      simpa using h0
    exact EReal.neg_le_neg_iff.1 h0'
  have hinf_le : (⨅ x, I x : ℝ≥0∞) ≤ 0 := by
    have hle' : ((⨅ x, I x : ℝ≥0∞) : EReal) ≤ ((0 : ℝ≥0∞) : EReal) := by
      simpa using hineq
    exact EReal.coe_ennreal_le_coe_ennreal_iff.1 hle'
  exact le_antisymm hinf_le bot_le

end Principle

section Cthickening

/-- Step for [kallenberg2021], Lemma 24.9: in a metric space, if the infimum of a good rate on a
closed set `F` is larger than the real number `r`, then its infimum on some closed `h`-neighbourhood
of `F`, with `h > 0`, is at least `r`. -/
theorem exists_pos_le_iInf_cthickening_of_isGoodRateFunction {S : Type*} [MetricSpace S] {I : S → ℝ≥0∞}
    (hI : IsGoodRateFunction I) {F : Set S} (hF : IsClosed F) {r : ℝ}
    (hr : (r : EReal) < ((⨅ y ∈ F, I y : ℝ≥0∞) : EReal)) :
    ∃ h : ℝ, 0 < h ∧ (r : EReal) ≤ ((⨅ x ∈ Metric.cthickening h F, I x : ℝ≥0∞) : EReal) := by
  by_cases hrneg : r < 0
  · refine ⟨1, one_pos, ?_⟩
    have h1 : (r : EReal) < 0 := EReal.coe_neg'.2 hrneg
    exact (h1.trans_le (EReal.coe_ennreal_nonneg _)).le
  · have hr0 : 0 ≤ r := le_of_not_gt hrneg
    let a : ℝ≥0∞ := ENNReal.ofReal r
    have hra : (a : EReal) = (r : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hr0]
    have ha_lt : a < (⨅ y ∈ F, I y : ℝ≥0∞) := by
      apply EReal.coe_ennreal_lt_coe_ennreal_iff.1
      simpa [hra] using hr
    let s : ℝ≥0 := NNReal.mk r hr0
    have hsa : (s : ℝ≥0∞) = a := by
      simpa [s, a] using (ENNReal.ofReal_eq_coe_nnreal hr0).symm
    have hKcompact : IsCompact {x : S | I x ≤ a} := by
      simpa [hsa] using hI s
    by_contra hno
    have hseq : ∀ n : ℕ, ∃ x : S,
        x ∈ Metric.cthickening (1 / ((n : ℝ) + 1)) F ∧ I x < a := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hnot : ¬ (r : EReal) ≤
          ((⨅ x ∈ Metric.cthickening (1 / ((n : ℝ) + 1)) F, I x : ℝ≥0∞) : EReal) :=
        fun hc ↦ hno ⟨1 / ((n : ℝ) + 1), hpos, hc⟩
      have hlt_ereal : ((⨅ x ∈ Metric.cthickening (1 / ((n : ℝ) + 1)) F, I x : ℝ≥0∞) : EReal) <
          (r : EReal) := lt_of_not_ge hnot
      have hlt : (⨅ x ∈ Metric.cthickening (1 / ((n : ℝ) + 1)) F, I x : ℝ≥0∞) < a := by
        apply EReal.coe_ennreal_lt_coe_ennreal_iff.1
        simpa [hra] using hlt_ereal
      obtain ⟨x, hx⟩ := iInf_lt_iff.1 hlt
      by_cases hxm : x ∈ Metric.cthickening (1 / ((n : ℝ) + 1)) F
      · refine ⟨x, hxm, ?_⟩
        have hxi : (⨅ (_ : x ∈ Metric.cthickening (1 / ((n : ℝ) + 1)) F), I x) = I x :=
          le_antisymm (iInf_le _ hxm) (le_iInf fun _ ↦ le_rfl)
        rwa [hxi] at hx
      · have htop : (⨅ (_ : x ∈ Metric.cthickening (1 / ((n : ℝ) + 1)) F), I x) = ⊤ :=
          iInf_eq_top.2 fun h ↦ absurd h hxm
        rw [htop] at hx
        exact absurd hx (not_lt_of_ge le_top)
    choose x hx using hseq
    have hx_thick : ∀ n : ℕ, x n ∈ Metric.cthickening (1 / ((n : ℝ) + 1)) F := fun n ↦ (hx n).1
    have hx_lt : ∀ n : ℕ, I (x n) < a := fun n ↦ (hx n).2
    obtain ⟨z, hzK, φ, hφ_mono, hz_tendsto⟩ :=
      hKcompact.tendsto_subseq (fun n ↦ (hx_lt n).le)
    have hyseq : ∀ n : ℕ, ∃ y ∈ F, dist (x n) y < 2 / ((n : ℝ) + 1) := by
      intro n
      have hmem := Metric.mem_cthickening_iff.1 (hx_thick n)
      have hsum : ENNReal.ofReal (1 / ((n : ℝ) + 1)) < ENNReal.ofReal (2 / ((n : ℝ) + 1)) := by
        rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
        have hd : 0 < (n : ℝ) + 1 := by positivity
        field_simp
        norm_num
      have hlt_inf : Metric.infEDist (x n) F < ENNReal.ofReal (2 / ((n : ℝ) + 1)) :=
        lt_of_le_of_lt hmem hsum
      obtain ⟨y, hyF, hxy_edist⟩ := Metric.infEDist_lt_iff.1 hlt_inf
      refine ⟨y, hyF, ?_⟩
      rw [edist_dist] at hxy_edist
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hxy_edist
    choose y hyF hy_dist using hyseq
    have hzF : z ∈ F := by
      refine hF.mem_of_tendsto (f := fun n ↦ y (φ n)) (x := z) (b := atTop) ?_
        (Eventually.of_forall fun n ↦ hyF (φ n))
      rw [tendsto_iff_dist_tendsto_zero]
      have hxφ : Tendsto (fun n ↦ dist (x (φ n)) z) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.1 hz_tendsto
      have hφ_tendsto : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
      have hinv : Tendsto (fun n ↦ 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_tendsto
      have htwo : Tendsto (fun n ↦ 2 / ((φ n : ℝ) + 1)) atTop (𝓝 0) := by
        have := hinv.const_mul (2 : ℝ)
        simpa [div_eq_mul_inv, mul_comm] using this
      have hbound_tendsto : Tendsto (fun n ↦ dist (x (φ n)) z + 2 / ((φ n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa using hxφ.add htwo
      refine squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ ?_) hbound_tendsto
      calc
        dist (y (φ n)) z = dist z (y (φ n)) := dist_comm _ _
        _ ≤ dist z (x (φ n)) + dist (x (φ n)) (y (φ n)) := dist_triangle _ _ _
        _ = dist (x (φ n)) z + dist (x (φ n)) (y (φ n)) := by rw [dist_comm z (x (φ n))]
        _ ≤ dist (x (φ n)) z + 2 / ((φ n : ℝ) + 1) := by
          gcongr
          exact (hy_dist (φ n)).le
    have hz_le : I z ≤ a := hzK
    have hz_gt : a < I z := lt_of_lt_of_le ha_lt (iInf₂_le z hzF)
    exact (not_lt_of_ge hz_le hz_gt).elim

end Cthickening

end Kallenberg.Internal.LargeDeviations
