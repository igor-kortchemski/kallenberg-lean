/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticIntegrators.DisjointIntegralConvergence
public import Kallenberg.Internal.StochasticIntegrators.ExchangeableSemimartingales
public import Kallenberg.Internal.StochasticIntegrators.PredictableImageChecks
public import Kallenberg.Internal.StochasticIntegrators.PredictablePaths
public import Kallenberg.Internal.Exchangeability.ScalarBridgeRepresentation

/-! # Stochastic integrators and predictable transformations helpers: predictable invariance on the unit interval

Lemmas for the proofs of the statements of `Kallenberg.StochasticIntegrators.PredictableInvariance`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators

/-- The time interval `[0, 1]`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.StochasticIntegrators

open Kallenberg.Internal.Semimartingales Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

/-- The graph on the half-line of the values of a unit-interval-valued process lying in `B`. -/
private noncomputable def preimageSet (V : ℝ≥0 → Ω → I) (B : Set I) : Set (ℝ≥0 × Ω) :=
  Function.uncurry V ⁻¹' B

/-- The part of `preimageSet V B` in the time rectangle `(0, 1] × Ω`. -/
private noncomputable def unitPreimageSet (V : ℝ≥0 → Ω → I) (B : Set I) : Set (ℝ≥0 × Ω) :=
  preimageSet V B ∩ (Set.Ioc 0 1 ×ˢ Set.univ)

/-- Preimages of measurable sets under a predictable process are predictable. -/
private lemma measurableSet_preimageSet {𝓕 : Filtration ℝ≥0 m} {V : ℝ≥0 → Ω → I}
    (hV : IsStronglyPredictable 𝓕 V) {B : Set I} (hB : MeasurableSet B) :
    MeasurableSet[𝓕.predictable] (preimageSet V B) := by
  exact hV.measurable hB

/-- Restricted preimages under a predictable process are predictable. -/
private lemma measurableSet_unitPreimageSet {𝓕 : Filtration ℝ≥0 m} {V : ℝ≥0 → Ω → I}
    (hV : IsStronglyPredictable 𝓕 V) {B : Set I} (hB : MeasurableSet B) :
    MeasurableSet[𝓕.predictable] (unitPreimageSet V B) := by
  exact (measurableSet_preimageSet hV hB).inter
    (measurableSet_predictable_Ioc_prod 0 1 MeasurableSet.univ)

/-- Restricted preimages are monotone in the value set. -/
private lemma unitPreimageSet_mono {V : ℝ≥0 → Ω → I} {B C : Set I} (hBC : B ⊆ C) :
    unitPreimageSet V B ⊆ unitPreimageSet V C :=
  Set.inter_subset_inter_left _ (Set.preimage_mono hBC)

/-- Disjoint measurable value sets have disjoint restricted preimages. -/
private lemma disjoint_unitPreimageSet {V : ℝ≥0 → Ω → I} {B C : Set I}
    (hBC : Disjoint B C) : Disjoint (unitPreimageSet V B) (unitPreimageSet V C) := by
  refine Set.disjoint_left.2 fun p hpB hpC ↦ ?_
  exact Set.disjoint_left.1 hBC hpB.1 hpC.1

/-- The difference of two cumulative restricted preimages is the restricted preimage of the
corresponding left-open interval. -/
private lemma unitPreimageSet_Iic_sdiff {V : ℝ≥0 → Ω → I} (s t : I) :
    unitPreimageSet V (Set.Iic t) \ unitPreimageSet V (Set.Iic s) =
      unitPreimageSet V (Set.Ioc s t) := by
  ext p
  simp only [unitPreimageSet, preimageSet, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_Iic, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨ht, hR⟩, hs⟩
    have hs' : ¬ Function.uncurry V p ≤ s := fun h ↦ hs ⟨h, hR⟩
    exact ⟨⟨lt_of_not_ge hs', ht⟩, hR⟩
  · rintro ⟨⟨hs, ht⟩, hR⟩
    exact ⟨⟨ht, hR⟩, fun h ↦ (not_le_of_gt hs) h.1⟩

/-- The duration on `(0, 1]` of the preimage of a measurable unit-interval set under a
measure-preserving predictable map is the volume of that set. -/
private lemma ae_setDuration_preimage_capOne
    {𝓕 : Filtration I m} {V : I → Ω → I} (hV : IsStronglyPredictable 𝓕 V)
    (hVmap : ∀ᵐ ω ∂P, (volume : Measure I).map (fun s ↦ V s ω) = volume)
    (B : Set I) (hB : MeasurableSet B) :
    ∀ᵐ ω ∂P, setDuration 1
      (unitPreimageSet (fun s ω ↦ V (unitInterval.capOne s) ω) B) ω = volume B := by
  have hpath (ω : Ω) : Measurable fun s : I ↦ V s ω := measurable_path_of_isStronglyPredictable hV ω
  filter_upwards [hVmap] with ω hω
  unfold setDuration
  have hset : {s : ℝ≥0 | s ≤ 1 ∧
      (s, ω) ∈ unitPreimageSet (fun s ω ↦ V (unitInterval.capOne s) ω) B} =
      {s ∈ Set.Ioc 0 1 | unitInterval.capOne s ∈ (fun s : I ↦ V s ω) ⁻¹' B} := by
    ext s
    simp only [Set.mem_ofPred_eq, unitPreimageSet, preimageSet, Set.mem_inter_iff, Set.mem_prod,
      Set.mem_univ, and_true, Set.mem_Ioc, Set.mem_preimage, Function.uncurry_apply_pair]
    aesop
  rw [hset, lebesgueNNReal_Ioc_capOne _ (hpath ω hB)]
  calc
    volume ((fun s : I ↦ V s ω) ⁻¹' B) =
        ((volume : Measure I).map (fun s ↦ V s ω)) B := (Measure.map_apply (hpath ω) hB).symm
    _ = volume B := congrArg (fun μ : Measure I ↦ μ B) hω

/-- The prefix sums of the lengths between successive points of a monotone unit-interval
partition are the partition times. -/
private lemma prefixSum_toNNReal_sub {K : ℕ} (t : Fin (K + 1) → I) (ht : Monotone t)
    (ht0 : t 0 = 0) (l : Fin K) :
    prefixSum (fun k ↦ unitInterval.toNNReal (t k.succ) - unitInterval.toNNReal (t k.castSucc)) l =
      unitInterval.toNNReal (t l.castSucc) := by
  classical
  let b : Fin K → ℝ≥0 := fun k ↦ unitInterval.toNNReal (t k.succ) - unitInterval.toNNReal (t k.castSucc)
  let q : ℕ → I := fun j ↦ t ⟨min j K, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hb (k : Fin K) : ((b k : ℝ≥0) : ℝ) = (t k.succ : ℝ) - (t k.castSucc : ℝ) := by
    exact NNReal.coe_sub (unitInterval.monotone_toNNReal (ht k.castSucc_le_succ))
  apply NNReal.eq
  change ((prefixSum b l : ℝ≥0) : ℝ) = (t l.castSucc : ℝ)
  calc
    ((prefixSum b l : ℝ≥0) : ℝ) = ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k < l), (b k : ℝ) := by
      simp only [prefixSum, b]
      push_cast
      rfl
    _ = ∑ j ∈ Finset.range l.val, (((q (j + 1) : I) : ℝ) - ((q j : I) : ℝ)) := by
      refine Finset.sum_bij (fun k _ ↦ k.val) (fun k hk ↦ ?_) (fun a _ c _ h ↦ Fin.ext h)
        (fun j hj ↦ ?_) (fun k hk ↦ ?_)
      · rw [Finset.mem_range]
        exact (Finset.mem_filter.1 hk).2
      · refine ⟨⟨j, (Finset.mem_range.1 hj).trans l.isLt⟩, ?_, rfl⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hj⟩
      · have hkl : k.val < K := (show k.val < l.val from (Finset.mem_filter.1 hk).2).trans l.isLt
        have hk1 : k.val + 1 ≤ K := Nat.succ_le_of_lt hkl
        rw [hb]
        simp only [q, min_eq_left hkl.le, min_eq_left hk1]
        rfl
    _ = ((q l.val : I) : ℝ) - ((q 0 : I) : ℝ) := Finset.sum_range_sub (fun j ↦ ((q j : I) : ℝ)) l.val
    _ = (t l.castSucc : ℝ) := by
      have hl : l.val ≤ K := l.isLt.le
      have hql : q l.val = t l.castSucc := by
        apply congrArg t
        apply Fin.ext
        simp [hl]
      have hq0 : q 0 = t 0 := by
        apply congrArg t
        apply Fin.ext
        simp
      rw [hql, hq0, ht0]
      simp

/-- The sum of all interval lengths in a monotone unit-interval partition starting at zero is
its last time. -/
private lemma sum_toNNReal_sub {K : ℕ} (t : Fin (K + 1) → I) (ht : Monotone t)
    (ht0 : t 0 = 0) :
    (∑ k : Fin K, (unitInterval.toNNReal (t k.succ) - unitInterval.toNNReal (t k.castSucc))) =
      unitInterval.toNNReal (t (Fin.last K)) := by
  classical
  cases K with
  | zero => simp [show Fin.last 0 = (0 : Fin 1) from rfl, ht0]
  | succ K =>
      let b : Fin (K + 1) → ℝ≥0 := fun k ↦
        unitInterval.toNNReal (t k.succ) - unitInterval.toNNReal (t k.castSucc)
      have hpre : prefixSum b (Fin.last K) = ∑ k : Fin K, b k.castSucc := by
        unfold prefixSum
        refine Finset.sum_bij (fun j hj ↦ ⟨j.val, Fin.val_lt_last
          (Fin.lt_last_iff_ne_last.1 (Finset.mem_filter.1 hj).2)⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ c _ h ↦ by
            apply Fin.ext
            exact congrArg (fun z : Fin K ↦ z.val) h) (fun k _ ↦ ?_) (fun _ _ ↦ rfl)
        · refine ⟨k.castSucc, ?_, ?_⟩
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.castSucc_lt_last k⟩
          · apply Fin.ext
            rfl
      rw [Fin.sum_univ_castSucc, ← hpre]
      change prefixSum b (Fin.last K) + b (Fin.last K) = _
      rw [prefixSum_toNNReal_sub t ht ht0 (Fin.last K)]
      change unitInterval.toNNReal (t (Fin.last K).castSucc) +
        (unitInterval.toNNReal (t (Fin.last K).succ) -
          unitInterval.toNNReal (t (Fin.last K).castSucc)) =
        unitInterval.toNNReal (t (Fin.last (K + 1)))
      rw [Fin.succ_last]
      exact add_tsub_cancel_of_le
        (unitInterval.monotone_toNNReal (ht (Fin.last K).castSucc_le_succ))

/-- A predictable-set integral of an exchangeable process vanishes at time `1` almost surely if
the pathwise duration of the set is almost surely zero. -/
private lemma ae_terminal_eq_zero_of_setDuration_eq_zero
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsFiltrationExchangeableUpTo 𝓕 X 1 P)
    (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hXsemi : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i)
    {A : Set (ℝ≥0 × Ω)} (hA : MeasurableSet[𝓕.predictable] A)
    {J : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hJ : IsSetIntegral 𝓕 P X A J)
    (hD : ∀ᵐ ω ∂P, setDuration 1 A ω = 0) : ∀ᵐ ω ∂P, J 1 ω = 0 := by
  have hzero (ε : ℝ) (hε : 0 < ε) : P {ω | ε < ‖J 1 ω‖} = 0 := by
    have hlim : Tendsto (fun δ : ℝ≥0 ↦ initialTail X P (2 * δ) (ε / 2)) (𝓝[>] 0) (𝓝 0) := by
      have htwo : Tendsto (fun δ : ℝ≥0 ↦ 2 * δ) (𝓝[>] 0) (𝓝 0) := by
        have h := (continuous_const.mul continuous_id : Continuous fun δ : ℝ≥0 ↦ 2 * δ).tendsto 0
        convert h.mono_left nhdsWithin_le_nhds using 1; simp
      exact (tendsto_initialTail_nhds_zero hX.measurable hXc (half_pos hε)).comp htwo
    have hbound : ∀ δ : ℝ≥0, δ ∈ Set.Ioi 0 →
        P {ω | ε < ‖J 1 ω‖} ≤ initialTail X P (2 * δ) (ε / 2) := by
      intro δ hδ
      have hset : {ω | ε < ‖J 1 ω‖} =ᵐ[P]
          {ω | setDuration 1 A ω < (δ : ℝ≥0∞) ∧ ε < ‖J 1 ω‖} := by
        filter_upwards [hD] with ω hω
        simp only [hω]
        exact propext (and_iff_right (by exact_mod_cast hδ)).symm
      rw [measure_congr hset]
      exact measure_setDuration_lt_and_lt_norm_le_initialTail h𝓕 hX hXc hXsemi hA J hJ δ hε
    have hbound' : (fun _ : ℝ≥0 ↦ P {ω | ε < ‖J 1 ω‖}) ≤ᶠ[𝓝[>] 0]
        fun δ ↦ initialTail X P (2 * δ) (ε / 2) := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact hbound δ hδ
    have hle : P {ω | ε < ‖J 1 ω‖} ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim hbound'
    exact nonpos_iff_eq_zero.1 hle
  have hset : {ω | J 1 ω ≠ 0} = ⋃ n : ℕ, {ω | (1 / ((n : ℝ) + 1)) < ‖J 1 ω‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ne_eq, ← norm_pos_iff]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt h
      exact ⟨n, by simpa [Nat.cast_add, Nat.cast_one, add_comm] using hn⟩
    · rintro ⟨n, hn⟩
      exact lt_of_lt_of_le (by positivity) hn.le
  rw [ae_iff, hset]
  exact measure_iUnion_null fun n ↦ hzero _ (by positivity)

/-- Construction of the predictable image on the unit interval, together with its coordinate
integrals as predictable-set integrals. -/
private lemma exists_predictableImageOnUnitInterval_model
    {𝓕 : Filtration I m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    [IsProbabilityMeasure P] {X : I → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsFiltrationExchangeableProcess 𝓕 X P) (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    {V : I → Ω → I} (hV : IsStronglyPredictable 𝓕 V) :
    ∃ K : I → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      (∀ t, IsSetIntegral 𝓕.extendUnitInterval P (fun s ↦ X (unitInterval.capOne s))
        (preimageSet (fun s ω ↦ V (unitInterval.capOne s) ω) (Set.Iic t)) (K t)) ∧
      IsPredictableImageOnUnitInterval 𝓕 P X V (fun t ω ↦ K t 1 ω) ∧
      ∀ t, Measurable (K t 1) := by
  let G : Filtration ℝ≥0 m := 𝓕.extendUnitInterval
  let X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun s ↦ X (unitInterval.capOne s)
  let V' : ℝ≥0 → Ω → I := fun s ω ↦ V (unitInterval.capOne s) ω
  have hG := isRightContinuous_and_isCompleteFor_extendUnitInterval (P := P) h𝓕
  have : G.IsRightContinuous := hG.1
  have hComplete : G.IsCompleteFor P := hG.2
  have hV' : IsStronglyPredictable G V' := isStronglyPredictable_comp_capOne 𝓕 hV
  have hsemi : IsVectorSemimartingale G P fun s ω i ↦ X' s ω i :=
    isVectorSemimartingale_extend_of_isFiltrationExchangeableProcess h𝓕 hX hXc
  have hB (t : I) : MeasurableSet[G.predictable] (preimageSet V' (Set.Iic t)) :=
    measurableSet_preimageSet hV' measurableSet_Iic
  choose J hJ using fun (t : I) (i : Fin d) ↦
    (exists_isPredictableIntegral_and_unique hComplete (hsemi i)
      (isLocallyBoundedPredictable_indicator (hB t))).1
  let K : I → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t s ω ↦ WithLp.toLp 2 fun i ↦ J t i s ω
  have hK (t : I) : IsSetIntegral G P X' (preimageSet V' (Set.Iic t)) (K t) := by
    intro i
    exact hJ t i
  refine ⟨K, hK, ?_, fun t ↦ IsSetIntegral.measurable hComplete (hK t) 1⟩
  apply (isPredictableImageOnUnitInterval_iff h𝓕).2
  intro t i
  refine ⟨fun s ω ↦ K t s ω i, ?_, Eventually.of_forall fun ω ↦ rfl⟩
  change IsPredictableIntegral G P (fun s ω ↦ X' s ω i)
    (fun s ω ↦ (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (V' s ω)) (fun s ω ↦ K t s ω i)
  simpa only [preimageSet, Set.indicator, Set.mem_preimage, Function.uncurry_apply_pair,
    Set.mem_Iic, Pi.one_apply] using hK t i

/-- The canonical predictable image has the law of the original unit-interval process. -/
private lemma identDistrib_predictableImageOnUnitInterval_model
    {𝓕 : Filtration I m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    [IsProbabilityMeasure P] {X : I → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsFiltrationExchangeableProcess 𝓕 X P) (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    {V : I → Ω → I} (hV : IsStronglyPredictable 𝓕 V)
    (hVmap : ∀ᵐ ω ∂P, (volume : Measure I).map (fun s ↦ V s ω) = volume)
    (K : I → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hK : ∀ t, IsSetIntegral 𝓕.extendUnitInterval P (fun s ↦ X (unitInterval.capOne s))
      (preimageSet (fun s ω ↦ V (unitInterval.capOne s) ω) (Set.Iic t)) (K t))
    (hKm : ∀ t, Measurable (K t 1)) :
    IdentDistrib (fun ω t ↦ K t 1 ω) (fun ω t ↦ X t ω) P P := by
  let G : Filtration ℝ≥0 m := 𝓕.extendUnitInterval
  let X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun s ↦ X (unitInterval.capOne s)
  let V' : ℝ≥0 → Ω → I := fun s ω ↦ V (unitInterval.capOne s) ω
  have hG := isRightContinuous_and_isCompleteFor_extendUnitInterval (P := P) h𝓕
  have : G.IsRightContinuous := hG.1
  have hComplete : G.IsCompleteFor P := hG.2
  have hV' : IsStronglyPredictable G V' := isStronglyPredictable_comp_capOne 𝓕 hV
  have hsemi : IsVectorSemimartingale G P fun s ω i ↦ X' s ω i :=
    isVectorSemimartingale_extend_of_isFiltrationExchangeableProcess h𝓕 hX hXc
  have hXc' : ∀ᵐ ω ∂P, IsCadlag fun s ↦ X' s ω :=
    hXc.mono fun ω hω ↦ isCadlag_comp_capOne hω
  have hXup : IsFiltrationExchangeableUpTo G X' 1 P :=
    isFiltrationExchangeableUpTo_extendUnitInterval hX
  have hB (t : I) : MeasurableSet[G.predictable] (preimageSet V' (Set.Iic t)) :=
    measurableSet_preimageSet hV' measurableSet_Iic
  let Kstop : I → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ↦
    stoppedProcess (K t) (fun _ : Ω ↦ ((1 : ℝ≥0) : WithTop ℝ≥0))
  have hKstop (t : I) : IsSetIntegral G P X' (unitPreimageSet V' (Set.Iic t)) (Kstop t) := by
    exact IsSetIntegral.restrictIoc hComplete (hB t) (hK t)
  have hKstop_one (t : I) (ω : Ω) : Kstop t 1 ω = K t 1 ω := by
    simp [Kstop, stoppedProcess]
  have hD0 : ∀ᵐ ω ∂P, setDuration 1 (unitPreimageSet V' (Set.Iic 0)) ω = 0 := by
    filter_upwards [ae_setDuration_preimage_capOne hV hVmap (Set.Iic 0) measurableSet_Iic] with ω hω
    simpa using hω
  have hzero : ∀ᵐ ω ∂P, K 0 1 ω = 0 := by
    have hz := ae_terminal_eq_zero_of_setDuration_eq_zero hComplete hXup hXc' hsemi
      (measurableSet_unitPreimageSet hV' measurableSet_Iic) (hKstop 0) hD0
    filter_upwards [hz] with ω hω
    rw [← hKstop_one 0 ω]
    exact hω
  have hXm (t : I) : Measurable (X t) := (hX.adapted t).mono (𝓕.le t) le_rfl
  apply IdentDistrib.symm
  apply Kallenberg.Internal.Exchangeability.identDistrib_of_forall_integral_exp_sum_inner_sub_eq
    hXm hKm hX.zero hzero
  intro N t ht ht0 ht1 u
  let b : Fin N → ℝ≥0 := fun k ↦ unitInterval.toNNReal (t k.succ) - unitInterval.toNNReal (t k.castSucc)
  let A : ℕ → Fin N → Set (ℝ≥0 × Ω) := fun _ k ↦
    unitPreimageSet V' (Set.Ioc (t k.castSucc) (t k.succ))
  let L : ℕ → Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun _ k s ω ↦
    Kstop (t k.succ) s ω - Kstop (t k.castSucc) s ω
  have hA (n : ℕ) (k : Fin N) : MeasurableSet[G.predictable] (A n k) :=
    measurableSet_unitPreimageSet hV' measurableSet_Ioc
  have hAdisj (n : ℕ) : Pairwise fun j k ↦ Disjoint (A n j) (A n k) := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with hjk' | hkj'
    · apply disjoint_unitPreimageSet
      apply Set.Ioc_disjoint_Ioc_of_le
      exact ht (by change j.val + 1 ≤ k.val; omega)
    · apply Disjoint.symm
      apply disjoint_unitPreimageSet
      apply Set.Ioc_disjoint_Ioc_of_le
      exact ht (by change k.val + 1 ≤ j.val; omega)
  have hAIoc (n : ℕ) (k : Fin N) : A n k ⊆ Set.Ioc 0 1 ×ˢ Set.univ := Set.inter_subset_right
  have hsubset (k : Fin N) : unitPreimageSet V' (Set.Iic (t k.castSucc)) ⊆
      unitPreimageSet V' (Set.Iic (t k.succ)) :=
    unitPreimageSet_mono (Set.Iic_subset_Iic.2 (ht k.castSucc_le_succ))
  have hL (n : ℕ) (k : Fin N) : IsSetIntegral G P X' (A n k) (L n k) := by
    have hd := IsSetIntegral.diff hComplete
      (measurableSet_unitPreimageSet hV' measurableSet_Iic)
      (measurableSet_unitPreimageSet hV' measurableSet_Iic)
      (hKstop (t k.succ)) (hKstop (t k.castSucc)) (hsubset k)
    rw [unitPreimageSet_Iic_sdiff] at hd
    exact hd
  have hduration (k : Fin N) : TendstoInMeasure P (fun n ↦ setDuration 1 (A n k)) atTop
      (fun _ ↦ (b k : ℝ≥0∞)) := by
    have hD : ∀ n, setDuration 1 (A n k) =ᵐ[P] fun _ ↦ (b k : ℝ≥0∞) := by
      intro n
      filter_upwards [ae_setDuration_preimage_capOne hV hVmap
        (Set.Ioc (t k.castSucc) (t k.succ)) measurableSet_Ioc] with ω hω
      change setDuration 1 (unitPreimageSet V' (Set.Ioc (t k.castSucc) (t k.succ))) ω = (b k : ℝ≥0∞)
      rw [hω, unitInterval.volume_Ioc]
      have hc : ((b k : ℝ≥0) : ℝ) = (t k.succ : ℝ) - (t k.castSucc : ℝ) :=
        NNReal.coe_sub (unitInterval.monotone_toNNReal (ht k.castSucc_le_succ))
      rw [← hc]
      exact ENNReal.ofReal_coe_nnreal
    have hconst : TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) ↦ (b k : ℝ≥0∞)) atTop fun _ ↦ (b k : ℝ≥0∞) :=
      fun ε hε ↦ by simp [hε.ne']
    exact hconst.congr_left
      (fun n ↦ (hD n).symm)
  have hlaws (f : BoundedContinuousFunction (Fin N → EuclideanSpace ℝ (Fin d)) ℝ) :=
    tendsto_integral_setIntegral_of_tendstoInMeasure_setDuration hComplete hXc' hsemi
      (fun _ ↦ hXup) (T := fun _ ↦ 1) (fun n ↦ by
        change (∑ k, b k) ≤ 1
        rw [show (∑ k, b k) = unitInterval.toNNReal (t (Fin.last N)) from sum_toNNReal_sub t ht ht0,
          ht1]
        exact le_rfl) hA hAdisj hAIoc hL hduration f
  have hprefix (k : Fin N) : prefixSum b k = unitInterval.toNNReal (t k.castSucc) :=
    prefixSum_toNNReal_sub t ht ht0 k
  have hprefix_add (k : Fin N) : prefixSum b k + b k = unitInterval.toNNReal (t k.succ) := by
    rw [hprefix]
    exact add_tsub_cancel_of_le (unitInterval.monotone_toNNReal (ht k.castSucc_le_succ))
  have hLeval (k : Fin N) (ω : Ω) : L 0 k 1 ω = K (t k.succ) 1 ω - K (t k.castSucc) 1 ω := by
    simp [L, hKstop_one]
  have hGeval (k : Fin N) (ω : Ω) :
      X' (prefixSum b k + b k) ω - X' (prefixSum b k) ω = X (t k.succ) ω - X (t k.castSucc) ω := by
    rw [hprefix_add, hprefix]
    exact congrArg₂ (fun a c ↦ a - c)
      (congrArg (fun s ↦ X s ω) (capOne_toNNReal_and_toNNReal_capOne.1 (t k.succ)))
      (congrArg (fun s ↦ X s ω) (capOne_toNNReal_and_toNNReal_capOne.1 (t k.castSucc)))
  have hFm : Measurable (fun ω k ↦ L 0 k 1 ω) := by
    rw [measurable_pi_iff]
    intro k
    simp_rw [hLeval]
    exact (hKm _).sub (hKm _)
  have hGm : Measurable (fun ω k ↦ X' (prefixSum b k + b k) ω - X' (prefixSum b k) ω) := by
    rw [measurable_pi_iff]
    intro k
    exact (hXup.measurable _).sub (hXup.measurable _)
  have hid : IdentDistrib (fun ω k ↦ L 0 k 1 ω)
      (fun ω k ↦ X' (prefixSum b k + b k) ω - X' (prefixSum b k) ω) P P := by
    apply identDistrib_of_forall_boundedContinuous_integral_eq hFm.aemeasurable hGm.aemeasurable
    intro f
    exact (tendsto_nhds_unique (hlaws f) tendsto_const_nhds).symm
  have hFfun : (fun ω k ↦ L 0 k 1 ω) = (fun ω k ↦ K (t k.succ) 1 ω - K (t k.castSucc) 1 ω) := by
    funext ω k
    exact hLeval k ω
  have hGfun : (fun ω k ↦ X' (prefixSum b k + b k) ω - X' (prefixSum b k) ω) =
      (fun ω k ↦ X (t k.succ) ω - X (t k.castSucc) ω) := by
    funext ω k
    exact hGeval k ω
  rw [hFfun, hGfun] at hid
  let Φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℂ := fun v ↦
    Complex.exp (Complex.I * ((∑ k, inner ℝ (u k) (v k) : ℝ) : ℂ))
  have hΦ : Measurable Φ := by fun_prop
  have hi := (hid.comp hΦ).integral_eq
  simpa only [Function.comp_def, Φ] using hi.symm

/-- [kallenberg2021], Theorem 27.16, for `I = [0, 1]`: let `X` be an `𝓕`-exchangeable process in
`ℝᵈ` on `[0, 1]` with regular paths, and `V` a predictable map from `[0, 1] × Ω` to `[0, 1]` which
almost surely preserves Lebesgue measure `λ`: `λ ∘ V⁻¹ = λ`. Then the process
`(X ∘ V⁻¹)_t = ∫_0^1 1 {V_s ≤ t} dX_s` exists, and every version of it has the law of `X`, as a
process. -/
theorem exists_isPredictableImageOnUnitInterval_and_identDistrib
    {𝓕 : Filtration I m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    [IsProbabilityMeasure P] {X : I → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsFiltrationExchangeableProcess 𝓕 X P) (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    {V : I → Ω → I} (hV : IsStronglyPredictable 𝓕 V)
    (hVmap : ∀ᵐ ω ∂P, (volume : Measure I).map (fun s ↦ V s ω) = volume) :
    (∃ Y : I → Ω → EuclideanSpace ℝ (Fin d), IsPredictableImageOnUnitInterval 𝓕 P X V Y) ∧
      ∀ Y : I → Ω → EuclideanSpace ℝ (Fin d), IsPredictableImageOnUnitInterval 𝓕 P X V Y →
        IdentDistrib (fun ω t ↦ Y t ω) (fun ω t ↦ X t ω) P P := by
  obtain ⟨K, hK, hImage, hKm⟩ := exists_predictableImageOnUnitInterval_model h𝓕 hX hXc hV
  refine ⟨⟨fun t ω ↦ K t 1 ω, hImage⟩, ?_⟩
  intro Y hY
  have hKX : IdentDistrib (fun ω t ↦ K t 1 ω) (fun ω t ↦ X t ω) P P :=
    identDistrib_predictableImageOnUnitInterval_model h𝓕 hX hXc hV hVmap K hK hKm
  have hG := isRightContinuous_and_isCompleteFor_extendUnitInterval (P := P) h𝓕
  have : 𝓕.extendUnitInterval.IsRightContinuous := hG.1
  have : P.IsComplete := hG.2.isComplete
  have hVersion : IsVersion P Y (fun t ω ↦ K t 1 ω) :=
    isVersion_of_isPredictableImage hG.2 hY hImage
  have hYm : AEMeasurable (fun ω t ↦ Y t ω) P :=
    (measurable_pi_iff.2 fun t ↦ (hKm t).congr_ae (hVersion t).symm).aemeasurable
  apply (identDistrib_iff_forall_finset_identDistrib hYm hKX.aemeasurable_snd).2
  intro S
  have hfin := (identDistrib_iff_forall_finset_identDistrib
    hKX.aemeasurable_fst hKX.aemeasurable_snd).1 hKX S
  refine ⟨(Finset.measurable_restrict _).comp_aemeasurable hYm, hfin.aemeasurable_snd, ?_⟩
  calc
    P.map (fun ω ↦ S.restrict (Y · ω)) = P.map (fun ω ↦ S.restrict (fun t ↦ K t 1 ω)) :=
      map_restrict_eq_of_forall_ae_eq hVersion S
    _ = P.map (fun ω ↦ S.restrict (X · ω)) := hfin.map_eq

end Kallenberg.Internal.StochasticIntegrators
