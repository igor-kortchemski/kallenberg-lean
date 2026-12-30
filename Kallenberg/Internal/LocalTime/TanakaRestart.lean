/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.ErgodicTheory.ConservativeFeller
public import Kallenberg.StochasticCalculus.Approximation
public import Kallenberg.StochasticCalculus.IntegrationByParts
public import Kallenberg.Internal.StochasticCalculus.Partitions
public import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
public import Kallenberg.LocalTime.LevelRegularity
public import Kallenberg.LocalTime.SpatialApproximation
public import Kallenberg.LocalTime.TanakaFormula
public import Kallenberg.Internal.LocalTime.ProcessCompositionIntegrands
public import Kallenberg.Internal.LocalTime.PathMeasureCalculus
public import Kallenberg.Internal.LocalTime.RegularAdditiveVersions
public import Kallenberg.Internal.LocalTime.LeftSignOccupationMeasure
public import Kallenberg.Internal.LocalTime.TanakaLocalTimeProperties
public import Kallenberg.Internal.LocalTime.RegenerativeVisitSets
import all Kallenberg.Internal.LocalTime.RegenerativeVisitSets
import Kallenberg.Internal.LocalTime.VisitRestart

/-! # Auxiliary results: Joint restart law for Tanaka time

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.TanakaClocks`.

The local time `L` of Tanaka's formula is a Borel functional `Φ` of the path of `X`, and the
increments of `L` after an optional time `τ` with `X_τ = a` are the same functional of the shifted
path. So the joint law of the shifted path and of the increments follows from the regeneration of
`X` alone. The functional is built in two steps: the quadratic variation as a limit of dyadic sums,
then the local time as a limit of occupation measures. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime.TanakaRestart

/-! ### The law of the shifted path -/

section PathLaw

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {a : ℝ} {R : Measure (ℝ≥0 → ℝ)}
  {X : Ω → CadlagPath ℝ}

/-- The path shifted by a measurable random time is measurable. -/
private lemma measurable_shift (hX : Measurable X) {σ : Ω → ℝ≥0} (hσ : Measurable σ) : Measurable fun ω ↦ (X ω).shift (σ ω) :=
  (measurable_eval_and_shift_cadlagPath (S := ℝ)).2.1.comp (hσ.prodMk hX)

end PathLaw

/-! ### The quadratic variation as a functional of the path -/

section Variation

/-- The sum of the squares of the increments of a path along the dyadic partition of `[0, t]` of
depth `k`. -/
private noncomputable def dyadicSum (t : ℝ≥0) (k : ℕ) (x : CadlagPath ℝ) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ k), (x.1 (Internal.StochasticCalculus.dyadicPartition t k (j + 1)) - x.1 (Internal.StochasticCalculus.dyadicPartition t k j)) *
    (x.1 (Internal.StochasticCalculus.dyadicPartition t k (j + 1)) - x.1 (Internal.StochasticCalculus.dyadicPartition t k j))

private lemma measurable_eval (t : ℝ≥0) : Measurable fun x : CadlagPath ℝ ↦ x.1 t :=
  (measurable_pi_apply t).comp measurable_subtype_coe

private lemma measurable_dyadicSum (t : ℝ≥0) (k : ℕ) : Measurable (dyadicSum t k) :=
  Finset.measurable_sum _ fun _ _ ↦ ((measurable_eval _).sub (measurable_eval _)).mul ((measurable_eval _).sub (measurable_eval _))

/-- The clock that runs through `[0, σ]` during the time interval `[0, 1]`, if `σ ≤ N`, and then
advances at speed `t`. -/
private noncomputable def restartClock {Ω : Type*} (N t : ℝ≥0) (σ : Ω → ℝ≥0) (u : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  min (σ ω) (N * u) + (u - 1) * t

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

private lemma continuous_restartClock (N t : ℝ≥0) (σ : Ω → ℝ≥0) (ω : Ω) : Continuous fun u ↦ restartClock N t σ u ω := by
  unfold restartClock
  fun_prop

private lemma isFiniteTimeChange_restartClock (N t : ℝ≥0) {σ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 fun ω ↦ (σ ω : WithTop ℝ≥0)) :
    IsFiniteTimeChange 𝓕 (restartClock N t σ) where
  isStoppingTime u := by
    have h1 : IsStoppingTime 𝓕 fun ω ↦ ((min (σ ω) (N * u) : ℝ≥0) : WithTop ℝ≥0) := by
      simpa only [WithTop.coe_min] using hσ.min_const (N * u)
    rcases eq_or_ne ((u - 1) * t) 0 with h | h
    · simpa only [restartClock, h, add_zero] using h1
    · have h2 : IsWeaklyOptional 𝓕 fun ω ↦ ((min (σ ω) (N * u) : ℝ≥0) : WithTop ℝ≥0) := fun r _ ↦ h1.measurableSet_lt r
      simpa only [restartClock, WithTop.coe_add] using h2.isStoppingTime_add (pos_iff_ne_zero.2 h)
  mono ω u v huv := by
    change min (σ ω) (N * u) + (u - 1) * t ≤ min (σ ω) (N * v) + (v - 1) * t
    gcongr
  isRightContinuous ω := (continuous_restartClock N t σ ω).isRightContinuous

private lemma isTimeChangeContinuous_restartClock {N t : ℝ≥0} {σ : Ω → ℝ≥0} {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω) :
    IsTimeChangeContinuous P (restartClock N t σ) Y := by
  filter_upwards [hY] with ω hω
  refine ⟨hω, fun s u h1 h2 ↦ ?_⟩
  have hs : restartClock N t σ s ω ≤ u := by
    rcases eq_or_ne s 0 with rfl | hs
    · simp [restartClock]
    · have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hs⟩
      exact le_of_tendsto (((continuous_restartClock N t σ ω).tendsto s).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall (s := Set.Iio s) fun r hr ↦ h1 r hr)
  rw [le_antisymm h2 hs]

/-- After an optional time `σ ≤ N`, the dyadic sums of the shifted path tend to the increment of the
quadratic variation, almost surely along a subsequence of any given sequence of depths. -/
private lemma exists_subseq_dyadicSum_shift [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (hc : 𝓕.IsCompleteFor P)
    {X : Ω → CadlagPath ℝ} {Q : ℝ≥0 → Ω → ℝ} (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ (X ω).1 t)
    (hQ : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ (X ω).1 t) (fun t ω ↦ (X ω).1 t) Q)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 fun ω ↦ (σ ω : WithTop ℝ≥0)) {N : ℝ≥0} (hN : ∀ ω, σ ω ≤ N) (t : ℝ≥0)
    {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) :
    ∃ ms : ℕ → ℕ, Tendsto ms atTop atTop ∧
      ∀ᵐ ω ∂P, Tendsto (fun i ↦ dyadicSum t (ns (ms i)) ((X ω).shift (σ ω))) atTop (𝓝 (Q (σ ω + t) ω - Q (σ ω) ω)) := by
  have hτ := isFiniteTimeChange_restartClock N t hσ
  have hrc : hτ.filtration.IsRightContinuous := (isRightContinuous_and_isCompleteFor_timeChange (P := P) hτ).1 inferInstance
  have hcomp := (isRightContinuous_and_isCompleteFor_timeChange (P := P) hτ).2 hc
  have hXτ : IsTimeChangeContinuous P (restartClock N t σ) fun t ω ↦ (X ω).1 t := isTimeChangeContinuous_restartClock hXc
  have hC := isSemimartingaleCovariation_timeChange hc hτ hXτ hXτ hQ
  let p : ℕ → ℕ → ℝ≥0 := fun k j ↦ Internal.StochasticCalculus.dyadicPartition 1 k j
  have hp0 : ∀ k, p k 0 = 0 := fun k ↦ Internal.StochasticCalculus.dyadicPartition_zero 1 k
  have hp1 : ∀ k, p k (2 ^ k) = 1 := fun k ↦ Internal.StochasticCalculus.dyadicPartition_top 1 k
  have hp2 : ∀ k, p k (2 ^ k + 2 ^ k) = 2 := fun k ↦ by
    simp only [p, Internal.StochasticCalculus.dyadicPartition, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, mul_one]
    rw [← two_mul, mul_div_assoc, div_self (by positivity), mul_one]
  have hpm : ∀ k j, p k j ≤ p k (j + 1) := fun k j ↦ Internal.StochasticCalculus.dyadicPartition_mono 1 k j.le_succ
  have hmesh2 : Tendsto (fun k ↦ (Finset.range (2 ^ k + 2 ^ k)).sup fun j ↦ p k (j + 1) - p k j) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (Internal.StochasticCalculus.tendsto_dyadicPartition_width 1)
      (fun k ↦ zero_le) fun k ↦ Finset.sup_le fun j _ ↦ ?_
    exact (Internal.StochasticCalculus.dyadicPartition_sub_succ 1 k j).le
  have hT1 := tendstoInMeasure_sum_increments hcomp hC hp0 hp1 (fun k j _ ↦ hpm k j) (Internal.StochasticCalculus.tendsto_dyadicPartition_mesh 1)
  have hT2 := tendstoInMeasure_sum_increments hcomp hC hp0 hp2 (fun k j _ ↦ hpm k j) hmesh2
  obtain ⟨m1, hm1, h1⟩ := (hT1.comp hns).exists_seq_tendsto_ae'
  obtain ⟨m2, hm2, h2⟩ := ((hT2.comp hns).comp hm1).exists_seq_tendsto_ae'
  refine ⟨m1 ∘ m2, hm1.comp hm2, ?_⟩
  filter_upwards [h1, h2] with ω h1 h2
  have hc1 : restartClock N t σ 1 ω = σ ω := by simp [restartClock, hN ω]
  have hc3 : ∀ v : ℝ≥0, restartClock N t σ (1 + v) ω = σ ω + v * t := fun v ↦ by
    have : σ ω ≤ N * (1 + v) := (hN ω).trans (le_mul_of_one_le_right zero_le le_self_add)
    simp [restartClock, min_eq_left this]
  have hc2 : restartClock N t σ 2 ω = σ ω + t := by
    have := hc3 1
    rwa [one_mul, one_add_one_eq_two] at this
  have h3 := h2.sub (h1.comp hm2)
  rw [hc1, hc2] at h3
  refine h3.congr fun i ↦ ?_
  simp only [Function.comp_apply]
  generalize ns (m1 (m2 i)) = k
  rw [Finset.sum_range_add, add_sub_cancel_left]
  unfold dyadicSum
  have hpt : ∀ j, restartClock N t σ (p k (2 ^ k + j)) ω = Internal.StochasticCalculus.dyadicPartition t k j + σ ω := fun j ↦ by
    have : p k (2 ^ k + j) = 1 + (j : ℝ≥0) / 2 ^ k := by
      simp only [p, Internal.StochasticCalculus.dyadicPartition, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, mul_one, add_div]
      rw [div_self (by positivity)]
    rw [this, hc3, add_comm, Internal.StochasticCalculus.dyadicPartition, div_mul_eq_mul_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_assoc, hpt, hpt]
  rfl

/-- An optional time `τ`, finite on the event `H`, such that the law of the shifted path on `H` is
absolutely continuous for the law of the path. -/
private structure IsRestartTime (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : Ω → CadlagPath ℝ) (τ : Ω → WithTop ℝ≥0) (H : Set Ω) : Prop where
  isStoppingTime : IsStoppingTime 𝓕 τ
  measurableSet : MeasurableSet H
  ne_top : ∀ ω ∈ H, τ ω ≠ ⊤
  absolutelyContinuous : (P.restrict H).map (fun ω ↦ (X ω).shift ((τ ω).untopD 0)) ≪ P.map X

/-- The quadratic variation at a fixed time is a Borel functional of the path, and its increment
after a restart time is the same functional of the shifted path. -/
private lemma exists_variation_functional [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (hc : 𝓕.IsCompleteFor P)
    {X : Ω → CadlagPath ℝ} {Q : ℝ≥0 → Ω → ℝ} (hXm : Measurable X) (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ (X ω).1 t)
    (hQ : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ (X ω).1 t) (fun t ω ↦ (X ω).1 t) Q) (t : ℝ≥0) :
    ∃ g : CadlagPath ℝ → ℝ, Measurable g ∧ (∀ᵐ ω ∂P, g (X ω) = Q t ω) ∧
      ∀ (τ : Ω → WithTop ℝ≥0) (H : Set Ω), IsRestartTime 𝓕 P X τ H →
        ∀ᵐ ω ∂P.restrict H, g ((X ω).shift ((τ ω).untopD 0)) = Q ((τ ω).untopD 0 + t) ω - Q ((τ ω).untopD 0) ω := by
  have hQ0 : ∀ᵐ ω ∂P, Q 0 ω = 0 := by
    obtain ⟨M, A, M', A', -, -, h⟩ := hQ
    exact h.zero
  obtain ⟨ns, hns, h⟩ := exists_subseq_dyadicSum_shift hc hXc hQ (σ := fun _ ↦ 0) (isStoppingTime_const 𝓕 0) (N := 0)
    (fun _ ↦ le_rfl) t tendsto_id
  have hX : ∀ᵐ ω ∂P, Tendsto (fun i ↦ dyadicSum t (ns i) (X ω)) atTop (𝓝 (Q t ω)) := by
    filter_upwards [h, hQ0] with ω h1 h2
    have h3 : (X ω).shift 0 = X ω := Subtype.ext (funext fun s ↦ congrArg (X ω).1 (add_zero s))
    simpa only [h3, zero_add, h2, sub_zero, id_eq] using h1
  let E : Set (CadlagPath ℝ) := {x | ∃ c, Tendsto (fun i ↦ dyadicSum t (ns i) x) atTop (𝓝 c)}
  have hE : MeasurableSet E := measurableSet_exists_tendsto fun i ↦ measurable_dyadicSum t (ns i)
  have hEX : ∀ᵐ x ∂P.map X, x ∈ E := (ae_map_iff hXm.aemeasurable hE).2 (hX.mono fun ω h ↦ ⟨_, h⟩)
  refine ⟨fun x ↦ limsup (fun i ↦ dyadicSum t (ns i) x) atTop, Measurable.limsup fun i ↦ measurable_dyadicSum t (ns i),
    hX.mono fun ω h ↦ h.limsup_eq, fun τ H hτ ↦ ?_⟩
  have hS := measurable_shift hXm (hτ.isStoppingTime.measurable'.untopD 0)
  have hEs : ∀ᵐ ω ∂P.restrict H, (X ω).shift ((τ ω).untopD 0) ∈ E :=
    ae_of_ae_map hS.aemeasurable (hτ.absolutelyContinuous.ae_le hEX)
  let σ : ℕ → Ω → ℝ≥0 := fun n ω ↦ (min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopD 0
  have hσc : ∀ n ω, (σ n ω : WithTop ℝ≥0) = min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) := fun n ω ↦ by
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)))
    simp only [σ, ← hr]
    rfl
  have hσ : ∀ n, IsStoppingTime 𝓕 fun ω ↦ (σ n ω : WithTop ℝ≥0) := fun n ↦ by
    simpa only [hσc] using hτ.isStoppingTime.min_const (n : ℝ≥0)
  have hσn : ∀ n ω, σ n ω ≤ n := fun n ω ↦ WithTop.coe_le_coe.1 ((hσc n ω).trans_le (min_le_right _ _))
  choose ms hms hm using fun n ↦ exists_subseq_dyadicSum_shift hc hXc hQ (hσ n) (hσn n) t hns
  filter_upwards [hEs, ae_restrict_of_ae (ae_all_iff.2 hm), ae_restrict_mem hτ.measurableSet] with ω h1 h2 h3
  obtain ⟨c, hc⟩ := h1
  obtain ⟨n, hn⟩ := exists_nat_ge ((τ ω).untopD 0)
  have hs : σ n ω = (τ ω).untopD 0 := by
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (hτ.ne_top ω h3)
    rw [← hr] at hn ⊢
    have hn' : r ≤ n := hn
    have h4 := hσc n ω
    rw [← hr, min_eq_left (WithTop.coe_le_coe.2 hn')] at h4
    exact WithTop.coe_injective h4
  have h4 := h2 n
  rw [hs] at h4
  rw [hc.limsup_eq]
  exact tendsto_nhds_unique (hc.comp (hms n)) h4

/-- A continuous nondecreasing function is recovered from its values on a dense set. -/
private lemma iInf_dense_eq {D : Set ℝ≥0} (hD : Dense D) {A : ℝ≥0 → ℝ} (hA : Monotone A) (hAc : Continuous A) (t : ℝ≥0) :
    ⨅ r : {r : D // t < r}, A r = A t := by
  have : Nonempty {r : D // t < r} := by
    obtain ⟨r, hr, h⟩ := hD.exists_gt t
    exact ⟨⟨⟨r, hr⟩, h⟩⟩
  have hbdd : BddBelow (Set.range fun r : {r : D // t < r} ↦ A r) := ⟨A t, by
    rintro _ ⟨r, rfl⟩
    exact hA r.2.le⟩
  refine le_antisymm (le_of_forall_gt fun c hc ↦ ?_) (le_ciInf fun r ↦ hA r.2.le)
  have h1 : ∀ᶠ u in 𝓝[>] t, A u < c := ((hAc.tendsto t).mono_left nhdsWithin_le_nhds).eventually_lt_const hc
  obtain ⟨b, hb, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  obtain ⟨r, hr, h3, h4⟩ := hD.exists_between (Set.mem_Ioi.1 hb)
  exact (ciInf_le hbdd ⟨⟨r, hr⟩, h3⟩).trans_lt (h2 ⟨h3, h4⟩)

/-- The quadratic variation, at all times together, is a Borel functional of the path that is
nondecreasing for every path, and its increments after a restart time are the same functional of the
shifted path. -/
private lemma exists_variation_process [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (hc : 𝓕.IsCompleteFor P)
    {X : Ω → CadlagPath ℝ} {Q : ℝ≥0 → Ω → ℝ} (hXm : Measurable X) (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ (X ω).1 t)
    (hQ : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ (X ω).1 t) (fun t ω ↦ (X ω).1 t) Q) :
    ∃ q : ℝ≥0 → CadlagPath ℝ → ℝ, (∀ x, Monotone fun t ↦ q t x) ∧ (∀ t, Measurable (q t)) ∧ (∀ᵐ ω ∂P, ∀ t, q t (X ω) = Q t ω) ∧
      ∀ (τ : Ω → WithTop ℝ≥0) (H : Set Ω), IsRestartTime 𝓕 P X τ H → ∀ᵐ ω ∂P.restrict H, ∀ t,
        q t ((X ω).shift ((τ ω).untopD 0)) = Q ((τ ω).untopD 0 + t) ω - Q ((τ ω).untopD 0) ω := by
  have hQ0 : ∀ᵐ ω ∂P, Q 0 ω = 0 := by
    obtain ⟨M, A, M', A', -, -, h⟩ := hQ
    exact h.zero
  have hQc := ae_monotone_continuous_of_isSemimartingaleCovariation_self hc hQ
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hDc' : Countable D := hDc.to_subtype
  choose g hgm hgX hgs using fun t ↦ exists_variation_functional hc hXm hXc hQ t
  let G : Set (CadlagPath ℝ) := ⋂ (r : D) (r' : D) (_ : r ≤ r'), {x | 0 ≤ g r x} ∩ {x | g r x ≤ g r' x}
  have hG : MeasurableSet G := MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun r' ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_le measurable_const (hgm r)).inter (measurableSet_le (hgm r) (hgm r'))
  have hGm : ∀ x, x ∈ G ↔ ∀ r r' : D, r ≤ r' → 0 ≤ g r x ∧ g r x ≤ g r' x := fun x ↦ by
    simp only [G, Set.mem_iInter]
    rfl
  have hne : ∀ t : ℝ≥0, Nonempty {r : D // t < r} := fun t ↦ by
    obtain ⟨r, hr, h⟩ := hD.exists_gt t
    exact ⟨⟨⟨r, hr⟩, h⟩⟩
  let q : ℝ≥0 → CadlagPath ℝ → ℝ := fun t ↦ G.indicator fun x ↦ ⨅ r : {r : D // t < r}, g r x
  have key : ∀ (x : CadlagPath ℝ) (A : ℝ≥0 → ℝ), Monotone A → Continuous A → A 0 = 0 → (∀ r : D, g r x = A r) → ∀ t, q t x = A t := by
    intro x A hA hAc hA0 h t
    have hx : x ∈ G := (hGm x).2 fun r r' hr ↦ by
      rw [h, h]
      exact ⟨hA0.symm.le.trans (hA zero_le), hA hr⟩
    simp only [q, Set.indicator_of_mem hx, h]
    exact iInf_dense_eq hD hA hAc t
  refine ⟨q, fun x u v huv ↦ ?_, fun t ↦ (Measurable.iInf fun r ↦ hgm _).indicator hG, ?_, fun τ H hτ ↦ ?_⟩
  · by_cases hx : x ∈ G
    · simp only [q, Set.indicator_of_mem hx]
      have := hne v
      refine le_ciInf fun r ↦ ciInf_le (f := fun r : {r : D // u < r} ↦ g r x) ⟨0, ?_⟩ ⟨r.1, huv.trans_lt r.2⟩
      rintro _ ⟨r, rfl⟩
      exact ((hGm x).1 hx r.1 r.1 le_rfl).1
    · simp [q, Set.indicator_of_notMem hx]
  · filter_upwards [hQ0, hQc, ae_all_iff.2 fun r : D ↦ hgX r] with ω h1 h2 h3
    exact key _ (fun t ↦ Q t ω) h2.1 h2.2 h1 h3
  · filter_upwards [ae_restrict_of_ae hQc, ae_all_iff.2 fun r : D ↦ hgs r τ H hτ] with ω h2 h3
    refine key _ (fun t ↦ Q ((τ ω).untopD 0 + t) ω - Q ((τ ω).untopD 0) ω) (fun u v huv ↦ ?_) ?_ (by simp) h3
    · exact sub_le_sub_right (h2.1 (add_le_add_right huv _)) _
    · exact (h2.2.comp (continuous_const.add continuous_id)).sub continuous_const

end Variation

/-! ### The local time as a functional of the path -/

section LocalTime

/-- The time spent by the path `x` in `[a, a + h)` up to the time `t`, for the clock `y`. -/
private noncomputable def occupation (a h : ℝ) (t : ℝ≥0) (x y : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Set.Ioc 0 t, (Set.Ico a (a + h)).indicator 1 (x u) ∂pathMeasure y

/-- The time spent by the shifted path, for the shifted clock, is an increment of the time spent by
the path. -/
private lemma occupation_add {a h : ℝ} (s t : ℝ≥0) {x y : ℝ≥0 → ℝ} (hx : Measurable x) (hy : Monotone y) (hyc : Continuous y) :
    occupation a h (s + t) x y = occupation a h s x y + occupation a h t (fun u ↦ x (u + s)) fun u ↦ y (s + u) - y s := by
  have hg : Measurable fun u ↦ (Set.Ico a (a + h)).indicator (1 : ℝ → ℝ≥0∞) (x u) :=
    (measurable_one.indicator measurableSet_Ico).comp hx
  have h1 := lintegral_pathMeasure_shift_Ioc hy hyc s t hg
  have h2 : occupation a h t (fun u ↦ x (u + s)) (fun u ↦ y (s + u) - y s) =
      ∫⁻ u in Set.Ioc s (s + t), (Set.Ico a (a + h)).indicator 1 (x u) ∂pathMeasure y := by
    rw [← h1]
    simp only [occupation, add_comm _ s]
  rw [h2, occupation, occupation, ← Set.Ioc_union_Ioc_eq_Ioc (zero_le : 0 ≤ s) (le_self_add : s ≤ s + t),
    lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl)]

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The local time of Tanaka's formula, at all times together, is a Borel functional of the path,
and its increments after a restart time are the same functional of the shifted path. -/
private lemma exists_localTime_functional [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (hc : 𝓕.IsCompleteFor P) {a : ℝ}
    {X : Ω → CadlagPath ℝ} {L : ℝ≥0 → Ω → ℝ} (hXm : Measurable X) (hL : IsSemimartingaleLocalTime 𝓕 P (fun t ω ↦ (X ω).1 t) a L) :
    ∃ Φ : CadlagPath ℝ → ℝ≥0 → ℝ, Measurable Φ ∧ (∀ᵐ ω ∂P, ∀ t, Φ (X ω) t = L t ω) ∧
      ∀ (τ : Ω → WithTop ℝ≥0) (H : Set Ω), IsRestartTime 𝓕 P X τ H → ∀ᵐ ω ∂P.restrict H, ∀ t,
        Φ ((X ω).shift ((τ ω).untopD 0)) t = L ((τ ω).untopD 0 + t) ω - L ((τ ω).untopD 0) ω := by
  have hS := isContinuousSemimartingale_of_isSemimartingaleLocalTime hc hL
  have hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ (X ω).1 t := StochasticCalculus.IsContinuousSemimartingale.continuous hS
  obtain ⟨Q, hQ⟩ := (Kallenberg.exists_isSemimartingaleCovariation_and_unique hc hS hS).1
  have hQc := ae_monotone_continuous_of_isSemimartingaleCovariation_self hc hQ
  obtain ⟨Λ, hΛ⟩ := Kallenberg.exists_isSemimartingaleLocalTimeField hc hS
  have hΛL := (Kallenberg.exists_isSemimartingaleLocalTime_and_unique hc hS a).2.1 _ _ (hΛ.isSemimartingaleLocalTime a) hL
  obtain ⟨q, hqm, hqb, hqX, hqs⟩ := exists_variation_process hc hXm hXc hQ
  let w : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hw : Tendsto w atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun k ↦ Set.mem_Ioi.2 (by positivity)⟩
  have hev : Measurable fun p : ℝ≥0 × CadlagPath ℝ ↦ p.2.1 p.1 := (measurable_eval_and_shift_cadlagPath (S := ℝ)).1
  have hpath : ∀ x : CadlagPath ℝ, Measurable x.1 := fun x ↦ hev.comp measurable_prodMk_right
  have hlim : ∀ᵐ ω ∂P, ∀ t, (∀ k, occupation a (w k) t (X ω).1 (fun u ↦ Q u ω) ≠ ⊤) ∧
      Tendsto (fun k ↦ (w k)⁻¹ * (occupation a (w k) t (X ω).1 fun u ↦ Q u ω).toReal) atTop (𝓝 (L t ω)) := by
    filter_upwards [ae_tendstoUniformlyOn_clockOccupationMeasure_Ico_nhdsGT hc hΛ hQ, hΛL] with ω h1 h2 t
    have h3 : ∀ k, occupation a (w k) t (X ω).1 (fun u ↦ Q u ω) =
        clockOccupationMeasure (fun t ω ↦ (X ω).1 t) Q t ω (Set.Ico a (a + w k)) := fun k ↦
      ((clockOccupationMeasure_apply_and_lintegral (X := fun t ω ↦ (X ω).1 t) (Q := Q) (hpath (X ω)) t).1 _ measurableSet_Ico).symm
    have hfin := isFiniteMeasure_clockOccupationMeasure (fun t ω ↦ (X ω).1 t) Q t ω
    refine ⟨fun k ↦ by
      rw [h3]
      exact measure_ne_top _ _, ?_⟩
    have h5 := ((h1 a t).tendsto_at (Set.mem_Iic.2 le_rfl)).comp hw
    rw [← h2 t]
    refine h5.congr fun k ↦ ?_
    simp only [Function.comp_apply, h3]
    rfl
  let Φ : CadlagPath ℝ → ℝ≥0 → ℝ := fun x t ↦ limsup (fun k ↦ (w k)⁻¹ * (occupation a (w k) t x.1 fun u ↦ q u x).toReal) atTop
  refine ⟨Φ, measurable_pi_iff.2 fun t ↦ Measurable.limsup fun k ↦ (Measurable.ennreal_toReal ?_).const_mul _, ?_, fun τ H hτ ↦ ?_⟩
  · have hg : Measurable fun p : ℝ≥0 × CadlagPath ℝ ↦
        (Set.Ioc 0 t).indicator (fun u ↦ (Set.Ico a (a + w k)).indicator (1 : ℝ → ℝ≥0∞) (p.2.1 u)) p.1 :=
      ((measurable_one.indicator measurableSet_Ico).comp hev).indicator (measurable_fst (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := t)))
    have h1 := measurable_lintegral_pathMeasure (Y := q) hqm hqb hg
    simp only [lintegral_indicator measurableSet_Ioc] at h1
    exact h1
  · filter_upwards [hlim, hqX] with ω h1 h2 t
    simp only [Φ, h2]
    exact (h1 t).2.limsup_eq
  · filter_upwards [ae_restrict_of_ae hlim, ae_restrict_of_ae hQc, hqs τ H hτ] with ω h1 h2 h3 t
    simp only [Φ, h3]
    refine Tendsto.limsup_eq (((h1 _).2.sub (h1 _).2).congr fun k ↦ ?_)
    have h4 := occupation_add (a := a) (h := w k) ((τ ω).untopD 0) t (hpath (X ω)) h2.1 h2.2
    have h5 := (h1 ((τ ω).untopD 0 + t)).1 k
    rw [h4] at h5
    rw [h4, ENNReal.toReal_add (ENNReal.add_ne_top.1 h5).1 (ENNReal.add_ne_top.1 h5).2, mul_add, add_sub_cancel_left]
    rfl

end LocalTime

/-- [kallenberg2021], Proposition 29.14, the step on regeneration: let `X` be a continuous
semi-martingale that starts at `a` and is regenerative at `a`, with local time `L` at `a` given by
Tanaka's formula. On an event `H` of the past of an optional time `τ` such that `τ < ∞` and
`X_τ = a` on `H`, the joint law of the shifted path `θ_τ X` and of the increments `L_{τ + t} - L_τ`,
`t ≥ 0`, is `P H` times the joint law of `X` and `L`. That `X` is a continuous semi-martingale is
contained in the existence of `L`. -/
theorem restart {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (hc : 𝓕.IsCompleteFor P) {a : ℝ} {R : Measure (ℝ≥0 → ℝ)}
    {X : Ω → CadlagPath ℝ} {L : ℝ≥0 → Ω → ℝ}
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a)
    (hL : IsSemimartingaleLocalTime 𝓕 P (fun t ω ↦ (X ω).1 t) a L)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {H : Set Ω} (hH : MeasurableSet[hτ.ambientSpace] H)
    (hf : ∀ ω ∈ H, τ ω ≠ ⊤)
    (hv : ∀ᵐ ω ∂P.restrict H, (X ω).1 ((τ ω).untopD 0) = a) :
    (P.restrict H).map (fun ω ↦ let s := (τ ω).untopD 0; ((X ω).shift s, fun t : ℝ≥0 ↦ L (s + t) ω - L s ω)) =
      P H • P.map (fun ω ↦ (X ω, fun t : ℝ≥0 ↦ L t ω)) := by
  have hXm := measurable_path hX.adapted
  have hv' : ∀ᵐ ω ∂P, ω ∈ H → τ ω ≠ ⊤ ∧ (X ω).1 ((τ ω).untopD 0) = a := by
    filter_upwards [(ae_restrict_iff' hH.1).1 hv] with ω hω hωH
    exact ⟨hf ω hωH, hω hωH⟩
  have hlaw := map_shift_restrict hc hX h0 hτ hH hv'
  have hS := measurable_shift hXm (hτ.measurable'.untopD 0)
  obtain ⟨Φ, hΦ, h1, h2⟩ := exists_localTime_functional hc hXm hL
  have h3 := h2 τ H ⟨hτ, hH.1, hf, hlaw ▸ Measure.smul_absolutelyContinuous⟩
  have hG : Measurable fun x ↦ (x, Φ x) := measurable_id.prodMk hΦ
  have e1 : (P.restrict H).map (fun ω ↦ let s := (τ ω).untopD 0; ((X ω).shift s, fun t : ℝ≥0 ↦ L (s + t) ω - L s ω)) =
      (P.restrict H).map ((fun x ↦ (x, Φ x)) ∘ fun ω ↦ (X ω).shift ((τ ω).untopD 0)) :=
    Measure.map_congr (h3.mono fun ω h ↦ Prod.ext rfl (funext fun t ↦ (h t).symm))
  have e2 : P.map (fun ω ↦ (X ω, fun t : ℝ≥0 ↦ L t ω)) = P.map ((fun x ↦ (x, Φ x)) ∘ X) :=
    Measure.map_congr (h1.mono fun ω h ↦ Prod.ext rfl (funext fun t ↦ (h t).symm))
  rw [e1, e2, ← Measure.map_map hG hS, ← Measure.map_map hG hXm, hlaw, Measure.map_smul _ hG.aemeasurable]

end Kallenberg.Internal.LocalTime.TanakaRestart
