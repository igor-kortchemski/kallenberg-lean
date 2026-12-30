/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Internal.LocalTime.RegularAdditiveVersions
public import Kallenberg.Internal.LocalTime.AdditivityAfterLifetime
public import Kallenberg.Internal.Martingale.HittingTimes
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Feller.StrongMarkov
public import Kallenberg.Internal.Feller.MeanEscapeTime
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus

/-! # Auxiliary results: The inverse of a local time at a point

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.AdditiveLocalTimes`.

* `inverseTime hL n` is an optional time, equal to `inf {t ; L_t > n}` on every path where `L` is
  regular.
* `IsLocalTimePath L a ω` collects the properties of a path of a local time `L` at `a` which hold
  almost surely under every law. They are kept by all the shifts, so that they hold also after an
  optional time. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.LocalTime

/-! ### The inverse of an adapted process at the integer levels -/

section InverseTime

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {L : ℝ≥0 → Ω → ℝ}

/-- Two elements of `[0, ∞]` are equal if they are below the same finite times. -/
private lemma eq_of_forall_lt_coe_iff {x y : WithTop ℝ≥0} (h : ∀ r : ℝ≥0, x < r ↔ y < r) : x = y := by
  have key {x y : WithTop ℝ≥0} (h : ∀ r : ℝ≥0, y < r → x < r) : x ≤ y := by
    by_contra hxy
    rw [not_le] at hxy
    cases y with
    | top => exact absurd hxy not_top_lt
    | coe b =>
      cases x with
      | top => exact absurd (h (b + 1) (WithTop.coe_lt_coe.2 (lt_add_of_pos_right b one_pos))) not_top_lt
      | coe c => exact lt_irrefl _ (h c hxy)
  exact le_antisymm (key fun r ↦ (h r).2) (key fun r ↦ (h r).1)

/-- [kallenberg2021], Theorem 29.24: the inverse `inf {t ; L_t > n}` of an adapted process `L` at
the level `n`, equal to `⊤` if there is no such time. It is built from an adapted version of `L`
with nondecreasing paths, so that it is always an optional time for a right-continuous filtration;
the formula holds on the paths where `L` is regular, see `inverseTime_eq_sInf`. -/
noncomputable def inverseTime (hL : Adapted 𝓕 L) (n : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  Kallenberg.Internal.Feller.pathInverse (fun t ↦ (exists_adapted_monotone_version hL (n + 1)).choose t ω) n

/-- The inverse at the level `n` is an optional time. -/
theorem isStoppingTime_inverseTime [𝓕.IsRightContinuous] (hL : Adapted 𝓕 L) (n : ℕ) : IsStoppingTime 𝓕 (inverseTime hL n) :=
  Kallenberg.Internal.Feller.isStoppingTime_pathInverse (exists_adapted_monotone_version hL (n + 1)).choose_spec.1
    (exists_adapted_monotone_version hL (n + 1)).choose_spec.2.1 n

variable {ω : Ω}

/-- On a path where `L` is zero at time `0`, nondecreasing and continuous, the inverse at the level
`n` is `inf {t ; L_t > n}`. -/
theorem inverseTime_eq_sInf (hL : Adapted 𝓕 L) (h0 : L 0 ω = 0) (hm : Monotone fun t ↦ L t ω) (hc : Continuous fun t ↦ L t ω)
    (n : ℕ) : inverseTime hL n ω = sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | (n : ℝ) < L t ω}) := by
  have hY := (exists_adapted_monotone_version hL (n + 1)).choose_spec.2.2.2 ω h0 hm hc
  have hYc : Continuous fun t ↦ (exists_adapted_monotone_version hL (n + 1)).choose t ω := by
    simp only [hY]
    exact hc.min continuous_const
  have hr (t : ℝ≥0) : Function.rightLim (fun t ↦ (exists_adapted_monotone_version hL (n + 1)).choose t ω) t =
      min (L t ω) ((n + 1 : ℕ) : ℝ) :=
    (rightLim_eq_of_tendsto (hYc.isRightContinuous t)).trans (hY t)
  have hset : {t | (((n : ℝ≥0)) : ℝ) < Function.rightLim (fun t ↦ (exists_adapted_monotone_version hL (n + 1)).choose t ω) t -
      Function.rightLim (fun t ↦ (exists_adapted_monotone_version hL (n + 1)).choose t ω) 0} = {t | (n : ℝ) < L t ω} := by
    ext t
    have h1 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_lt.2 n.lt_succ_self
    simp only [Set.mem_ofPred_eq, hr, h0, min_eq_left h1, sub_zero, NNReal.coe_natCast, lt_min_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h2⟩⟩
  rw [inverseTime, Kallenberg.Internal.Feller.pathInverse, hset]

/-- On a regular path, the inverse at the level `n` is less than `t` iff `L_t > n`. -/
theorem inverseTime_lt_coe_iff (hL : Adapted 𝓕 L) (h0 : L 0 ω = 0) (hm : Monotone fun t ↦ L t ω)
    (hc : Continuous fun t ↦ L t ω) (n : ℕ) (t : ℝ≥0) : inverseTime hL n ω < t ↔ (n : ℝ) < L t ω := by
  rw [inverseTime_eq_sInf hL h0 hm hc, sInf_lt_iff]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, hrt⟩
    exact lt_of_lt_of_le hr (hm (WithTop.coe_lt_coe.1 hrt).le)
  · intro h
    have ht : 0 < t := by
      refine pos_iff_ne_zero.2 fun ht ↦ ?_
      rw [ht, h0] at h
      exact absurd h (not_lt.2 (Nat.cast_nonneg n))
    have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    have hev : ∀ᶠ r in 𝓝[<] t, (n : ℝ) < L r ω :=
      (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds h)
    obtain ⟨r, hr, hrt⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨r, ⟨r, hr, rfl⟩, WithTop.coe_lt_coe.2 hrt⟩

/-- On a regular path, `t` is at most the inverse at the level `n` iff `L_t ≤ n`. -/
theorem coe_le_inverseTime_iff (hL : Adapted 𝓕 L) (h0 : L 0 ω = 0) (hm : Monotone fun t ↦ L t ω)
    (hc : Continuous fun t ↦ L t ω) (n : ℕ) (t : ℝ≥0) : (t : WithTop ℝ≥0) ≤ inverseTime hL n ω ↔ L t ω ≤ n := by
  rw [← not_lt, inverseTime_lt_coe_iff hL h0 hm hc, not_lt]

/-- On a regular path, the inverse at the level `n` is infinite iff `L ≤ n` at all times. -/
theorem inverseTime_eq_top_iff (hL : Adapted 𝓕 L) (h0 : L 0 ω = 0) (hm : Monotone fun t ↦ L t ω)
    (hc : Continuous fun t ↦ L t ω) (n : ℕ) : inverseTime hL n ω = ⊤ ↔ ∀ t, L t ω ≤ n := by
  refine ⟨fun h t ↦ (coe_le_inverseTime_iff hL h0 hm hc n t).1 (h ▸ le_top), fun h ↦ ?_⟩
  refine eq_of_forall_lt_coe_iff fun r ↦ ?_
  rw [inverseTime_lt_coe_iff hL h0 hm hc]
  exact ⟨fun h' ↦ absurd h' (not_lt.2 (h r)), fun h' ↦ absurd h' not_top_lt⟩

/-- On a regular path, `L` takes the value `n` at the inverse at the level `n`, if it is finite. -/
theorem apply_inverseTime (hL : Adapted 𝓕 L) (h0 : L 0 ω = 0) (hm : Monotone fun t ↦ L t ω)
    (hc : Continuous fun t ↦ L t ω) {n : ℕ} {t : ℝ≥0} (ht : inverseTime hL n ω = t) : L t ω = n := by
  refine le_antisymm ((coe_le_inverseTime_iff hL h0 hm hc n t).1 ht.ge) ?_
  refine ge_of_tendsto (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi t))) ?_
  exact eventually_nhdsWithin_of_forall fun r hr ↦
    ((inverseTime_lt_coe_iff hL h0 hm hc n r).1 (ht ▸ WithTop.coe_lt_coe.2 hr)).le

/-- On a regular path, the inverse is nondecreasing in the level. -/
theorem monotone_inverseTime (hL : Adapted 𝓕 L) (h0 : L 0 ω = 0) (hm : Monotone fun t ↦ L t ω)
    (hc : Continuous fun t ↦ L t ω) : Monotone fun n ↦ inverseTime hL n ω := by
  intro n k hnk
  change inverseTime hL n ω ≤ inverseTime hL k ω
  cases hk : inverseTime hL k ω with
  | top => exact le_top
  | coe t =>
    refine WithTop.le_of_forall_lt_iff_le.1 fun r hr ↦ ?_
    have h1 : inverseTime hL k ω < r := hk ▸ hr
    rw [inverseTime_lt_coe_iff hL h0 hm hc] at h1
    exact ((inverseTime_lt_coe_iff hL h0 hm hc n r).2 ((Nat.cast_le.2 hnk).trans_lt h1)).le

/-- On a regular path, the inverse at a level `n ≥ 1` is positive. -/
theorem inverseTime_pos (hL : Adapted 𝓕 L) (h0 : L 0 ω = 0) (hm : Monotone fun t ↦ L t ω)
    (hc : Continuous fun t ↦ L t ω) {n : ℕ} (hn : 0 < n) : 0 < inverseTime hL n ω := by
  refine pos_iff_ne_zero.2 fun h ↦ ?_
  have h1 := apply_inverseTime hL h0 hm hc (t := 0) h
  rw [h0] at h1
  exact hn.ne (Nat.cast_injective (R := ℝ) (Nat.cast_zero.trans h1))

/-- On a regular path, every finite time is at most the inverse at some level: the inverses at the
integer levels tend to `∞`. -/
theorem exists_coe_le_inverseTime (hL : Adapted 𝓕 L) (h0 : L 0 ω = 0) (hm : Monotone fun t ↦ L t ω)
    (hc : Continuous fun t ↦ L t ω) (t : ℝ≥0) : ∃ n, (t : WithTop ℝ≥0) ≤ inverseTime hL n ω :=
  (exists_nat_ge (L t ω)).imp fun n hn ↦ (coe_le_inverseTime_iff hL h0 hm hc n t).2 hn

end InverseTime

/-! ### Regular paths of a local time at a point -/

section Paths

variable {S : Type*} [TopologicalSpace S] {L : ℝ≥0 → FellerPath S → ℝ}

/-- Used for [kallenberg2021], Theorem 29.24: on the path `ω`, the process `L` is zero at time `0`,
nondecreasing, continuous, additive for all pairs of times, and between two times at which it
differs there is a visit to the state `a`. For a local time at `a` this holds almost surely under
every law, see `ae_isLocalTimePath`, and it is kept by all the shifts, see `IsLocalTimePath.shift`.
-/
structure IsLocalTimePath [T2Space (OnePoint S)] (L : ℝ≥0 → FellerPath S → ℝ) (a : OnePoint S) (ω : FellerPath S) : Prop where
  zero : L 0 ω = 0
  monotone : Monotone fun t ↦ L t ω
  continuous : Continuous fun t ↦ L t ω
  add : ∀ s t, L (s + t) ω = L s ω + L t (ω.shift s)
  exists_visit : ∀ s t, L s ω < L t ω → ∃ r ∈ Set.Ioo s t, ω.1 r = a

/-- If the closed support of the measure of a nondecreasing continuous path is in the closure of a
set of times, then this set has a point strictly between any two times at which the path differs. -/
theorem exists_mem_Ioo_of_support_subset_closure {y : ℝ≥0 → ℝ} (hm : Monotone y) (hc : Continuous y) {V : Set ℝ≥0}
    (hV : (pathMeasure y).support ⊆ closure V) {s t : ℝ≥0} (hst : y s < y t) : ∃ r ∈ Set.Ioo s t, r ∈ V := by
  have hlt : s < t := lt_of_not_ge fun h ↦ absurd hst (not_lt.2 (hm h))
  have hpos : 0 < pathMeasure y (Set.Ioo s t) := by
    refine pos_iff_ne_zero.2 fun h0 ↦ ?_
    have h1 : pathMeasure y (Set.Ioc s t) = 0 := by
      rw [← Set.Ioo_union_right hlt]
      exact measure_union_null h0 ((Kallenberg.Internal.StochasticCalculus.continuous_iff_pathMeasure_singleton hm hc.isRightContinuous).1 hc t)
    rw [(Kallenberg.Internal.Compensator.pathMeasure_spec hm hc.isRightContinuous).1 s t, ENNReal.ofReal_eq_zero] at h1
    linarith
  obtain ⟨u, hu, hus⟩ := Measure.nonempty_inter_support_of_pos hpos
  exact mem_closure_iff.1 (hV hus) _ isOpen_Ioo hu

/-- The inverse of an adapted process on the canonical space at the level `n` is an optional time
for the right-continuous filtration. -/
theorem isStoppingTime_inverseTime_feller [MeasurableSpace (OnePoint S)] (hL : Adapted (fellerFiltration S) L) (n : ℕ) :
    IsStoppingTime (fellerFiltration S) (inverseTime hL n) := by
  have hrc : (fellerFiltration S).IsRightContinuous := by
    unfold fellerFiltration Filtration.pathRightCont
    infer_instance
  exact isStoppingTime_inverseTime hL n

/-- The exponential `e^{-κ_n}` of the inverse `κ_n` at the level `n`, with `e^{-∞} = 0`, is
measurable for the past of `κ_n`. -/
theorem measurable_expNeg_inverseTime [MeasurableSpace (OnePoint S)] (hL : Adapted (fellerFiltration S) L) (n : ℕ) :
    Measurable[(isStoppingTime_inverseTime_feller hL n).ambientSpace]
      fun ω ↦ ENNReal.ofReal (ENNReal.expNeg (timeToENNReal (inverseTime hL n ω))) := by
  have h := Kallenberg.Internal.Martingale.measurable_ambientSpace (isStoppingTime_inverseTime_feller hL n)
  exact ENNReal.measurable_ofReal.comp (Kallenberg.Internal.PointProcesses.measurable_expNeg.comp
    (Kallenberg.Internal.Feller.measurable_timeToENNReal_comp fun t ↦ h measurableSet_Ioi))

variable [T2Space (OnePoint S)] {a : OnePoint S} {ω : FellerPath S}

/-- The increments of a local time after the time `s` are its values on the shifted path. -/
theorem IsLocalTimePath.apply_shift (h : IsLocalTimePath L a ω) (s t : ℝ≥0) :
    L t (ω.shift s) = L (s + t) ω - L s ω := by
  rw [h.add s t]
  ring

/-- The properties of `IsLocalTimePath` are kept by the shift by every time. -/
theorem IsLocalTimePath.shift (h : IsLocalTimePath L a ω) (s : ℝ≥0) :
    IsLocalTimePath L a (ω.shift s) := by
  have hs := h.apply_shift s
  refine ⟨by simp [hs], fun u v huv ↦ ?_, ?_, fun u v ↦ ?_, fun u v huv ↦ ?_⟩
  · simp only [hs]
    exact sub_le_sub_right (h.monotone (add_le_add_right huv s)) _
  · simp only [hs]
    exact (h.continuous.comp (continuous_const.add continuous_id)).sub continuous_const
  · have h1 : (ω.shift s).shift u = ω.shift (s + u) :=
      Subtype.ext (funext fun t ↦ by rw [fellerShift_apply, fellerShift_apply, fellerShift_apply, add_assoc, add_comm u s])
    rw [h1, hs, hs, h.apply_shift, add_assoc]
    ring
  · rw [hs, hs, sub_lt_sub_iff_right] at huv
    obtain ⟨r, ⟨h1, h2⟩, hr⟩ := h.exists_visit _ _ huv
    refine ⟨r - s, ⟨lt_tsub_iff_left.2 h1, ?_⟩, ?_⟩
    · exact (tsub_lt_iff_left (le_self_add.trans h1.le)).2 h2
    · rw [fellerShift_apply, tsub_add_cancel_of_le (le_self_add.trans h1.le)]
      exact hr

variable [MeasurableSpace (OnePoint S)]

/-- If the inverse at the level `n` is finite, there are visits to `a` just after it. -/
theorem IsLocalTimePath.exists_visit_after_inverseTime (h : IsLocalTimePath L a ω) (hL : Adapted (fellerFiltration S) L)
    {n : ℕ} {t : ℝ≥0} (ht : inverseTime hL n ω = t) {u : ℝ≥0} (hu : t < u) : ∃ r ∈ Set.Ioo t u, ω.1 r = a := by
  refine h.exists_visit t u ?_
  rw [apply_inverseTime hL h.zero h.monotone h.continuous ht]
  exact (inverseTime_lt_coe_iff hL h.zero h.monotone h.continuous n u).1 (ht ▸ WithTop.coe_lt_coe.2 hu)

/-- If the inverse at the level `n` is finite, the path is at `a` at this time. -/
theorem IsLocalTimePath.eval_inverseTime (h : IsLocalTimePath L a ω) (hL : Adapted (fellerFiltration S) L)
    {n : ℕ} {t : ℝ≥0} (ht : inverseTime hL n ω = t) : ω.1 t = a := by
  have hfr : ∃ᶠ r in 𝓝[>] t, ω.1 r ∈ ({a} : Set (OnePoint S)) := by
    rw [(nhdsGT_basis t).frequently_iff]
    intro u hu
    exact h.exists_visit_after_inverseTime hL ht hu
  exact isClosed_singleton.mem_of_frequently_of_tendsto hfr (ω.2.isCadlag.isRightContinuous t)

/-- The inverse at the level `n + k` is the inverse at the level `n`, plus the inverse at the level
`k` for the path shifted by it. -/
theorem IsLocalTimePath.inverseTime_add (h : IsLocalTimePath L a ω) (hL : Adapted (fellerFiltration S) L)
    {n : ℕ} {t : ℝ≥0} (ht : inverseTime hL n ω = t) (k : ℕ) :
    inverseTime hL (n + k) ω = t + inverseTime hL k (ω.shift t) := by
  have hLt := apply_inverseTime hL h.zero h.monotone h.continuous ht
  have h' := h.shift t
  refine eq_of_forall_lt_coe_iff fun r ↦ ?_
  rw [inverseTime_lt_coe_iff hL h.zero h.monotone h.continuous]
  rcases le_or_gt t r with htr | hrt
  · obtain ⟨u, rfl⟩ := exists_add_of_le htr
    rw [h.add, hLt, WithTop.coe_add, WithTop.add_lt_add_iff_left WithTop.coe_ne_top,
      inverseTime_lt_coe_iff hL h'.zero h'.monotone h'.continuous, Nat.cast_add, add_lt_add_iff_left]
  · refine ⟨fun h1 ↦ absurd h1 (not_lt.2 ?_), fun h1 ↦ absurd h1 (not_lt.2 ?_)⟩
    · refine (h.monotone hrt.le).trans ?_
      change L t ω ≤ _
      rw [hLt]
      exact Nat.cast_le.2 (Nat.le_add_right n k)
    · exact (WithTop.coe_le_coe.2 hrt.le).trans le_self_add

/-- If the inverse at the level `n` is finite, then the inverse at the level `0` is `0` for the path
shifted by it. -/
theorem IsLocalTimePath.inverseTime_zero_shift (h : IsLocalTimePath L a ω) (hL : Adapted (fellerFiltration S) L)
    {n : ℕ} {t : ℝ≥0} (ht : inverseTime hL n ω = t) : inverseTime hL 0 (ω.shift t) = 0 := by
  have h1 := h.inverseTime_add hL ht 0
  rw [add_zero, ht] at h1
  exact (WithTop.add_left_cancel WithTop.coe_ne_top (h1.symm.trans (add_zero _).symm))

/-- If the inverse at the level `n` is finite, it is less than the inverse at the next level. -/
theorem IsLocalTimePath.inverseTime_lt_succ (h : IsLocalTimePath L a ω) (hL : Adapted (fellerFiltration S) L)
    {n : ℕ} (hn : inverseTime hL n ω ≠ ⊤) : inverseTime hL n ω < inverseTime hL (n + 1) ω := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hn
  have h' := h.shift t
  rw [h.inverseTime_add hL ht.symm 1, ← ht]
  have h1 := (WithTop.add_lt_add_iff_left (WithTop.coe_ne_top (a := t))).2
    (inverseTime_pos hL h'.zero h'.monotone h'.continuous one_pos)
  rwa [add_zero] at h1

end Paths

/-! ### The inverse of a local time at a point, under the laws of a Feller process -/

section Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)} {L : ℝ≥0 → FellerPath S → ℝ} {a : OnePoint S}

/-- Almost surely under every law, the paths of a local time `L` at `a` have the properties of
`IsLocalTimePath`. -/
theorem ae_isLocalTimePath (hQ : IsFellerFamily T Q)
    (hL : IsAdditiveLocalTime Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1) (fun t ω ↦ ω.1 t) a L)
    (x : OnePoint S) : ∀ᵐ ω ∂Q x, IsLocalTimePath L a ω := by
  have hp := hL.isPerfectAdditiveFunctional
  filter_upwards [hp.ae_zero x, hp.ae_monotone x, hp.ae_continuous x, ae_forall_add_of_isPerfectAdditiveFunctional hQ hp x,
    hL.isSupportedByVisits x] with ω h0 hm hc hadd hs
  exact ⟨h0, hm, hc, hadd, fun s t hst ↦ exists_mem_Ioo_of_support_subset_closure hm hc hs hst⟩

/-- The strong Markov property of a local time at `a` at its inverse at the level `n`, on an event
`A` of the past: after this time the path has the law of the process started at `a`. -/
theorem setLIntegral_shift_inverseTime (hQ : IsFellerFamily T Q)
    (hL : IsAdditiveLocalTime Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1) (fun t ω ↦ ω.1 t) a L)
    (x : OnePoint S) (n : ℕ) {ξ : FellerPath S → ℝ≥0∞} (hξ : Measurable ξ) {A : Set (FellerPath S)}
    (hA : MeasurableSet[(isStoppingTime_inverseTime_feller hL.isPerfectAdditiveFunctional.adapted n).ambientSpace] A) :
    ∫⁻ ω in A ∩ {ω | inverseTime hL.isPerfectAdditiveFunctional.adapted n ω ≠ ⊤},
        ξ (ω.shift ((inverseTime hL.isPerfectAdditiveFunctional.adapted n ω).untopD 0)) ∂Q x =
      (∫⁻ ω, ξ ω ∂Q a) * Q x (A ∩ {ω | inverseTime hL.isPerfectAdditiveFunctional.adapted n ω ≠ ⊤}) := by
  have hLa := hL.isPerfectAdditiveFunctional.adapted
  have hτ := isStoppingTime_inverseTime_feller hLa n
  have h := Kallenberg.Internal.Feller.setLIntegral_eval_eq_comp_fellerShift hQ (Measure.dirac x) hτ hξ hA
  rw [Measure.dirac_bind Q.measurable] at h
  have hs : MeasurableSet (A ∩ {ω | inverseTime hLa n ω ≠ ⊤}) :=
    hA.1.inter (Kallenberg.Internal.Martingale.measurable_ambientSpace hτ (measurableSet_singleton ⊤).compl).1
  rw [← h, ← setLIntegral_const]
  refine setLIntegral_congr_fun_ae hs ?_
  filter_upwards [ae_isLocalTimePath hQ hL x] with ω hω hωs
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hωs.2
  rw [← ht, WithTop.untopD_coe, hω.eval_inverseTime hLa ht.symm]

/-- The strong Markov property of a local time at `a` at its inverse at the level `n`, with a factor
`η ≥ 0` which is measurable for the past. -/
theorem lintegral_mul_shift_inverseTime (hQ : IsFellerFamily T Q)
    (hL : IsAdditiveLocalTime Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1) (fun t ω ↦ ω.1 t) a L)
    (x : OnePoint S) (n : ℕ) {ξ η : FellerPath S → ℝ≥0∞} (hξ : Measurable ξ)
    (hη : Measurable[(isStoppingTime_inverseTime_feller hL.isPerfectAdditiveFunctional.adapted n).ambientSpace] η) :
    ∫⁻ ω in {ω | inverseTime hL.isPerfectAdditiveFunctional.adapted n ω ≠ ⊤},
        η ω * ξ (ω.shift ((inverseTime hL.isPerfectAdditiveFunctional.adapted n ω).untopD 0)) ∂Q x =
      (∫⁻ ω in {ω | inverseTime hL.isPerfectAdditiveFunctional.adapted n ω ≠ ⊤}, η ω ∂Q x) * ∫⁻ ω, ξ ω ∂Q a := by
  have hLa := hL.isPerfectAdditiveFunctional.adapted
  have hτ := isStoppingTime_inverseTime_feller hLa n
  have hG : hτ.ambientSpace ≤ (inferInstance : MeasurableSpace (FellerPath S)) := fun _ h ↦ h.1
  have hτm : Measurable (inverseTime hLa n) := (Kallenberg.Internal.Martingale.measurable_ambientSpace hτ).mono hG le_rfl
  have hf : Measurable fun ω : FellerPath S ↦ ξ (ω.shift ((inverseTime hLa n ω).untopD 0)) :=
    hξ.comp (Kallenberg.Internal.Feller.measurable_fellerPath_shift_comp (hτm.untopD 0))
  have htrim : (((Q x).restrict {ω | inverseTime hLa n ω ≠ ⊤}).withDensity
        fun ω ↦ ξ (ω.shift ((inverseTime hLa n ω).untopD 0))).trim hG =
      ((∫⁻ ω, ξ ω ∂Q a) • (Q x).restrict {ω | inverseTime hLa n ω ≠ ⊤}).trim hG := by
    refine @Measure.ext _ hτ.ambientSpace _ _ fun A hA ↦ ?_
    rw [trim_measurableSet_eq hG hA, trim_measurableSet_eq hG hA, withDensity_apply _ (hG _ hA), Measure.restrict_restrict (hG _ hA),
      Measure.smul_apply, Measure.restrict_apply (hG _ hA), smul_eq_mul]
    exact setLIntegral_shift_inverseTime hQ hL x n hξ hA
  have h := congrArg (fun μ ↦ @lintegral _ hτ.ambientSpace μ η) htrim
  rw [lintegral_trim hG hη, lintegral_trim hG hη, lintegral_withDensity_eq_lintegral_mul _ hf (hη.mono hG le_rfl),
    lintegral_smul_measure, smul_eq_mul] at h
  simpa only [Pi.mul_apply, mul_comm] using h

/-- [kallenberg2021], Theorem 29.24: under the law started at `a`, a local time at `a` increases
immediately: its inverse at the level `0` is `0` almost surely. -/
theorem ae_inverse_zero_eq_zero (hQ : IsFellerFamily T Q)
    (hL : IsAdditiveLocalTime Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1) (fun t ω ↦ ω.1 t) a L) :
    ∀ᵐ ω ∂Q a, inverseTime hL.isPerfectAdditiveFunctional.adapted 0 ω = 0 := by
  have hLa := hL.isPerfectAdditiveFunctional.adapted
  have hτ := isStoppingTime_inverseTime_feller hLa 0
  have hQm := (isMarkovKernel_of_isFellerFamily hQ).1
  have hτm : Measurable (inverseTime hLa 0) := (Kallenberg.Internal.Martingale.measurable_ambientSpace hτ).mono (fun _ h ↦ h.1) le_rfl
  have hB : MeasurableSet {ω | inverseTime hLa 0 ω = 0} := hτm (measurableSet_singleton 0)
  rcases measure_stoppingTime_eq_zero_or_one hQ a hτ with h0 | h1
  · refine absurd (fun x ↦ ?_) hL.not_ae_zero
    have h := setLIntegral_shift_inverseTime hQ hL x 0 (measurable_one.indicator hB) MeasurableSet.univ
    rw [lintegral_indicator_one hB, h0, zero_mul, Set.univ_inter] at h
    have hs : MeasurableSet {ω | inverseTime hLa 0 ω ≠ ⊤} := hτm (measurableSet_singleton ⊤).compl
    have h2 : Q x {ω | inverseTime hLa 0 ω ≠ ⊤} = 0 := by
      rw [← h, ← setLIntegral_one]
      refine setLIntegral_congr_fun_ae hs ?_
      filter_upwards [ae_isLocalTimePath hQ hL x] with ω hω hωs
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hωs
      have hmem : ω.shift t ∈ {ω | inverseTime hLa 0 ω = 0} := hω.inverseTime_zero_shift hLa ht.symm
      rw [← ht, WithTop.untopD_coe, Set.indicator_of_mem hmem, Pi.one_apply]
    have h3 : ∀ᵐ ω ∂Q x, inverseTime hLa 0 ω = ⊤ := by
      rw [ae_iff]
      exact h2
    filter_upwards [h3, ae_isLocalTimePath hQ hL x] with ω hω hωp t
    refine le_antisymm ?_ (hωp.zero.symm.trans_le (hωp.monotone zero_le))
    simpa using (inverseTime_eq_top_iff hLa hωp.zero hωp.monotone hωp.continuous 0).1 hω t
  · exact (mem_ae_iff_prob_eq_one hB).2 h1

/-- [kallenberg2021], Theorem 29.24 (i), first half: if a Feller process has a local time at `a`,
then `a` is regular for itself. -/
theorem isRegularForItself_of_isAdditiveLocalTime (hQ : IsFellerFamily T Q)
    (hL : IsAdditiveLocalTime Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1) (fun t ω ↦ ω.1 t) a L) :
    IsRegularForItself Q (fun t (ω : FellerPath S) ↦ ω.1 t) a := by
  have hLa := hL.isPerfectAdditiveFunctional.adapted
  filter_upwards [ae_inverse_zero_eq_zero hQ hL, ae_isLocalTimePath hQ hL a] with ω h0 hω
  refine eq_of_forall_lt_coe_iff fun r ↦ ⟨fun h ↦ zero_le.trans_lt h, fun h ↦ ?_⟩
  obtain ⟨u, ⟨hu0, hur⟩, hu⟩ := hω.exists_visit_after_inverseTime hLa (t := 0) h0 (WithTop.coe_lt_coe.1 h)
  exact Kallenberg.Internal.Martingale.hittingPos_lt_iff.2 ⟨u, hu0, hu, WithTop.coe_lt_coe.2 hur⟩

/-- The exponential `e^{-(t + s)}` is a product, also for `s = ∞`. -/
private lemma ofReal_expNeg_add (t : ℝ≥0) (s : WithTop ℝ≥0) :
    ENNReal.ofReal (ENNReal.expNeg (timeToENNReal (t + s))) =
      ENNReal.ofReal (ENNReal.expNeg (timeToENNReal t)) * ENNReal.ofReal (ENNReal.expNeg (timeToENNReal s)) := by
  cases s with
  | top =>
    have h : timeToENNReal ⊤ = ∞ := rfl
    rw [WithTop.add_top, h, ENNReal.expNeg_top, ENNReal.ofReal_zero, mul_zero]
  | coe s =>
    have h (r : ℝ≥0) : timeToENNReal r = (r : ℝ≥0∞) := rfl
    rw [← WithTop.coe_add, h, h, h, ENNReal.expNeg_coe, ENNReal.expNeg_coe, ENNReal.expNeg_coe,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, NNReal.coe_add, neg_add]

/-- [kallenberg2021], Theorem 29.24: the inverse at the level `1` of a local time is positive almost
surely under every law, so that `E_x e^{-κ_1} < 1`, with `e^{-∞} = 0`. -/
theorem measure_inverse_one (hQ : IsFellerFamily T Q)
    (hL : IsAdditiveLocalTime Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1) (fun t ω ↦ ω.1 t) a L)
    (x : OnePoint S) :
    (∀ᵐ ω ∂Q x, 0 < inverseTime hL.isPerfectAdditiveFunctional.adapted 1 ω) ∧
      ∫⁻ ω, ENNReal.ofReal (ENNReal.expNeg (timeToENNReal (inverseTime hL.isPerfectAdditiveFunctional.adapted 1 ω))) ∂Q x < 1 := by
  have hLa := hL.isPerfectAdditiveFunctional.adapted
  have hQm := (isMarkovKernel_of_isFellerFamily hQ).1
  have hpos : ∀ᵐ ω ∂Q x, 0 < inverseTime hLa 1 ω := by
    filter_upwards [ae_isLocalTimePath hQ hL x] with ω hω
    exact inverseTime_pos hLa hω.zero hω.monotone hω.continuous one_pos
  have hlt : ∀ᵐ ω ∂Q x, ENNReal.ofReal (ENNReal.expNeg (timeToENNReal (inverseTime hLa 1 ω))) < 1 := by
    filter_upwards [hpos] with ω hω
    cases h : inverseTime hLa 1 ω with
    | top =>
      have h' : timeToENNReal ⊤ = ∞ := rfl
      rw [h', ENNReal.expNeg_top, ENNReal.ofReal_zero]
      exact one_pos
    | coe t =>
      have h' : timeToENNReal t = (t : ℝ≥0∞) := rfl
      have ht : 0 < t := WithTop.coe_lt_coe.1 (h ▸ hω)
      rw [h', ENNReal.expNeg_coe, ENNReal.ofReal_lt_one, Real.exp_lt_one_iff, neg_lt_zero]
      exact NNReal.coe_pos.2 ht
  refine ⟨hpos, ?_⟩
  have hfin : ∫⁻ ω, ENNReal.ofReal (ENNReal.expNeg (timeToENNReal (inverseTime hLa 1 ω))) ∂Q x ≠ ∞ := by
    refine ((lintegral_mono_ae (hlt.mono fun _ h ↦ h.le)).trans_lt ?_).ne
    rw [lintegral_one, measure_univ]
    exact ENNReal.one_lt_top
  calc ∫⁻ ω, ENNReal.ofReal (ENNReal.expNeg (timeToENNReal (inverseTime hLa 1 ω))) ∂Q x < ∫⁻ _, 1 ∂Q x :=
        lintegral_strict_mono (IsProbabilityMeasure.ne_zero _) aemeasurable_const hfin hlt
    _ = 1 := by rw [lintegral_one, measure_univ]

/-- [kallenberg2021], Theorem 29.24: the inverses of a local time at `a` at the integer levels have
the renewal property `E_x e^{-κ_{n+1}} = E_x e^{-κ_n} E_a e^{-κ_1}`, with `e^{-∞} = 0`. -/
theorem lintegral_expNeg_inverseTime_succ (hQ : IsFellerFamily T Q)
    (hL : IsAdditiveLocalTime Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1) (fun t ω ↦ ω.1 t) a L)
    (x : OnePoint S) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (ENNReal.expNeg (timeToENNReal (inverseTime hL.isPerfectAdditiveFunctional.adapted (n + 1) ω))) ∂Q x =
      (∫⁻ ω, ENNReal.ofReal (ENNReal.expNeg (timeToENNReal (inverseTime hL.isPerfectAdditiveFunctional.adapted n ω))) ∂Q x) *
        ∫⁻ ω, ENNReal.ofReal (ENNReal.expNeg (timeToENNReal (inverseTime hL.isPerfectAdditiveFunctional.adapted 1 ω))) ∂Q a := by
  have hLa := hL.isPerfectAdditiveFunctional.adapted
  have hG (k : ℕ) : (isStoppingTime_inverseTime_feller hLa k).ambientSpace ≤ (inferInstance : MeasurableSpace (FellerPath S)) :=
    fun _ h ↦ h.1
  have hs : MeasurableSet {ω | inverseTime hLa n ω ≠ ⊤} :=
    (Kallenberg.Internal.Martingale.measurable_ambientSpace (isStoppingTime_inverseTime_feller hLa n) (measurableSet_singleton ⊤).compl).1
  have htop {τ : WithTop ℝ≥0} (h : τ = ⊤) : ENNReal.ofReal (ENNReal.expNeg (timeToENNReal τ)) = 0 := by
    have h' : timeToENNReal ⊤ = ∞ := rfl
    rw [h, h', ENNReal.expNeg_top, ENNReal.ofReal_zero]
  have h1 : ∫⁻ ω, ENNReal.ofReal (ENNReal.expNeg (timeToENNReal (inverseTime hLa n ω))) ∂Q x =
      ∫⁻ ω in {ω | inverseTime hLa n ω ≠ ⊤}, ENNReal.ofReal (ENNReal.expNeg (timeToENNReal (inverseTime hLa n ω))) ∂Q x := by
    rw [← lintegral_indicator hs]
    refine lintegral_congr fun ω ↦ ?_
    by_cases h : inverseTime hLa n ω = ⊤
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | inverseTime hLa n ω ≠ ⊤} from fun h' ↦ h' h), htop h]
    · rw [Set.indicator_of_mem (show ω ∈ {ω | inverseTime hLa n ω ≠ ⊤} from h)]
  rw [h1, ← lintegral_mul_shift_inverseTime hQ hL x n ((measurable_expNeg_inverseTime hLa 1).mono (hG 1) le_rfl)
    (measurable_expNeg_inverseTime hLa n), ← lintegral_indicator hs]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_isLocalTimePath hQ hL x] with ω hω
  by_cases h : inverseTime hLa n ω = ⊤
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | inverseTime hLa n ω ≠ ⊤} from fun h' ↦ h' h)]
    exact htop (top_le_iff.1 (h.ge.trans (monotone_inverseTime hLa hω.zero hω.monotone hω.continuous n.le_succ)))
  · rw [Set.indicator_of_mem (show ω ∈ {ω | inverseTime hLa n ω ≠ ⊤} from h)]
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 h
    rw [hω.inverseTime_add hLa ht.symm 1, ← ht, WithTop.untopD_coe, ofReal_expNeg_add]

/-- [kallenberg2021], Theorem 29.24: `E_x e^{-κ_n} ≤ (E_a e^{-κ_1})^n` for the inverses `κ_n` of a
local time at `a` at the integer levels, with `e^{-∞} = 0`. The base is less than `1` by
`measure_inverse_one`. -/
theorem lintegral_expNeg_inverseTime_le_pow (hQ : IsFellerFamily T Q)
    (hL : IsAdditiveLocalTime Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1) (fun t ω ↦ ω.1 t) a L)
    (x : OnePoint S) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (ENNReal.expNeg (timeToENNReal (inverseTime hL.isPerfectAdditiveFunctional.adapted n ω))) ∂Q x ≤
      (∫⁻ ω, ENNReal.ofReal (ENNReal.expNeg (timeToENNReal (inverseTime hL.isPerfectAdditiveFunctional.adapted 1 ω))) ∂Q a) ^ n := by
  have hQm := (isMarkovKernel_of_isFellerFamily hQ).1
  induction n with
  | zero =>
    rw [pow_zero]
    refine (lintegral_mono (g := fun _ ↦ 1) fun ω ↦ ?_).trans_eq (by rw [lintegral_one, measure_univ])
    refine ENNReal.ofReal_le_one.2 ?_
    unfold ENNReal.expNeg
    split_ifs
    · exact zero_le_one
    · exact Real.exp_le_one_iff.2 (neg_nonpos.2 ENNReal.toReal_nonneg)
  | succ n ih =>
    rw [lintegral_expNeg_inverseTime_succ hQ hL x n, pow_succ]
    exact mul_le_mul_left ih _

end Feller

end Kallenberg.Internal.LocalTime
