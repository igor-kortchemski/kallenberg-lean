/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Internal.LocalTime.AdditivityAfterLifetime
public import Kallenberg.Internal.LocalTime.KilledSemigroupPotentials
public import Kallenberg.Internal.LocalTime.InverseLocalTime
public import Kallenberg.Internal.LocalTime.CanonicalFellerMarkovLaws
public import Kallenberg.Internal.LocalTime.PathMeasureCalculus
public import Kallenberg.Internal.LocalTime.PointHittingTimes
public import Kallenberg.Internal.LocalTime.RegularAdditiveVersions
public import Kallenberg.Internal.LocalTime.VolkonskyFunctionalExistence

/-! # Auxiliary results ([kallenberg2021], 29.24 (i): existence of a local time at a regular point)

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.AdditiveLocalTimes`.

For a regular point `a`, the function `E_x e^{-τ_a}` is uniformly `1`-excessive, so that it is the
`1`-potential of a perfect continuous additive functional `L`. The strong Markov property at `τ_a`
gives `L = 0` on `[0, τ_a]`; applied after all the rational times, this shows that `L` increases
only on the closure of the set of visits to `a`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.LocalTime

/-! ### The discount of an extended time -/

section Discount

/-- The discount `e^{-τ}` in `[0, ∞]` of a time `τ`, with `e^{-∞} = 0`. -/
private noncomputable def disc (τ : WithTop ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (ENNReal.expNeg (timeToENNReal τ))

private lemma disc_coe (t : ℝ≥0) : disc t = ENNReal.ofReal (Real.exp (-(1 * t))) := by
  change ENNReal.ofReal (ENNReal.expNeg (t : ℝ≥0∞)) = _
  rw [ENNReal.expNeg_coe, one_mul]

private lemma disc_top : disc ⊤ = 0 := by
  have h : timeToENNReal ⊤ = ∞ := rfl
  rw [disc, h, ENNReal.expNeg_top, ENNReal.ofReal_zero]

private lemma disc_zero : disc 0 = 1 := by
  have h := disc_coe 0
  simpa using h

private lemma disc_add (s t : WithTop ℝ≥0) : disc (s + t) = disc s * disc t := by
  cases s with
  | top => rw [WithTop.top_add, disc_top, zero_mul]
  | coe s =>
    cases t with
    | top => rw [WithTop.add_top, disc_top, mul_zero]
    | coe t =>
      rw [← WithTop.coe_add, disc_coe, disc_coe, disc_coe, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, NNReal.coe_add]
      congr 2
      ring

private lemma disc_anti {s t : WithTop ℝ≥0} (h : s ≤ t) : disc t ≤ disc s := by
  cases t with
  | top => rw [disc_top]; exact zero_le
  | coe t =>
    cases s with
    | top => exact absurd (top_le_iff.1 h) WithTop.coe_ne_top
    | coe s =>
      rw [disc_coe, disc_coe]
      have h1 : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 (WithTop.coe_le_coe.1 h)
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))

private lemma disc_le_one (t : WithTop ℝ≥0) : disc t ≤ 1 := disc_zero ▸ disc_anti bot_le

private lemma disc_coe_ne_zero (t : ℝ≥0) : disc t ≠ 0 := by
  rw [disc_coe]
  exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

private lemma continuous_disc_coe : Continuous fun t : ℝ≥0 ↦ disc t := by
  simp only [disc_coe]
  exact ENNReal.continuous_ofReal.comp (by fun_prop)

private lemma measurable_disc_comp {Ω : Type*} {m : MeasurableSpace Ω} {τ : Ω → WithTop ℝ≥0} (h : Measurable τ) :
    Measurable fun ω ↦ disc (τ ω) :=
  ENNReal.measurable_ofReal.comp (Kallenberg.Internal.PointProcesses.measurable_expNeg.comp
    (Kallenberg.Internal.Feller.measurable_timeToENNReal_comp fun _ ↦ h measurableSet_Ioi))

end Discount

/-! ### The visits to a point of a shifted path -/

section Visits

variable {S : Type*} [TopologicalSpace S]

/-- The hitting time of the state `a` by the canonical process. -/
private noncomputable def hit (a : OnePoint S) (ω : FellerPath S) : WithTop ℝ≥0 :=
  hittingPos (fun t (ω : FellerPath S) ↦ ω.1 t) {a} ω

private lemma hit_le {a : OnePoint S} {ω : FellerPath S} {s : ℝ≥0} (hs : 0 < s) (h : ω.1 s = a) : hit a ω ≤ s :=
  sInf_le ⟨s, ⟨hs, h⟩, rfl⟩

private lemma hit_lt_iff {a : OnePoint S} {ω : FellerPath S} {t : WithTop ℝ≥0} :
    hit a ω < t ↔ ∃ s : ℝ≥0, 0 < s ∧ ω.1 s = a ∧ (s : WithTop ℝ≥0) < t :=
  Kallenberg.Internal.Martingale.hittingPos_lt_iff

variable [T2Space (OnePoint S)]

private lemma shift_shift_comm (ω : FellerPath S) (s t : ℝ≥0) : (ω.shift s).shift t = (ω.shift t).shift s :=
  Subtype.ext (funext fun u ↦ by
    simp only [Kallenberg.Internal.Feller.fellerShift_apply, add_assoc, add_comm s t])

/-- The first visit to `a` is before the first visit after the time `h`. -/
private lemma hit_le_add_hit_shift (a : OnePoint S) (ω : FellerPath S) (h : ℝ≥0) : hit a ω ≤ h + hit a (ω.shift h) := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨c, hc1, hc2⟩ := exists_between hlt
  obtain ⟨c, rfl⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hc2)
  have hhc : h ≤ c := WithTop.coe_le_coe.1 (le_self_add.trans hc1.le)
  obtain ⟨d, rfl⟩ := exists_add_of_le hhc
  rw [WithTop.coe_add, WithTop.add_lt_add_iff_left WithTop.coe_ne_top] at hc1
  obtain ⟨s, hs0, hs, hsd⟩ := hit_lt_iff.1 hc1
  rw [Kallenberg.Internal.Feller.fellerShift_apply] at hs
  have h1 := (hit_le (add_pos_of_pos_of_nonneg hs0 zero_le) hs).trans_lt
    (WithTop.coe_lt_coe.2 (add_lt_add_left (WithTop.coe_lt_coe.1 hsd) h))
  rw [add_comm d h] at h1
  exact lt_asymm h1 hc2

end Visits

/-! ### The Markov property for integrals and for almost sure properties -/

section Markov

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)} {a : OnePoint S} {σ : FellerPath S → WithTop ℝ≥0}

private lemma measurable_shift (h : ℝ≥0) : Measurable fun ω : FellerPath S ↦ ω.shift h :=
  Kallenberg.Internal.Feller.measurable_fellerPath_shift_comp measurable_const

/-- The Markov property at a fixed time, integrated. -/
private lemma lintegral_eval_eq_shift (hQ : IsFellerFamily T Q) (x : OnePoint S) (h : ℝ≥0) {ξ : FellerPath S → ℝ≥0∞}
    (hξ : Measurable ξ) : ∫⁻ ω, ∫⁻ y, ξ y ∂Q (ω.1 h) ∂Q x = ∫⁻ ω, ξ (ω.shift h) ∂Q x := by
  have h1 := Kallenberg.Internal.Feller.setLIntegral_eval_eq_comp_fellerShift hQ (Measure.dirac x)
    (isStoppingTime_const (fellerFiltration S) h) hξ MeasurableSet.univ
  rw [Measure.dirac_bind Q.measurable] at h1
  have hs : {ω : FellerPath S | (fun _ ↦ (h : WithTop ℝ≥0)) ω ≠ ⊤} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ WithTop.coe_ne_top
  rw [Set.univ_inter, hs, setLIntegral_univ, setLIntegral_univ] at h1
  exact h1

/-- A property which holds almost surely under all the initial laws holds almost surely after a
fixed time. -/
private lemma ae_shift (hQ : IsFellerFamily T Q) {p : FellerPath S → Prop}
    (hp : ∀ (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν], ∀ᵐ ω ∂ν.bind Q, p ω) (x : OnePoint S) (h : ℝ≥0) :
    ∀ᵐ ω ∂Q x, p (ω.shift h) := by
  have hQm := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1
  have hev := Kallenberg.Internal.Feller.measurable_fellerPath_eval (S := S) h
  have hν : IsProbabilityMeasure ((Q x).map fun ω : FellerPath S ↦ ω.1 h) := 
    (Measure.isProbabilityMeasure_map_iff hev.aemeasurable).2 inferInstance
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hp ((Q x).map fun ω : FellerPath S ↦ ω.1 h)))
  rw [Measure.bind_apply hN Q.aemeasurable, lintegral_map (Q.measurable_coe hN) hev] at hN0
  have h1 := lintegral_eval_eq_shift hQ x h (measurable_one.indicator hN)
  simp only [lintegral_indicator_one hN] at h1
  rw [hN0] at h1
  have h2 := (lintegral_eq_zero_iff ((measurable_one.indicator hN).comp (measurable_shift h))).1 h1.symm
  filter_upwards [h2] with ω hω
  by_contra hne
  have h3 : N.indicator (1 : FellerPath S → ℝ≥0∞) (ω.shift h) = 0 := hω
  rw [Set.indicator_of_mem (hsub hne)] at h3
  exact one_ne_zero h3

/-- `σ` is an optional time which is almost surely the hitting time of `a` under every initial law,
and where the process is at `a`. -/
private structure IsHittingVersion (Q : Kernel (OnePoint S) (FellerPath S)) (a : OnePoint S) (σ : FellerPath S → WithTop ℝ≥0) :
    Prop where
  isStoppingTime : IsStoppingTime (fellerFiltration S) σ
  ae_eq_hit : ∀ (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν], ∀ᵐ ω ∂ν.bind Q, σ ω = hit a ω
  ae_eval : ∀ x, ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0, σ ω = t → ω.1 t = a

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [BorelSpace (OnePoint S)] in
private lemma IsHittingVersion.measurable (hσ : IsHittingVersion Q a σ) : Measurable σ :=
  (Kallenberg.Internal.Martingale.measurable_ambientSpace hσ.isStoppingTime).mono (fun _ h ↦ h.1) le_rfl

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [BorelSpace (OnePoint S)] in
private lemma IsHittingVersion.ae_eq (hσ : IsHittingVersion Q a σ) (x : OnePoint S) : ∀ᵐ ω ∂Q x, σ ω = hit a ω := by
  have h := hσ.ae_eq_hit (Measure.dirac x)
  rwa [Measure.dirac_bind Q.measurable] at h

/-- The strong Markov property at the hitting time of `a`, discounted. -/
private lemma IsHittingVersion.lintegral_disc_mul_shift (hQ : IsFellerFamily T Q) (hσ : IsHittingVersion Q a σ) (x : OnePoint S)
    {ξ : FellerPath S → ℝ≥0∞} (hξ : Measurable ξ) :
    ∫⁻ ω, disc (σ ω) * ξ (ω.shift ((σ ω).untopD 0)) ∂Q x = (∫⁻ ω, disc (σ ω) ∂Q x) * ∫⁻ ω, ξ ω ∂Q a := by
  have hτ := hσ.isStoppingTime
  have hG : hτ.ambientSpace ≤ (inferInstance : MeasurableSpace (FellerPath S)) := fun _ h ↦ h.1
  have hs : MeasurableSet {ω | σ ω ≠ ⊤} := hσ.measurable (measurableSet_singleton ⊤).compl
  have hη : Measurable[hτ.ambientSpace] fun ω ↦ disc (σ ω) :=
    measurable_disc_comp (Kallenberg.Internal.Martingale.measurable_ambientSpace hτ)
  have hf : Measurable fun ω : FellerPath S ↦ ξ (ω.shift ((σ ω).untopD 0)) :=
    hξ.comp (Kallenberg.Internal.Feller.measurable_fellerPath_shift_comp (hσ.measurable.untopD 0))
  have hset {A : Set (FellerPath S)} (hA : MeasurableSet[hτ.ambientSpace] A) :
      ∫⁻ ω in A ∩ {ω | σ ω ≠ ⊤}, ξ (ω.shift ((σ ω).untopD 0)) ∂Q x = (∫⁻ ω, ξ ω ∂Q a) * Q x (A ∩ {ω | σ ω ≠ ⊤}) := by
    have h := Kallenberg.Internal.Feller.setLIntegral_eval_eq_comp_fellerShift hQ (Measure.dirac x) hτ hξ hA
    rw [Measure.dirac_bind Q.measurable] at h
    rw [← h, ← setLIntegral_const]
    refine setLIntegral_congr_fun_ae ((hG _ hA).inter hs) ?_
    filter_upwards [hσ.ae_eval x] with ω hω hωs
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hωs.2
    rw [← ht, WithTop.untopD_coe, hω t ht.symm]
  have htrim : (((Q x).restrict {ω | σ ω ≠ ⊤}).withDensity fun ω ↦ ξ (ω.shift ((σ ω).untopD 0))).trim hG =
      ((∫⁻ ω, ξ ω ∂Q a) • (Q x).restrict {ω | σ ω ≠ ⊤}).trim hG := by
    refine @Measure.ext _ hτ.ambientSpace _ _ fun A hA ↦ ?_
    rw [trim_measurableSet_eq hG hA, trim_measurableSet_eq hG hA, withDensity_apply _ (hG _ hA),
      Measure.restrict_restrict (hG _ hA), Measure.smul_apply, Measure.restrict_apply (hG _ hA), smul_eq_mul]
    exact hset hA
  have h := congrArg (fun μ ↦ @lintegral _ hτ.ambientSpace μ fun ω ↦ disc (σ ω)) htrim
  rw [lintegral_trim hG hη, lintegral_trim hG hη, lintegral_withDensity_eq_lintegral_mul _ hf (hη.mono hG le_rfl),
    lintegral_smul_measure, smul_eq_mul] at h
  have hres {g : FellerPath S → ℝ≥0∞} (hg : ∀ ω, σ ω = ⊤ → g ω = 0) :
      ∫⁻ ω in {ω | σ ω ≠ ⊤}, g ω ∂Q x = ∫⁻ ω, g ω ∂Q x := by
    rw [← lintegral_indicator hs]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : σ ω = ⊤
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | σ ω ≠ ⊤} from fun h' ↦ h' hω), hg ω hω]
    · rw [Set.indicator_of_mem (show ω ∈ {ω | σ ω ≠ ⊤} from hω)]
  rw [hres fun ω hω ↦ by rw [Pi.mul_apply, hω, disc_top, mul_zero], hres fun ω hω ↦ by rw [hω, disc_top]] at h
  simpa only [Pi.mul_apply, mul_comm] using h

/-- A property which holds almost surely under `Q a` holds almost surely after the hitting time of
`a`, under every law. -/
private lemma IsHittingVersion.ae_shift (hQ : IsFellerFamily T Q) (hσ : IsHittingVersion Q a σ) {p : FellerPath S → Prop}
    (hp : ∀ᵐ ω ∂Q a, p ω) (x : OnePoint S) : ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0, σ ω = t → p (ω.shift t) := by
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  have h1 := hσ.lintegral_disc_mul_shift hQ x (measurable_one.indicator hN)
  rw [lintegral_indicator_one hN, hN0, mul_zero] at h1
  have h2 := (lintegral_eq_zero_iff ((measurable_disc_comp hσ.measurable).mul
    ((measurable_one.indicator hN).comp
      (Kallenberg.Internal.Feller.measurable_fellerPath_shift_comp (hσ.measurable.untopD 0))))).1 h1
  filter_upwards [h2] with ω hω t ht
  by_contra hne
  have h3 : disc (σ ω) * N.indicator (1 : FellerPath S → ℝ≥0∞) (ω.shift ((σ ω).untopD 0)) = 0 := hω
  rw [ht, WithTop.untopD_coe, Set.indicator_of_mem (hsub hne), Pi.one_apply, mul_one] at h3
  exact disc_coe_ne_zero t h3

/-! ### The discounted hitting time is uniformly excessive -/

/-- The function `E_x e^{-σ}`, in `[0, ∞]`. -/
private noncomputable def hitPot (Q : Kernel (OnePoint S) (FellerPath S)) (σ : FellerPath S → WithTop ℝ≥0) (x : OnePoint S) : ℝ≥0∞ :=
  ∫⁻ ω, disc (σ ω) ∂Q x

/-- The function `E_x e^{-(h + σ ∘ θ_h)}`, in `[0, ∞]`. -/
private noncomputable def nextPot (Q : Kernel (OnePoint S) (FellerPath S)) (σ : FellerPath S → WithTop ℝ≥0) (h : ℝ≥0)
    (x : OnePoint S) : ℝ≥0∞ :=
  ∫⁻ ω, disc (h + σ (ω.shift h)) ∂Q x

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
private lemma hitPot_le_one (hQ : IsFellerFamily T Q) (x : OnePoint S) : hitPot Q σ x ≤ 1 := by
  have hQm := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1
  calc hitPot Q σ x ≤ ∫⁻ _, 1 ∂Q x := lintegral_mono fun _ ↦ disc_le_one _
    _ = 1 := by rw [lintegral_one, measure_univ]

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [BorelSpace (OnePoint S)] in
private lemma IsHittingVersion.measurable_hitPot (hσ : IsHittingVersion Q a σ) : Measurable (hitPot Q σ) :=
  (measurable_disc_comp hσ.measurable).lintegral_kernel

private lemma IsHittingVersion.measurable_next (hσ : IsHittingVersion Q a σ) (h : ℝ≥0) :
    Measurable fun ω : FellerPath S ↦ disc (h + σ (ω.shift h)) := by
  simp only [disc_add]
  exact ((measurable_disc_comp hσ.measurable).comp (measurable_shift h)).const_mul _

/-- The Markov property at the time `h`. -/
private lemma IsHittingVersion.nextPot_eq (hQ : IsFellerFamily T Q) (hσ : IsHittingVersion Q a σ) (h : ℝ≥0) (x : OnePoint S) :
    nextPot Q σ h x = disc h * ∫⁻ ω, hitPot Q σ (ω.1 h) ∂Q x := by
  have hm := measurable_disc_comp hσ.measurable
  have h1 := lintegral_eval_eq_shift hQ x h hm
  simp only [nextPot, hitPot, disc_add]
  rw [h1]
  exact lintegral_const_mul _ (hm.comp (measurable_shift h))

private lemma IsHittingVersion.nextPot_le (hQ : IsFellerFamily T Q) (hσ : IsHittingVersion Q a σ) (h : ℝ≥0) (x : OnePoint S) :
    nextPot Q σ h x ≤ hitPot Q σ x := by
  refine lintegral_mono_ae ?_
  filter_upwards [hσ.ae_eq x, Kallenberg.Internal.LocalTime.ae_shift hQ hσ.ae_eq_hit x h] with ω h1 h2
  rw [h1, h2]
  exact disc_anti (hit_le_add_hit_shift a ω h)

/-- By the strong Markov property at `σ`, a visit after the time `σ + h` is a visit after the time
`h`. -/
private lemma IsHittingVersion.mul_le_nextPot (hQ : IsFellerFamily T Q) (hσ : IsHittingVersion Q a σ) (h : ℝ≥0) (x : OnePoint S) :
    hitPot Q σ x * nextPot Q σ h a ≤ nextPot Q σ h x := by
  have h1 := hσ.lintegral_disc_mul_shift hQ x (hσ.measurable_next h)
  rw [hitPot, nextPot, ← h1]
  refine lintegral_mono_ae ?_
  filter_upwards [Kallenberg.Internal.LocalTime.ae_shift hQ hσ.ae_eq_hit x h,
    hσ.ae_shift hQ (Kallenberg.Internal.LocalTime.ae_shift hQ hσ.ae_eq_hit a h) x] with ω h2 h3
  cases ht : σ ω with
  | top => rw [disc_top, zero_mul]; exact zero_le
  | coe t =>
    rw [WithTop.untopD_coe, ← disc_add, h2, h3 t ht, shift_shift_comm ω t h]
    refine disc_anti ?_
    calc (h : WithTop ℝ≥0) + hit a (ω.shift h) ≤ h + (t + hit a ((ω.shift h).shift t)) :=
          add_le_add_right (hit_le_add_hit_shift a (ω.shift h) t) _
      _ = t + (h + hit a ((ω.shift h).shift t)) := add_left_comm _ _ _

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
private lemma IsHittingVersion.hitPot_self (hQ : IsFellerFamily T Q) (hσ : IsHittingVersion Q a σ)
    (hreg : ∀ᵐ ω ∂Q a, hit a ω = 0) : hitPot Q σ a = 1 := by
  have hQm := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1
  have h1 : ∀ᵐ ω ∂Q a, disc (σ ω) = 1 := by
    filter_upwards [hσ.ae_eq a, hreg] with ω h1 h2
    rw [h1, h2, disc_zero]
  rw [hitPot, lintegral_congr_ae h1, lintegral_one, measure_univ]

omit [SecondCountableTopology S] in
private lemma IsHittingVersion.hitPot_infty (hQ : IsFellerFamily T Q) (hσ : IsHittingVersion Q a σ) (ha : a ≠ OnePoint.infty) :
    hitPot Q σ OnePoint.infty = 0 := by
  have h1 : ∀ᵐ ω ∂Q OnePoint.infty, disc (σ ω) = 0 := by
    filter_upwards [hσ.ae_eq OnePoint.infty, (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).2 OnePoint.infty] with ω h1 h2
    have h3 : hit a ω = ⊤ := by
      by_contra hne
      obtain ⟨s, -, hs, -⟩ := hit_lt_iff.1 (lt_top_iff_ne_top.2 hne)
      have h4 := (Kallenberg.Internal.Feller.eq_infty_iff_terminalTime_le ω 0).1.1 h2
      exact ha (hs.symm.trans ((Kallenberg.Internal.Feller.eq_infty_iff_terminalTime_le ω s).1.2
        (h4.trans (WithTop.coe_le_coe.2 zero_le))))
    rw [h1, h3, disc_top]
  rw [hitPot, lintegral_congr_ae h1, lintegral_zero]

/-- If `a` is regular, the first visit after the time `h` tends to `0` with `h`, under `Q a`. -/
private lemma IsHittingVersion.tendsto_nextPot (hQ : IsFellerFamily T Q) (hσ : IsHittingVersion Q a σ)
    (hreg : ∀ᵐ ω ∂Q a, hit a ω = 0) : Tendsto (fun h ↦ nextPot Q σ h a) (𝓝[>] 0) (𝓝 1) := by
  have hQm := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1
  refine tendsto_of_seq_tendsto fun u hu ↦ ?_
  have hu0 : Tendsto u atTop (𝓝 0) := hu.mono_right nhdsWithin_le_nhds
  have hlim : ∀ᵐ ω ∂Q a, Tendsto (fun n ↦ disc (u n + σ (ω.shift (u n)))) atTop (𝓝 1) := by
    filter_upwards [hreg, ae_all_iff.2 fun n ↦ Kallenberg.Internal.LocalTime.ae_shift hQ hσ.ae_eq_hit a (u n)] with ω h0 hω
    refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ Eventually.of_forall fun n ↦ (disc_le_one _).trans_lt hc⟩
    have h1 : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, c < disc t := by
      have h2 : Tendsto (fun t : ℝ≥0 ↦ disc t) (𝓝[>] 0) (𝓝 (disc (0 : ℝ≥0))) :=
        continuous_disc_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact h2.eventually (lt_mem_nhds (hc.trans_eq disc_zero.symm))
    obtain ⟨ε, hε, hε0⟩ := (h1.and self_mem_nhdsWithin).exists
    obtain ⟨s, hs0, hs, hsε⟩ := hit_lt_iff.1 (h0.trans_lt (WithTop.coe_lt_coe.2 hε0) : hit a ω < (ε : WithTop ℝ≥0))
    filter_upwards [hu0.eventually (gt_mem_nhds hs0)] with n hn
    refine hε.trans_le (disc_anti ?_)
    rw [hω n]
    have h3 : hit a (ω.shift (u n)) ≤ ((s - u n : ℝ≥0) : WithTop ℝ≥0) := by
      refine hit_le (tsub_pos_of_lt hn) ?_
      rw [Kallenberg.Internal.Feller.fellerShift_apply, tsub_add_cancel_of_le hn.le, hs]
    refine (add_le_add_right h3 _).trans ?_
    rw [← WithTop.coe_add, add_tsub_cancel_of_le hn.le]
    exact hsε.le
  have h := tendsto_lintegral_of_dominated_convergence (μ := Q a) (fun _ ↦ 1) (fun n ↦ hσ.measurable_next (u n))
    (fun n ↦ ae_of_all _ fun ω ↦ disc_le_one _) (by rw [lintegral_one, measure_univ]; exact ENNReal.one_ne_top) hlim
  rwa [lintegral_one, measure_univ] at h

/-- For a regular point `a`, the function `E_x e^{-τ_a}` is uniformly `1`-excessive. -/
private lemma IsHittingVersion.isUniformlyExcessive (hQ : IsFellerFamily T Q) (hσ : IsHittingVersion Q a σ)
    (ha : a ≠ OnePoint.infty) (hreg : ∀ᵐ ω ∂Q a, hit a ω = 0) :
    IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) 1 fun x ↦ (hitPot Q σ x).toReal := by
  have hQm := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1
  have hfin (x : OnePoint S) : hitPot Q σ x ≠ ∞ := ((hitPot_le_one hQ x).trans_lt ENNReal.one_lt_top).ne
  have hf1 (x : OnePoint S) : (hitPot Q σ x).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (hitPot_le_one hQ x)
  have hm := hσ.measurable_hitPot
  let K : ℝ≥0 → OnePoint S → ℝ := fun h x ↦ (∫⁻ ω, hitPot Q σ (ω.1 h) ∂Q x).toReal
  have hK (h : ℝ≥0) (x : OnePoint S) : killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) h
      (fun x ↦ (hitPot Q σ x).toReal) x = K h x := by
    rw [killedTransition_eq_integral_eval (by rw [hσ.hitPot_infty hQ ha, ENNReal.toReal_zero]) h x]
    exact integral_toReal (hm.comp (Kallenberg.Internal.Feller.measurable_fellerPath_eval h)).aemeasurable
      (ae_of_all _ fun ω ↦ (hfin _).lt_top)
  have hK1 (h : ℝ≥0) (x : OnePoint S) : K h x ≤ 1 := by
    refine ENNReal.toReal_mono ENNReal.one_ne_top ?_
    calc ∫⁻ ω, hitPot Q σ (ω.1 h) ∂Q x ≤ ∫⁻ _, 1 ∂Q x := lintegral_mono fun ω ↦ hitPot_le_one hQ _
      _ = 1 := by rw [lintegral_one, measure_univ]
  have hg (h : ℝ≥0) (x : OnePoint S) : (nextPot Q σ h x).toReal = Real.exp (-(((1 : ℝ≥0) : ℝ) * h)) * K h x := by
    rw [hσ.nextPot_eq hQ, ENNReal.toReal_mul, disc_coe, ENNReal.toReal_ofReal (Real.exp_pos _).le, NNReal.coe_one]
  have hgf (h : ℝ≥0) (x : OnePoint S) : (nextPot Q σ h x).toReal ≤ (hitPot Q σ x).toReal :=
    ENNReal.toReal_mono (hfin x) (hσ.nextPot_le hQ h x)
  refine ⟨hm.ennreal_toReal, ⟨1, fun x ↦ ?_⟩, fun h x ↦ ?_, fun h x ↦ ?_, ?_⟩
  · rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact hf1 x
  · rw [hK, ← hg]
    exact ENNReal.toReal_nonneg
  · rw [hK, ← hg]
    exact hgf h x
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have h1 : Tendsto (fun h ↦ (nextPot Q σ h a).toReal) (𝓝[>] 0) (𝓝 1) :=
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp (hσ.tendsto_nextPot hQ hreg)
    have h2 : Tendsto (fun h : ℝ≥0 ↦ Real.exp (-(((1 : ℝ≥0) : ℝ) * h))) (𝓝[>] 0) (𝓝 1) := by
      have h3 : Continuous fun h : ℝ≥0 ↦ Real.exp (-(((1 : ℝ≥0) : ℝ) * h)) := by fun_prop
      have h4 := h3.tendsto 0
      simp only [NNReal.coe_zero, mul_zero, neg_zero, Real.exp_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    filter_upwards [h1.eventually (lt_mem_nhds (show 1 - ε / 2 < 1 by linarith)),
      h2.eventually (lt_mem_nhds (show 1 - ε / 2 < 1 by linarith))] with h h3 h4 x
    have h5 : (hitPot Q σ x).toReal * (nextPot Q σ h a).toReal ≤ (nextPot Q σ h x).toReal := by
      rw [← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (((hσ.nextPot_le hQ h x).trans_lt (hfin x).lt_top).ne) (hσ.mul_le_nextPot hQ h x)
    have h6 := hgf h x
    have h7 := hf1 x
    have h8 := hK1 h x
    have h9 : 0 ≤ (hitPot Q σ x).toReal := ENNReal.toReal_nonneg
    have h10 : 0 ≤ K h x := ENNReal.toReal_nonneg
    have h11 : Real.exp (-(((1 : ℝ≥0) : ℝ) * h)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    rw [hK, Real.dist_eq, abs_lt]
    rw [hg h x] at h5 h6
    have h12 := mul_nonneg h9 (sub_nonneg.2 h3.le)
    have h13 := mul_nonneg h10 (sub_nonneg.2 h11)
    have h14 := mul_nonneg h10 (sub_nonneg.2 h4.le)
    have h15 := mul_nonneg (sub_nonneg.2 h7) hε.le
    have h16 := mul_nonneg (sub_nonneg.2 h8) hε.le
    constructor <;> nlinarith

/-! ### The functional vanishes until the first visit -/

/-- If the `1`-potential of a perfect functional `L` is `E_x e^{-σ}`, then `L` vanishes on `[0, σ]`,
under every law. It is stated for a version `R` of `L` with regular paths. -/
private lemma IsHittingVersion.ae_eq_zero_of_le (hQ : IsFellerFamily T Q) (hσ : IsHittingVersion Q a σ) {L R : ℝ≥0 → FellerPath S → ℝ}
    (hL : IsPerfectAdditiveFunctional Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1) L)
    (hpot : ∀ x, additivePotential Q L 1 x = hitPot Q σ x) (ha1 : hitPot Q σ a = 1) (hRm : ∀ t, Measurable (R t))
    (hRr : ∀ ω, R 0 ω = 0 ∧ Monotone (fun t ↦ R t ω) ∧ Continuous fun t ↦ R t ω)
    (hRL : ∀ ω, L 0 ω = 0 → Monotone (fun t ↦ L t ω) → Continuous (fun t ↦ L t ω) → ∀ t, R t ω = L t ω) (x : OnePoint S) :
    ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ ω → R t ω = 0 := by
  let D : FellerPath S → ℝ≥0∞ := fun ω ↦ ∫⁻ t : ℝ≥0, disc t ∂pathMeasure (fun t ↦ R t ω)
  have hdm : Measurable fun t : ℝ≥0 ↦ disc t := continuous_disc_coe.measurable
  have hDm : Measurable D := measurable_lintegral_pathMeasure (fun ω ↦ (hRr ω).2.1) hRm
    (g := fun p : ℝ≥0 × FellerPath S ↦ disc p.1) (hdm.comp measurable_fst)
  have hreg (y : OnePoint S) : ∀ᵐ ω ∂Q y, L 0 ω = 0 ∧ Monotone (fun t ↦ L t ω) ∧ Continuous fun t ↦ L t ω := by
    filter_upwards [hL.ae_zero y, hL.ae_monotone y, hL.ae_continuous y] with ω h0 hm hc
    exact ⟨h0, hm, hc⟩
  have hDE (y : OnePoint S) : ∫⁻ ω, D ω ∂Q y = hitPot Q σ y := by
    rw [← hpot, additivePotential_eq_of_regular_version hRL hreg 1 y]
    simp only [additivePotential, D, disc_coe, NNReal.coe_one]
  have hsplit : ∀ᵐ ω ∂Q x, ∀ s : ℝ≥0,
      D ω = ∫⁻ t in Set.Iic s, disc t ∂pathMeasure (fun t ↦ R t ω) + disc s * D (ω.shift s) := by
    filter_upwards [hreg x, ae_forall_add_of_isPerfectAdditiveFunctional hQ hL x] with ω h hadd s
    have hR := hRL ω h.1 h.2.1 h.2.2
    have hs (t : ℝ≥0) : L t (ω.shift s) = L (s + t) ω - L s ω := by rw [hadd s t]; ring
    have hRs := hRL (ω.shift s) (by simp [hs])
      (fun u v huv ↦ by
        simp only [hs]
        exact sub_le_sub_right (h.2.1 (add_le_add_right huv s)) _)
      (by
        simp only [hs]
        exact (h.2.2.comp (continuous_const.add continuous_id)).sub continuous_const)
    have hfun : (fun t ↦ R t (ω.shift s)) = fun t ↦ R (s + t) ω - R s ω := funext fun t ↦ by rw [hRs, hs, hR, hR]
    have h1 := lintegral_pathMeasure_shift (hRr ω).2.1 (hRr ω).2.2 s hdm
    have h2 : disc s * D (ω.shift s) = ∫⁻ t in Set.Ioi s, disc t ∂pathMeasure (fun t ↦ R t ω) := by
      rw [← h1]
      simp only [D, hfun, WithTop.coe_add, disc_add]
      exact (lintegral_const_mul _ hdm).symm
    rw [h2, ← Set.compl_Iic]
    exact (lintegral_add_compl _ measurableSet_Iic).symm
  have hfin : ∫⁻ ω, D ω ∂Q x ≠ ∞ := by
    rw [hDE]
    exact ((hitPot_le_one hQ x).trans_lt ENNReal.one_lt_top).ne
  have hint : ∫⁻ ω, disc (σ ω) * D (ω.shift ((σ ω).untopD 0)) ∂Q x = ∫⁻ ω, D ω ∂Q x := by
    rw [hσ.lintegral_disc_mul_shift hQ x hDm, hDE, hDE, ha1, mul_one]
    rfl
  have hle : (fun ω ↦ disc (σ ω) * D (ω.shift ((σ ω).untopD 0))) ≤ᵐ[Q x] D := by
    filter_upwards [hsplit] with ω hω
    cases h : σ ω with
    | top => rw [disc_top, zero_mul]; exact zero_le
    | coe s => rw [WithTop.untopD_coe, hω s]; exact le_add_self
  have heq := ae_eq_of_ae_le_of_lintegral_le hle (hint ▸ hfin) hDm.aemeasurable hint.ge
  filter_upwards [heq, hsplit, ae_lt_top hDm hfin] with ω h1 h2 h3 t ht
  have h4 : ∫⁻ u in Set.Iic t, disc u ∂pathMeasure (fun t ↦ R t ω) = 0 := by
    cases h : σ ω with
    | top =>
      simp only [h, disc_top, zero_mul] at h1
      exact le_antisymm ((setLIntegral_le_lintegral _ _).trans h1.ge) zero_le
    | coe s =>
      simp only [h, WithTop.untopD_coe] at h1
      have h5 := h2 s
      rw [h1] at h5
      have h6 : ∫⁻ u in Set.Iic s, disc u ∂pathMeasure (fun t ↦ R t ω) = 0 :=
        (ENNReal.add_left_inj h3.ne).1 (h5.symm.trans (zero_add _).symm)
      rw [h] at ht
      exact le_antisymm ((lintegral_mono_set (Set.Iic_subset_Iic.2 (WithTop.coe_le_coe.1 ht))).trans h6.le) zero_le
  have h5 : disc t * pathMeasure (fun t ↦ R t ω) (Set.Iic t) = 0 := by
    refine le_antisymm (le_trans ?_ h4.le) zero_le
    rw [← setLIntegral_const]
    exact setLIntegral_mono hdm fun u hu ↦ disc_anti (WithTop.coe_le_coe.2 hu)
  have h6 := measure_mono_null (Set.Ioc_subset_Iic_self (a := 0)) ((mul_eq_zero.1 h5).resolve_left (disc_coe_ne_zero t))
  rw [(Kallenberg.Internal.Compensator.pathMeasure_spec (hRr ω).2.1 (hRr ω).2.2.isRightContinuous).1 0 t, (hRr ω).1, sub_zero,
    ENNReal.ofReal_eq_zero] at h6
  exact le_antisymm h6 ((hRr ω).1.symm.trans_le ((hRr ω).2.1 zero_le))

/-- The same after every fixed time `q`, with the hitting time of `a` itself. -/
private lemma IsHittingVersion.ae_shift_eq_zero_of_le (hQ : IsFellerFamily T Q) (hσ : IsHittingVersion Q a σ)
    {R : ℝ≥0 → FellerPath S → ℝ} (hRm : ∀ t, Measurable (R t))
    (hRr : ∀ ω, R 0 ω = 0 ∧ Monotone (fun t ↦ R t ω) ∧ Continuous fun t ↦ R t ω)
    (h0 : ∀ x, ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ ω → R t ω = 0) (x : OnePoint S) (q : ℝ≥0) :
    ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ hit a (ω.shift q) → R t (ω.shift q) = 0 := by
  have hpq (ω : FellerPath S) : (∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ ω → R t ω = 0) ↔
      ∀ n : ℕ, R ((min (σ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopD 0) ω = 0 := by
    have hmin (n : ℕ) : (((min (σ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopD 0 : ℝ≥0) : WithTop ℝ≥0) =
        min (σ ω) ((n : ℝ≥0) : WithTop ℝ≥0) := by
      obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1
        (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right (σ ω) ((n : ℝ≥0) : WithTop ℝ≥0)))
      rw [← hc, WithTop.untopD_coe]
    refine ⟨fun h n ↦ h _ ((hmin n).trans_le (min_le_left _ _)), fun h t ht ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge t
    have h1 : t ≤ (min (σ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopD 0 := by
      rw [← WithTop.coe_le_coe, hmin]
      exact le_min ht (WithTop.coe_le_coe.2 hn)
    exact le_antisymm (((hRr ω).2.1 h1).trans (h n).le) ((hRr ω).1.symm.trans_le ((hRr ω).2.1 zero_le))
  have hmeas : MeasurableSet {ω | ∀ n : ℕ, R ((min (σ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopD 0) ω = 0} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun n ↦ ?_
    have h1 : Measurable (Function.uncurry R) := measurable_uncurry_of_continuous_of_measurable (fun ω ↦ (hRr ω).2.2) hRm
    exact (h1.comp (((hσ.measurable.min measurable_const).untopD 0).prodMk measurable_id)) (measurableSet_singleton 0)
  have hN := measure_preimage_shift_eq_zero_of_isMarkovFamily (isMarkovFamily_and_isTerminalTime_of_isFellerFamily hQ).1
    hmeas.compl (fun y ↦ ae_iff.1 ((h0 y).mono fun ω hω ↦ (hpq ω).1 hω)) x q
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN, Kallenberg.Internal.LocalTime.ae_shift hQ hσ.ae_eq_hit x q] with ω h1 h2
  rw [← h2]
  exact (hpq _).2 (not_not.1 h1)

end Markov

/-! ### The support of the measure of a path -/

/-- If a nondecreasing continuous path is constant on every interval from a rational time which
contains no point of `V`, then its measure is supported by the closure of `V`. -/
private lemma support_pathMeasure_subset_closure {y : ℝ≥0 → ℝ} (hm : Monotone y) (hc : Continuous y) {V : Set ℝ≥0}
    (h : ∀ (q : ℚ≥0) (r : ℝ≥0), (q : ℝ≥0) < r → (∀ s ∈ Set.Ioo (q : ℝ≥0) r, s ∉ V) → y r = y q) :
    (pathMeasure y).support ⊆ closure V := by
  intro u hu
  by_contra hcl
  have hU : (closure V)ᶜ ∈ 𝓝 u := isClosed_closure.isOpen_compl.mem_nhds hcl
  obtain ⟨r, hur, hr⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (mem_nhdsWithin_of_mem_nhds hU)
  have hrV {s : ℝ≥0} (h1 : u ≤ s) (h2 : s < r) : s ∉ V := fun hs ↦ hr ⟨h1, h2⟩ (subset_closure hs)
  have key : ∃ q : ℚ≥0, (q : ℝ≥0) < r ∧ (∀ s ∈ Set.Ioo (q : ℝ≥0) r, s ∉ V) ∧
      ∃ W ∈ 𝓝 u, W ⊆ {0} ∪ Set.Ioc (q : ℝ≥0) r := by
    rcases eq_or_ne u 0 with rfl | hu0
    · refine ⟨0, by simpa using hur, fun s hs ↦ hrV zero_le hs.2, Set.Iio r, Iio_mem_nhds hur, fun s hs ↦ ?_⟩
      rcases eq_or_ne s 0 with rfl | hs0
      · exact Or.inl rfl
      · exact Or.inr ⟨by simpa using pos_iff_ne_zero.2 hs0, le_of_lt hs⟩
    · obtain ⟨l, hlu, hl⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' (pos_iff_ne_zero.2 hu0)).1 (mem_nhdsWithin_of_mem_nhds hU)
      obtain ⟨q, hlq, hqu⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hlu)
      lift q to ℚ≥0 using by exact_mod_cast l.coe_nonneg.trans hlq.le
      have hlq' : l < (q : ℝ≥0) := by exact_mod_cast hlq
      have hqu' : (q : ℝ≥0) < u := by exact_mod_cast hqu
      refine ⟨q, hqu'.trans hur, fun s hs ↦ ?_, Set.Ioo (q : ℝ≥0) r, Ioo_mem_nhds hqu' hur, fun s hs ↦ Or.inr ⟨hs.1, hs.2.le⟩⟩
      rcases le_total s u with hsu | hus
      · exact fun hsV ↦ hl ⟨hlq'.trans hs.1, hsu⟩ (subset_closure hsV)
      · exact hrV hus hs.2
  obtain ⟨q, hqr, hq, W, hW, hWs⟩ := key
  refine Measure.notMem_support_iff_exists.2 ⟨W, hW, measure_mono_null hWs (measure_union_null
    (Kallenberg.Internal.StochasticCalculus.pathMeasure_singleton_zero hm hc.isRightContinuous) ?_)⟩ hu
  rw [(Kallenberg.Internal.Compensator.pathMeasure_spec hm hc.isRightContinuous).1 q r, h q r hqr hq, sub_self, ENNReal.ofReal_zero]

/-! ### Existence of a local time at a regular point -/

section Existence

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]

/-- There is a decreasing sequence of open neighbourhoods of a point of `S ∪ {∞}` whose closures
shrink to this point. -/
private lemma exists_ball_family (a : OnePoint S) :
    ∃ B : ℕ → Set (OnePoint S), (∀ n, IsOpen (B n)) ∧ Antitone B ∧ (∀ n, a ∈ B n) ∧
      ∀ y : ℕ → OnePoint S, (∀ n, y n ∈ closure (B n)) → Tendsto y atTop (𝓝 a) := by
  have hPol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  let _ : MetricSpace (OnePoint S) := TopologicalSpace.metrizableSpaceMetric (OnePoint S)
  refine ⟨fun n ↦ Metric.ball a (1 / ((n : ℝ) + 1)), fun n ↦ Metric.isOpen_ball,
    fun n m hnm ↦ Metric.ball_subset_ball (Nat.one_div_le_one_div hnm), fun n ↦ Metric.mem_ball_self Nat.one_div_pos_of_nat,
    fun y hy ↦ ?_⟩
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
  exact Metric.mem_closedBall.1 (Metric.closure_ball_subset_closedBall (hy n))

variable [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

private lemma exists_isHittingVersion (hQ : IsFellerFamily T Q) (a : S)
    (hreg : IsRegularForItself Q (fun t (ω : FellerPath S) ↦ ω.1 t) (a : OnePoint S)) :
    ∃ σ, IsHittingVersion Q (a : OnePoint S) σ := by
  obtain ⟨B, hBo, hBa, hBm, hBc⟩ := exists_ball_family (a : OnePoint S)
  refine ⟨fellerHittingTimeSup B, isStoppingTime_fellerHittingTimeSup_of_isOpen hBo, fun ν _ ↦
    ae_eq_hittingPos_singleton_of_isRegularForItself hQ a hreg ν hBo hBa hBm hBc, fun x ↦ ?_⟩
  have h := ae_eval_fellerHittingTimeSup_eq hQ a (Measure.dirac x) hBo hBa hBm hBc
  rwa [Measure.dirac_bind Q.measurable] at h

/-- [kallenberg2021], Theorem 29.24 (i), second half: if `a ∈ S` is regular for itself, then a
Feller process has a local time at `a`, whose `1`-potential is `E_x e^{-τ_a}`, with `e^{-∞} = 0`. -/
theorem exists_isAdditiveLocalTime_of_isRegularForItself (hQ : IsFellerFamily T Q) (a : S)
    (hreg : IsRegularForItself Q (fun t (ω : FellerPath S) ↦ ω.1 t) (a : OnePoint S)) :
    ∃ L : ℝ≥0 → FellerPath S → ℝ, IsAdditiveLocalTime Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1)
        (fun t ω ↦ ω.1 t) (a : OnePoint S) L ∧
      ∀ x, additivePotential Q L 1 x = ∫⁻ ω, ENNReal.ofReal
        (ENNReal.expNeg (timeToENNReal (hittingPos (fun t (ω : FellerPath S) ↦ ω.1 t) {(a : OnePoint S)} ω))) ∂Q x := by
  obtain ⟨σ, hσ⟩ := exists_isHittingVersion hQ a hreg
  obtain ⟨L, hL, hpot⟩ := exists_isPerfectAdditiveFunctional_of_isUniformlyExcessive hQ one_pos
    (hσ.isUniformlyExcessive hQ (OnePoint.coe_ne_infty a) hreg)
  have hpot' (x : OnePoint S) : additivePotential Q L 1 x = hitPot Q σ x := by
    rw [hpot x, ENNReal.ofReal_toReal ((hitPot_le_one hQ x).trans_lt ENNReal.one_lt_top).ne]
  have ha1 := hσ.hitPot_self hQ hreg
  obtain ⟨R, hRm, hRr, hRL⟩ := exists_measurable_regular_version fun t ↦ (hL.adapted t).mono ((fellerFiltration S).le t) le_rfl
  have h0 := hσ.ae_eq_zero_of_le hQ hL hpot' ha1 hRm hRr hRL
  refine ⟨L, ⟨hL, fun x ↦ ?_, fun hz ↦ ?_⟩, fun x ↦ ?_⟩
  · filter_upwards [hL.ae_zero x, hL.ae_monotone x, hL.ae_continuous x, ae_forall_add_of_isPerfectAdditiveFunctional hQ hL x,
      ae_all_iff.2 fun q : ℚ≥0 ↦ hσ.ae_shift_eq_zero_of_le hQ hRm hRr h0 x q] with ω hz hm hc hadd hω
    refine support_pathMeasure_subset_closure hm hc fun q r hqr hV ↦ ?_
    have hs (t : ℝ≥0) : L t (ω.shift q) = L (q + t) ω - L q ω := by rw [hadd q t]; ring
    have hRs := hRL (ω.shift q) (by simp [hs])
      (fun u v huv ↦ by
        simp only [hs]
        exact sub_le_sub_right (hm (add_le_add_right huv _)) _)
      (by
        simp only [hs]
        exact (hc.comp (continuous_const.add continuous_id)).sub continuous_const)
    have h1 : ((r - q : ℝ≥0) : WithTop ℝ≥0) ≤ hit (a : OnePoint S) (ω.shift q) := by
      by_contra hlt
      obtain ⟨s, hs0, hsa, hsr⟩ := hit_lt_iff.1 (not_le.1 hlt)
      rw [Kallenberg.Internal.Feller.fellerShift_apply] at hsa
      exact hV (s + q) ⟨lt_add_of_pos_left _ hs0, lt_tsub_iff_right.1 (WithTop.coe_lt_coe.1 hsr)⟩ hsa
    have h2 := hω q _ h1
    rw [hRs, hs, add_tsub_cancel_of_le hqr.le] at h2
    exact sub_eq_zero.1 h2
  · have h1 : additivePotential Q L 1 a = 0 := by
      rw [additivePotential, lintegral_congr_ae (g := fun _ ↦ 0), lintegral_zero]
      filter_upwards [hz a] with ω hω
      rw [show (fun t ↦ L t ω) = fun _ ↦ 0 from funext hω, Kallenberg.Internal.StochasticCalculus.pathMeasure_const, lintegral_zero_measure]
    rw [hpot', ha1] at h1
    exact one_ne_zero h1
  · rw [hpot']
    refine lintegral_congr_ae ?_
    filter_upwards [hσ.ae_eq x] with ω hω
    rw [hω]
    rfl

/-- [kallenberg2021], Theorem 29.24 (i) (Blumenthal and Getoor): a Feller process has a local time
at the point `a ∈ S` iff `a` is regular for itself. -/
theorem exists_isAdditiveLocalTime_iff_isRegularForItself (hQ : IsFellerFamily T Q) (a : S) :
    (∃ L : ℝ≥0 → FellerPath S → ℝ, IsAdditiveLocalTime Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1)
        (fun t ω ↦ ω.1 t) (a : OnePoint S) L) ↔
      IsRegularForItself Q (fun t (ω : FellerPath S) ↦ ω.1 t) (a : OnePoint S) :=
  ⟨fun ⟨_, hL⟩ ↦ isRegularForItself_of_isAdditiveLocalTime hQ hL,
    fun hreg ↦ (exists_isAdditiveLocalTime_of_isRegularForItself hQ a hreg).imp fun _ h ↦ h.1⟩

end Existence

end Kallenberg.Internal.LocalTime
