/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Internal.Feller.EscapeTimes
public import Kallenberg.Internal.Feller.CharacteristicOperatorFormula
public import Kallenberg.Internal.Feller.DynkinFormula
public import Kallenberg.Internal.Feller.LocalOperatorChecks
public import Kallenberg.Internal.Feller.StrongMarkovProperty

/-! # Auxiliary results ([kallenberg2021], 17.24: continuity before the terminal time and locality)

Lemmas for the proofs of the statements of `Kallenberg.Feller.Diffusion`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty ContDiff

namespace Kallenberg.Internal.Feller

/-! ### Continuity of a path from its small escapes -/

section Deterministic

variable {S : Type*} [MetricSpace S]

/-- Step for [kallenberg2021], Theorem 17.24: let `D` be a dense set of times. Suppose that for
every `q ∈ D` and every `n`, the path restarted at time `q`, if it leaves the closed ball of radius
`1 / (n + 1)` around `x q ∈ S` at a time when it is still in `S`, is in this closed ball at that
time. Then the path is continuous on `[0, ζ)`. -/
theorem continuousOn_of_dist_escapeTime_shift_le [LocallyCompactSpace S] (x : FellerPath S) {D : Set ℝ≥0} (hD : Dense D)
    (hx : ∀ q ∈ D, ∀ (n : ℕ) (v : ℝ≥0), escapeTime (1 / ((n : ℝ) + 1)) (x.shift q).1 = v →
      ∀ a b : S, x.1 q = a → x.1 (v + q) = b → dist b a ≤ 1 / ((n : ℝ) + 1)) :
    ContinuousOn x.1 {t : ℝ≥0 | (t : WithTop ℝ≥0) < terminalTime x.1} := by
  intro t ht
  refine ContinuousAt.continuousWithinAt (continuousAt_iff_continuous_left'_right'.2 ⟨?_, x.2.isCadlag.isRightContinuous t⟩)
  rcases eq_or_ne t 0 with rfl | h0
  · have hempty : Set.Iio (0 : ℝ≥0) = ∅ := Set.eq_empty_of_forall_notMem fun u hu ↦ not_lt.2 zero_le (Set.mem_Iio.1 hu)
    rw [ContinuousWithinAt, hempty, nhdsWithin_empty]
    exact tendsto_bot
  have htpos : 0 < t := pos_iff_ne_zero.2 h0
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
  obtain ⟨l, hl⟩ := x.2.isCadlag.tendsto_nhdsLT t
  have hlne : l ≠ OnePoint.infty := by
    rw [← leftLim_eq_of_tendsto hl]
    exact (eq_infty_iff_terminalTime_le x t).2 ht
  have htne : x.1 t ≠ OnePoint.infty := fun h ↦ not_le_of_gt ht ((eq_infty_iff_terminalTime_le x t).1.1 h)
  obtain ⟨c, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hlne
  obtain ⟨b, hb⟩ := (OnePoint.ne_infty_iff_exists.1 htne).imp fun _ ↦ Eq.symm
  suffices hbc : b = c by
    unfold ContinuousWithinAt
    rw [hb, hbc]
    exact hl
  by_contra hbc
  have hd : 0 < dist b c := dist_pos.2 hbc
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < dist b c / 3 by positivity)
  set h : ℝ := 1 / ((n : ℝ) + 1) with hh_def
  have hh : 0 < h := by positivity
  have hU : ((↑) : S → OnePoint S) '' Metric.ball c (h / 2) ∈ 𝓝 (c : OnePoint S) :=
    (OnePoint.isOpenMap_coe _ Metric.isOpen_ball).mem_nhds ⟨c, Metric.mem_ball_self (half_pos hh), rfl⟩
  obtain ⟨s, hst, hs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' htpos).1 (hl hU)
  obtain ⟨q, hqD, hsq, hqt⟩ := hD.exists_between (Set.mem_Iio.1 hst)
  obtain ⟨a, ha, haq⟩ := hs ⟨hsq, hqt⟩
  rw [Metric.mem_ball] at ha
  have hba : h < dist b a := by
    have h1 := dist_triangle b a c
    linarith
  have hsh0 : (x.shift q).1 0 = (a : OnePoint S) := by rw [fellerShift_apply, zero_add, haq]
  have hesc : escapeTime h (x.shift q).1 = ((t - q : ℝ≥0) : WithTop ℝ≥0) := by
    rw [(escapeTime_spec a hh.le).1 _ hsh0]
    refine le_antisymm (sInf_le ⟨t - q, ?_, rfl⟩) (le_sInf ?_)
    · rintro ⟨z, hz, hzt⟩
      rw [fellerShift_apply, tsub_add_cancel_of_le hqt.le, hb] at hzt
      rw [OnePoint.coe_injective hzt, Metric.mem_closedBall] at hz
      exact not_le_of_gt hba hz
    · rintro _ ⟨u, hu, rfl⟩
      refine WithTop.coe_le_coe.2 (tsub_le_iff_right.2 ?_)
      by_contra hlt
      obtain ⟨z, hz, hzu⟩ := hs ⟨hsq.trans_le le_add_self, not_le.1 hlt⟩
      refine hu ⟨z, ?_, hzu⟩
      rw [Metric.mem_ball] at hz
      rw [Metric.mem_closedBall]
      have h1 := dist_triangle_right z a c
      linarith
  have hfin := hx q hqD n (t - q) hesc a b haq.symm (by rw [tsub_add_cancel_of_le hqt.le, hb])
  exact not_le_of_gt hba hfin

end Deterministic

/-! ### The Markov property at a fixed time -/

section Shift

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

/-- The Markov property at a fixed time `q`, for null events: if an event `B` is null under `P_z`
for every `z ∈ S ∪ {∞}`, then the path restarted at time `q` is almost surely outside `B`, under
`P_ν` for every initial law `ν`. -/
theorem ae_shift_notMem_of_forall_measure_eq_zero (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    (q : ℝ≥0) {B : Set (FellerPath S)} (hB : MeasurableSet B) (hB0 : ∀ z, Q z B = 0) : ∀ᵐ x ∂ν.bind Q, x.shift q ∉ B := by
  have hP := (isFellerProcess_canonical hQ ν).1
  have hτ : IsStoppingTime (fellerFiltration S) fun _ ↦ (q : WithTop ℝ≥0) := isStoppingTime_const _ q
  have hG : hτ.ambientSpace ≤ (inferInstance : MeasurableSpace (FellerPath S)) := fun _ h ↦ h.1
  have hξ : Measurable (B.indicator (1 : FellerPath S → ℝ≥0∞)) := measurable_one.indicator hB
  have hshift : Measurable fun x : FellerPath S ↦ x.shift q := measurable_fellerPath_shift_comp measurable_const
  have h := condLExp_comp_fellerShift_ae_eq hQ ν hτ (σ := fun _ ↦ q) (fun _ _ ↦ rfl) hξ
  have huniv : {x : FellerPath S | (q : WithTop ℝ≥0) ≠ ⊤} = Set.univ := Set.eq_univ_of_forall fun _ ↦ WithTop.coe_ne_top
  rw [huniv, Set.indicator_univ] at h
  have h1 : ∫⁻ x, B.indicator (1 : FellerPath S → ℝ≥0∞) (x.shift q) ∂ν.bind Q = 0 := by
    rw [← lintegral_condLExp hG]
    refine (lintegral_congr_ae (h.mono fun x hx ↦ (hx WithTop.coe_ne_top).trans ?_)).trans lintegral_zero
    rw [lintegral_indicator_one hB, hB0]
  filter_upwards [(lintegral_eq_zero_iff (hξ.comp hshift)).1 h1] with x hx hmem
  simp only [Function.comp_apply, Set.indicator_of_mem hmem, Pi.one_apply, Pi.zero_apply, one_ne_zero] at hx

end Shift

/-! ### Escapes from small balls -/

section EscapeEvent

variable {S : Type*} [MetricSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace (OnePoint S)]
  [BorelSpace (OnePoint S)]

/-- The event that the path is in `S` at time `0` and at its escape time `τ_h`, at a distance
greater than `h`. -/
private def farEscape (h : ℝ) : Set (FellerPath S) :=
  (fun y : FellerPath S ↦ (y.1 0, y.1 ((escapeTime h y.1).untopD 0))) ⁻¹'
    (Prod.map ((↑) : S → OnePoint S) ((↑) : S → OnePoint S) '' {p : S × S | h < dist p.2 p.1})

private lemma measurableSet_farEscape {h : ℝ} (hh : 0 < h) : MeasurableSet (farEscape (S := S) h) := by
  have hsc : SecondCountableTopology (OnePoint S) := Kallenberg.Internal.Measure.secondCountableTopology_onePoint S
  have hU : IsOpen {p : S × S | h < dist p.2 p.1} := isOpen_lt continuous_const (continuous_snd.dist continuous_fst)
  have hV := (OnePoint.isOpenMap_coe (X := S)).prodMap (OnePoint.isOpenMap_coe (X := S)) _ hU
  exact ((measurable_fellerPath_eval 0).prodMk (measurable_fellerPath_eval_comp
    (measurable_untopD_of_isStoppingTime (isStoppingTime_escapeTime hh)))) hV.measurableSet

end EscapeEvent

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth test function around `x`: for positive `h`, `ε` and `m`, there is `f ∈ Ĉ^∞` with values
`≥ 0`, equal to `0` on the ball of radius `h + ε / 2` around `x`, and to `1` at the points at
distance between `h + ε` and `m` from `x`. -/
theorem exists_smooth_annulus (x : E) {h ε m : ℝ} (hh : 0 < h) (hε : 0 < ε) (hm : 0 < m) :
    ∃ f ∈ smoothCompactSupport E, (∀ y, 0 ≤ f y) ∧ (∀ y ∈ Metric.ball x (h + ε / 2), f y = 0) ∧
      ∀ y, h + ε ≤ dist y x → dist y x ≤ m → f y = 1 := by
  let χ₁ : ContDiffBump x := { rIn := h + ε / 2, rOut := h + ε, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let χ₂ : ContDiffBump x := { rIn := m, rOut := m + 1, rIn_pos := hm, rIn_lt_rOut := by linarith }
  have hsm : ContDiff ℝ ∞ fun y ↦ (1 - χ₁ y) * χ₂ y := (contDiff_const.sub χ₁.contDiff).mul χ₂.contDiff
  have hcs : HasCompactSupport fun y ↦ (1 - χ₁ y) * χ₂ y := χ₂.hasCompactSupport.mul_left (f := fun y ↦ 1 - χ₁ y)
  refine ⟨⟨⟨_, hsm.continuous⟩, hcs.is_zero_at_infty⟩, ⟨hsm, hcs⟩, fun y ↦ ?_, fun y hy ↦ ?_, fun y h1 h2 ↦ ?_⟩
  · exact mul_nonneg (sub_nonneg.2 χ₁.le_one) χ₂.nonneg
  · change (1 - χ₁ y) * χ₂ y = 0
    rw [χ₁.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), sub_self, zero_mul]
  · change (1 - χ₁ y) * χ₂ y = 1
    rw [χ₁.zero_of_le_dist h1, χ₂.one_of_mem_closedBall h2, sub_zero, one_mul]

variable [MeasurableSpace (OnePoint E)] [BorelSpace (OnePoint E)] {T : ℝ≥0 → C₀(E, ℝ) →L[ℝ] C₀(E, ℝ)}
  {Q : Kernel (OnePoint E) (FellerPath E)}

/-- Step for [kallenberg2021], Theorem 17.24: let the generator be local on `Ĉ^∞`, with `Ĉ^∞` in its
domain. If the process starts from `x`, then almost surely, if it is in the state space `E` at its
escape time `τ_h`, it is at a distance at most `h` from `x`. -/
theorem ae_dist_escapeTime_le_of_isLocalOnSmooth (hQ : IsFellerFamily T Q)
    (hD : smoothCompactSupport E ≤ (semigroupGenerator T).domain) (hloc : (semigroupGenerator T).IsLocalOnSmooth) (x : E) {h : ℝ}
    (hh : 0 < h) :
    ∀ᵐ y ∂Q x, ∀ v : ℝ≥0, escapeTime h y.1 = v → ∀ b : E, y.1 v = (b : OnePoint E) → dist b x ≤ h := by
  have hproper : ProperSpace E := FiniteDimensional.proper ℝ E
  have hsc : SecondCountableTopology E := inferInstance
  have hQm := (isMarkovKernel_of_isFellerFamily hQ).1
  have hprob : IsProbabilityMeasure (Q x) := hQm.isProbabilityMeasure (x : OnePoint E)
  have hε (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  choose f hfs hf0 hfball hf1 using fun n : ℕ ↦
    exists_smooth_annulus x hh (hε n) (show (0 : ℝ) < (n : ℝ) + 1 by positivity)
  have hstep (n : ℕ) : ∀ᵐ y ∂Q x, stoppedValueWithTop (fun t (y : FellerPath E) ↦ (f n).toOnePoint (y.1 t)) (fun _ ↦ 0)
      (fun y ↦ min (escapeTime h y.1) ((n : ℝ≥0) : WithTop ℝ≥0)) y = 0 := by
    have hσ : IsStoppingTime (fellerFiltration E) fun y ↦ min (escapeTime h y.1) ((n : ℝ≥0) : WithTop ℝ≥0) :=
      (isStoppingTime_escapeTime hh).min_const (n : ℝ≥0)
    have hA (z : E) (hz : z ∈ Metric.closedBall x h) : semigroupGenerator T ⟨f n, hD (hfs n)⟩ z = 0 := by
      refine hloc _ z (hfs n) ?_
      have hz' : z ∈ Metric.ball x (h + 1 / ((n : ℝ) + 1) / 2) := by
        rw [Metric.mem_closedBall] at hz
        rw [Metric.mem_ball]
        linarith [hε n]
      filter_upwards [Metric.isOpen_ball.mem_nhds hz'] with y hy
      exact hfball n y hy
    have hdyn := dynkin_formula hQ x hσ ⟨n, ae_of_all _ fun y ↦ min_le_right _ _⟩ ⟨f n, hD (hfs n)⟩
    have hint : ∫ y, ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < min (escapeTime h y.1) ((n : ℝ≥0) : WithTop ℝ≥0)},
        (semigroupGenerator T ⟨f n, hD (hfs n)⟩).toOnePoint (y.1 s) ∂lebesgueNNReal ∂Q x = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [(isMarkovKernel_of_isFellerFamily hQ).2 x] with y hy
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      obtain ⟨z, hz, hzs⟩ := mem_closedBall_of_lt_escapeTime hh.le hy (lt_of_lt_of_le hs (min_le_left _ _))
      rw [← hzs, ZeroAtInftyContinuousMap.toOnePoint_coe]
      exact hA z hz
    have hfx : f n x = 0 := hfball n x (Metric.mem_ball_self (by linarith [hε n]))
    rw [hint, add_zero] at hdyn
    have hzero := hdyn.trans hfx
    have hnonneg (z : OnePoint E) : 0 ≤ (f n).toOnePoint z := by
      induction z using OnePoint.rec with
      | infty => simp
      | coe z => exact hf0 n z
    refine (integral_eq_zero_iff_of_nonneg (fun y ↦ ?_) (integrable_stoppedValueWithTop_toOnePoint (Q x) (f n) hσ)).1 hzero
    simp only [stoppedValueWithTop, Pi.zero_apply]
    cases min (escapeTime h y.1) ((n : ℝ≥0) : WithTop ℝ≥0) with
    | top => exact le_rfl
    | coe v => exact hnonneg _
  filter_upwards [ae_all_iff.2 hstep] with y hy v hv b hb
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (dist b x)
  obtain ⟨n₃, hn₃⟩ := exists_nat_ge v
  let n := max n₁ (max n₂ n₃)
  have h1 : h + 1 / ((n : ℝ) + 1) ≤ dist b x := by
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((n₁ : ℝ) + 1) := Nat.one_div_le_one_div (le_max_left _ _)
    linarith
  have h2 : dist b x ≤ (n : ℝ) + 1 := by
    have h3 : (n₂ : ℝ) ≤ n := Nat.cast_le.2 ((le_max_left n₂ n₃).trans (le_max_right _ _))
    linarith
  have h3 : min (escapeTime h y.1) ((n : ℝ≥0) : WithTop ℝ≥0) = v := by
    rw [hv]
    exact min_eq_left (WithTop.coe_le_coe.2 (hn₃.trans (Nat.cast_le.2 ((le_max_right n₂ n₃).trans (le_max_right _ _)))))
  have h4 := hy n
  simp only [stoppedValueWithTop, h3] at h4
  change (f n).toOnePoint (y.1 v) = 0 at h4
  rw [hb, ZeroAtInftyContinuousMap.toOnePoint_coe, hf1 n b h1 h2] at h4
  exact one_ne_zero h4

/-- Under the locality of the generator, the event of an escape at a distance greater than `h` is
null for each canonical law. -/
private lemma measure_farEscape_eq_zero (hQ : IsFellerFamily T Q) (hD : smoothCompactSupport E ≤ (semigroupGenerator T).domain)
    (hloc : (semigroupGenerator T).IsLocalOnSmooth) {h : ℝ} (hh : 0 < h) (z : OnePoint E) : Q z (farEscape h) = 0 := by
  have hstart := (isMarkovKernel_of_isFellerFamily hQ).2 z
  rw [measure_eq_zero_iff_ae_notMem]
  induction z using OnePoint.rec with
  | infty =>
    filter_upwards [hstart] with y hy
    rintro ⟨p, -, hp⟩
    exact OnePoint.coe_ne_infty p.1 ((congrArg Prod.fst hp).trans hy)
  | coe x =>
    filter_upwards [hstart, ae_dist_escapeTime_le_of_isLocalOnSmooth hQ hD hloc x hh] with y hy hesc
    rintro ⟨p, hp, hpy⟩
    have h1 : p.1 = x := OnePoint.coe_injective ((congrArg Prod.fst hpy).trans hy)
    have h2 : (p.2 : OnePoint E) = y.1 ((escapeTime h y.1).untopD 0) := congrArg Prod.snd hpy
    have hp' : h < dist p.2 p.1 := hp
    rw [h1] at hp'
    cases hτ : escapeTime h y.1 with
    | top =>
      rw [hτ, WithTop.untopD_top, hy] at h2
      rw [OnePoint.coe_injective h2, dist_self] at hp'
      exact lt_asymm hh hp'
    | coe v =>
      rw [hτ, WithTop.untopD_coe] at h2
      exact not_le_of_gt hp' (hesc v hτ p.2 h2.symm)

/-- [kallenberg2021], Theorem 17.24, (ii) ⇒ (i): if the generator is local on `Ĉ^∞`, with `Ĉ^∞` in
its domain, then the canonical process is almost surely continuous on `[0, ζ)`, for every initial
law. -/
theorem ae_continuousOn_of_isLocalOnSmooth (hQ : IsFellerFamily T Q) (hD : smoothCompactSupport E ≤ (semigroupGenerator T).domain)
    (hloc : (semigroupGenerator T).IsLocalOnSmooth) (ν : Measure (OnePoint E)) [IsProbabilityMeasure ν] :
    ∀ᵐ x ∂ν.bind Q, ContinuousOn x.1 {t : ℝ≥0 | (t : WithTop ℝ≥0) < terminalTime x.1} := by
  have hproper : ProperSpace E := FiniteDimensional.proper ℝ E
  have hsc : SecondCountableTopology E := inferInstance
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hall : ∀ᵐ x ∂ν.bind Q, ∀ q ∈ D, ∀ n : ℕ, x.shift q ∉ farEscape (1 / ((n : ℝ) + 1)) := by
    refine (ae_ball_iff hDc).2 fun q _ ↦ ae_all_iff.2 fun n ↦ ?_
    have hh : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ae_shift_notMem_of_forall_measure_eq_zero hQ ν q (measurableSet_farEscape hh) (measure_farEscape_eq_zero hQ hD hloc hh)
  refine hall.mono fun x hx ↦ continuousOn_of_dist_escapeTime_shift_le x hDd fun q hq n v hv a b ha hb ↦ ?_
  by_contra hlt
  refine hx q hq n ⟨(a, b), not_le.1 hlt, Prod.ext ?_ ?_⟩
  · change (a : OnePoint E) = (x.shift q).1 0
    rw [fellerShift_apply, zero_add, ha]
  · change (b : OnePoint E) = (x.shift q).1 ((escapeTime (1 / ((n : ℝ) + 1)) (x.shift q).1).untopD 0)
    rw [hv, WithTop.untopD_coe, fellerShift_apply, hb]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace (OnePoint E)] [BorelSpace (OnePoint E)] in
/-- If a path started from `x` is continuous on `[0, ζ)`, then at its escape time `τ_h` it is in the
closed ball of radius `h` around `x`, or at `∞`. -/
theorem mem_closedBall_or_eq_infty_of_continuousOn [ProperSpace E] {x : E} {h : ℝ} (hh : 0 ≤ h) (y : FellerPath E) (hy : y.1 0 = x)
    (hc : ContinuousOn y.1 {t : ℝ≥0 | (t : WithTop ℝ≥0) < terminalTime y.1}) {v : ℝ≥0} (hv : escapeTime h y.1 = v) :
    y.1 v ∈ ((↑) : E → OnePoint E) '' Metric.closedBall x h ∨ y.1 v = OnePoint.infty := by
  by_cases hinf : y.1 v = OnePoint.infty
  · exact .inr hinf
  left
  rcases eq_or_ne v 0 with rfl | h0
  · exact ⟨x, Metric.mem_closedBall_self hh, hy.symm⟩
  have hvζ : (v : WithTop ℝ≥0) < terminalTime y.1 := not_le.1 fun hle ↦ hinf ((eq_infty_iff_terminalTime_le y v).1.2 hle)
  have hne : (𝓝[<] v).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
  have hsub : Set.Iio v ⊆ {t : ℝ≥0 | (t : WithTop ℝ≥0) < terminalTime y.1} := fun u hu ↦
    (WithTop.coe_lt_coe.2 (Set.mem_Iio.1 hu)).trans hvζ
  have hcl : IsClosed (((↑) : E → OnePoint E) '' Metric.closedBall x h) :=
    ((isCompact_closedBall x h).image OnePoint.continuous_coe).isClosed
  refine hcl.mem_of_tendsto ((hc v hvζ).mono hsub) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  refine mem_closedBall_of_lt_escapeTime hh hy ?_
  rw [hv]
  exact WithTop.coe_lt_coe.2 hu

/-- [kallenberg2021], Theorem 17.24, (i) ⇒ (ii): if the canonical process started from any `x ∈ E`
is almost surely continuous on `[0, ζ)`, then the generator is local on `Ĉ^∞`. -/
theorem isLocalOnSmooth_of_ae_continuousOn (hQ : IsFellerFamily T Q)
    (hc : ∀ x : E, ∀ᵐ y ∂Q x, ContinuousOn y.1 {t : ℝ≥0 | (t : WithTop ℝ≥0) < terminalTime y.1}) :
    (semigroupGenerator T).IsLocalOnSmooth := by
  have hproper : ProperSpace E := FiniteDimensional.proper ℝ E
  have hsc : SecondCountableTopology E := inferInstance
  intro f x _ hf0
  have hchar := hasCharacteristicFormula_semigroupGenerator hQ f x
  by_cases hx : IsAbsorbingState (Q x) x
  · exact hchar.1 hx
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hf0
  refine tendsto_nhds_unique (hchar.2 hx) (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hr] with h hh
  have hzero : ∫ y, stoppedValueWithTop (fun t (y : FellerPath E) ↦ (f : C₀(E, ℝ)).toOnePoint (y.1 t)) (fun _ ↦ 0)
      (fun y ↦ escapeTime h y.1) y ∂Q x = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hc x, (isMarkovKernel_of_isFellerFamily hQ).2 x] with y hyc hy
    simp only [stoppedValueWithTop, Pi.zero_apply]
    cases hτ : escapeTime h y.1 with
    | top => rfl
    | coe v =>
      change (f : C₀(E, ℝ)).toOnePoint (y.1 v) = 0
      rcases mem_closedBall_or_eq_infty_of_continuousOn hh.1.le y hy hyc hτ with ⟨z, hz, hzv⟩ | hinf
      · rw [← hzv, ZeroAtInftyContinuousMap.toOnePoint_coe]
        exact hball z (Metric.closedBall_subset_ball hh.2 hz)
      · rw [hinf]
        simp
  rw [hzero, hball x (Metric.mem_ball_self hr), sub_self, zero_div]

end Euclidean

section Target

variable {d : ℕ} [MeasurableSpace (OnePoint (EuclideanSpace ℝ (Fin d)))] [BorelSpace (OnePoint (EuclideanSpace ℝ (Fin d)))]
  {T : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ)}
  {Q : Kernel (OnePoint (EuclideanSpace ℝ (Fin d))) (FellerPath (EuclideanSpace ℝ (Fin d)))}

/-- [kallenberg2021], Theorem 17.24 (Dynkin), (i) ⇔ (ii): let `A` be the generator of a Feller
process `X` in `ℝ^d`, with `Ĉ^∞` in its domain. Then `X` is continuous on `[0, ζ)` almost surely
under `P_ν`, for every initial law `ν` on `ℝ^d ∪ {∞}`, iff `A` is local on `Ĉ^∞`. A jump to `∞` at
time `ζ` is allowed. -/
theorem ae_continuousOn_iff_isLocalOnSmooth (hQ : IsFellerFamily T Q)
    (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ (semigroupGenerator T).domain) :
    (∀ (ν : Measure (OnePoint (EuclideanSpace ℝ (Fin d)))) [IsProbabilityMeasure ν], ∀ᵐ x ∂ν.bind Q,
        ContinuousOn x.1 {t : ℝ≥0 | (t : WithTop ℝ≥0) < terminalTime x.1}) ↔
      (semigroupGenerator T).IsLocalOnSmooth := by
  refine ⟨fun h ↦ isLocalOnSmooth_of_ae_continuousOn hQ fun x ↦ ?_, fun hloc ν _ ↦ ae_continuousOn_of_isLocalOnSmooth hQ hD hloc ν⟩
  have h1 := h (Measure.dirac (x : OnePoint (EuclideanSpace ℝ (Fin d))))
  rwa [Measure.dirac_bind Q.measurable] at h1

end Target

end Kallenberg.Internal.Feller
