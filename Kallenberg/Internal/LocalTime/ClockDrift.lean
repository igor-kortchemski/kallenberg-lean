/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.BrownianCalculus.DefinitionChecks
public import Kallenberg.Internal.BrownianCalculus.TerminalCompensator
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
public import Kallenberg.Internal.Markov.Shift
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.LocalTime.RegenerativeSets
public import Kallenberg.Internal.LocalTime.ClockRatio
public import Kallenberg.Internal.LocalTime.VisitRestart
public import Kallenberg.Internal.LocalTime.OccupationDichotomy
import all Kallenberg.Internal.LocalTime.OccupationDichotomy
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Measure.Support

/-! # Auxiliary results: Proportionality through the sum clock

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ExcursionClocks`.

Let `L` be a clock whose support is the closure of the visit set. Every other clock `A` is a
multiple of `L`. At a finite time of the inverse of `A + L` the path is at the state `a`, since
otherwise both clocks would be constant just after this time. So the pair `(A, L)` restarts there,
independently of the past, and `ClockRatio.proportional` applies. The time spent at `a` is a clock,
which gives the second result. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

universe u v

/-! ### Clocks increase only near visits -/

/-- A clock carried by the closure of a set of times is constant on an interval without points of
this set. -/
private lemma eq_of_disjoint_Ioo {l : ℝ≥0 → ℝ} (hm : Monotone l) (hc : Continuous l) {C : Set ℝ≥0}
    (hs : (pathMeasure l).support ⊆ closure C) {v u w : ℝ≥0} (hd : Disjoint (Set.Ioo v u) C) (hvw : v ≤ w) (hwu : w < u) :
    l w = l v := by
  have h1 : Set.Ioc v w ⊆ (pathMeasure l).supportᶜ := fun x hx hx' ↦
    Set.disjoint_left.1 (hd.closure_right isOpen_Ioo) ⟨hx.1, hx.2.trans_lt hwu⟩ (hs hx')
  have h2 : pathMeasure l (Set.Ioc v w) = 0 := measure_mono_null h1 Measure.measure_compl_support
  rw [Kallenberg.Internal.BrownianCalculus.pathMeasure_Ioc hm hc.isRightContinuous, ENNReal.ofReal_eq_zero] at h2
  exact le_antisymm (by linarith) (hm hvw)

section Clocks

variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {S : Type v} [TopologicalSpace S] [PolishSpace S]
  [MeasurableSpace S] [BorelSpace S] {a : S} {X : Ω → CadlagPath S} {R : Measure (ℝ≥0 → S)}

/-- The evaluation of a path is measurable in the pair of the time and the path. -/
private lemma measurable_eval : Measurable fun p : ℝ≥0 × CadlagPath S ↦ p.2.1 p.1 := by
  let : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  exact Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous (Y := fun t (p : ℝ≥0 × CadlagPath S) ↦ p.2.1 t)
    (fun t ↦ (measurable_pi_apply t).comp (measurable_subtype_coe.comp measurable_snd)) (fun p ↦ p.2.2.isRightContinuous) measurable_fst

/-- A cadlag path with visits to `a` arbitrarily close to `v` on the right is at `a` at the time
`v`. -/
private lemma eq_of_forall_not_disjoint {S : Type*} [TopologicalSpace S] [T1Space S] {a : S} (x : CadlagPath S) {v : ℝ≥0}
    (h : ∀ u, v < u → ¬ Disjoint (Set.Ioo v u) (x.timesAt a)) : x.1 v = a := by
  by_contra hne
  have hev : ∀ᶠ s in 𝓝[>] v, x.1 s ∈ ({a}ᶜ : Set S) :=
    (x.2.isRightContinuous v).tendsto
      (isClosed_singleton.isOpen_compl.mem_nhds hne)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  exact h u hu (Set.disjoint_left.2 fun s hs hsa ↦ hsub hs hsa)

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] [BorelSpace S] in
/-- At the finite inverse times of the sum of two clocks the path is at `a`. -/
private lemma ae_eq_at_inverse {A L : ℝ≥0 → Ω → ℝ} (ha : ShiftClock 𝓕 P a X A) (hl : ShiftClock 𝓕 P a X L)
    (hinv : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (inverseRate (A + L) s ω < ⊤ ↔ (s : ℝ≥0∞) < terminalValue (A + L) ω) ∧
      ∀ t : ℝ≥0, inverseRate (A + L) s ω = t → (A + L) t ω = s) :
    ∀ᵐ ω ∂P, ∀ s v : ℝ≥0, inverseRate (A + L) (s : ℝ) ω = v → (X ω).1 v = a := by
  filter_upwards [hinv, ha.2.1, hl.2.1] with ω hi hA hL s v hv
  refine eq_of_forall_not_disjoint (X ω) fun u hu hd ↦ ?_
  have h1 : A v ω + L v ω = s := (hi s).2 v hv
  have h2 : inverseRate (A + L) (s : ℝ) ω < (u : WithTop ℝ≥0) := hv ▸ WithTop.coe_lt_coe.2 hu
  obtain ⟨_, ⟨w, hw, rfl⟩, hwu⟩ := sInf_lt_iff.1 h2
  have hw' : (s : ℝ) < A w ω + L w ω := hw
  have hwu' : w < u := WithTop.coe_lt_coe.1 hwu
  have hvw : v ≤ w := by
    have : inverseRate (A + L) (s : ℝ) ω ≤ (w : WithTop ℝ≥0) := sInf_le ⟨w, hw, rfl⟩
    exact WithTop.coe_le_coe.1 (hv ▸ this)
  have h3 : A w ω = A v ω := eq_of_disjoint_Ioo hA.2.1 hA.2.2.1 hA.2.2.2 hd hvw hwu'
  have h4 : L w ω = L v ω := eq_of_disjoint_Ioo hL.2.1 hL.2.2.1 hL.2.2.2 hd hvw hwu'
  linarith

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] [PolishSpace S] [BorelSpace S] in
/-- The increments of a clock after a measurable random time are almost everywhere measurable, as a
random path. -/
private lemma exists_measurable_increments (h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ} (ha : ShiftClock 𝓕 P a X A)
    {σ : Ω → ℝ≥0} (hσ : Measurable σ) :
    ∃ D : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (D t)) ∧ ∀ᵐ ω ∂P, ∀ t, A (σ ω + t) ω - A (σ ω) ω = D t ω := by
  obtain ⟨A', hA', hc, hAA'⟩ := Kallenberg.Internal.StochasticCalculus.exists_continuous_indistinguishable h𝓕
    (fun t ↦ (ha.1 t).stronglyMeasurable) (ha.2.1.mono fun ω h ↦ h.2.2.1)
  have hm (t : ℝ≥0) : Measurable (A' t) := (hA' t).measurable.mono (𝓕.le t) le_rfl
  refine ⟨fun t ω ↦ A' (σ ω + t) ω - A' (σ ω) ω, fun t ↦ ?_, ?_⟩
  · exact (Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous hm (fun ω ↦ (hc ω).isRightContinuous) (hσ.add_const t)).sub
      (Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous hm (fun ω ↦ (hc ω).isRightContinuous) hσ)
  · filter_upwards [hAA'] with ω h t
    rw [h, h]

variable (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
  (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a)

include h𝓕 hX h0 in
/-- The joint law of the increments of two clocks after an optional time `τ` with `X_τ = a`, on an
event `H` of the past of `τ`, is `P H` times the joint law of the two clocks. -/
private lemma map_increments_restrict {A L : ℝ≥0 → Ω → ℝ} (ha : ShiftClock 𝓕 P a X A) (hl : ShiftClock 𝓕 P a X L)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {H : Set Ω} (hH : MeasurableSet[hτ.ambientSpace] H)
    (hv : ∀ᵐ ω ∂P, ω ∈ H → τ ω ≠ ⊤ ∧ (X ω).1 ((τ ω).untopD 0) = a) :
    (P.restrict H).map (fun ω ↦ fun t : ℝ≥0 ↦
        (A ((τ ω).untopD 0 + t) ω - A ((τ ω).untopD 0) ω, L ((τ ω).untopD 0 + t) ω - L ((τ ω).untopD 0) ω)) =
      P H • P.map (fun ω t ↦ (A t ω, L t ω)) := by
  have hXm : Measurable X := measurable_path hX.adapted
  have hσ : Measurable fun ω ↦ (τ ω).untopD 0 := hτ.measurable'.untopD 0
  have hsh : Measurable fun ω ↦ (X ω).shift ((τ ω).untopD 0) :=
    Measurable.subtype_mk (p := IsCadlag) (Measurable.of_eval fun t ↦
      measurable_eval.comp ((hσ.const_add t).prodMk hXm)) (h := fun ω ↦ ((X ω).shift ((τ ω).untopD 0)).2)
  have hHm : MeasurableSet H := hH.1
  have hlaw := map_shift_restrict h𝓕 hX h0 hτ hH hv
  obtain ⟨D, hD, hAD⟩ := exists_measurable_increments h𝓕 ha hσ
  obtain ⟨E, hE, hLE⟩ := exists_measurable_increments h𝓕 hl hσ
  obtain ⟨-, hA0, f, hf, hfA⟩ := id ha
  obtain ⟨-, hL0, g, hg, hgL⟩ := id hl
  have hpair : AEMeasurable (fun ω ↦ fun t : ℝ≥0 ↦
      (A ((τ ω).untopD 0 + t) ω - A ((τ ω).untopD 0) ω, L ((τ ω).untopD 0 + t) ω - L ((τ ω).untopD 0) ω)) (P.restrict H) := by
    refine AEMeasurable.restrict ⟨fun ω t ↦ (D t ω, E t ω), measurable_pi_iff.2 fun t ↦ (hD t).prodMk (hE t), ?_⟩
    filter_upwards [hAD, hLE] with ω h1 h2
    funext t
    rw [h1, h2]
  have hAL : Measurable fun ω t ↦ (A t ω, L t ω) :=
    measurable_pi_iff.2 fun t ↦ ((ha.1 t).mono (𝓕.le t) le_rfl).prodMk ((hl.1 t).mono (𝓕.le t) le_rfl)
  -- both pairs are the same functional of a path
  have h1 : ∀ᵐ ω ∂P.restrict H, ∀ t,
      (A ((τ ω).untopD 0 + t) ω - A ((τ ω).untopD 0) ω, L ((τ ω).untopD 0 + t) ω - L ((τ ω).untopD 0) ω) =
        (f t ((X ω).shift ((τ ω).untopD 0)), g t ((X ω).shift ((τ ω).untopD 0))) := by
    refine (ae_restrict_iff' hHm).2 ?_
    filter_upwards [hv, hfA τ hτ, hgL τ hτ] with ω h h2 h3 hω t
    obtain ⟨h4, h5⟩ := h hω
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 h4
    have h6 : τ ω = ((τ ω).untopD 0 : ℝ≥0) := by rw [← hr, WithTop.untopD_coe]
    rw [h2 _ h6 h5 t, h3 _ h6 h5 t]
  have h2 : ∀ᵐ ω ∂P, ∀ t, (A t ω, L t ω) = (f t (X ω), g t (X ω)) := by
    have hst : IsStoppingTime 𝓕 fun _ : Ω ↦ ((0 : ℝ≥0) : WithTop ℝ≥0) := (Kallenberg.ambientSpace_const 𝓕 0).choose
    filter_upwards [h0, hfA _ hst, hgL _ hst, hA0, hL0] with ω h h3 h4 h5 h6 t
    have h7 : (X ω).shift 0 = X ω := Subtype.ext (funext fun s ↦ congrArg (X ω).1 (add_zero s))
    have h8 := h3 0 rfl h t
    have h9 := h4 0 rfl h t
    rw [zero_add, h7, h5.1, sub_zero] at h8
    rw [zero_add, h7, h6.1, sub_zero] at h9
    rw [h8, h9]
  -- finite-dimensional laws
  let ν : Measure (ℝ≥0 → ℝ × ℝ) := P H • P.map (fun ω t ↦ (A t ω, L t ω))
  have hν : IsFiniteMeasure ν := Measure.smul_finite _ (measure_ne_top P H)
  have hfin (I : Finset ℝ≥0) : IsFiniteMeasure (ν.map I.restrict) := inferInstance
  refine IsProjectiveLimit.unique (P := fun I ↦ ν.map I.restrict) (fun I ↦ ?_) fun I ↦ rfl
  have hr : Measurable (I.restrict : (ℝ≥0 → ℝ × ℝ) → I → ℝ × ℝ) := Finset.measurable_restrict I
  let F : CadlagPath S → I → ℝ × ℝ := fun x t ↦ (f t x, g t x)
  have hF : AEMeasurable F (P.map X) := AEMeasurable.of_eval fun t ↦ (hf t).prodMk (hg t)
  have hF' : AEMeasurable F ((P.restrict H).map fun ω ↦ (X ω).shift ((τ ω).untopD 0)) := by
    rw [hlaw]
    exact hF.smul_measure _
  refine Eq.trans (b := ν.map (I.restrict : (ℝ≥0 → ℝ × ℝ) → I → ℝ × ℝ)) ?_ rfl
  calc ((P.restrict H).map _).map (I.restrict : (ℝ≥0 → ℝ × ℝ) → I → ℝ × ℝ)
      = (P.restrict H).map (fun ω ↦ F ((X ω).shift ((τ ω).untopD 0))) := by
        rw [AEMeasurable.map_map_of_aemeasurable hr.aemeasurable hpair]
        refine Measure.map_congr ?_
        filter_upwards [h1] with ω h
        funext t
        exact h t
    _ = ((P.restrict H).map fun ω ↦ (X ω).shift ((τ ω).untopD 0)).map F :=
        (AEMeasurable.map_map_of_aemeasurable hF' hsh.aemeasurable).symm
    _ = P H • (P.map X).map F := by rw [hlaw, Measure.map_smul _ hF]
    _ = ν.map (I.restrict : (ℝ≥0 → ℝ × ℝ) → I → ℝ × ℝ) := by
        rw [Measure.map_smul _ hr.aemeasurable, Measure.map_map hr hAL, AEMeasurable.map_map_of_aemeasurable hF hXm.aemeasurable]
        congr 1
        refine Measure.map_congr ?_
        filter_upwards [h2] with ω h
        funext t
        exact (h t).symm

variable {L : ℝ≥0 → Ω → ℝ} (hl : ShiftClock 𝓕 P a X L)
  (hs : ∀ᵐ ω ∂P, (pathMeasure (L · ω)).support = closure ((X ω).timesAt a))

include h𝓕 hX h0 hl hs

/-- Used for [kallenberg2021], Theorem 29.11: if the support of the clock `L` is almost surely the
closure of the set of visits to `a`, then every clock `A` is almost surely a constant multiple of
`L`. -/
theorem exists_mul {A : ℝ≥0 → Ω → ℝ} (ha : ShiftClock 𝓕 P a X A) :
    ∃ c : ℝ≥0, ∀ᵐ ω ∂P, ∀ t, A t ω = c * L t ω := by
  have hinv := (isStoppingTime_inverseRate h𝓕 (C := A + L) (ha.1.add hl.1)
    (by filter_upwards [ha.2.1, hl.2.1] with ω h1 h2 using h1.2.2.1.add h2.2.2.1)
    (by filter_upwards [ha.2.1, hl.2.1] with ω h1 h2 using h1.2.1.add h2.2.1)
    (by filter_upwards [ha.2.1, hl.2.1] with ω h1 h2 using by simp [h1.1, h2.1])).2
  have hat := ae_eq_at_inverse ha hl hinv
  refine ClockRatio.proportional h𝓕 ha.1 hl.1 ?_ ?_ ?_
  · filter_upwards [ha.2.1, hl.2.1] with ω h1 h2 F hF
    rcases hF with rfl | rfl
    · exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
    · exact ⟨h2.1, h2.2.1, h2.2.2.1⟩
  · filter_upwards [hl.2.1, hs, h0] with ω h1 h2 h3
    refine pos_iff_ne_zero.2 fun hz ↦ ?_
    have h4 (t : ℝ≥0) : L t ω = 0 := by
      refine le_antisymm (ENNReal.ofReal_eq_zero.1 (le_antisymm ?_ zero_le)) (h1.1 ▸ h1.2.1 zero_le)
      exact hz ▸ le_iSup (fun t ↦ ENNReal.ofReal (L t ω)) t
    have h5 : (0 : ℝ≥0) ∈ (pathMeasure (L · ω)).support := h2 ▸ subset_closure h3
    have h6 : (L · ω) = fun _ ↦ (0 : ℝ) := funext h4
    rw [h6, Kallenberg.Internal.StochasticCalculus.pathMeasure_const, Measure.support_zero] at h5
    exact h5
  · rintro s τ rfl hτ H hH hne
    refine map_increments_restrict h𝓕 hX h0 ha hl hτ hH ?_
    filter_upwards [hat] with ω h hω
    refine ⟨hne ω hω, h s _ ?_⟩
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (hne ω hω)
    rw [← hr, WithTop.untopD_coe]

omit hl hs in
/-- The time spent at `a` is a clock. -/
private lemma shiftClock_occupation :
    ShiftClock 𝓕 P a X fun t ω ↦ (lebesgueNNReal ((X ω).timesAt a ∩ Set.Iic t)).toReal := by
  have hΞ := Kallenberg.isRegenerativeSet_of_isRegenerativeAt h𝓕 hX h0
  have hfin (C : Set ℝ≥0) (t : ℝ≥0) : lebesgueNNReal (C ∩ Set.Iic t) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]; exact ENNReal.coe_ne_top)
      (measure_mono Set.inter_subset_right)
  have hev : Measurable fun p : ℝ≥0 × CadlagPath S ↦ p.2.1 p.1 := measurable_eval
  have hCm (x : CadlagPath S) : MeasurableSet (x.timesAt a) :=
    (hev.comp (measurable_id.prodMk measurable_const)) (measurableSet_singleton a)
  have hinc (x : CadlagPath S) (s t : ℝ≥0) :
      (lebesgueNNReal (x.timesAt a ∩ Set.Iic (s + t))).toReal - (lebesgueNNReal (x.timesAt a ∩ Set.Iic s)).toReal =
        (lebesgueNNReal ((x.shift s).timesAt a ∩ Set.Iic t)).toReal := by
    have h1 : (x.shift s).timesAt a = {r | s + r ∈ x.timesAt a} := by
      ext r
      change x.1 (r + s) = a ↔ x.1 (s + r) = a
      rw [add_comm]
    have h2 : lebesgueNNReal (x.timesAt a ∩ Set.Iic (s + t)) =
        lebesgueNNReal (x.timesAt a ∩ Set.Iic s) + lebesgueNNReal (x.timesAt a ∩ Set.Icc s (s + t)) := by
      have h3 : lebesgueNNReal (x.timesAt a ∩ Set.Iic s ∩ (x.timesAt a ∩ Set.Icc s (s + t))) = 0 :=
        measure_mono_null (fun r hr ↦ Set.mem_singleton_iff.2 (le_antisymm hr.1.2 hr.2.2.1)) (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton s)
      rw [← measure_union_add_inter _ ((hCm x).inter measurableSet_Icc), h3, add_zero, ← Set.inter_union_distrib_left,
        Set.Iic_union_Icc_eq_Iic le_self_add]
    rw [h1, lebesgueNNReal_shift_inter_Iic, h2, ENNReal.toReal_add (hfin _ _)
      (ne_top_of_le_ne_top (hfin (x.timesAt a) (s + t)) (measure_mono (Set.inter_subset_inter_right _ Set.Icc_subset_Iic_self)))]
    ring
  refine ⟨fun t ↦ (measurable_lebesgueNNReal_inter_Iic hΞ t).ennreal_toReal, .of_forall fun ω ↦ ?_,
    fun t x ↦ (lebesgueNNReal (x.timesAt a ∩ Set.Iic t)).toReal, fun t ↦ ?_, fun τ _ ↦ .of_forall fun ω s _ _ t ↦ hinc _ s t⟩
  · -- path properties
    set C := (X ω).timesAt a with hC
    let ν : Measure ℝ≥0 := lebesgueNNReal.restrict C
    have hν0 (r : ℝ≥0) : ν {r} = 0 :=
      le_antisymm ((Measure.restrict_apply_le C _).trans_eq (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton r)) zero_le
    have hval (t : ℝ≥0) : lebesgueNNReal (C ∩ Set.Iic t) = ν (Set.Ioc 0 t) := by
      have h1 : ν (Set.Iic t) = lebesgueNNReal (C ∩ Set.Iic t) := by
        rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm]
      rw [← h1]
      refine le_antisymm ?_ (measure_mono Set.Ioc_subset_Iic_self)
      calc ν (Set.Iic t) ≤ ν ({0} ∪ Set.Ioc 0 t) := measure_mono fun s hs ↦ by
            rcases eq_or_ne s 0 with rfl | h
            · exact Or.inl rfl
            · exact Or.inr ⟨pos_iff_ne_zero.2 h, hs⟩
        _ ≤ ν {0} + ν (Set.Ioc 0 t) := measure_union_le _ _
        _ = ν (Set.Ioc 0 t) := by rw [hν0, zero_add]
    have hfun : (fun t ↦ (lebesgueNNReal (C ∩ Set.Iic t)).toReal) = fun t ↦ (ν (Set.Ioc 0 t)).toReal :=
      funext fun t ↦ by rw [hval]
    obtain ⟨h1, h2, h3⟩ := Kallenberg.Internal.StochasticCalculus.pathMeasure_toReal_measure_Ioc (hν0 0) fun t ↦ hval t ▸ hfin C t
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (lebesgueNNReal (C ∩ Set.Iic 0)).toReal = 0
      rw [hval]
      simp
    · exact hfun ▸ h1
    · rw [hfun]
      exact (Kallenberg.Internal.StochasticCalculus.continuous_iff_pathMeasure_singleton h1 h2).2 fun t ↦ by rw [h3, hν0]
    · change (pathMeasure fun t ↦ (lebesgueNNReal (C ∩ Set.Iic t)).toReal).support ⊆ closure C
      rw [hfun, h3]
      exact Measure.support_restrict_subset.trans Set.inter_subset_left
  · -- measurability of the functional
    refine (Measurable.ennreal_toReal (measurable_occupation_of_indicator (A := fun x : CadlagPath S ↦ x.timesAt a) ?_)).aemeasurable
    have hS : MeasurableSet {p : Set.Iic t × CadlagPath S | p.2.1 p.1 = a} :=
      (hev.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)) (measurableSet_singleton a)
    exact (measurable_const (a := (1 : ℝ))).indicator hS

/-- Used for [kallenberg2021], Theorem 29.11: if the support of the clock `L` is almost surely the
closure of the set of visits to `a`, then the time spent at `a` is almost surely a constant multiple
of `L`. -/
theorem occupation :
    ∃ c : ℝ≥0, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, lebesgueNNReal ((X ω).timesAt a ∩ Set.Iic t) = ENNReal.ofReal (c * L t ω) := by
  obtain ⟨c, hc⟩ := exists_mul h𝓕 hX h0 hl hs (shiftClock_occupation h𝓕 hX h0)
  refine ⟨c, hc.mono fun ω h t ↦ ?_⟩
  rw [← h t, ENNReal.ofReal_toReal]
  exact ne_top_of_le_ne_top (by rw [Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]; exact ENNReal.coe_ne_top)
    (measure_mono Set.inter_subset_right)

end Clocks

end Kallenberg.Internal.LocalTime
