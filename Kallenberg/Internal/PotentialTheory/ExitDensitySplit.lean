/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.KilledBrownianDensity
-- `import all` for the private `setLIntegral_killedDensity`
import all Kallenberg.Internal.PotentialTheory.GreenExhaustion
import Kallenberg.Internal.Martingale.OptionalTimes
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Auxiliary results: Strong Markov splitting away from a frontier

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.InducedFunctionals`. The main
result is the splitting of the killed density of an open set `D` at the exit time of an open set `V`
with closure in `D`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

namespace ExitDensitySplit

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D V : Set (EuclideanSpace ℝ (Fin d))}

/-- For open sets `V` and `D` with `closure V ⊆ D`, a path started in `V` that leaves `V` at a
finite time does so strictly before it leaves `D`. -/
theorem domainExitTime_lt_of_closure_subset (hD : IsOpen D) (hv : IsOpen V) (hs : closure V ⊆ D)
    {ω : ContinuousPath (EuclideanSpace ℝ (Fin d))} (hω : ω.1 0 ∈ V) (hfin : domainExitTime V ω < ⊤) :
    domainExitTime V ω < domainExitTime D ω := by
  have hf := domainExitTime_mem_frontier_of_mem hv hω hfin
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hfin.ne
  rw [← hr, WithTop.untopD_coe] at hf
  rw [← hr, lt_domainExitTime_iff hD (hs (subset_closure hω))]
  intro s hsr
  rcases hsr.eq_or_lt with rfl | hsr
  · exact hs (frontier_subset_closure hf)
  rcases eq_zero_or_pos s with rfl | h0
  · exact hs (subset_closure hω)
  · exact hs (subset_closure (domainExitTime_mem_of_lt ω h0 (hr ▸ WithTop.coe_lt_coe.2 hsr)))

/-- The integrand of the second row of the splitting is jointly measurable. -/
private lemma measurable_row (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hv : IsOpen V) (t : ℝ≥0) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      ENNReal.ofReal (killedDensity Q D (t - (domainExitTime V p.2).untopD 0) (p.2.1 ((domainExitTime V p.2).untopD 0)) p.1) := by
  have hσ : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ (domainExitTime V ω).untopD 0 :=
    (measurable_domainExitTime hv).untopD 0
  have h : Measurable fun p : EuclideanSpace ℝ (Fin d) × ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      (t - (domainExitTime V p.2).untopD 0, p.2.1 ((domainExitTime V p.2).untopD 0), p.1) :=
    (measurable_const.sub (hσ.comp measurable_snd)).prodMk
      (((Internal.LocalTime.measurable_continuousPath_eval_time hσ).comp measurable_snd).prodMk measurable_fst)
  exact ((measurable_killedDensity hQ hD).comp h).ennreal_ofReal

private lemma measurable_row_path (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hv : IsOpen V) (t : ℝ≥0) (y : EuclideanSpace ℝ (Fin d)) :
    Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      ENNReal.ofReal (killedDensity Q D (t - (domainExitTime V ω).untopD 0) (ω.1 ((domainExitTime V ω).untopD 0)) y) := by
  have h : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ (y, ω) := measurable_const.prodMk measurable_id
  have h' := (measurable_row hQ hD hv t).comp h
  exact h'

private lemma setLIntegral_split(hQ : IsBrownianFamily Q) (hD : IsOpen D) (hv : IsOpen V) (hs : closure V ⊆ D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ V) {t : ℝ≥0} (ht : 0 < t) {J : Set (EuclideanSpace ℝ (Fin d))}
    (hJ : MeasurableSet J) (hJV : ∀ y ∈ J, y ∉ frontier V) :
    ∫⁻ y in J, ENNReal.ofReal (killedDensity Q D t x y) = (∫⁻ y in J, ENNReal.ofReal (killedDensity Q V t x y)) +
      ∫⁻ y in J, ∫⁻ ω in {ω | domainExitTime V ω < (t : WithTop ℝ≥0)}, ENNReal.ofReal (killedDensity Q D
        (t - (domainExitTime V ω).untopD 0) (ω.1 ((domainExitTime V ω).untopD 0)) y) ∂Q x := by
  have hT := Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have := hT.isMarkovKernel
  have hind : Measurable (J.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)) := measurable_one.indicator hJ
  have hF : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | domainExitTime V ω < (t : WithTop ℝ≥0)} :=
    measurable_domainExitTime hv measurableSet_Iio
  have hSD (r : ℝ≥0) : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (r : WithTop ℝ≥0) < domainExitTime D ω} :=
    measurable_domainExitTime hD measurableSet_Ioi
  have hSV : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (t : WithTop ℝ≥0) < domainExitTime V ω} :=
    measurable_domainExitTime hv measurableSet_Ioi
  have hev : Measurable (Function.uncurry fun (s : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 s) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω ↦ ω.2) Internal.LocalTime.measurable_continuousPath_eval
  have hSΨ : MeasurableSet {p : ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      ((t - p.1 : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D p.2} :=
    measurableSet_lt (WithTop.measurable_coe.comp (measurable_const.sub measurable_fst))
      ((measurable_domainExitTime hD).comp measurable_snd)
  let Ψ : ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    {p : ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d)) | ((t - p.1 : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D p.2}.indicator
      fun p ↦ J.indicator 1 (p.2.1 (t - p.1))
  have hΨ : Measurable Ψ :=
    (hind.comp (hev.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd))).indicator hSΨ
  have hshift := setLIntegral_shift_time hT x (isStoppingTime_domainExitTime hv)
    (F := {ω | domainExitTime V ω < (t : WithTop ℝ≥0)})
    (Kallenberg.Internal.Martingale.measurable_ambientSpace (isStoppingTime_domainExitTime hv) measurableSet_Iio)
    (fun ω h ↦ ne_top_of_lt (show domainExitTime V ω < t from h)) hΨ
  -- the inner integral after the exit
  have hinner : ∫⁻ ω in {ω | domainExitTime V ω < (t : WithTop ℝ≥0)}, (∫⁻ ω', Ψ ((domainExitTime V ω).untopD 0, ω')
        ∂Q (ω.1 ((domainExitTime V ω).untopD 0))) ∂Q x =
      ∫⁻ ω in {ω | domainExitTime V ω < (t : WithTop ℝ≥0)}, (∫⁻ y in J, ENNReal.ofReal (killedDensity Q D
        (t - (domainExitTime V ω).untopD 0) (ω.1 ((domainExitTime V ω).untopD 0)) y)) ∂Q x := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (hT.ae_eval_zero x), ae_restrict_mem hF] with ω hω hωt
    have hωt' : domainExitTime V ω < (t : WithTop ℝ≥0) := hωt
    have hz := hs (frontier_subset_closure
      (domainExitTime_mem_frontier_of_mem hv (hω ▸ hx) (lt_top_of_lt hωt')))
    rw [setLIntegral_killedDensity hQ hD (tsub_pos_of_lt ((WithTop.untopD_lt_iff (ne_top_of_le_ne_top WithTop.coe_ne_top hωt'.le)).2 hωt')) hz hJ,
      ← lintegral_indicator (hSD _)]
    rfl
  -- the pathwise splitting
  have hpath : ∀ᵐ ω ∂Q x,
      {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}.indicator (fun ω ↦ J.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (ω.1 t)) ω =
        {ω | (t : WithTop ℝ≥0) < domainExitTime V ω}.indicator (fun ω ↦ J.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (ω.1 t)) ω +
        {ω | domainExitTime V ω < (t : WithTop ℝ≥0)}.indicator
          (fun ω ↦ Ψ ((domainExitTime V ω).untopD 0, ω.shift ((domainExitTime V ω).untopD 0))) ω := by
    filter_upwards [hT.ae_eval_zero x] with ω hω
    have hω0 : ω.1 0 ∈ V := hω ▸ hx
    rcases lt_trichotomy (domainExitTime V ω) t with h | h | h
    · have hlt := domainExitTime_lt_of_closure_subset hD hv hs hω0 (lt_top_of_lt h)
      rw [Set.indicator_of_notMem (show ω ∉ {ω | (t : WithTop ℝ≥0) < domainExitTime V ω} from h.le.not_gt), zero_add,
        Set.indicator_of_mem (show ω ∈ {ω | domainExitTime V ω < (t : WithTop ℝ≥0)} from h)]
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h)
      rw [← hr] at h hlt ⊢
      have hrt : r < t := WithTop.coe_lt_coe.1 h
      have h3 := (isTerminalTime_domainExitTime_and_mem_frontier hD).1.eq_add_shift r ω hlt
      have h4 : (t : WithTop ℝ≥0) < domainExitTime D ω ↔ ((t - r : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D (ω.shift r) := by
        have h7 : (t : WithTop ℝ≥0) = r + ((t - r : ℝ≥0) : WithTop ℝ≥0) := by
          rw [← WithTop.coe_add, add_tsub_cancel_of_le hrt.le]
        rw [h3, h7]
        exact WithTop.add_lt_add_iff_left WithTop.coe_ne_top
      have h5 : (ω.shift r).1 (t - r) = ω.1 t := congrArg ω.1 (tsub_add_cancel_of_le hrt.le)
      rw [WithTop.untopD_coe]
      by_cases h6 : (t : WithTop ℝ≥0) < domainExitTime D ω
      · rw [Set.indicator_of_mem (show ω ∈ {ω | (t : WithTop ℝ≥0) < domainExitTime D ω} from h6), ← h5]
        exact (Set.indicator_of_mem (show (r, ω.shift r) ∈ {p : ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d)) |
          ((t - p.1 : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D p.2} from h4.1 h6)
          (fun p ↦ J.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (p.2.1 (t - p.1)))).symm
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | (t : WithTop ℝ≥0) < domainExitTime D ω} from h6)]
        exact (Set.indicator_of_notMem (show (r, ω.shift r) ∉ {p : ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d)) |
          ((t - p.1 : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D p.2} from fun h' ↦ h6 (h4.2 h')) _).symm
    · have hf := domainExitTime_mem_frontier_of_mem hv hω0 (h ▸ WithTop.coe_lt_top t)
      rw [h, WithTop.untopD_coe] at hf
      have h0 : J.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (ω.1 t) = 0 :=
        Set.indicator_of_notMem (fun hm ↦ hJV _ hm hf) _
      rw [Set.indicator_of_notMem (show ω ∉ {ω | (t : WithTop ℝ≥0) < domainExitTime V ω} from h.le.not_gt),
        Set.indicator_of_notMem (show ω ∉ {ω | domainExitTime V ω < (t : WithTop ℝ≥0)} from h.ge.not_gt), add_zero]
      exact Set.indicator_apply_eq_zero.2 fun _ ↦ h0
    · have hle := h.trans_le (domainExitTime_le_of_subset (subset_closure.trans hs) ω)
      rw [Set.indicator_of_mem (show ω ∈ {ω | (t : WithTop ℝ≥0) < domainExitTime V ω} from h),
        Set.indicator_of_mem (show ω ∈ {ω | (t : WithTop ℝ≥0) < domainExitTime D ω} from hle),
        Set.indicator_of_notMem (show ω ∉ {ω | domainExitTime V ω < (t : WithTop ℝ≥0)} from h.le.not_gt), add_zero]
  have hswap : ∫⁻ y in J, ∫⁻ ω in {ω | domainExitTime V ω < (t : WithTop ℝ≥0)}, ENNReal.ofReal (killedDensity Q D
        (t - (domainExitTime V ω).untopD 0) (ω.1 ((domainExitTime V ω).untopD 0)) y) ∂Q x =
      ∫⁻ ω in {ω | domainExitTime V ω < (t : WithTop ℝ≥0)}, (∫⁻ y in J, ENNReal.ofReal (killedDensity Q D
        (t - (domainExitTime V ω).untopD 0) (ω.1 ((domainExitTime V ω).untopD 0)) y)) ∂Q x :=
    lintegral_lintegral_swap (measurable_row hQ hD hv t).aemeasurable
  have hm : Measurable ({ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (t : WithTop ℝ≥0) < domainExitTime V ω}.indicator
      fun ω ↦ J.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (ω.1 t)) :=
    (hind.comp (Internal.LocalTime.measurable_continuousPath_eval t)).indicator hSV
  rw [hswap, ← hinner,← hshift, setLIntegral_killedDensity hQ hD ht (hs (subset_closure hx)) hJ,
    setLIntegral_killedDensity hQ hv ht hx hJ, ← lintegral_indicator (hSD t), ← lintegral_indicator hSV, ← lintegral_indicator hF,
    ← lintegral_add_left hm]
  exact lintegral_congr_ae hpath

private lemma continuousOn_row_inner (hQ : IsBrownianFamily Q) (hv : IsOpen V) {t : ℝ≥0} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) : ContinuousOn (fun y ↦ ENNReal.ofReal (killedDensity Q V t x y)) (D \ frontier V) := by
  intro y hy
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hyV : y ∈ V
  · exact ENNReal.continuous_ofReal.continuousAt.comp ((continuousOn_killedDensity_right hQ hv ht x).continuousAt (hv.mem_nhds hyV))
  · have hyc : y ∈ (closure V)ᶜ := fun h ↦ hy.2 (hv.frontier_eq ▸ ⟨h, hyV⟩)
    refine (continuousAt_const (y := (0 : ℝ≥0∞))).congr ?_
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hyc] with z hz
    rw [killedDensity_of_notMem_right x fun h ↦ hz (subset_closure h), ENNReal.ofReal_zero]

private lemma continuousOn_row_exit (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hv : IsOpen V)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ V) (t : ℝ≥0) :
    ContinuousOn (fun y ↦ ∫⁻ ω in {ω | domainExitTime V ω < (t : WithTop ℝ≥0)}, ENNReal.ofReal (killedDensity Q D
      (t - (domainExitTime V ω).untopD 0) (ω.1 ((domainExitTime V ω).untopD 0)) y) ∂Q x) (D \ frontier V) := by
  have hT := Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have := hT.isMarkovKernel
  have hF : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | domainExitTime V ω < (t : WithTop ℝ≥0)} :=
    measurable_domainExitTime hv measurableSet_Iio
  intro y₀ hy₀
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 isClosed_frontier.isOpen_compl y₀ hy₀.2
  obtain ⟨C, -, hC⟩ := exists_forall_toReal_brownianDensity_le d (half_pos hε)
  refine tendsto_lintegral_filter_of_dominated_convergence (μ := (Q x).restrict {ω | domainExitTime V ω < (t : WithTop ℝ≥0)})
    (F := fun y ω ↦ ENNReal.ofReal (killedDensity Q D (t - (domainExitTime V ω).untopD 0)
      (ω.1 ((domainExitTime V ω).untopD 0)) y)) (fun _ ↦ ENNReal.ofReal C)
    (Eventually.of_forall fun y ↦ measurable_row_path hQ hD hv t y) ?_ ?_ ?_
  · filter_upwards [Metric.ball_mem_nhds y₀ (half_pos hε)] with y hy
    filter_upwards [ae_restrict_of_ae (hT.ae_eval_zero x), ae_restrict_mem hF] with ω hω hωt
    have hf := domainExitTime_mem_frontier_of_mem hv (hω ▸ hx) (lt_top_of_lt (show domainExitTime V ω < t from hωt))
    refine ENNReal.ofReal_le_ofReal ((killedDensity_le Q D _ _ _).trans (hC _ _ ?_))
    by_contra hlt
    refine hεV ?_ hf
    have h1 := Metric.mem_ball.1 hy
    have h2 := dist_triangle (ω.1 ((domainExitTime V ω).untopD 0)) y y₀
    rw [dist_eq_norm (ω.1 ((domainExitTime V ω).untopD 0)) y] at h2
    rw [Metric.mem_ball]
    linarith [not_le.1 hlt]
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  · filter_upwards [ae_restrict_mem hF] with ω hωt
    have hpos : 0 < t - (domainExitTime V ω).untopD 0 := tsub_pos_of_lt ((WithTop.untopD_lt_iff (ne_top_of_le_ne_top WithTop.coe_ne_top hωt.le)).2 hωt)
    have hc := (continuousOn_killedDensity_right hQ hD hpos (ω.1 ((domainExitTime V ω).untopD 0))).continuousAt
      (hD.mem_nhds hy₀.1)
    exact (ENNReal.continuous_ofReal.tendsto _).comp hc.tendsto

/-- The strong Markov splitting of the killed density at the exit time `τ` of an open set `V` with
closure in the open set `D`: for `x ∈ V`, `t > 0` and every `y` outside the frontier of `V`,
`p_t^D(x, y) = p_t^V(x, y) + E_x (p_{t - τ}^D(X_τ, y) ; τ < t)`. -/
theorem splitRow {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {V : Set (EuclideanSpace ℝ (Fin d))}
    (hv : IsOpen V) (hs : closure V ⊆ D) {x : (EuclideanSpace ℝ (Fin d))} (hx : x ∈ V) {t : ℝ≥0} (ht : 0 < t)
    {y : (EuclideanSpace ℝ (Fin d))} (hy : y ∉ frontier V) :
    ENNReal.ofReal (killedDensity Q D t x y) = ENNReal.ofReal (killedDensity Q V t x y) +
      ∫⁻ ω in {ω | domainExitTime V ω < (t : WithTop ℝ≥0)}, ENNReal.ofReal (killedDensity Q D
        (t - (domainExitTime V ω).untopD 0) (ω.1 ((domainExitTime V ω).untopD 0)) y) ∂Q x := by
  by_cases hyD : y ∈ D
  swap
  · simp only [killedDensity_of_notMem_right _ hyD, killedDensity_of_notMem_right _ fun h ↦ hyD (hs (subset_closure h)),
      ENNReal.ofReal_zero, lintegral_zero, add_zero]
  have := (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  have hW : IsOpen (D \ frontier V) := hD.sdiff isClosed_frontier
  have hmV := (measurable_killedDensity_right hQ hv t x).ennreal_ofReal
  have hae : (fun y ↦ ENNReal.ofReal (killedDensity Q D t x y)) =ᵐ[volume.restrict (D \ frontier V)]
      fun y ↦ ENNReal.ofReal (killedDensity Q V t x y) +
        ∫⁻ ω in {ω | domainExitTime V ω < (t : WithTop ℝ≥0)}, ENNReal.ofReal (killedDensity Q D
          (t - (domainExitTime V ω).untopD 0) (ω.1 ((domainExitTime V ω).untopD 0)) y) ∂Q x := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (measurable_killedDensity_right hQ hD t x).ennreal_ofReal
      (hmV.add (measurable_row hQ hD hv t).lintegral_prod_right') fun B hB _ ↦ ?_
    rw [Measure.restrict_restrict hB, lintegral_add_left hmV]
    exact setLIntegral_split hQ hD hv hs hx ht (hB.inter hW.measurableSet) fun z hz ↦ hz.2.2
  exact Measure.eqOn_open_of_ae_eq hae hW
    (ENNReal.continuous_ofReal.comp_continuousOn ((continuousOn_killedDensity_right hQ hD ht x).mono Set.sdiff_subset))
    ((continuousOn_row_inner hQ hv ht x).add (continuousOn_row_exit hQ hD hv hx t)) ⟨hyD, hy⟩

end ExitDensitySplit

end Kallenberg.Internal.PotentialTheory
