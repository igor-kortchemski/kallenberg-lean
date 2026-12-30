/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.ClockPullback
public import Kallenberg.Internal.OneDimensionalDiffusions.TraceContinuity
-- `import all` for the private `measurableSet_forall_mem`
import all Kallenberg.Internal.OneDimensionalDiffusions.ScaleTransfer
public import Kallenberg.Internal.OneDimensionalDiffusions.Restart
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Kallenberg.Internal.LocalTime.ContinuousOccupationDensity
import Kallenberg.Internal.LocalTime.BrownianOccupationDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Kernel.Basic

/-! # Auxiliary results: Strong Markov law of the trace

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.ClockLaws`.

The inverse `σ` of the clock of a path `w` satisfies `σ_{t+u} = s + σ_u ∘ θ_s` for `s = σ_t`, on
every path with a continuous occupation density. Hence the time-changed path, shifted by `t`, is the
time change of the path shifted by `σ_t`. With the pull-back of the optional times, the strong
Markov property of Brownian motion gives that of the time-changed Brownian motions, which form a
diffusion. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

open Kallenberg.Internal.LocalTime

namespace TraceMarkov

variable {I : Set ℝ} {ν : Measure ℝ}

/-! ### The inverse clock after one of its times -/

/-- After the time `s = σ_t` of the inverse clock, the clock exceeds `t + u` exactly when the clock
of the shifted path exceeds `u`. -/
private theorem clock_iff {w : ContinuousPath ℝ} (hw : IsOccGood w) {t s : ℝ≥0} (hs : ClockInverse.inv ν t w = s) (u d : ℝ≥0) :
    ((t + u : ℝ≥0) : ℝ≥0∞) < levelClock ν occDensity (s + d) w ↔ (u : ℝ≥0∞) < levelClock ν occDensity d (w.shift s) := by
  obtain ⟨hle, -, hgt⟩ := ClockGrowth.cut ν hw hs
  have hadd := TraceContinuity.levelClock_add ν hw s d
  rcases hle.eq_or_lt with heq | hlt
  · rw [hadd, heq, ENNReal.coe_add, ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top]
  rcases eq_or_ne d 0 with rfl | hd
  · rw [add_zero, ClockGrowth.levelClock_zero]
    exact iff_of_false (not_lt.2 (hle.trans (ENNReal.coe_le_coe.2 le_self_add))) not_lt_zero
  have hsd : s < s + d := lt_add_of_pos_right s (pos_iff_ne_zero.2 hd)
  -- the clock jumps from a value less than `t` to infinity
  have htop : levelClock ν occDensity (s + d) w = ∞ := by
    by_contra hne
    have hc := (ClockGrowth.regular ν hw).2.2.2 (s + d) (lt_top_iff_ne_top.2 hne) s hsd.le
    have hc' : Tendsto (fun r ↦ levelClock ν occDensity r w) (𝓝[Set.Ioc s (s + d)] s) (𝓝 (levelClock ν occDensity s w)) :=
      hc.mono_left (nhdsWithin_mono _ fun r hr ↦ hr.2)
    have hnb : (𝓝[Set.Ioc s (s + d)] s).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT hsd]
      exact nhdsGT_neBot_of_exists_gt ⟨s + d, hsd⟩
    exact hlt.not_ge (ge_of_tendsto hc' (eventually_nhdsWithin_of_forall fun r hr ↦ (hgt r hr.1).le))
  have htop' : levelClock ν occDensity d (w.shift s) = ∞ := by
    rw [hadd, ENNReal.add_eq_top] at htop
    exact htop.resolve_left (hle.trans_lt ENNReal.coe_lt_top).ne
  rw [htop, htop']
  exact iff_of_true ENNReal.coe_lt_top ENNReal.coe_lt_top

/-- The inverse clock at the level `t` is at most every time at which the clock exceeds `t`. -/
private theorem inv_le {w : ContinuousPath ℝ} (hw : IsOccGood w) {t p : ℝ≥0} (hp : (t : ℝ≥0∞) < levelClock ν occDensity p w) :
    ClockInverse.inv ν t w ≤ p := by
  rw [ClockInverse.eq ν hw]
  exact sInf_le ⟨p, hp, rfl⟩

/-- If the inverse clock is finite at all levels, this holds also for the path shifted by one of its
times. -/
private theorem inv_shift_lt_top {w : ContinuousPath ℝ} (hw : IsOccGood w) (hf : ∀ t : ℝ≥0, ClockInverse.inv ν t w < ⊤) {t s : ℝ≥0}
    (hs : ClockInverse.inv ν t w = s) (u : ℝ≥0) : ClockInverse.inv ν u (w.shift s) < ⊤ := by
  obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.1 (hf (t + u)).ne
  have hsp : s ≤ p := by
    have h := ClockInverse.mono ν w (le_self_add : t ≤ t + u)
    simp only [hs, ← hp] at h
    exact WithTop.coe_le_coe.1 h
  have hlt := (ClockGrowth.cut ν hw hp.symm).2.2 (p + 1) (lt_add_one p)
  obtain ⟨d, hd⟩ := exists_add_of_le (hsp.trans (lt_add_one p).le)
  rw [hd, clock_iff hw hs] at hlt
  exact (inv_le (isOccGood_shift hw s) hlt).trans_lt (WithTop.coe_lt_top d)

/-- The inverse clock after one of its times `s = σ_t`: `σ_{t+u} = s + σ_u ∘ θ_s`. -/
private theorem inv_add {w : ContinuousPath ℝ} (hw : IsOccGood w) {t s u r : ℝ≥0} (hs : ClockInverse.inv ν t w = s)
    (hr : ClockInverse.inv ν u (w.shift s) = r) : ClockInverse.inv ν (t + u) w = ((s + r : ℝ≥0) : WithTop ℝ≥0) := by
  refine le_antisymm (le_of_forall_gt fun c hc ↦ ?_) ?_
  · obtain ⟨p, hp, hpc⟩ := WithTop.lt_iff_exists_coe_btwn.1 hc
    have hp' : s + r < p := WithTop.coe_lt_coe.1 hp
    obtain ⟨d, rfl⟩ := exists_add_of_le (le_self_add.trans hp'.le)
    have hrd : r < d := lt_of_add_lt_add_left hp'
    exact (inv_le hw ((clock_iff hw hs u d).2 ((ClockGrowth.cut ν (isOccGood_shift hw s) hr).2.2 d hrd))).trans_lt hpc
  · rw [ClockInverse.eq ν hw]
    refine le_sInf ?_
    rintro _ ⟨p, hp, rfl⟩
    change ((t + u : ℝ≥0) : ℝ≥0∞) < levelClock ν occDensity p w at hp
    have hsp : s ≤ p := by
      by_contra hn
      refine hp.not_ge (((ClockGrowth.cut ν hw hs).2.1 p (not_le.1 hn)).trans (ENNReal.coe_le_coe.2 le_self_add))
    obtain ⟨d, rfl⟩ := exists_add_of_le hsp
    have h := inv_le (isOccGood_shift hw s) ((clock_iff hw hs u d).1 hp)
    rw [hr] at h
    exact WithTop.coe_le_coe.2 (add_le_add_right (WithTop.coe_le_coe.1 h) s)

/-- The time-changed path, shifted by `t`, is the time change of the path shifted by the time `σ_t`
of the inverse clock. -/
private theorem changed_shift (h : SpeedSupport.Base I ν) {w : ContinuousPath ℝ} (hw : IsOccGood w)
    (hf : ∀ t : ℝ≥0, ClockInverse.inv ν t w < ⊤) {t s : ℝ≥0} (hs : ClockInverse.inv ν t w = s) :
    (TraceContinuity.changed ν w).shift t = TraceContinuity.changed ν (w.shift s) := by
  refine Subtype.ext (funext fun u ↦ ?_)
  change (TraceContinuity.changed ν w).1 (u + t) = _
  have hf' := inv_shift_lt_top hw hf hs
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (hf' u).ne
  rw [TraceContinuity.changed_apply h hw hf, TraceContinuity.changed_apply h (isOccGood_shift hw s) hf', add_comm u t,
    inv_add hw hs hr.symm, ← hr, WithTop.untopD_coe, WithTop.untopD_coe, add_comm s r]
  rfl

/-! ### The laws of the time-changed paths -/

/-- The constant path. -/
private def constPath (x : EReal) : ContinuousPath EReal := ⟨fun _ ↦ x, continuous_const⟩

private theorem measurable_constPath : Measurable constPath :=
  Measurable.subtype_mk (measurable_pi_iff.2 fun _ ↦ measurable_id)

/-- The finite points of the closure of `I`, in the extended line. -/
private def states (I : Set ℝ) : Set EReal := {⊥}ᶜ ∩ {⊤}ᶜ ∩ EReal.toReal ⁻¹' closure I

private theorem measurableSet_states (I : Set ℝ) : MeasurableSet (states I) :=
  ((measurableSet_singleton _).compl.inter (measurableSet_singleton _).compl).inter
    (measurable_ereal_toReal isClosed_closure.measurableSet)

private theorem coe_mem_states {x : ℝ} : (x : EReal) ∈ states I ↔ x ∈ closure I := by
  simp [states]

private theorem exists_of_mem_states {e : EReal} (he : e ∈ states I) : ∃ x ∈ closure I, (x : EReal) = e :=
  ⟨e.toReal, he.2, EReal.coe_toReal he.1.2 he.1.1⟩

open scoped Classical in
/-- The laws of the time-changed Brownian motions started at the finite points of the closure of
`I`, and of the constant paths elsewhere. -/
private noncomputable def law (I : Set ℝ) (ν : Measure ℝ) (W : Kernel ℝ (ContinuousPath ℝ)) : Kernel EReal (ContinuousPath EReal) :=
  Kernel.piecewise (measurableSet_states I) ((W.map (TraceContinuity.changed ν)).comap EReal.toReal measurable_ereal_toReal)
    (Kernel.deterministic constPath measurable_constPath)

variable {W : Kernel ℝ (ContinuousPath ℝ)}

private theorem law_coe {x : ℝ} (hx : x ∈ closure I) : law I ν W x = (W x).map (TraceContinuity.changed ν) := by
  classical
  rw [law, Kernel.piecewise_apply, ite_eq_left (coe_mem_states.2 hx), Kernel.comap_apply, EReal.toReal_coe,
    Kernel.map_apply _ (TraceContinuity.meas ν)]

private theorem law_of_notMem {e : EReal} (he : e ∉ states I) : law I ν W e = Measure.dirac (constPath e) := by
  classical
  rw [law, Kernel.piecewise_apply, ite_eq_right he,Kernel.deterministic_apply]

private theorem isMarkovKernel_law (hW : IsRealBrownianFamily W) : IsMarkovKernel (law I ν W) := by
  have := (isTranslationFamily_of_isRealBrownianFamily hW).isMarkovKernel
  refine ⟨fun e ↦ ?_⟩
  by_cases he : e ∈ states I
  · obtain ⟨x, hx, rfl⟩ := exists_of_mem_states he
    rw [law_coe hx]
    exact (Measure.isProbabilityMeasure_map_iff (TraceContinuity.meas ν).aemeasurable).2 inferInstance
  · rw [law_of_notMem he]
    infer_instance

/-- The law started at a point of the closure of `I` that is not in `I` is that of the constant
path: the inverse clock is `0`. -/
private theorem absorbing (h : SpeedSupport.Base I ν) (ho : ∀ e ∈ closure I \ I, e ∈ ν.singularitySet) (hW : IsRealBrownianFamily W)
    {e : EReal} (he : e ∉ ((↑) '' I : Set EReal)) : IsAbsorbingPoint (law I ν W) e := by
  have hm : MeasurableSet {z : ContinuousPath EReal | ∀ t, z.1 t = e} := measurableSet_forall_mem (isClosed_singleton (x := e))
  by_cases hs : e ∈ states I
  · obtain ⟨x, hx, rfl⟩ := exists_of_mem_states hs
    have hxs := ho x ⟨hx, fun hxI ↦ he ⟨x, hxI, rfl⟩⟩
    rw [IsAbsorbingPoint, law_coe hx, ae_map_iff (TraceContinuity.meas ν).aemeasurable hm]
    filter_upwards [Internal.LocalTime.ae_isOccGood hW x, ClockGrowth.finite hW (SpeedSupport.facts h).2.1 x, SingularDebut.afterHit hW ν x,
      (isTranslationFamily_of_isRealBrownianFamily hW).ae_eval_zero x] with w hw hf ha h0 t
    have hz : ClockInverse.inv ν t w = ((0 : ℝ≥0) : WithTop ℝ≥0) := by
      refine le_antisymm (le_of_forall_gt fun c hc ↦ ?_) (WithTop.coe_le_iff.2 fun _ _ ↦ zero_le)
      obtain ⟨p, hp, hpc⟩ := WithTop.lt_iff_exists_coe_btwn.1 hc
      refine (inv_le hw ?_).trans_lt hpc
      rw [ha 0 p (WithTop.coe_lt_coe.1 hp) (h0.symm ▸ hxs)]
      exact ENNReal.coe_lt_top
    rw [TraceContinuity.changed_apply h hw hf, hz, WithTop.untopD_coe, h0]
  · rw [IsAbsorbingPoint, law_of_notMem hs, ae_dirac_iff hm]
    exact fun _ ↦ rfl

/-- The restart formula for the laws of the time-changed paths, at every optional time. -/
private theorem restart (h : SpeedSupport.Base I ν) (hW : IsRealBrownianFamily W) (e : EReal) {τ : ContinuousPath EReal → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ) {D : Set (ContinuousPath EReal)}
    (hm : MeasurableSet[hτ.ambientSpace] D) (hD : ∀ z ∈ D, τ z ≠ ⊤) {g : ContinuousPath EReal → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z in D, g (z.shift ((τ z).untopD 0)) ∂law I ν W e = ∫⁻ z in D, ∫⁻ v, g v ∂law I ν W (z.1 ((τ z).untopD 0)) ∂law I ν W e := by
  have hDm : MeasurableSet D := hm.1
  have hL : Measurable fun z : ContinuousPath EReal ↦ g (z.shift ((τ z).untopD 0)) :=
    hg.comp (TimeValues.shift.comp ((hτ.measurable'.untopD 0).prodMk measurable_id))
  have hR : Measurable fun z : ContinuousPath EReal ↦ ∫⁻ v, g v ∂law I ν W (z.1 ((τ z).untopD 0)) :=
    hg.lintegral_kernel.comp ((TimeValues.past hτ).mono (fun _ hB ↦ hB.1) le_rfl)
  by_cases he : e ∈ states I
  · obtain ⟨x, hx, rfl⟩ := exists_of_mem_states he
    have hZ := TraceContinuity.meas ν
    have hgood : ∀ᵐ w ∂W x, IsOccGood w ∧ ∀ t : ℝ≥0, ClockInverse.inv ν t w < ⊤ :=
      (Internal.LocalTime.ae_isOccGood hW x).and (ClockGrowth.finite hW (SpeedSupport.facts h).2.1 x)
    obtain ⟨ρ, hρ, F, hF, hFt, hFD, hρe⟩ := ClockPullback.pull ν
      (hgood.mono fun w hw ↦ TraceContinuity.changed_apply h hw.1 hw.2) (hgood.mono fun w hw ↦ hw.2) hτ hm hD
    have hFm : MeasurableSet F := hF.1
    rw [law_coe hx, setLIntegral_map hDm hL hZ, setLIntegral_map hDm hR hZ, ← setLIntegral_congr hFD, ← setLIntegral_congr hFD]
    -- on `F` the state and the future of the time-changed path are read on the original path at the time `ρ`
    have key : ∀ᵐ w ∂W x, w ∈ F →
        (TraceContinuity.changed ν w).shift ((τ (TraceContinuity.changed ν w)).untopD 0) =
            TraceContinuity.changed ν (w.shift ((ρ w).untopD 0)) ∧
          law I ν W ((TraceContinuity.changed ν w).1 ((τ (TraceContinuity.changed ν w)).untopD 0)) =
            (W (w.1 ((ρ w).untopD 0))).map (TraceContinuity.changed ν) := by
      filter_upwards [hgood, hρe] with w hw hr hwF
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (hFt w hwF)
      have hs' := (hr hwF).symm.trans hs.symm
      rw [← hs, WithTop.untopD_coe]
      refine ⟨changed_shift h hw.1 hw.2 hs', ?_⟩
      rw [TraceContinuity.changed_apply h hw.1 hw.2, hs', WithTop.untopD_coe]
      exact law_coe (TraceContinuity.mem_closure h hw.1 hs')
    calc
      _ = ∫⁻ w in F, g (TraceContinuity.changed ν (w.shift ((ρ w).untopD 0))) ∂W x :=
        setLIntegral_congr_fun_ae hFm (key.mono fun w hw hwF ↦ by rw [(hw hwF).1])
      _ = ∫⁻ w in F, ∫⁻ v, g (TraceContinuity.changed ν v) ∂W (w.1 ((ρ w).untopD 0)) ∂W x :=
        (isTranslationFamily_of_isRealBrownianFamily hW).setLIntegral_shift x hρ hF hFt (hg.comp hZ)
      _ = _ := setLIntegral_congr_fun_ae hFm (key.mono fun w hw hwF ↦ by rw [(hw hwF).2, lintegral_map hg hZ])
  · classical
    rw [law_of_notMem he, setLIntegral_dirac' hL hDm, setLIntegral_dirac' hR hDm]
    refine if_congr Iff.rfl ?_ rfl
    change g (constPath e) = ∫⁻ v, g v ∂law I ν W e
    rw [law_of_notMem he, lintegral_dirac' _ hg]

/-- The laws of the time-changed Brownian motions form a diffusion in `I`. -/
private theorem isDiffusion_law (h : SpeedSupport.Base I ν) (ho : ∀ e ∈ closure I \ I, e ∈ ν.singularitySet)
    (hW : IsRealBrownianFamily W) : IsDiffusion I (law I ν W) := by
  refine Restart.converse h.1 (isMarkovKernel_law hW) (fun e ↦ ?_) (fun x hx ↦ ?_) (fun e he ↦ absorbing h ho hW he)
    (fun e _ hτ _ hm hD _ hg ↦ restart h hW e hτ hm hD hg)
  · have h0 : Measurable fun z : ContinuousPath EReal ↦ z.1 0 := (measurable_pi_apply (0 : ℝ≥0)).comp measurable_subtype_coe
    have hm : MeasurableSet {z : ContinuousPath EReal | z.1 0 = e} := h0 (measurableSet_singleton e)
    by_cases he : e ∈ states I
    · obtain ⟨x, hx, rfl⟩ := exists_of_mem_states he
      rw [law_coe hx, ae_map_iff (TraceContinuity.meas ν).aemeasurable hm]
      exact (TraceContinuity.paths h hW hx).mono fun w hw ↦ hw.1
    · rw [law_of_notMem he, ae_dirac_iff hm]
      rfl
  · rw [law_coe (subset_closure hx), ae_map_iff (TraceContinuity.meas ν).aemeasurable (measurableSet_forall_mem isClosed_closure)]
    filter_upwards [Internal.LocalTime.ae_isOccGood hW x, ClockGrowth.finite hW (SpeedSupport.facts h).2.1 x,
      TraceContinuity.paths h hW (subset_closure hx)] with w hw hf hp t
    rw [TraceContinuity.changed_apply h hw hf]
    exact image_closure_subset_closure_image continuous_coe_real_ereal ⟨_, hp.2.2 t, rfl⟩

/-- The laws of the time-changed Brownian motions are based on the measure `ν`, for every version of
the local time. -/
private theorem isTimeChangeMeasure_law (h : SpeedSupport.Base I ν) (hW : IsRealBrownianFamily W) :
    IsTimeChangeMeasure I (law I ν W) ν where
  measure_compl_closure := h.2.2.1
  measure_Icc := h.2.2.2
  map_eq W' L hW' hL x hx := by
    obtain rfl := isRealBrownianFamily_unique hW hW'
    rw [law_coe hx, Measure.map_map measurable_subtype_coe (TraceContinuity.meas ν)]
    refine Measure.map_congr ?_
    filter_upwards [TraceContinuity.paths h hW hx, hL.ae_nonneg x, hL.ae_continuous x, hL.ae_map_eq_withDensity x] with w hw hn hc hd
    funext t
    have hclock (s : ℝ≥0) : levelClock ν L s w = levelClock ν occDensity s w :=
      lintegral_congr fun y ↦ by rw [occDensity_eq_of_isOccGood hc hn hd y s]
    have hinv : inverseRate (levelClock ν L) (t : ℝ≥0∞) w = inverseRate (levelClock ν occDensity) (t : ℝ≥0∞) w := by
      simp only [inverseRate, debut, Set.mem_ofPred_eq, hclock]
    rw [Function.comp_apply, hw.2.1 t, clockChangedProcess, clockChangedProcess, hinv]

/-- Let `ν` be a measure carried by the closure of an interval `I`, positive and finite on the
segments of its interior, such that every finite endpoint of `I` outside `I` is in the singular set
of `ν`. Then the Brownian motions with the time change based on `ν` form a diffusion in `I`. -/
theorem construct (h : SpeedSupport.Base I ν) (ho : ∀ e ∈ closure I \ I, e ∈ ν.singularitySet) :
    ∃ P : Kernel EReal (ContinuousPath EReal), IsDiffusion I P ∧ IsTimeChangeMeasure I P ν := by
  obtain ⟨W, hW⟩ := exists_isRealBrownianFamily
  exact ⟨law I ν W, isDiffusion_law h ho hW, isTimeChangeMeasure_law h hW⟩

end TraceMarkov

end Kallenberg.Internal.OneDimensionalDiffusions
