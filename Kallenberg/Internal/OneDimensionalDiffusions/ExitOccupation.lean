/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.ExitPotential
public import Kallenberg.Internal.OneDimensionalDiffusions.NaturalClock
public import Kallenberg.Internal.OneDimensionalDiffusions.NaturalReturn
import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
import Kallenberg.Internal.OneDimensionalDiffusions.IntervalEnds
import Kallenberg.Internal.OneDimensionalDiffusions.NoHolding
import Kallenberg.Internal.OneDimensionalDiffusions.SingularDebut
import Kallenberg.Internal.OneDimensionalDiffusions.SpeedSupport
import Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
import Kallenberg.Internal.JumpProcess.Points
import Kallenberg.Internal.Feller.CharacteristicOperatorFormula

/-! # Auxiliary results: Green occupation and mean exit time

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.ClockLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

open Kallenberg.Internal.LocalTime

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {ν : Measure ℝ}

/-- The set of continuous paths in the extended line that stay at a fixed state is measurable. -/
private lemma measurableSet_forall_eval_eq (e : EReal) :
    MeasurableSet {z : ContinuousPath EReal | ∀ t : ℝ≥0, z.1 t = e} := by
  have h : {z : ContinuousPath EReal | ∀ t : ℝ≥0, z.1 t = e} =
      ⋂ n, {z : ContinuousPath EReal | z.1 (TopologicalSpace.denseSeq ℝ≥0 n) = e} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun hz n ↦ hz _, fun hz t ↦ ?_⟩
    exact (TopologicalSpace.denseRange_denseSeq ℝ≥0).induction_on t
      (isClosed_eq z.2 continuous_const) hz
  rw [h]
  exact MeasurableSet.iInter fun n ↦ by
    have hm : Measurable fun z : ContinuousPath EReal =>
        z.1 (TopologicalSpace.denseSeq ℝ≥0 n) :=
      (measurable_pi_apply (TopologicalSpace.denseSeq ℝ≥0 n)).comp measurable_subtype_coe
    exact hm (measurableSet_singleton e)

/-- If a real point of the closure of `I` belongs to the singular set of `ν`, then it is absorbing
for any diffusion which is a time-changed Brownian motion based on `ν`. -/
private lemma absorbing_of_mem_singularitySet (hν : IsTimeChangeMeasure I P ν) (hbase : SpeedSupport.Base I ν)
    {x : ℝ} (hx : x ∈ closure I) (hs : x ∈ ν.singularitySet) :
    IsAbsorbingPoint P (x : EReal) := by
  obtain ⟨W, hw⟩ := exists_isRealBrownianFamily
  have hlaw := NaturalClock.law hν hbase hw hx
  have hm : MeasurableSet {z : ContinuousPath EReal | ∀ t : ℝ≥0, z.1 t = (x : EReal)} :=
    measurableSet_forall_eval_eq (x : EReal)
  rw [IsAbsorbingPoint, hlaw, ae_map_iff (TraceContinuity.meas ν).aemeasurable hm]
  filter_upwards [Internal.LocalTime.ae_isOccGood hw x, ClockGrowth.finite hw (SpeedSupport.facts hbase).2.1 x,
    SingularDebut.afterHit hw ν x, (isTranslationFamily_of_isRealBrownianFamily hw).ae_eval_zero x]
    with w hgood hfin hafter h0
  intro t
  have hz : ClockInverse.inv ν t w = ((0 : ℝ≥0) : WithTop ℝ≥0) := by
    refine le_antisymm (le_of_forall_gt fun c hc ↦ ?_) (WithTop.coe_le_iff.2 fun _ _ ↦ zero_le)
    obtain ⟨p, hp, hpc⟩ := WithTop.lt_iff_exists_coe_btwn.1 hc
    have hinv : ClockInverse.inv ν t w ≤ (p : WithTop ℝ≥0) := by
      rw [ClockInverse.eq ν hgood]
      refine sInf_le ⟨p, ?_, rfl⟩
      change (t : ℝ≥0∞) < levelClock ν occDensity p w
      rw [hafter 0 p (WithTop.coe_lt_coe.1 hp) (h0.symm ▸ hs)]
      exact ENNReal.coe_lt_top
    exact hinv.trans_lt hpc
  rw [TraceContinuity.changed_apply hbase hgood hfin, hz, WithTop.untopD_coe, h0]

/-- In the recurrent case, the singular set of the time-change measure is empty. -/
private lemma singularitySet_eq_empty_of_recurrent (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν)
    (hbase : SpeedSupport.Base I ν) (hr : IsRecurrentDiffusion I P) : ν.singularitySet = ∅ := by
  have hs := isOnNaturalScale_of_isTimeChangeMeasure hP hν
  obtain ⟨-, hrefl⟩ := (NaturalReturn.classify hP hs).mp hr
  have hfacts := SpeedSupport.facts hbase
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hysing
  have hycl : y ∈ closure I := hfacts.2.2.2.1 hysing
  by_cases hyint : y ∈ interior I
  · exact Set.disjoint_left.1 hfacts.2.2.1 hyint hysing
  · have hyend : y ∈ closure I \ interior I := ⟨hycl, hyint⟩
    have hrefl_y := hrefl y hyend
    have habs_y := absorbing_of_mem_singularitySet hν hbase hycl hysing
    exact (isReflectingPoint_iff_not_isAbsorbingPoint hP (y : EReal)).1.mp hrefl_y habs_y

/-- For barriers in the closure of `I` in the extended line, no singular point lies strictly between
them. -/
private lemma singular_notMem_Ioo_of_mem_closure (hP : IsRegularDiffusion I P) (hbase : SpeedSupport.Base I ν)
    {a b : EReal} (ha : a ∈ closure ((↑) '' I : Set EReal)) (hb : b ∈ closure ((↑) '' I : Set EReal)) :
    ∀ y ∈ ν.singularitySet, (y : EReal) ∉ Set.Ioo a b := by
  obtain ⟨l, r, -, hcl, hint, -, -⟩ := IntervalEnds.ends hP.ordConnected hP.nonempty_interior
  have ha_in : a ∈ Set.Icc l r := hcl ▸ ha
  have hb_in : b ∈ Set.Icc l r := hcl ▸ hb
  intro y hysing hyIoo
  have hy_int : (y : EReal) ∈ ((↑) '' interior I : Set EReal) := by
    rw [hint]
    exact ⟨ha_in.1.trans_lt hyIoo.1, hyIoo.2.trans_le hb_in.2⟩
  obtain ⟨z, hz, hzy⟩ := hy_int
  have hzy' : z = y := EReal.coe_injective hzy
  rw [hzy'] at hz
  exact Set.disjoint_left.1 (SpeedSupport.facts hbase).2.2.1 hz hysing

/-- A finite barrier in the closure of `I` in the extended line, hit by a real path, belongs to the
closure of `I`. -/
private lemma mem_closure_of_eq_barrier (hP : IsRegularDiffusion I P)
    {y : ℝ} {a b : EReal} (ha : a ∈ closure ((↑) '' I : Set EReal)) (hb : b ∈ closure ((↑) '' I : Set EReal))
    (hy : (y : EReal) = a ∨ (y : EReal) = b) : y ∈ closure I := by
  obtain ⟨l, r, -, hcl, -, hclI, -⟩ := IntervalEnds.ends hP.ordConnected hP.nonempty_interior
  have hyIcc : (y : EReal) ∈ Set.Icc l r := by
    rcases hy with h | h
    · rw [h]
      exact hcl ▸ ha
    · rw [h]
      exact hcl ▸ hb
  rw [hclI]
  exact hyIcc

/-- A finite barrier which is either `⊥`, `⊤`, or in the closure of `I` in the extended line, hit by
a real path, belongs to the closure of `I`. -/
private lemma mem_closure_of_eq_barrier_of_inf_or_mem (hP : IsRegularDiffusion I P)
    {y : ℝ} {a b : EReal}
    (ha : a = ⊥ ∨ a ∈ closure ((↑) '' I : Set EReal))
    (hb : b = ⊤ ∨ b ∈ closure ((↑) '' I : Set EReal))
    (hy : (y : EReal) = a ∨ (y : EReal) = b) : y ∈ closure I := by
  obtain ⟨l, r, -, hcl, -, hclI, -⟩ := IntervalEnds.ends hP.ordConnected hP.nonempty_interior
  rcases hy with h | h
  · rcases ha with hbot | hmem
    · exact absurd (h.trans hbot) (EReal.coe_ne_bot y)
    · have hyIcc : (y : EReal) ∈ Set.Icc l r := hcl ▸ (h ▸ hmem)
      rw [hclI]
      exact hyIcc
  · rcases hb with htop | hmem
    · exact absurd (h.trans htop) (EReal.coe_ne_top y)
    · have hyIcc : (y : EReal) ∈ Set.Icc l r := hcl ▸ (h ▸ hmem)
      rw [hclI]
      exact hyIcc

/-- The occupation integral of a measurable test function before the first hit of two barriers is
measurable in the path. -/
private lemma measurable_occupation (a b : EReal) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun ω : ContinuousPath EReal ↦
      ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < firstHitTimePair a b ω.1},
        f (ω.1 t).toReal ∂lebesgueNNReal := by
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  let H : ContinuousPath EReal → WithTop ℝ≥0 := fun ω ↦ firstHitTimePair a b ω.1
  have hH : Measurable H := (HitEvents.hit_pair a b).measurable'
  let g : ℝ≥0 × ContinuousPath EReal → ℝ≥0∞ := fun p ↦
    if (p.1 : WithTop ℝ≥0) < H p.2 then f ((p.2.1 p.1).toReal) else 0
  have hS : MeasurableSet {p : ℝ≥0 × ContinuousPath EReal | (p.1 : WithTop ℝ≥0) < H p.2} :=
    measurableSet_lt (WithTop.continuous_coe.measurable.comp measurable_fst) (hH.comp measurable_snd)
  have hval : Measurable fun p : ℝ≥0 × ContinuousPath EReal ↦ f ((p.2.1 p.1).toReal) :=
    hf.comp (measurable_ereal_toReal.comp TimeValues.joint)
  have hg : Measurable g := Measurable.ite hS hval measurable_const
  have hgmeas : Measurable fun ω : ContinuousPath EReal ↦ ∫⁻ t : ℝ≥0, g (t, ω) ∂lebesgueNNReal :=
    Measurable.lintegral_prod_left' hg
  have hFω : ∀ ω : ContinuousPath EReal,
      (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < firstHitTimePair a b ω.1},
        f (ω.1 t).toReal ∂lebesgueNNReal) =
      ∫⁻ t : ℝ≥0, g (t, ω) ∂lebesgueNNReal := by
    intro ω
    rw [← lintegral_indicator (Kallenberg.Internal.Feller.measurableSet_coe_lt (H ω))]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : (t : WithTop ℝ≥0) < H ω
    · have ht' : t ∈ {s : ℝ≥0 | (s : WithTop ℝ≥0) < H ω} := ht
      rw [Set.indicator_of_mem ht']
      simp only [g]
      rw [ite_eq_left ht]
    · have ht' : t ∉ {s : ℝ≥0 | (s : WithTop ℝ≥0) < H ω} := ht
      rw [Set.indicator_of_notMem ht']
      simp only [g]
      rw [ite_eq_right ht]
  rw [show (fun ω : ContinuousPath EReal ↦
        ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < firstHitTimePair a b ω.1},
          f (ω.1 t).toReal ∂lebesgueNNReal) =
      (fun ω : ContinuousPath EReal ↦ ∫⁻ t : ℝ≥0, g (t, ω) ∂lebesgueNNReal) from funext hFω]
  exact hgmeas

/-- [kallenberg2021], Lemma 33.10, formula (12): let `X` be a regular diffusion in `I` which is a
time-changed Brownian motion based on `ν`. Then
`E_x ∫_0^{τ_{a,b}} f(X_t) dt = ∫ g_{a,b}(x, y) f(y) ν(dy)` for every measurable `f ≥ 0` and all
`a ≤ x ≤ b`, in two cases: if `a` and `b` are in the closure of `I` in the extended line; and, for a
recurrent diffusion, if each of them is in the closure of `I` or infinite. The function `g_{a,b}` is
`0` outside `[a, b]`, and at `a` and `b`, where `ν` can have an infinite mass: there `0 · ∞ = 0`. In
the first case an endpoint can be infinite if `I` is unbounded, without recurrence. -/
theorem lintegral_lintegral_firstHitTimePair_eq (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) {a b : EReal}
    (h : (a ∈ closure ((↑) '' I : Set EReal) ∧ b ∈ closure ((↑) '' I : Set EReal)) ∨
      IsRecurrentDiffusion I P ∧ (a = ⊥ ∨ a ∈ closure ((↑) '' I : Set EReal)) ∧ (b = ⊤ ∨ b ∈ closure ((↑) '' I : Set EReal)))
    {x : ℝ} (hx : x ∈ closure I) (hax : a ≤ x) (hxb : (x : EReal) ≤ b) :
    ∫⁻ ω, ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < firstHitTimePair a b ω.1}, f (ω.1 t).toReal ∂lebesgueNNReal ∂P (x : EReal) =
      ∫⁻ y, intervalGreenFunction a b x y * f y ∂ν := by
  have hbase : SpeedSupport.Base I ν :=
    ⟨hP.ordConnected, hP.nonempty_interior, hν.measure_compl_closure, hν.measure_Icc⟩
  have hc : ∀ y ∈ ν.singularitySet, (y : EReal) ∉ Set.Ioo a b := by
    rcases h with ⟨ha, hb⟩ | ⟨hr, ha, hb⟩
    · exact singular_notMem_Ioo_of_mem_closure hP hbase ha hb
    · have hsing := singularitySet_eq_empty_of_recurrent hP hν hbase hr
      intro y hy
      rw [hsing] at hy
      exact hy.elim
  have hd : ∀ y : ℝ, (y : EReal) = a ∨ (y : EReal) = b → y ∈ closure I := by
    rcases h with ⟨ha, hb⟩ | ⟨-, ha, hb⟩
    · exact fun y hy ↦ mem_closure_of_eq_barrier hP ha hb hy
    · exact fun y hy ↦ mem_closure_of_eq_barrier_of_inf_or_mem hP ha hb hy
  obtain ⟨W, hw⟩ := exists_isRealBrownianFamily
  have hlaw := NaturalClock.law hν hbase hw hx
  have hF := measurable_occupation a b hf
  calc
    ∫⁻ ω, ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < firstHitTimePair a b ω.1},
        f (ω.1 t).toReal ∂lebesgueNNReal ∂P (x : EReal)
        = ∫⁻ ω, ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < firstHitTimePair a b ω.1},
            f (ω.1 t).toReal ∂lebesgueNNReal ∂((W x).map (TraceContinuity.changed ν)) := by rw [hlaw]
    _ = ∫⁻ w, ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < firstHitTimePair a b (TraceContinuity.changed ν w).1},
            f ((TraceContinuity.changed ν w).1 t).toReal ∂lebesgueNNReal ∂W x :=
          lintegral_map hF (TraceContinuity.meas ν)
    _ = ∫⁻ y, intervalGreenFunction a b x y * f y ∂ν :=
          ExitPotential.potential hbase hw hax hxb hc hd hf

/-- [kallenberg2021], formula (14) of Chapter 33: under the conditions of Lemma 33.10,
`E_x τ_{a,b} = ∫ g_{a,b}(x, y) ν(dy)`. -/
theorem meanExitTime_eq_lintegral_intervalGreenFunction (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν) {a b : EReal}
    (h : (a ∈ closure ((↑) '' I : Set EReal) ∧ b ∈ closure ((↑) '' I : Set EReal)) ∨
      IsRecurrentDiffusion I P ∧ (a = ⊥ ∨ a ∈ closure ((↑) '' I : Set EReal)) ∧ (b = ⊤ ∨ b ∈ closure ((↑) '' I : Set EReal)))
    {x : ℝ} (hx : x ∈ closure I) (hax : a ≤ x) (hxb : (x : EReal) ≤ b) :
    meanExitTime P a b x = ∫⁻ y, intervalGreenFunction a b x y ∂ν := by
  have hocc := lintegral_lintegral_firstHitTimePair_eq hP hν (f := fun _ : ℝ => (1 : ℝ≥0∞)) measurable_const
    h hx hax hxb
  calc
    meanExitTime P a b x
        = ∫⁻ ω, ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < firstHitTimePair a b ω.1},
            (fun _ : ℝ => (1 : ℝ≥0∞)) (ω.1 t).toReal ∂lebesgueNNReal ∂P (x : EReal) := by
          rw [meanExitTime]
          refine lintegral_congr fun ω ↦ ?_
          rw [setLIntegral_one, Kallenberg.Internal.Feller.lebesgueNNReal_coe_lt]
    _ = ∫⁻ y, intervalGreenFunction a b x y * (1 : ℝ≥0∞) ∂ν := hocc
    _ = ∫⁻ y, intervalGreenFunction a b x y ∂ν := by
          refine lintegral_congr fun y ↦ ?_
          rw [mul_one]

end Kallenberg.Internal.OneDimensionalDiffusions
