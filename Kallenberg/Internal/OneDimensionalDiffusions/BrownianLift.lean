/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.LocalTime.ContinuousOccupationDensity
public import Kallenberg.Internal.LocalTime.BrownianOccupationDensity
import all Kallenberg.Internal.LocalTime.BrownianOccupationDensity -- private `isOccupationDensityField_occDensity`
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Kallenberg.Internal.OneDimensionalDiffusions.ClockInverse
import Kallenberg.Internal.FunctionalConvergence.PathMeasurability
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Auxiliary results: Canonical continuous paths and law transport

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Clocks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.LocalTime
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

/-- If the coordinates of a process are a.e. measurable and its paths are a.e. continuous, its
`ContinuousMap.ofPath` bundle is a.e. measurable. -/
private lemma aemeasurable_ofPath {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    (hmeas : ∀ t, AEMeasurable (fun ω ↦ X t ω) P) :
    AEMeasurable (fun ω ↦ ContinuousMap.ofPath (fun t ↦ X t ω)) P := by
  refine Kallenberg.Internal.FunctionalConvergence.aemeasurable_continuousMap_of_eval fun t ↦ ?_
  have hcongr : (fun ω ↦ ContinuousMap.ofPath (fun s ↦ X s ω) t) =ᵐ[P]
      fun ω ↦ X t ω := by
    filter_upwards [hcont] with ω hω
    simp [ContinuousMap.ofPath, hω]
  exact (aemeasurable_congr hcongr).2 (hmeas t)

/-- A process whose coordinates are a.e. measurable and whose paths are a.e. continuous has a
measurable version in the space of continuous paths. -/
private lemma exists_measurable_continuousPath_version {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    (hmeas : ∀ t, AEMeasurable (fun ω ↦ X t ω) P) :
    ∃ Z : Ω → ContinuousPath ℝ, Measurable Z ∧ (∀ᵐ ω ∂P, ∀ t, (Z ω).1 t = X t ω) := by
  classical
  let Cmap : Ω → C(ℝ≥0, ℝ) := fun ω ↦ ContinuousMap.ofPath (fun t ↦ X t ω)
  have hCmap : AEMeasurable Cmap P := aemeasurable_ofPath hcont hmeas
  let Zmap : Ω → C(ℝ≥0, ℝ) := hCmap.mk Cmap
  have hZmap_meas : Measurable Zmap := hCmap.measurable_mk
  have hZmap_eq : Cmap =ᵐ[P] Zmap := hCmap.ae_eq_mk
  let Z : Ω → ContinuousPath ℝ := fun ω ↦ ⟨fun t ↦ Zmap ω t, (Zmap ω).continuous⟩
  have hZmeas : Measurable Z := by
    refine measurable_continuousPath_of_eval fun t ↦ ?_
    exact (ContinuousMap.measurable_eval t).comp hZmap_meas
  refine ⟨Z, hZmeas, ?_⟩
  filter_upwards [hZmap_eq, hcont] with ω hω hcontω
  intro t
  change Zmap ω t = X t ω
  have hEval : Zmap ω t = Cmap ω t := by rw [hω]
  rw [hEval]
  change ContinuousMap.ofPath (fun s ↦ X s ω) t = X t ω
  simp [ContinuousMap.ofPath, hcontω]

/-- A measurable continuous-path version of a Brownian motion `X - x` has law `W x` for any
Brownian family `W`. -/
private lemma map_eq_of_isBrownian_version {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {W : Kernel ℝ (ContinuousPath ℝ)} (hW : IsRealBrownianFamily W) {X : ℝ≥0 → Ω → ℝ} {x : ℝ}
    (hB : IsBrownianReal (fun t ω ↦ X t ω - x) P) {Z : Ω → ContinuousPath ℝ} (hZ : Measurable Z)
    (hZeq : ∀ᵐ ω ∂P, ∀ t, (Z ω).1 t = X t ω) :
    P.map Z = W x := by
  have hPprob : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hWprob : IsProbabilityMeasure (W x) := (hW x).isGaussianProcess.isProbabilityMeasure
  have hZeq_t (t : ℝ≥0) : (fun ω ↦ (Z ω).1 t - x) =ᵐ[P] fun ω ↦ X t ω - x := by
    filter_upwards [hZeq] with ω hω
    rw [hω t]
  have hB' : IsBrownianReal (fun t ω ↦ (Z ω).1 t - x) P := by
    refine ⟨hB.toIsPreBrownianReal.congr (fun t ↦ (hZeq_t t).symm), ?_⟩
    filter_upwards with ω
    exact (Z ω).2.sub continuous_const
  have hraw := map_path_eq_of_isBrownianReal
    (fun t ↦ (measurable_continuousPath_eval t).sub_const x) (hW x)
    (fun t ↦ ((measurable_continuousPath_eval t).comp hZ).sub_const x) hB'
  simp only [Function.comp_apply] at hraw
  have hmeasZraw : Measurable (fun ω ↦ fun t : ℝ≥0 ↦ (Z ω).1 t - x) :=
    measurable_pi_iff.2 fun t ↦ ((measurable_continuousPath_eval t).comp hZ).sub_const x
  have hmeasWraw : Measurable (fun ω : ContinuousPath ℝ ↦ fun t : ℝ≥0 ↦ ω.1 t - x) :=
    measurable_pi_iff.2 fun t ↦ (measurable_continuousPath_eval t).sub_const x
  let addx : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) := fun f t ↦ f t + x
  have haddx : Measurable addx :=
    measurable_pi_iff.2 fun t ↦ (measurable_pi_apply t).add measurable_const
  have hraw' := congrArg (fun η : Measure (ℝ≥0 → ℝ) => η.map addx) hraw
  rw [Measure.map_map haddx hmeasZraw, Measure.map_map haddx hmeasWraw] at hraw'
  have hcompZ : (addx ∘ fun ω ↦ fun t : ℝ≥0 ↦ (Z ω).1 t - x) = Subtype.val ∘ Z := by
    funext ω t
    simp [addx]
  have hcompW : (addx ∘ fun ω : ContinuousPath ℝ ↦ fun t : ℝ≥0 ↦ ω.1 t - x) = Subtype.val := by
    funext ω t
    simp [addx]
  rw [hcompZ, hcompW, ← Measure.map_map measurable_subtype_coe hZ] at hraw'
  exact map_continuousPath_val_injective hraw'

/-- The inverse clock `ClockInverse.inv ν t` is measurable, for every measure `ν` and level `t`. -/
private lemma measurable_clockInverse (ν : Measure ℝ) (t : ℝ≥0) :
    Measurable (ClockInverse.inv ν t) := by
  refine measurable_of_Iic (fun z : WithTop ℝ≥0 => ?_)
  induction z using WithTop.recTopCoe with
  | top =>
      have hset : ClockInverse.inv ν t ⁻¹' Set.Iic (⊤ : WithTop ℝ≥0) = Set.univ := by
        ext w
        simp
      rw [hset]
      exact MeasurableSet.univ
  | coe q =>
      have hset : ClockInverse.inv ν t ⁻¹' Set.Iic (q : WithTop ℝ≥0) =
          {w : ContinuousPath ℝ | ClockInverse.inv ν t w ≤ (q : WithTop ℝ≥0)} := rfl
      rw [hset]
      exact (Filtration.pathRightCont (S := ℝ) Continuous).le q _
        ((ClockInverse.stop ν t).measurableSet_le q)

/-- The inverse rate depends only on the values of the clock. -/
private lemma inverseRate_congr {Ω Ω' : Type*} (C : ℝ≥0 → Ω → ℝ≥0∞)
    (C' : ℝ≥0 → Ω' → ℝ≥0∞) (ω : Ω) (ω' : Ω') (t : ℝ≥0∞)
    (h : ∀ s, C s ω = C' s ω') :
    inverseRate C t ω = inverseRate C' t ω' := by
  unfold inverseRate debut
  congr 1
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s, ?_, rfl⟩
    simp only [Set.mem_ofPred_eq] at hs ⊢
    rwa [← h s]
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s, ?_, rfl⟩
    simp only [Set.mem_ofPred_eq] at hs ⊢
    rwa [h s]

/-- For a Brownian family `W` and a probability measure `μ` on `ℝ`, almost every path of the
mixture `μ.bind W` has a continuous occupation density. -/
theorem BrownianLift.good {W : Kernel ℝ (ContinuousPath ℝ)} (hW : IsRealBrownianFamily W)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] : ∀ᵐ w ∂μ.bind W, IsOccGood w := by
  let T : ContinuousPath ℝ → ContinuousPath ℝ := fun w ↦ translatePath (-w.1 0) w
  have hTmeas : Measurable T := by
    refine measurable_continuousPath_of_eval fun t ↦ ?_
    change Measurable fun w : ContinuousPath ℝ ↦ -w.1 0 + w.1 t
    exact (measurable_continuousPath_eval 0).neg.add (measurable_continuousPath_eval t)
  have hTlaw : (μ.bind W).map T = W 0 := by
    have hWmeas : Measurable W := Kernel.measurable W
    rw [Measure.map_bind hWmeas.aemeasurable hTmeas.aemeasurable]
    have hTfam : IsTranslationFamily W := isTranslationFamily_of_isRealBrownianFamily hW
    have hWmap : ∀ x : ℝ, (W x).map T = W 0 := by
      intro x
      have hx0 : ∀ᵐ w ∂W x, w.1 0 = x := by
        filter_upwards [(hW x).eval_zero_ae_eq_zero] with w hw
        exact sub_eq_zero.mp hw
      calc
        (W x).map T = (W x).map (translatePath (-x)) := by
          apply Measure.map_congr
          filter_upwards [hx0] with w hw
          change translatePath (-w.1 0) w = translatePath (-x) w
          rw [hw]
        _ = W 0 := by simpa using (hTfam.eq_map_translatePath x 0).symm
    calc
      μ.bind (fun x ↦ (W x).map T) = μ.bind (fun _ : ℝ ↦ W 0) := by
        congr 1
        funext x
        exact hWmap x
      _ = W 0 := by
        rw [Measure.bind_const, measure_univ, one_smul]
  have hgoodmap : ∀ᵐ y ∂(μ.bind W).map T, IsOccGood y := by
    rw [hTlaw]
    exact ae_isOccGood hW 0
  filter_upwards [ae_of_ae_map hTmeas.aemeasurable hgoodmap] with w hw
  exact (isOccGood_translatePath_iff (-w.1 0) w).1 hw

/-- The product of a measure on `ℝ` and the Brownian law at `0`, mapped by path translation, is the
mixture of the Brownian family. -/
private lemma prod_map_translatePath_eq_bind {W : Kernel ℝ (ContinuousPath ℝ)}
    (hW : IsRealBrownianFamily W) (μ : Measure ℝ) :
    (μ.prod (W 0)).map (fun p : ℝ × ContinuousPath ℝ ↦ translatePath p.1 p.2) = μ.bind W := by
  classical
  have hW0prob : IsProbabilityMeasure (W 0) := (hW 0).isGaussianProcess.isProbabilityMeasure
  have hT : IsTranslationFamily W := isTranslationFamily_of_isRealBrownianFamily hW
  let F : ℝ × ContinuousPath ℝ → ContinuousPath ℝ := fun p ↦ translatePath p.1 p.2
  have hF : Measurable F := measurable_translatePath_uncurry
  have hprod : μ.prod (W 0) = μ.bind (fun x : ℝ ↦ (W 0).map (Prod.mk x)) :=
    Measure.prod_eq_of_sfinite μ (W 0)
  calc
    (μ.prod (W 0)).map F
        = (μ.bind (fun x : ℝ ↦ (W 0).map (Prod.mk x))).map F := by rw [hprod]
    _ = μ.bind (fun x : ℝ ↦ ((W 0).map (Prod.mk x)).map F) := by
      rw [Measure.map_bind (Measurable.map_prodMk_left (ν := W 0)).aemeasurable hF.aemeasurable]
    _ = μ.bind (fun x : ℝ ↦ (W 0).map (translatePath x)) := by
      congr 1
      funext x
      calc
        ((W 0).map (Prod.mk x)).map F = (W 0).map (F ∘ Prod.mk x) := by
          rw [Measure.map_map hF measurable_prodMk_left]
        _ = (W 0).map (translatePath x) := rfl
    _ = μ.bind W := by
      congr 1
      funext x
      exact (hT.eq_map_zero x).symm

/-- A random continuous-path version of a process `B` whose increments after its random initial
value are Brownian, when the initial value is independent of the increments, has the law obtained by
mixing the Brownian laws against the law of the initial value. -/
theorem BrownianLift.lift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : Kernel ℝ (ContinuousPath ℝ)}
    {B : ℝ≥0 → Ω → ℝ} (h0 : Measurable (B 0))
    (h : IsBrownianReal (fun t w ↦ B t w - B 0 w) μ)
    (hi : IndepFun (B 0) (fun w t ↦ B t w - B 0 w) μ) (hW : IsRealBrownianFamily W) :
    ∃ Z : Ω → ContinuousPath ℝ, Measurable Z ∧ (∀ᵐ w ∂μ, ∀ t, (Z w).1 t = B t w) ∧
      μ.map Z = (μ.map (B 0)).bind W := by
  classical
  have hμprob : IsProbabilityMeasure μ := h.isGaussianProcess.isProbabilityMeasure
  let V : ℝ≥0 → Ω → ℝ := fun t w ↦ B t w - B 0 w
  have hVmeas : ∀ t, AEMeasurable (fun w ↦ V t w) μ := fun t ↦ h.aemeasurable t
  obtain ⟨Y, hYmeas, hYeq⟩ := exists_measurable_continuousPath_version h.cont hVmeas
  have hYlaw : μ.map Y = W 0 := by
    have hBzero : IsBrownianReal (fun t w ↦ V t w - 0) μ := by simpa using h
    exact map_eq_of_isBrownian_version hW hBzero hYmeas hYeq
  have hcoord_eq : ∀ᵐ w ∂μ, ∀ t, (Y w).1 t = V t w := hYeq
  have hVeqY : (fun w t ↦ B t w - B 0 w) =ᵐ[μ] fun w ↦ (Y w).1 := by
    filter_upwards [hYeq] with w hw
    funext t
    exact (hw t).symm
  have hiYcoord : IndepFun (B 0) (fun w ↦ (Y w).1) μ :=
    hi.congr (EventuallyEq.refl _ _) hVeqY
  have hiY : IndepFun (B 0) Y μ := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    rw [MeasurableSpace.measurableSet_comap] at ht
    obtain ⟨t', ht', rfl⟩ := ht
    exact hiYcoord.measure_inter_preimage_eq_mul s t' hs ht'
  have hprod : μ.map (fun w ↦ (B 0 w, Y w)) = (μ.map (B 0)).prod (μ.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map h0.aemeasurable hYmeas.aemeasurable).1 hiY
  let Z : Ω → ContinuousPath ℝ := fun w ↦ translatePath (B 0 w) (Y w)
  have hZmeas : Measurable Z :=
    measurable_translatePath_uncurry.comp (h0.prodMk hYmeas)
  have hZeq : ∀ᵐ w ∂μ, ∀ t, (Z w).1 t = B t w := by
    filter_upwards [hYeq] with w hw
    intro t
    change B 0 w + (Y w).1 t = B t w
    rw [hw t]
    ring
  have hpair_meas : Measurable fun w ↦ (B 0 w, Y w) := h0.prodMk hYmeas
  have hTadd : Measurable (fun p : ℝ × ContinuousPath ℝ ↦ translatePath p.1 p.2) :=
    measurable_translatePath_uncurry
  have hlaw : μ.map Z = ((μ.map (B 0)).prod (W 0)).map
      (fun p : ℝ × ContinuousPath ℝ ↦ translatePath p.1 p.2) := by
    calc
      μ.map Z = μ.map ((fun p : ℝ × ContinuousPath ℝ ↦ translatePath p.1 p.2) ∘
          fun w ↦ (B 0 w, Y w)) := rfl
      _ = (μ.map fun w ↦ (B 0 w, Y w)).map
          (fun p : ℝ × ContinuousPath ℝ ↦ translatePath p.1 p.2) := by
            rw [Measure.map_map hTadd hpair_meas]
      _ = ((μ.map (B 0)).prod (W 0)).map
          (fun p : ℝ × ContinuousPath ℝ ↦ translatePath p.1 p.2) := by
            rw [hprod, hYlaw]
  refine ⟨Z, hZmeas, hZeq, ?_⟩
  rw [hlaw]
  exact prod_map_translatePath_eq_bind hW (μ.map (B 0))

/-- Check of `IsTimeChangeMeasure`: the Brownian motion and its local time can be taken on any
probability space. -/
theorem map_eq_of_isTimeChangeMeasure {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {ν : Measure ℝ}
    (hν : IsTimeChangeMeasure I P ν) {Ω : Type*} {m : MeasurableSpace Ω} {P' : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} {x : ℝ} (hx : x ∈ closure I)
    (hB : IsBrownianReal (fun t ω ↦ B t ω - x) P') {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : IsContinuousOccupationDensity P' B L) :
    (P (x : EReal)).map Subtype.val =
      P'.map fun ω t ↦ (clockChangedProcess (levelClock ν L) B t ω : EReal) := by
  classical
  have hP'prob : IsProbabilityMeasure P' := hB.isGaussianProcess.isProbabilityMeasure
  have hBmeas : ∀ t : ℝ≥0, AEMeasurable (fun ω ↦ B t ω) P' := by
    intro t
    have hBt : AEMeasurable (fun ω ↦ B t ω - x) P' := hB.aemeasurable t
    have hsum : AEMeasurable (fun ω ↦ (B t ω - x) + x) P' := hBt.add_const x
    have hfun : (fun ω ↦ (B t ω - x) + x) = fun ω ↦ B t ω := by
      funext ω
      ring
    rwa [hfun] at hsum
  have hBcont : ∀ᵐ ω ∂P', Continuous fun t ↦ B t ω := by
    filter_upwards [hB.cont] with ω hω
    have hfun : (fun t ↦ B t ω) = fun t ↦ (B t ω - x) + x := by
      funext t
      ring
    rw [hfun]
    exact hω.add continuous_const
  obtain ⟨Z, hZmeas, hZeq⟩ := exists_measurable_continuousPath_version hBcont hBmeas
  obtain ⟨W, hW⟩ := exists_isRealBrownianFamily
  have hZlaw : P'.map Z = W x := map_eq_of_isBrownian_version hW hB hZmeas hZeq
  have hZgood : ∀ᵐ ω ∂P', IsOccGood (Z ω) := by
    have hgoodmap : ∀ᵐ y ∂P'.map Z, IsOccGood y := by
      rw [hZlaw]
      exact ae_isOccGood hW x
    exact ae_of_ae_map hZmeas.aemeasurable hgoodmap
  have hLeq : ∀ᵐ ω ∂P', ∀ y t, L y t ω = occDensity y t (Z ω) := by
    filter_upwards [hL.ae_nonneg, hL.ae_continuous, hL.ae_map_eq_withDensity, hZeq, hZgood]
      with ω hLnonneg hLcont hLmap hZB hZg
    intro y t
    symm
    refine occDensity_eq_of_isOccGood hLcont hLnonneg ?_ y t
    intro s
    calc
      occ (Z ω) s = (lebesgueNNReal.restrict (Set.Iic s)).map (fun t ↦ (Z ω).1 t) := rfl
      _ = (lebesgueNNReal.restrict (Set.Iic s)).map (fun t ↦ B t ω) := by
        apply Measure.map_congr
        filter_upwards with t
        exact hZB t
      _ = volume.withDensity (fun y ↦ ENNReal.ofReal (L y s ω)) := hLmap s
  let F : ContinuousPath ℝ → (ℝ≥0 → EReal) := fun w t ↦
    (w.1 ((ClockInverse.inv ν t w).untopD 0) : EReal)
  have hFmeas : Measurable F := by
    refine measurable_pi_iff.2 fun t ↦ ?_
    have hraw : Measurable fun w : ContinuousPath ℝ ↦
        w.1 ((ClockInverse.inv ν t w).untopD 0) :=
      measurable_continuousPath_eval_time ((measurable_clockInverse ν t).untopD 0)
    exact continuous_coe_real_ereal.measurable.comp hraw
  let Fcanon : ContinuousPath ℝ → (ℝ≥0 → EReal) := fun w t ↦
    (clockChangedProcess (levelClock ν occDensity) (fun s ω ↦ ω.1 s) t w : EReal)
  have hFcanon : F =ᵐ[W x] Fcanon := by
    filter_upwards [ae_isOccGood hW x] with w hw
    funext t
    dsimp only [F, Fcanon, clockChangedProcess]
    rw [ClockInverse.eq ν hw t]
  have hLocc : IsOccupationDensityField W occDensity := isOccupationDensityField_occDensity hW
  have hmapW : (P (x : EReal)).map Subtype.val = (W x).map Fcanon :=
    hν.map_eq W occDensity hW hLocc x hx
  let G : Ω → (ℝ≥0 → EReal) := fun ω t ↦
    (clockChangedProcess (levelClock ν L) B t ω : EReal)
  have hG : (F ∘ Z) =ᵐ[P'] G := by
    filter_upwards [hZeq, hZgood, hLeq] with ω hZB hZg hLω
    funext t
    dsimp only [Function.comp_apply, F, G, clockChangedProcess]
    have hclock : ∀ s : ℝ≥0, levelClock ν L s ω =
        levelClock ν occDensity s (Z ω) := by
      intro s
      unfold levelClock
      exact lintegral_congr fun y ↦ by rw [hLω y s]
    have hinv : inverseRate (levelClock ν L) (t : ℝ≥0∞) ω =
        inverseRate (levelClock ν occDensity) (t : ℝ≥0∞) (Z ω) :=
      inverseRate_congr (levelClock ν L) (levelClock ν occDensity) ω (Z ω) (t : ℝ≥0∞) hclock
    rw [ClockInverse.eq ν hZg t, hinv]
    exact congrArg (fun r : ℝ ↦ (r : EReal))
      (hZB ((inverseRate (levelClock ν occDensity) (t : ℝ≥0∞) (Z ω)).untopD 0))
  calc
    (P (x : EReal)).map Subtype.val = (W x).map Fcanon := hmapW
    _ = (W x).map F := (Measure.map_congr hFcanon).symm
    _ = (P'.map Z).map F := by rw [hZlaw]
    _ = P'.map (F ∘ Z) := Measure.map_map hFmeas hZmeas
    _ = P'.map G := Measure.map_congr hG

end Kallenberg.Internal.OneDimensionalDiffusions
