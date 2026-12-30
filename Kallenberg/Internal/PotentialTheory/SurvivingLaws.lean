/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.ShiftWindow
public import Kallenberg.Internal.PotentialTheory.ForwardPrefix
public import Kallenberg.Internal.PotentialTheory.NestedCharges
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Kallenberg.Internal.PotentialTheory.ExcessiveSuperharmonicity
import Kallenberg.Internal.PotentialTheory.GreenOccupationDensity
import Kallenberg.Internal.PotentialTheory.GreenPotentialExcessivity
import Kallenberg.Internal.PotentialTheory.ChargeIdentity
import Kallenberg.Internal.PotentialTheory.FiniteLastExit
import Kallenberg.Internal.PotentialTheory.GreenSymmetry
import Kallenberg.Internal.PotentialTheory.LastVisits
import Kallenberg.Internal.PotentialTheory.RegularUnions
import Kallenberg.Internal.PotentialTheory.UnitPotential
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # Auxiliary results: Finite dimensional laws on survival

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.LastExitReversal`.

The main lemma `prefix` states that, under the equilibrium initial measure, the finite-dimensional
tests of the path and of the path reversed at its last exit time `γ` have the same integral on the
event `T < γ`, for observation times at most `T`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Kallenberg.Internal.PotentialTheory.SurvivingLaws

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D K : Set (EuclideanSpace ℝ (Fin d))}

/-- In a Greenian open set, the Green potential of the equilibrium measure is the probability that
the last exit time is positive. -/
private lemma potential_eq (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D) (hK : IsCompact K) (hKD : K ⊆ D)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ D) :
    greenPotential Q D (equilibriumMeasure Q D K) y = Q y {ω | 0 < lastExitTime D K ω} := by
  rw [greenPotential_equilibriumMeasure hQ hD hG hK hKD hy]
  congr 1
  ext ω
  exact (lastExitTime_pos_iff D K ω).symm

/-- The Green potential of the equilibrium measure is at most `1`. -/
private lemma potential_le_one (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D) (hK : IsCompact K) (hKD : K ⊆ D)
    (y : EuclideanSpace ℝ (Fin d)) : greenPotential Q D (equilibriumMeasure Q D K) y ≤ 1 := by
  have hM : IsMarkovKernel Q := (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  by_cases hy : y ∈ D
  · rw [potential_eq hQ hD hG hK hKD hy]
    exact prob_le_one
  · have h0 : greenPotential Q D (equilibriumMeasure Q D K) y = 0 :=
      (lintegral_congr fun z ↦ GreenSymmetry.greenFunction_eq_zero_of_notMem Q D y z (Or.inl hy)).trans lintegral_zero
    rw [h0]
    exact zero_le

/-- The Green potential of the equilibrium measure is continuous at the points of a regular compact
set. -/
private lemma potential_continuousAt (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    (hK : K ∈ regularCompacts Q D) (hKD : K ⊆ D) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ K) :
    ContinuousAt (greenPotential Q D (equilibriumMeasure Q D K)) y := by
  have h1 := (greenPotential_equilibriumMeasure_eq_one_and_unique hQ hD hG hK).2.1 y hy
  have hlsc := ((isExcessiveOn_iff_isSuperharmonicOn_and_lowerSemicontinuousOn hQ hD _).1
    (isExcessiveOn_greenPotential hQ hD (equilibriumMeasure Q D K))).2
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · have h := lowerSemicontinuousWithinAt_iff.1 (hlsc y (hKD hy)) c hc
    rwa [hD.nhdsWithin_eq (hKD hy)] at h
  · rw [h1] at hc
    exact Eventually.of_forall fun z ↦ (potential_le_one hQ hD hG hK.1 hKD z).trans_lt hc

/-- Under a finite mixture of the laws of the Brownian family, the last exit time is almost surely
finite. -/
private lemma ae_bind_lt_top (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D) (hK : IsCompact K)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : ∀ᵐ ω ∂μ.bind Q, lastExitTime D K ω < ⊤ := by
  have hm : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | lastExitTime D K ω < ⊤}ᶜ :=
    (measurableSet_lt (RandomEvaluation.last hD hK.isClosed) measurable_const).compl
  change μ.bind Q {ω | lastExitTime D K ω < ⊤}ᶜ = 0
  rw [Measure.bind_apply hm Q.aemeasurable]
  exact (lintegral_congr fun x ↦ ae_lastExitTime_lt_top hQ hD hG hK x).trans lintegral_zero

/-- The identity of `prefix` when the time `T` and all the observation times are positive. -/
private lemma prefix_of_pos (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D) (hK : K ∈ regularCompacts Q D)
    {ι : Type} [Fintype ι] (u : ι → ℝ≥0) (T : ℝ≥0) (hu : ∀ i, u i ≤ T) (hT : 0 < T) (hp : ∀ i, 0 < u i)
    (f : (ι → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ≥0) :
    (∫⁻ ω in {ω | (T : WithTop ℝ≥0) < lastExitTime D K ω}, (f (fun i ↦ ω.1 (u i)) : ℝ≥0∞) ∂(equilibriumMeasure Q D K).bind Q) =
      ∫⁻ ω in {ω | (T : WithTop ℝ≥0) < lastExitTime D K ω}, (f (fun i ↦ ω.1 ((lastExitTime D K ω).untopD 0 - u i)) : ℝ≥0∞)
        ∂(equilibriumMeasure Q D K).bind Q := by
  have hKD : K ⊆ D := (RegularUnions.subset_and_isOpen_diff_of_isRegularClosedIn Q hD hK.2).1
  have hKc : IsClosed K := hK.1.isClosed
  have hlast : Measurable (lastExitTime D K) := RandomEvaluation.last hD hKc
  set μ := equilibriumMeasure Q D K with hμdef
  let a : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := greenPotential Q D μ
  let W : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := ForwardPrefix.forward Q D u T f a
  let M : ℝ≥0 := nndist f 0
  obtain ⟨hμK, ha1, -⟩ := greenPotential_equilibriumMeasure_eq_one_and_unique hQ hD hG hK
  have hμae : ∀ᵐ y ∂μ, y ∈ K := hμK
  have hμD : μ Dᶜ = 0 := measure_mono_null (Set.compl_subset_compl.2 hKD) hμK
  have ham : Measurable a := measurable_greenPotential hQ hD μ
  have hale : ∀ y, a y ≤ 1 := potential_le_one hQ hD hG hK.1 hKD
  have haD : ∀ y ∈ D, a y = Q y {ω | 0 < lastExitTime D K ω} := fun y hy ↦ potential_eq hQ hD hG hK.1 hKD hy
  obtain ⟨hWm, hWc⟩ := ForwardPrefix.regular hQ hD u T f hT hp ham hale
  have hWs : ∀ y ∈ D, W y = ∫⁻ ω in {ω | (T : WithTop ℝ≥0) < lastExitTime D K ω}, (f (fun i ↦ ω.1 (u i)) : ℝ≥0∞) ∂Q y :=
    fun y hy ↦ ForwardPrefix.survive hQ hD u T hu f haD hKc hy
  have hWle : ∀ y ∈ D, W y ≤ M * a y := fun y hy ↦ by
    rw [hWs y hy, haD y hy]
    calc
      _ ≤ ∫⁻ _ in {ω | (T : WithTop ℝ≥0) < lastExitTime D K ω}, (M : ℝ≥0∞) ∂Q y :=
        lintegral_mono fun ω ↦ ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f _)
      _ = M * Q y {ω | (T : WithTop ℝ≥0) < lastExitTime D K ω} := setLIntegral_const _ _
      _ ≤ _ := by
        refine mul_le_mul_right (measure_mono fun ω (h : (T : WithTop ℝ≥0) < lastExitTime D K ω) ↦ ?_) _
        exact (WithTop.coe_lt_coe.2 hT).trans h
  -- the test function `W / a`
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := D.indicator fun y ↦ W y / a y
  have hgm : Measurable g := (hWm.div ham).indicator hD.measurableSet
  have hgb : ∀ y, g y ≤ M := fun y ↦ by
    by_cases hy : y ∈ D
    · simp only [g, Set.indicator_of_mem hy]
      exact ENNReal.div_le_of_le_mul (hWle y hy)
    · simp only [g, Set.indicator_of_notMem hy]
      exact zero_le
  have hgc : ∀ y ∈ frontier K, ContinuousAt g y := fun y hy ↦ by
    have hyK : y ∈ K := hKc.frontier_subset hy
    have hyD : D ∈ 𝓝 y := hD.mem_nhds (hKD hyK)
    have hay : a y = 1 := ha1 y hyK
    have hdiv : ContinuousAt (fun z ↦ W z / a z) y :=
      ENNReal.Tendsto.div (hWc.continuousAt hyD) (Or.inr (by rw [hay]; exact one_ne_zero))
        (potential_continuousAt hQ hD hG hK hKD hyK) (Or.inl (by rw [hay]; exact ENNReal.one_ne_top))
    refine hdiv.congr ?_
    filter_upwards [hyD] with z hz
    exact (Set.indicator_of_mem hz fun y ↦ W y / a y).symm
  have hlim1 := WindowCharge.tendsto_lintegral_rate hQ hD hK.1 hKD μ hμD hgm hgb hgc
  have hlim2 := ShiftWindow.reversed hQ hD hK.1 μ hμD u T hu f
  -- the two approximations agree
  have happ : ∀ e : ℝ≥0, ∫⁻ y, greenPotential Q D μ y * (g y * WindowCharge.rate Q D K e y) =
      ∫⁻ y in D, WindowCharge.rate Q D K e y * W y := fun e ↦ by
    rw [← lintegral_indicator hD.measurableSet]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ D
    · simp only [g, Set.indicator_of_mem hy]
      have hcancel : a y * (W y / a y) = W y :=
        ENNReal.mul_div_cancel' (fun h ↦ le_antisymm ((hWle y hy).trans_eq (by rw [h, mul_zero])) zero_le)
          fun h ↦ absurd (hale y) (by rw [h]; simp)
      change a y * (W y / a y * _) = _
      rw [← mul_assoc, hcancel, mul_comm]
    · simp only [g, Set.indicator_of_notMem hy, zero_mul, mul_zero]
  have heq := tendsto_nhds_unique (hlim1.congr happ) hlim2
  rw [← (equilibriumMeasure_eq_bind_hittingKernel_and_eq_bind_quittingKernel hQ hD hG hK hK subset_rfl).2] at heq
  have hset : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (T : WithTop ℝ≥0) < lastExitTime D K ω} :=
    measurableSet_lt measurable_const hlast
  have hfm : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ (f (fun i ↦ ω.1 (u i)) : ℝ≥0∞) :=
    f.continuous.measurable.coe_nnreal_ennreal.comp (measurable_pi_iff.2 fun i ↦ Internal.LocalTime.measurable_continuousPath_eval (u i))
  calc
    _ = ∫⁻ x, ∫⁻ ω in {ω | (T : WithTop ℝ≥0) < lastExitTime D K ω}, (f (fun i ↦ ω.1 (u i)) : ℝ≥0∞) ∂Q x ∂μ := by
      rw [← lintegral_indicator hset, Measure.lintegral_bind Q.aemeasurable (hfm.indicator hset).aemeasurable]
      exact lintegral_congr fun x ↦ lintegral_indicator hset _
    _ = ∫⁻ y, g y ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hμae] with y hy
      have hay : a y = 1 := ha1 y hy
      simp only [g, Set.indicator_of_mem (hKD hy), hay, div_one]
      exact (hWs y (hKD hy)).symm
    _ = _ := heq
    _ = _ := by
      refine setLIntegral_congr ?_
      filter_upwards [ae_bind_lt_top hQ hD hG hK.1 μ] with ω hω
      exact propext ⟨fun h ↦ h.1, fun h ↦ ⟨h, hω⟩⟩

/-- Integrals of uniformly bounded continuous-in-time tests on the events `T + δ < γ` converge, as
`δ → 0`, to the integral on the event `T < γ`, for a finite measure. The event `γ = T` may have
positive measure. -/
private lemma tendsto_shifted {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] {γ : Ω → WithTop ℝ≥0}
    (hγ : Measurable γ) (T : ℝ≥0) {F : ℝ≥0 → Ω → ℝ≥0∞} (hF : ∀ δ, Measurable (F δ)) {M : ℝ≥0} (hM : ∀ δ ω, F δ ω ≤ M)
    (hc : ∀ ω, Continuous fun δ ↦ F δ ω) :
    Tendsto (fun δ ↦ ∫⁻ ω in {ω | (↑(T + δ) : WithTop ℝ≥0) < γ ω}, F δ ω ∂P) (𝓝[>] 0)
      (𝓝 (∫⁻ ω in {ω | (T : WithTop ℝ≥0) < γ ω}, F 0 ω ∂P)) := by
  have hS : ∀ t : ℝ≥0, MeasurableSet {ω | (t : WithTop ℝ≥0) < γ ω} := fun t ↦ measurableSet_lt measurable_const hγ
  simp_rw [← lintegral_indicator (hS _)]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ (M : ℝ≥0∞))
    (Eventually.of_forall fun δ ↦ (hF δ).indicator (hS _))
    (Eventually.of_forall fun δ ↦ ae_of_all _ fun ω ↦ (Set.indicator_le_self _ _ ω).trans (hM δ ω)) ?_
    (ae_of_all _ fun ω ↦ ?_)
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top P _)
  · by_cases h : (T : WithTop ℝ≥0) < γ ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω | (T : WithTop ℝ≥0) < γ ω} from h)]
      refine (((hc ω).tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
      have hev : ∀ᶠ δ : ℝ≥0 in 𝓝 0, (↑(T + δ) : WithTop ℝ≥0) < γ ω := by
        by_cases htop : γ ω = ⊤
        · exact Eventually.of_forall fun δ ↦ htop ▸ WithTop.coe_lt_top _
        · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 htop
          rw [← hr] at h ⊢
          have hcont : Tendsto (fun δ : ℝ≥0 ↦ T + δ) (𝓝 0) (𝓝 T) := by
            have h0 : Tendsto (fun δ : ℝ≥0 ↦ T + δ) (𝓝 0) (𝓝 (T + 0)) := tendsto_const_nhds.add tendsto_id
            rwa [add_zero] at h0
          filter_upwards [hcont.eventually_lt_const (WithTop.coe_lt_coe.1 h)] with δ hδ
          exact WithTop.coe_lt_coe.2 hδ
      filter_upwards [nhdsWithin_le_nhds hev] with δ hδ
      exact (Set.indicator_of_mem (show ω ∈ {ω | (↑(T + δ) : WithTop ℝ≥0) < γ ω} from hδ) _).symm
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | (T : WithTop ℝ≥0) < γ ω} from h)]
      refine tendsto_const_nhds.congr fun δ ↦ (Set.indicator_of_notMem (fun hδ ↦ h ?_) _).symm
      exact lt_of_le_of_lt (WithTop.coe_le_coe.2 le_self_add) hδ

/-- Finite-dimensional laws on survival: let `K` be a compact subset of the Greenian open set `D`,
with regular boundary, and `γ` its last exit time. Under the mixture of the laws of the Brownian
family by the equilibrium measure of `K`, a bounded continuous test of the path at finitely many
times `u i ≤ T` has the same integral on the event `T < γ` as the same test of the path reversed at
`γ`. -/
theorem «prefix» (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D) (hK : K ∈ regularCompacts Q D)
    {ι : Type} [Fintype ι] (u : ι → ℝ≥0) (T : ℝ≥0) (hu : ∀ i, u i ≤ T) (f : (ι → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ≥0) :
    (∫⁻ ω in {ω | (T : WithTop ℝ≥0) < lastExitTime D K ω}, (f (fun i ↦ ω.1 (u i)) : ℝ≥0∞) ∂(equilibriumMeasure Q D K).bind Q) =
      ∫⁻ ω in {ω | (T : WithTop ℝ≥0) < lastExitTime D K ω}, (f (fun i ↦ ω.1 ((lastExitTime D K ω).untopD 0 - u i)) : ℝ≥0∞)
        ∂(equilibriumMeasure Q D K).bind Q := by
  have hM : IsMarkovKernel Q := (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  have hlast : Measurable (lastExitTime D K) := RandomEvaluation.last hD hK.1.isClosed
  have hfc : Measurable fun z : ι → EuclideanSpace ℝ (Fin d) ↦ (f z : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
  have hb : ∀ z, (f z : ℝ≥0∞) ≤ (nndist f 0 : ℝ≥0) := fun z ↦
    ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f z)
  have h1 := tendsto_shifted ((equilibriumMeasure Q D K).bind Q) hlast T
    (F := fun δ ω ↦ (f (fun i ↦ ω.1 (u i + δ)) : ℝ≥0∞))
    (fun δ ↦ hfc.comp (measurable_pi_iff.2 fun i ↦ Internal.LocalTime.measurable_continuousPath_eval (u i + δ))) (fun δ ω ↦ hb _)
    (fun ω ↦ ENNReal.continuous_coe.comp (f.continuous.comp (continuous_pi fun i ↦
      ω.2.comp (continuous_const.add continuous_id))))
  have h2 := tendsto_shifted ((equilibriumMeasure Q D K).bind Q) hlast T
    (F := fun δ ω ↦ (f (fun i ↦ ω.1 ((lastExitTime D K ω).untopD 0 - (u i + δ))) : ℝ≥0∞))
    (fun δ ↦ hfc.comp (measurable_pi_iff.2 fun i ↦
      Internal.LocalTime.measurable_continuousPath_eval_time ((hlast.untopD 0).sub_const (u i + δ)))) (fun δ ω ↦ hb _)
    (fun ω ↦ ENNReal.continuous_coe.comp (f.continuous.comp (continuous_pi fun i ↦
      ω.2.comp (continuous_const.sub (continuous_const.add continuous_id)))))
  simp only [add_zero] at h1 h2
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : 0 < δ := hδ
  exact prefix_of_pos hQ hD hG hK (fun i ↦ u i + δ) (T + δ) (fun i ↦ add_le_add_left (hu i) δ) (add_pos_of_nonneg_of_pos zero_le hδ')
    (fun i ↦ add_pos_of_nonneg_of_pos zero_le hδ') f

end Kallenberg.Internal.PotentialTheory.SurvivingLaws
