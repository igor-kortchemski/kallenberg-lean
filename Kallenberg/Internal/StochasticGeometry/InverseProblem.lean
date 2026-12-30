/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.TraceClocks
public import Kallenberg.StochasticGeometry.MaximalDiffusions
public import Kallenberg.StochasticGeometry.BrownianGenerators
public import Kallenberg.Internal.StochasticGeometry.ClockEndpoint
-- opened for the private lemma `measurable_of_tendsto_truncated`
import all Kallenberg.Internal.StochasticGeometry.ClockEndpoint
public import Kallenberg.Internal.StochasticGeometry.CompactOperator
import Kallenberg.Internal.BrownianCalculus.InverseClock
import Kallenberg.Internal.JumpProcess.Points
import Kallenberg.Compensator.PredictableTimes
import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
import Kallenberg.Internal.StochasticCalculus.Stopped
import Kallenberg.Internal.StochasticCalculus.TimeChangeFlatness
import Kallenberg.StochasticCalculus.LocalMartingales
import Kallenberg.StochasticCalculus.PathsAndSteps
import Kallenberg.Internal.StochasticEquations.MartingaleProblemFiltration
import Kallenberg.Internal.StochasticGeometry.SpliceMartingale

/-! # Auxiliary results: Inverse sampling through the terminal clock

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.BrownianTimeChange`: the
path of an isotropic martingale, read along the inverse of its clock, solves the martingale problem
of half the Laplacian up to the terminal value of the clock. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry.InverseProblem

open CompactOperator DenseJets ClockEndpoint

/-! ### The image of the measure of a clock -/

section Paths

variable {c : ℝ≥0 → ℝ}

/-- A continuous nondecreasing clock started at `0` carries its Stieltjes measure on `(0, t]` to
Lebesgue measure on `(0, c t]`. -/
private lemma map_pathMeasure (hc : Continuous c) (hm : Monotone c) (h0 : c 0 = 0) (t : ℝ≥0) :
    ((pathMeasure c).restrict (Set.Ioc 0 t)).map (fun r ↦ (c r).toNNReal) =
      lebesgueNNReal.restrict (Set.Ioc 0 (c t).toNNReal) := by
  have hφ : Continuous fun r ↦ (c r).toNNReal := continuous_real_toNNReal.comp hc
  have hφm : Monotone fun r ↦ (c r).toNNReal := fun a b h ↦ Real.toNNReal_mono (hm h)
  have hnn : ∀ r, 0 ≤ c r := fun r ↦ h0 ▸ hm zero_le
  have hmass := (Kallenberg.Internal.Compensator.pathMeasure_spec hm hc.isRightContinuous).1
  have hfin : IsFiniteMeasure ((pathMeasure c).restrict (Set.Ioc 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ, hmass]; exact ENNReal.ofReal_lt_top⟩
  refine Measure.ext_of_Iic _ _ fun b ↦ ?_
  rw [Measure.map_apply hφ.measurable measurableSet_Iic, Measure.restrict_apply (hφ.measurable measurableSet_Iic),
    Measure.restrict_apply measurableSet_Iic]
  have h2 : Set.Iic b ∩ Set.Ioc 0 (c t).toNNReal = Set.Ioc 0 (min b (c t).toNNReal) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, le_min_iff]
    tauto
  -- the last time in `[0, t]` at which the clock is at most `b`
  obtain ⟨v, hv, hvb⟩ : ∃ v : ℝ≥0, (fun r ↦ (c r).toNNReal) ⁻¹' Set.Iic b ∩ Set.Ioc 0 t = Set.Ioc 0 v ∧
      (c v).toNNReal = min b (c t).toNNReal := by
    rcases le_total (c t).toNNReal b with h | h
    · refine ⟨t, ?_, (min_eq_right h).symm⟩
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨(hφm hx.2).trans h, hx⟩⟩
    · obtain ⟨w, hw, hwb⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ t) hφ.continuousOn
        (show b ∈ Set.Icc (c 0).toNNReal (c t).toNNReal from ⟨by simp [h0], h⟩)
      have hK : IsCompact (Set.Icc 0 t ∩ (fun r ↦ (c r).toNNReal) ⁻¹' Set.Iic b) :=
        isCompact_Icc.inter_right (isClosed_Iic.preimage hφ)
      obtain ⟨v, ⟨hvt, hvb⟩, hvmax⟩ := hK.exists_isGreatest ⟨w, hw, hwb.le⟩
      refine ⟨v, ?_, ?_⟩
      · ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc]
        exact ⟨fun hx ↦ ⟨hx.2.1, hvmax ⟨⟨zero_le, hx.2.2⟩, hx.1⟩⟩, fun hx ↦ ⟨(hφm hx.2).trans hvb, hx.1, hx.2.trans hvt.2⟩⟩
      · rw [min_eq_left h]
        exact le_antisymm hvb (hwb.symm.le.trans (hφm (hvmax ⟨hw, hwb.le⟩)))
  rw [h2, hv, hmass, h0, sub_zero, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc, ← hvb, ENNReal.coe_zero, tsub_zero]
  rfl

/-- The integral along a continuous nondecreasing clock started at `0` of a function of the clock is
a Lebesgue integral. -/
private lemma pathIntegral_clock (hc : Continuous c) (hm : Monotone c) (h0 : c 0 = 0) {g : ℝ≥0 → ℝ} (hg : Continuous g) (t : ℝ≥0) :
    pathIntegral (fun r ↦ g (c r).toNNReal) c t = ∫ r in Set.Ioc 0 (c t).toNNReal, g r ∂lebesgueNNReal := by
  have hint := ((pathIntegral_spec (hm.monotoneOn Set.univ).locallyBoundedVariationOn hc.isRightContinuous).2.2.2 hm).2
  have hφ : Continuous fun r ↦ (c r).toNNReal := continuous_real_toNNReal.comp hc
  rw [hint, ← map_pathMeasure hc hm h0 t, integral_map hφ.measurable.aemeasurable hg.aestronglyMeasurable]

/-- A clock stopped at the inverse clock of the level `u` is at most `u`. -/
private lemma toNNReal_le_of_le_inverseRate {Ω : Type*} {T : ℝ≥0 → Ω → ℝ} {ω : Ω} {u v : ℝ≥0}
    (h : ∀ t : ℝ≥0, inverseRate T u ω = t → T t ω = u) (hv : (v : WithTop ℝ≥0) ≤ inverseRate T u ω) : (T v ω).toNNReal ≤ u := by
  refine Real.toNNReal_le_iff_le_coe.2 ?_
  rcases hv.lt_or_eq with hv | hv
  · exact not_lt.1 fun hlt ↦ absurd hv (not_lt.2 (sInf_le ⟨v, hlt, rfl⟩))
  · exact (h v hv.symm).le

end Paths

/-! ### Sampling along the inverse clock -/

section Sampling

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- An event of the past of `σ` on which `σ ≤ n` belongs to the past of `min n σ`. -/
private lemma measurableSet_inter_le {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) {A : Set Ω} (hA : MeasurableSet[hσ.ambientSpace] A)
    (n : ℝ≥0) (hσn : IsStoppingTime 𝓕.rightCont fun ω ↦ min (n : WithTop ℝ≥0) (σ ω)) :
    MeasurableSet[hσn.ambientSpace] (A ∩ {ω | σ ω ≤ n}) := by
  refine ⟨𝓕.le n _ (hA.2 n), fun t ↦ 𝓕.le_rightCont t _ ?_⟩
  rcases le_total n t with h | h
  · have h1 : A ∩ {ω | σ ω ≤ n} ∩ {ω | min (n : WithTop ℝ≥0) (σ ω) ≤ t} = A ∩ {ω | σ ω ≤ n} :=
      Set.inter_eq_left.2 fun ω _ ↦ (min_le_left _ _).trans (WithTop.coe_le_coe.2 h)
    rw [h1]
    exact 𝓕.mono h _ (hA.2 n)
  · have h1 : A ∩ {ω | σ ω ≤ n} ∩ {ω | min (n : WithTop ℝ≥0) (σ ω) ≤ t} = A ∩ {ω | σ ω ≤ t} := by
      ext ω
      constructor
      · rintro ⟨⟨h2, h3⟩, h4⟩
        have h4 : min (n : WithTop ℝ≥0) (σ ω) ≤ t := h4
        rw [min_eq_right h3] at h4
        exact ⟨h2, h4⟩
      · rintro ⟨h2, h3⟩
        have h3 : σ ω ≤ t := h3
        exact ⟨⟨h2, h3.trans (WithTop.coe_le_coe.2 h)⟩, (min_le_right (n : WithTop ℝ≥0) (σ ω)).trans h3⟩
    rw [h1]
    exact hA.2 t

/-- Let `N` be a continuous local martingale, bounded up to every inverse time of the clock `T`. If
`X s` is the limit of `N` stopped at the inverse time of `s`, then `X` is a martingale for the
filtration of the inverse clock. -/
private lemma martingale_of_tendsto (h𝓕 : 𝓕.IsCompleteFor P) {T N X : ℝ≥0 → Ω → ℝ} (hτ : ∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate T s))
    (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hb : ∀ u : ℝ≥0, ∃ K : ℝ, ∀ᵐ ω ∂P, ∀ t, |stoppedProcess N (inverseRate T u) t ω| ≤ K)
    (hX : ∀ u : ℝ≥0, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ stoppedProcess N (inverseRate T u) (n : ℝ≥0) ω) atTop (𝓝 (X u ω))) :
    Martingale X (inverseRateFiltration 𝓕 T hτ) P := by
  have had : ∀ s, StronglyMeasurable[inverseRateFiltration 𝓕 T hτ s] (X s) := fun s ↦ by
    refine (measurable_of_tendsto_truncated h𝓕 hN.stronglyAdapted hN.continuous hτ s ?_).stronglyMeasurable
    filter_upwards [hX s] with ω h
    refine h.congr fun n ↦ ?_
    rw [stoppedProcess, min_comm]
  have hXb : ∀ s, ∃ K : ℝ, ∀ᵐ ω ∂P, ‖X s ω‖ ≤ K := fun s ↦ by
    obtain ⟨K, hK⟩ := hb s
    refine ⟨K, ?_⟩
    filter_upwards [hK, hX s] with ω h1 h2
    exact le_of_tendsto h2.norm (.of_forall fun n ↦ h1 n)
  have hXi : ∀ s, Integrable (X s) P := fun s ↦ by
    obtain ⟨K, hK⟩ := hXb s
    exact .of_bound ((had s).mono ((inverseRateFiltration 𝓕 T hτ).le s)).aestronglyMeasurable K hK
  have hNm : ∀ u : ℝ≥0, Martingale (stoppedProcess N (inverseRate T u)) 𝓕 P := fun u ↦ by
    obtain ⟨K, hK⟩ := hb u
    exact Kallenberg.martingale_of_isLocalMartingale_of_bounded
      (isContinuousLocalMartingale_stoppedProcess h𝓕 hN (hτ u)).toIsLocalMartingale hK
  -- the integrals of the stopped processes over an event of the inverse past tend to those of `X`
  have hlim : ∀ (u : ℝ≥0) (A : Set Ω), Tendsto (fun n : ℕ ↦ ∫ ω in A, stoppedProcess N (inverseRate T u) (n : ℝ≥0) ω ∂P) atTop
      (𝓝 (∫ ω in A, X u ω ∂P)) := fun u A ↦ by
    obtain ⟨K, hK⟩ := hb u
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ K) (fun n ↦ ((hNm u).integrable _).aestronglyMeasurable.restrict)
      (integrable_const _) (fun n ↦ ae_restrict_of_ae (hK.mono fun ω h ↦ h _)) (ae_restrict_of_ae (hX u))
  refine ⟨had, fun s u hsu ↦ (ae_eq_condExp_of_forall_setIntegral_eq ((inverseRateFiltration 𝓕 T hτ).le s) (hXi u)
    (fun A _ _ ↦ (hXi s).integrableOn) (fun A hA _ ↦ ?_) (had s).aestronglyMeasurable).symm⟩
  refine tendsto_nhds_unique ((hlim s A).congr fun n ↦ ?_) (hlim u A)
  have hA' : MeasurableSet[(hτ s).ambientSpace] A := hA
  obtain ⟨K, hK⟩ := hb u
  have hle : ∀ ω, inverseRate T s ω ≤ inverseRate T u ω := fun ω ↦ monotone_inverseRate T ω (NNReal.coe_le_coe.2 hsu)
  have hrc {σ : Ω → WithTop ℝ≥0} (h : IsStoppingTime 𝓕 σ) : IsStoppingTime 𝓕.rightCont σ := fun t ↦ 𝓕.le_rightCont t _ (h t)
  have hσ : IsStoppingTime 𝓕 fun ω ↦ min ((n : ℝ≥0) : WithTop ℝ≥0) (inverseRate T s ω) :=
    (isStoppingTime_const 𝓕 (n : ℝ≥0)).min (hτ s)
  have hval : ∀ ω, stoppedValue (stoppedProcess N (inverseRate T u)) (fun ω ↦ min ((n : ℝ≥0) : WithTop ℝ≥0) (inverseRate T s ω)) ω =
      stoppedProcess N (inverseRate T s) (n : ℝ≥0) ω := fun ω ↦ by
    refine stoppedProcess_eq_of_le ?_
    rw [coe_untopA_min]
    exact (min_le_right _ _).trans (hle ω)
  have hsplit : ∀ v : ℝ≥0, ∫ ω in A, stoppedProcess N (inverseRate T v) (n : ℝ≥0) ω ∂P =
      ∫ ω in A ∩ {ω | inverseRate T s ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}, stoppedProcess N (inverseRate T v) (n : ℝ≥0) ω ∂P +
        ∫ ω in A \ {ω | inverseRate T s ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}, stoppedProcess N (inverseRate T v) (n : ℝ≥0) ω ∂P := fun v ↦
    (integral_inter_add_sdiff (𝓕.le _ _ (hτ s (n : ℝ≥0))) ((hNm v).integrable _).integrableOn).symm
  rw [hsplit s, hsplit u]
  congr 1
  · have h := Kallenberg.Internal.StochasticEquations.setIntegral_stoppedValue_eq (hNm u) hK
      (hN.continuous.mono fun ω h ↦ continuous_stoppedProcess h _) (hrc hσ) (hrc (isStoppingTime_const 𝓕 (n : ℝ≥0)))
      (.of_forall fun ω ↦ min_le_left _ _) (measurableSet_inter_le (hτ s) hA' n (hrc hσ)) (.of_forall fun ω _ ↦ WithTop.coe_lt_top _)
    simp only [hval] at h
    exact h.symm
  · refine setIntegral_congr_fun (hA'.1.diff (𝓕.le _ _ (hτ s (n : ℝ≥0)))) fun ω hω ↦ ?_
    have h1 : ((n : ℝ≥0) : WithTop ℝ≥0) ≤ inverseRate T s ω := (not_le.1 hω.2).le
    exact (stoppedProcess_eq_of_le h1).trans (stoppedProcess_eq_of_le (h1.trans (hle ω))).symm

end Sampling

/-! ### The martingale problem up to the terminal value of the clock -/

section Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]
  [T2Space S] [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω}
  [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- For an isotropic martingale `M = Y ∘ T` with clock `T`, the increments of the martingale problem
of half the Laplacian along `Y`, read at the times of the clock, form a continuous local martingale.
-/
private lemma exists_localMartingale (h𝓕 : 𝓕.IsCompleteFor P) {ρ : SmoothRiemannianMetric I S} {D : HessianConnection I S}
    {M : ℝ≥0 → Ω → S} (hM : IsIsotropicMartingale ρ D 𝓕 P M) {T : ℝ≥0 → Ω → ℝ} (hT : IsRateProcess ρ 𝓕 P M T)
    {Y : Ω → C(ℝ≥0, OnePoint S)} (hY : ∀ᵐ ω ∂P, ∀ t, Y ω (T t ω).toNNReal = ↑(M t ω)) (f : C^∞⟮I, S; ℝ⟯) (hf : HasCompactSupport f) :
    ∃ N : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P N ∧
      ∀ᵐ ω ∂P, ∀ t, N t ω = inc f (op D (fun _ ↦ 0) (TraceTensor.tr ρ) f) (T t ω).toNNReal (Y ω) := by
  obtain ⟨hclock, hTc⟩ := ClockEndpoint.clock h𝓕 hM hT
  have hX : IsManifoldSemimartingale I 𝓕 P M := hM.isConnectionMartingale.isManifoldSemimartingale
  obtain ⟨V, hV, hN⟩ := hM.isConnectionMartingale.exists_covariation f
  have hVI : Indistinguishable P V (finiteVariationIntegral (fun s ω ↦ metricTrace ρ (M s ω) (D.hessian f (M s ω))) T) :=
    (((exists_isManifoldCovariation_and_unique h𝓕 hX (D.hessian f)).2 _ V
      (hclock.isManifoldCovariation (D.hessian f))).1 hV).2
  have hop : ∀ x, op D (fun _ ↦ 0) (TraceTensor.tr ρ) f x = 1 / 2 * metricTrace ρ x (D.hessian f x) := fun x ↦ by
    rw [op, map_zero, add_zero, TraceTensor.apply]
  have hG : Continuous fun y : OnePoint S ↦ y.elim 0 (op D (fun _ ↦ 0) (TraceTensor.tr ρ) f) :=
    continuous_elim_op D 0 (TraceTensor.tr ρ) (TraceTensor.smooth ρ) f hf
  refine ⟨_, IsContinuousLocalMartingale.sub_initial hN, ?_⟩
  filter_upwards [hY, hVI, hV.zero, hTc, hclock.monotone, hclock.zero] with ω h1 h2 h3 h4 h5 h6 t
  have hY0 : Y ω 0 = ↑(M 0 ω) := by
    have h := h1 0
    rwa [h6, Real.toNNReal_zero] at h
  have hVt : V t ω = 2 * ∫ r in Set.Ioc 0 (T t ω).toNNReal, (Y ω r).elim 0 (op D (fun _ ↦ 0) (TraceTensor.tr ρ) f) ∂lebesgueNNReal := by
    have hg : Continuous fun r ↦ 2 * (Y ω r).elim 0 (op D (fun _ ↦ 0) (TraceTensor.tr ρ) f) :=
      continuous_const.mul (hG.comp (Y ω).continuous)
    rw [← integral_const_mul, ← pathIntegral_clock h4 h5 h6 hg t, h2 t, finiteVariationIntegral]
    congr 1
    funext r
    rw [h1 r]
    change _ = 2 * op D (fun _ ↦ 0) (TraceTensor.tr ρ) f (M r ω)
    rw [hop]
    ring
  rw [inc, h1 t, hY0, hVt, h3]
  change _ = f (M t ω) - f (M 0 ω) - _
  ring

/-- Let `Y` be a continuous path in the one-point compactification with `M = Y ∘ T`, for an
isotropic martingale `M` with clock `T`, and let `r` be the terminal value of `T`. Then `Y` solves
the martingale problem of half the Laplacian up to the time `r`, for the filtration of the inverse
clock. -/
theorem stopped [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] (h𝓕 : 𝓕.IsCompleteFor P)
    {ρ : SmoothRiemannianMetric I S} {D : HessianConnection I S} {M : ℝ≥0 → Ω → S} (hM : IsIsotropicMartingale ρ D 𝓕 P M)
    {T : ℝ≥0 → Ω → ℝ} (hT : IsRateProcess ρ 𝓕 P M T) (hτ : ∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate T s)) (r : Ω → WithTop ℝ≥0)
    (Y : Ω → C(ℝ≥0, OnePoint S))
    (hy : ∀ᵐ ω ∂P, IsFellerPath (Y ω) ∧ (∀ t, Y ω (T t ω).toNNReal = ↑(M t ω)) ∧
      (∀ t : ℝ≥0, ((t : WithTop ℝ≥0) < r ω ↔ ∃ s, (t : ℝ) < T s ω) ∧ (r ω ≤ ↑t → ∀ u ≥ t, Y ω u = Y ω t)))
    (f : C^∞⟮I, S; ℝ⟯) (hf : HasCompactSupport f) :
    Martingale (stoppedProcess (fun s ω ↦ inc f (op D (fun _ ↦ 0) (TraceTensor.tr ρ) f) s (Y ω)) r) (inverseRateFiltration 𝓕 T hτ) P := by
  obtain ⟨hclock, hTc⟩ := ClockEndpoint.clock h𝓕 hM hT
  have hspec := (Internal.BrownianCalculus.isStoppingTime_inverseRate h𝓕 hclock.adapted hTc hclock.monotone hclock.zero).2
  obtain ⟨N, hN, hNY⟩ := exists_localMartingale h𝓕 hM hT (hy.mono fun ω h ↦ h.2.1) f hf
  -- the increments as a process of bounded continuous functions
  let F : BoundedContinuousFunction (OnePoint S) ℝ := .mkOfCompact ⟨_, continuous_elim f.contMDiff.continuous hf⟩
  let G : BoundedContinuousFunction (OnePoint S) ℝ :=
    .mkOfCompact ⟨_, continuous_elim_op D 0 (TraceTensor.tr ρ) (TraceTensor.smooth ρ) f hf⟩
  have hJc : ∀ p, Continuous fun t ↦ inc f (op D (fun _ ↦ 0) (TraceTensor.tr ρ) f) t p := fun p ↦ SpliceMartingale.continuous_J F G p
  have hJb : ∀ t p, |inc f (op D (fun _ ↦ 0) (TraceTensor.tr ρ) f) t p| ≤ 2 * ‖F‖ + ‖G‖ * t := fun t p ↦
    SpliceMartingale.norm_J_le F G t p
  refine martingale_of_tendsto h𝓕 hτ hN (fun u ↦ ⟨2 * ‖F‖ + ‖G‖ * u, ?_⟩) fun u ↦ ?_
  · filter_upwards [hNY, hspec] with ω h1 h2 t
    rw [stoppedProcess, h1]
    refine (hJb _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ?_) (norm_nonneg _)))
    refine toNNReal_le_of_le_inverseRate (h2 u).2 ?_
    rw [coe_untopA_min]
    exact min_le_right _ _
  · filter_upwards [hNY, hspec, hy, hclock.monotone] with ω h1 h2 h3 h4
    cases h : inverseRate T (u : ℝ) ω with
    | coe a =>
      -- the inverse time is finite: the level `u` is reached before the terminal value
      have hur : (u : WithTop ℝ≥0) < r ω := by
        refine (h3.2.2 u).1.2 ?_
        by_contra hne
        have hemp : {t : ℝ≥0 | (u : ℝ) < T t ω} = ∅ := Set.eq_empty_of_forall_notMem fun t ht ↦ hne ⟨t, ht⟩
        have htop : inverseRate T (u : ℝ) ω = ⊤ := by
          change sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t : ℝ≥0 | (u : ℝ) < T t ω}) = ⊤
          rw [hemp, Set.image_empty, sInf_empty]
        exact WithTop.coe_ne_top (h.symm.trans htop)
      rw [stoppedProcess_eq_of_le hur.le]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually_ge_atTop a] with n hn
      rw [stoppedProcess, h, untopA_min_coe, min_eq_right hn, h1, (h2 u).2 a h, Real.toNNReal_coe]
    | top =>
      -- the inverse time is infinite: the clock tends to its terminal value
      have hub : ∀ t, (T t ω : ℝ) ≤ u := fun t ↦ not_lt.1 fun hlt ↦ by
        have h5 : inverseRate T (u : ℝ) ω ≤ t := sInf_le ⟨t, hlt, rfl⟩
        rw [h] at h5
        exact absurd h5 (not_le.2 (WithTop.coe_lt_top t))
      have hru : r ω ≤ u := not_lt.1 fun hlt ↦ by
        obtain ⟨s, hs⟩ := (h3.2.2 u).1.1 hlt
        exact absurd hs (not_lt.2 (hub s))
      obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hru)
      rw [stoppedProcess_eq_of_ge hru, ← hb, WithTop.untopA_coe_nnreal]
      have hlub : IsLUB (Set.range fun t ↦ (T t ω).toNNReal) b := by
        refine ⟨?_, fun c hc ↦ ?_⟩
        · rintro _ ⟨t, rfl⟩
          refine Real.toNNReal_le_iff_le_coe.2 (not_lt.1 fun hlt ↦ ?_)
          have h5 := (h3.2.2 b).1.2 ⟨t, hlt⟩
          rw [← hb] at h5
          exact lt_irrefl _ h5
        · by_contra hcb
          have h5 : (c : WithTop ℝ≥0) < r ω := by
            rw [← hb]
            exact WithTop.coe_lt_coe.2 (not_le.1 hcb)
          obtain ⟨s, hs⟩ := (h3.2.2 c).1.1 h5
          exact absurd (hc ⟨s, rfl⟩) (not_le.2 (Real.lt_toNNReal_iff_coe_lt.2 hs))
      have hlim : Tendsto (fun t ↦ (T t ω).toNNReal) atTop (𝓝 b) :=
        tendsto_atTop_isLUB (fun s t hst ↦ Real.toNNReal_mono (h4 hst)) hlub
      refine (((hJc (Y ω)).tendsto b).comp (hlim.comp (tendsto_natCast_atTop_atTop (R := ℝ≥0)))).congr fun n ↦ ?_
      rw [stoppedProcess, h, untopA_min_top, h1]
      rfl

end Problem

end Kallenberg.Internal.StochasticGeometry.InverseProblem
