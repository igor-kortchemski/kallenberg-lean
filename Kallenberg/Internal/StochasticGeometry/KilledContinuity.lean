/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.Internal.StochasticGeometry.CompactOperator
public import Kallenberg.Internal.StochasticGeometry.LifetimeLimit
public import Kallenberg.Internal.StochasticGeometry.GlobalRates
-- opened for the private lemma `integral_stoppedProcess_eq_integral_indicator`
import all Kallenberg.Internal.StochasticGeometry.GlobalRates
import Kallenberg.Compensator.PredictableTimes
-- `import all` for the private `untopA_min_le`
import all Kallenberg.Internal.Compensator.Meyer
import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
import Kallenberg.Internal.StochasticCalculus.Stopped
import Kallenberg.StochasticCalculus.LocalMartingales
import Kallenberg.Internal.StochasticEquations.SolutionTimeIntegrals
import Kallenberg.StochasticGeometry.ConnectionChecks
import Kallenberg.Internal.StochasticGeometry.BeforeCriterion
import Kallenberg.Internal.StochasticGeometry.LifetimeTests
import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
import Kallenberg.Internal.StochasticGeometry.SpliceMartingale
import Kallenberg.StochasticGeometry.ManifoldIntegrals

/-! # Auxiliary results: Extension of maximal solutions to infinity

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MaximalDiffusions`: a
maximal solution of the local martingale problem in `S`, sent to `∞` from its lifetime on, is a
continuous path in `S ∪ {∞}` that solves the martingale problem of the smooth functions with compact
support for all times. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry.KilledContinuity

open CompactOperator DenseJets Kallenberg.Internal.StochasticCalculus

/-! ### Paths -/

section Paths

variable {S : Type*} [TopologicalSpace S]

private lemma integral_mask (F : ℝ≥0 → ℝ) (ζ τ : WithTop ℝ≥0) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, (if (s : WithTop ℝ≥0) < ζ ∧ (s : WithTop ℝ≥0) ≤ τ then F s else 0) ∂lebesgueNNReal =
      ∫ s in Set.Ioc 0 (min (t : WithTop ℝ≥0) τ).untopA, (if (s : WithTop ℝ≥0) < ζ then F s else 0) ∂lebesgueNNReal := by
  rw [integral_stoppedProcess_eq_integral_indicator]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  have h0 : (s : WithTop ℝ≥0) < ⊤ := WithTop.coe_lt_top s
  dsimp only
  split_ifs <;> first | rfl | (exfalso; tauto)

private lemma untopA_min_min (t : ℝ≥0) (σ τ : WithTop ℝ≥0) :
    (min ((min (t : WithTop ℝ≥0) σ).untopA : WithTop ℝ≥0) τ).untopA = (min (t : WithTop ℝ≥0) (min σ τ)).untopA :=
  WithTop.coe_injective (by rw [coe_untopA_min, coe_untopA_min, coe_untopA_min, min_assoc])

/-- A masked function that is integrable stays integrable without the second mask, on an interval
before the second time. -/
private lemma integrableOn_unmask {F : ℝ≥0 → ℝ} {ζ τ : WithTop ℝ≥0} {t u : ℝ≥0} (hut : u ≤ t) (hu : (u : WithTop ℝ≥0) ≤ τ)
    (h : IntegrableOn (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) < ζ ∧ (s : WithTop ℝ≥0) ≤ τ then F s else 0) (Set.Ioc 0 t) lebesgueNNReal) :
    IntegrableOn (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) < ζ then F s else 0) (Set.Ioc 0 u) lebesgueNNReal := by
  refine (h.mono_set (Set.Ioc_subset_Ioc_right hut)).congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
  have h1 : (s : WithTop ℝ≥0) ≤ τ := (WithTop.coe_le_coe.2 hs.2).trans hu
  simp only [h1, and_true]

/-- A continuous path that leaves every compact set before `z`, and along which the plateau
functions have left limits, tends to `∞` at `z`. -/
private lemma tendsto_infty [T2Space S] {x : ℝ≥0 → S} {z : ℝ≥0} (hx : ContinuousOn x (Set.Iio z))
    (hK : ∀ K : Set S, IsCompact K → ∃ t < z, x t ∉ K) {q : ℕ → S → ℝ} (hqs : ∀ n, HasCompactSupport (q n))
    (hq : ∀ K : Set S, IsCompact K → ∃ n, ∀ y ∈ K, q n y = 1) (hl : ∀ n, ∃ l, Tendsto (fun t ↦ q n (x t)) (𝓝[<] z) (𝓝 l)) :
    Tendsto (fun t ↦ (x t : OnePoint S)) (𝓝[<] z) (𝓝 OnePoint.infty) := by
  refine OnePoint.tendsto_coe_infty.comp ?_
  rw [coclosedCompact_eq_cocompact, hasBasis_cocompact.tendsto_right_iff]
  intro K hKc
  by_contra hcon
  have hfr : ∃ᶠ t in 𝓝[<] z, x t ∈ K := (not_eventually.1 hcon).mono fun t ht ↦ Set.notMem_compl_iff.1 ht
  obtain ⟨n, hn⟩ := hq K hKc
  obtain ⟨l, hl⟩ := hl n
  obtain ⟨t₀, ht₀, -⟩ := hK ∅ isCompact_empty
  have h1 : l = 1 := by
    by_contra hne
    obtain ⟨t, h2, h3⟩ := (hfr.and_eventually (hl.eventually_ne hne)).exists
    exact h3 (hn _ h2)
  have h2 : ∀ᶠ t in 𝓝[<] z, q n (x t) ≠ 0 := hl.eventually_ne (by rw [h1]; exact one_ne_zero)
  obtain ⟨b, hb, hbz⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht₀).1 h2
  have hc : IsCompact (tsupport (q n) ∪ x '' Set.Icc 0 b) :=
    (hqs n).isCompact.union (isCompact_Icc.image_of_continuousOn (hx.mono fun s hs ↦ hs.2.trans_lt hb))
  obtain ⟨t, htz, ht⟩ := hK _ hc
  rcases le_or_gt t b with h | h
  · exact ht (.inr ⟨t, ⟨zero_le, h⟩, rfl⟩)
  · exact ht (.inl (subset_tsupport _ (hbz ⟨h, htz⟩)))

/-- The path sent to `∞` at the time `z` is continuous if it tends to `∞` at `z`. -/
private lemma continuous_killed {x : ℝ≥0 → S} {z : WithTop ℝ≥0} (hx : ContinuousOn x {t | (t : WithTop ℝ≥0) < z})
    (hz : ∀ u : ℝ≥0, z = u → Tendsto (fun t ↦ (x t : OnePoint S)) (𝓝[<] u) (𝓝 OnePoint.infty)) :
    Continuous fun t : ℝ≥0 ↦ if (t : WithTop ℝ≥0) < z then (x t : OnePoint S) else OnePoint.infty := by
  cases z with
  | top =>
    simp only [WithTop.coe_lt_top, ite_true]
    have h : Continuous x := continuousOn_univ.1 (hx.mono fun t _ ↦ WithTop.coe_lt_top t)
    exact OnePoint.continuous_coe.comp h
  | coe u =>
    simp only [WithTop.coe_lt_coe] at hx ⊢
    refine continuous_iff_continuousAt.2 fun t ↦ ?_
    rcases lt_trichotomy t u with h | rfl | h
    · have h1 : ContinuousAt (fun s ↦ (x s : OnePoint S)) t :=
        OnePoint.continuous_coe.continuousAt.comp (hx.continuousAt (Iio_mem_nhds h))
      refine h1.congr ?_
      filter_upwards [Iio_mem_nhds h] with s hs
      exact (ite_eq_left (Set.mem_Iio.1 hs)).symm
    · refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩
      · rw [ContinuousWithinAt, ite_eq_right (lt_irrefl _)]
        refine (hz t rfl).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (ite_eq_left (Set.mem_Iio.1 hs)).symm
      · exact continuousWithinAt_const.congr (fun s hs ↦ ite_eq_right (not_lt.2 (le_of_lt hs))) (ite_eq_right (lt_irrefl _))
    · refine (continuousAt_const (y := (OnePoint.infty : OnePoint S))).congr ?_
      filter_upwards [Ioi_mem_nhds h] with s hs
      exact (ite_eq_right (not_lt.2 (le_of_lt hs))).symm

/-- A path that is continuous when stopped at times increasing to `z` is continuous before `z`. -/
private lemma continuousOn_of_stopped {Ω : Type*} {X : ℝ≥0 → Ω → S} {ζ : Ω → WithTop ℝ≥0} {r : ℕ → Ω → WithTop ℝ≥0} {ω : Ω}
    (hr : Tendsto (fun n ↦ r n ω) atTop (𝓝 (ζ ω))) (hc : ∀ n, Continuous fun t ↦ stoppedProcess X (r n) t ω) :
    ContinuousOn (fun t ↦ X t ω) {t | (t : WithTop ℝ≥0) < ζ ω} := by
  intro t ht
  obtain ⟨n, hn⟩ := (hr.eventually (Ioi_mem_nhds ht)).exists
  refine ContinuousAt.continuousWithinAt ((hc n).continuousAt.congr ?_)
  have h1 : ∀ᶠ s : ℝ≥0 in 𝓝 t, (s : WithTop ℝ≥0) < r n ω := WithTop.continuous_coe.continuousAt.eventually (Iio_mem_nhds hn)
  filter_upwards [h1] with s hs
  exact stoppedProcess_eq_of_le hs.le

/-- The masked function along a path that is continuous before `z` is integrable on bounded
intervals. -/
private lemma integrableOn_path {x : ℝ≥0 → S} {z : WithTop ℝ≥0} (hx : ContinuousOn x {t | (t : WithTop ℝ≥0) < z}) {g : S → ℝ}
    (hg : Continuous g) {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) (t : ℝ≥0) :
    IntegrableOn (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) < z then g (x s) else 0) (Set.Ioc 0 t) lebesgueNNReal := by
  have ho : IsOpen {t : ℝ≥0 | (t : WithTop ℝ≥0) < z} := isOpen_Iio.preimage WithTop.continuous_coe
  have hm : Measurable fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) < z then g (x s) else 0 :=
    (hg.comp_continuousOn hx).measurable_piecewise continuousOn_const ho.measurableSet
  have hfin : lebesgueNNReal (Set.Ioc 0 t) < ⊤ := by simp [Internal.JumpProcess.lebesgueNNReal_Ioc]
  refine Measure.integrableOn_of_bounded (M := max C 0) hfin.ne hm.aestronglyMeasurable (.of_forall fun s ↦ ?_)
  split_ifs
  · exact (hC _).trans (le_max_left _ _)
  · simp

private lemma isFellerPath_of_absorbed [T2Space (OnePoint S)] {p : ℝ≥0 → OnePoint S} (hc : Continuous p)
    (h : ∀ t, p t = OnePoint.infty → ∀ u, t ≤ u → p u = OnePoint.infty) : IsFellerPath p := by
  refine ⟨hc.isCadlag, fun t ht ↦ h t ?_⟩
  rwa [(hc.continuousWithinAt (s := Set.Iic t)).leftLim_eq, or_self] at ht

end Paths

/-! ### The stopped identities -/

section Stopped

variable {S : Type*} {Ω : Type*}

/-- The process `f(X_t) - ∫_0^t 1_{s < ζ} g(X_s) ds`. -/
private noncomputable def prim (ζ : Ω → WithTop ℝ≥0) (X : ℝ≥0 → Ω → S) (f g : S → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  f (X t ω) - ∫ s in Set.Ioc 0 t, (if (s : WithTop ℝ≥0) < ζ ω then g (X s ω) else 0) ∂lebesgueNNReal

private lemma abs_prim_le (ζ : Ω → WithTop ℝ≥0) (X : ℝ≥0 → Ω → S) {f g : S → ℝ} {C C' : ℝ} (hf : ∀ y, ‖f y‖ ≤ C) (hC' : 0 ≤ C')
    (hg : ∀ y, ‖g y‖ ≤ C') {t T : ℝ≥0} (ht : t ≤ T) (ω : Ω) : |prim ζ X f g t ω| ≤ C + C' * T := by
  have hfin : lebesgueNNReal (Set.Ioc 0 t) < ⊤ := by simp [Internal.JumpProcess.lebesgueNNReal_Ioc]
  have h1 : ‖∫ s in Set.Ioc 0 t, (if (s : WithTop ℝ≥0) < ζ ω then g (X s ω) else 0) ∂lebesgueNNReal‖ ≤
      C' * lebesgueNNReal.real (Set.Ioc 0 t) := by
    refine norm_setIntegral_le_of_norm_le_const hfin fun s _ ↦ ?_
    split_ifs
    · exact hg _
    · simpa using hC'
  have h2 : lebesgueNNReal.real (Set.Ioc 0 t) = t := by simp [Measure.real, Internal.JumpProcess.lebesgueNNReal_Ioc]
  rw [h2] at h1
  have h3 : C' * (t : ℝ) ≤ C' * T := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) hC'
  exact (norm_sub_le _ _).trans (add_le_add (hf _) (h1.trans h3))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
  {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- A maximal solution gives one sequence of times that announces its lifetime, such that the
compensated test processes stopped at these times are continuous local martingales. -/
private lemma stopped (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {a : ∀ x : S, TangentSpace I x}
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ} {ζ : Ω → WithTop ℝ≥0} {X : ℝ≥0 → Ω → S}
    (h : IsMaximalRateSolution D a c 𝓕 P ζ X) :
    ∃ r : ℕ → Ω → WithTop ℝ≥0, IsAnnouncedBy 𝓕 P ζ r ∧ (∀ n, IsManifoldSemimartingale I 𝓕 P (stoppedProcess X (r n))) ∧
      ∀ (f : C^∞⟮I, S; ℝ⟯) (n : ℕ), IsContinuousLocalMartingale 𝓕 P (stoppedProcess (prim ζ X f (op D a c f)) (r n)) := by
  obtain ⟨σ, hσ, h1⟩ := h.isLocalDriftBefore
  obtain ⟨-, ρ, hρ, h2⟩ := h.isLocalDiffusionRateBefore
  have hX (n : ℕ) : IsManifoldSemimartingale I 𝓕 P (stoppedProcess X (ρ n ⊓ σ n)) := by
    have h3 := LifetimeTests.stop h𝓕 (h1 n).1 (hρ.isStoppingTime n)
    rwa [stoppedProcess_stoppedProcess] at h3
  refine ⟨fun n ↦ ρ n ⊓ σ n, ⟨fun n ↦ (hρ.isStoppingTime n).min (hσ.isStoppingTime n), ?_, ?_, ?_⟩, hX, fun f n ↦ ?_⟩
  · filter_upwards [hρ.mono, hσ.mono] with ω h3 h4 i j hij using min_le_min (h3 hij) (h4 hij)
  · filter_upwards [hρ.tendsto, hσ.tendsto] with ω h3 h4
    simpa using h3.min h4
  · filter_upwards [hρ.lt] with ω h3 h4 n using (min_le_left _ _).trans_lt (h3 h4 n)
  obtain ⟨hp, hi, V, hV, hM⟩ := (h1 n).2 f
  obtain ⟨hq, hj, hW⟩ := h2 n (D.hessian f)
  have e1 := BeforeCriterion.stopBracket h𝓕 hV (hρ.isStoppingTime n)
  have e2 := BeforeCriterion.stopBracket h𝓕 hW (hσ.isStoppingTime n)
  rw [stoppedProcess_stoppedProcess] at e1 e2
  rw [inf_comm] at e2
  have hVW := (((exists_isManifoldCovariation_and_unique h𝓕 (hX n) (D.hessian f)).2 _ _ e2).1 e1).2
  refine IsContinuousLocalMartingale.congr h𝓕 (isContinuousLocalMartingale_stoppedProcess h𝓕 hM (hρ.isStoppingTime n)) ?_
  filter_upwards [hVW, hi, hj] with ω e i1 i2 t
  have e := e t
  have hu1 := untopA_min_min t (ρ n ω) (σ n ω)
  have hu2 := untopA_min_min t (σ n ω) (ρ n ω)
  rw [min_comm (σ n ω)] at hu2
  have hu0 : ((min (t : WithTop ℝ≥0) (min (ρ n ω) (σ n ω))).untopA : WithTop ℝ≥0) ≤ min (ρ n ω) (σ n ω) := by
    rw [coe_untopA_min]
    exact min_le_right _ _
  have hut := Kallenberg.Internal.Compensator.untopA_min_le t (min (ρ n ω) (σ n ω))
  simp only [stoppedProcess, Pi.inf_apply] at e ⊢
  rw [integral_mask, hu2] at e
  rw [e, integral_mask, hu1, prim]
  generalize (min (t : WithTop ℝ≥0) (min (ρ n ω) (σ n ω))).untopA = u at hu0 hut ⊢
  have j1 := integrableOn_unmask hut (hu0.trans (min_le_right _ _))
    ⟨(measurable_section_of_isStronglyProgressive hp ω).aestronglyMeasurable, i1 t⟩
  have j2 := integrableOn_unmask hut (hu0.trans (min_le_left _ _))
    ⟨(measurable_section_of_isStronglyProgressive hq ω).aestronglyMeasurable, i2 t⟩
  have h5 : (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) < ζ ω then op D a c f (X s ω) else 0) = fun s : ℝ≥0 ↦
      1 / 2 * (if (s : WithTop ℝ≥0) < ζ ω then c (X s ω) (D.hessian f (X s ω)) else 0) +
        if (s : WithTop ℝ≥0) < ζ ω then mvfderiv I f (X s ω) (a (X s ω)) else 0 := by
    funext s
    split_ifs
    · rfl
    · simp
  rw [h5, integral_add (j2.const_mul _) j1, integral_const_mul]
  ring

end Stopped

/-! ### Left limits at the lifetime, and measurability -/

section Limits

variable {S : Type*} [TopologicalSpace S] {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω}

/-- The killed process is adapted if the stopped processes are. -/
private lemma measurable_killed [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    (h𝓕 : 𝓕.IsCompleteFor P) {ζ : Ω → WithTop ℝ≥0} {X : ℝ≥0 → Ω → S} {r : ℕ → Ω → WithTop ℝ≥0} (hr : IsAnnouncedBy 𝓕 P ζ r)
    (hζ : IsStoppingTime 𝓕 ζ) (hX : ∀ n, Adapted 𝓕 (stoppedProcess X (r n))) (t : ℝ≥0) : Measurable[𝓕 t] (killedProcess ζ X t) := by
  intro B hB
  have hm (n : ℕ) : MeasurableSet[𝓕 t] {ω | ((stoppedProcess X (r n) t ω : S) : OnePoint S) ∈ B} :=
    hX n t (OnePoint.continuous_coe.measurable hB)
  have hA : MeasurableSet[𝓕 t] ((⋃ n, {ω | (t : WithTop ℝ≥0) < ζ ω} ∩ {ω | (t : WithTop ℝ≥0) < r n ω} ∩
      {ω | ((stoppedProcess X (r n) t ω : S) : OnePoint S) ∈ B}) ∪ ({ω | ζ ω ≤ t} ∩ {_ω | OnePoint.infty ∈ B})) :=
    (MeasurableSet.iUnion fun n ↦ ((hζ.measurableSet_gt t).inter ((hr.isStoppingTime n).measurableSet_gt t)).inter (hm n)).union
      ((hζ t).inter (MeasurableSet.const _))
  refine Kallenberg.Internal.StochasticEquations.measurableSet_of_ae_eq
    (fun N hN ↦ h𝓕.measurableSet_of_null t N hN) hA ?_
  filter_upwards [hr.tendsto] with ω h1
  apply propext
  symm
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, killedProcess]
  by_cases h : (t : WithTop ℝ≥0) < ζ ω
  · rw [ite_eq_left h]
    constructor
    · rintro (⟨n, ⟨-, h2⟩, h3⟩ | ⟨h2, -⟩)
      · rwa [stoppedProcess_eq_of_le h2.le] at h3
      · exact absurd h (not_lt.2 h2)
    · intro h3
      obtain ⟨n, hn⟩ := (h1.eventually (Ioi_mem_nhds h)).exists
      refine .inl ⟨n, ⟨h, hn⟩, ?_⟩
      rwa [stoppedProcess_eq_of_le (le_of_lt hn)]
  · rw [ite_eq_right h]
    constructor
    · rintro (⟨n, ⟨h2, -⟩, -⟩ | ⟨-, h2⟩)
      · exact absurd h2 h
      · exact h2
    · exact fun h2 ↦ .inr ⟨not_lt.1 h, h2⟩

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- A continuous local martingale that is bounded on bounded intervals is a martingale. -/
private lemma martingale_of_bounded (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hb : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ ω, ∀ t ≤ T, |M t ω| ≤ C) : Martingale M 𝓕 P := by
  refine ⟨hM.stronglyAdapted, fun s t hst ↦ ?_⟩
  obtain ⟨C, hC⟩ := hb t
  have h1 : Martingale (stoppedProcess M fun _ ↦ (t : WithTop ℝ≥0)) 𝓕 P := by
    refine martingale_of_isLocalMartingale_of_bounded
      (isContinuousLocalMartingale_stoppedProcess h𝓕 hM (isStoppingTime_const 𝓕 t)).toIsLocalMartingale (C := C) (.of_forall fun ω u ↦ ?_)
    simp only [stoppedProcess, untopA_min_coe]
    exact hC ω _ (min_le_right _ _)
  have h2 (u : ℝ≥0) (hu : u ≤ t) : stoppedProcess M (fun _ ↦ (t : WithTop ℝ≥0)) u = M u :=
    funext fun ω ↦ stoppedProcess_eq_of_le (WithTop.coe_le_coe.2 hu)
  have h3 := h1.condExp_ae_eq hst
  rwa [h2 t le_rfl, h2 s hst] at h3

/-- A test function along the process has a left limit at a finite lifetime. -/
private lemma leftLimit (h𝓕 : 𝓕.IsCompleteFor P) {ζ : Ω → WithTop ℝ≥0} {X : ℝ≥0 → Ω → S} {r : ℕ → Ω → WithTop ℝ≥0}
    (hr : IsAnnouncedBy 𝓕 P ζ r) (hX : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) {t | (t : WithTop ℝ≥0) < ζ ω}) {f g : S → ℝ}
    (hg : Continuous g) {C C' : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) (h0 : 0 ≤ C') (hC' : ∀ y, ‖g y‖ ≤ C')
    (hM : ∀ n, IsContinuousLocalMartingale 𝓕 P (stoppedProcess (prim ζ X f g) (r n))) :
    ∀ᵐ ω ∂P, ∀ z : ℝ≥0, ζ ω = z → ∃ l, Tendsto (fun t ↦ f (X t ω)) (𝓝[<] z) (𝓝 l) := by
  have key (T : ℕ) : ∃ L, Martingale L 𝓕 P ∧
      (∀ n, Indistinguishable P (stoppedProcess (stoppedProcess (prim ζ X f g) (r n)) fun _ ↦ ((T : ℝ≥0) : WithTop ℝ≥0))
        (stoppedProcess L (r n))) ∧ ∀ᵐ ω ∂P, Continuous fun t ↦ L t ω := by
    have hN (n : ℕ) := isContinuousLocalMartingale_stoppedProcess h𝓕 (hM n) (isStoppingTime_const 𝓕 (T : ℝ≥0))
    have hb (ω : Ω) (n : ℕ) (t : ℝ≥0) :
        |stoppedProcess (stoppedProcess (prim ζ X f g) (r n)) (fun _ ↦ ((T : ℝ≥0) : WithTop ℝ≥0)) t ω| ≤ C + C' * (T : ℝ≥0) := by
      simp only [stoppedProcess, untopA_min_coe]
      exact abs_prim_le ζ X hC h0 hC' ((Kallenberg.Internal.Compensator.untopA_min_le _ _).trans (min_le_right _ _)) ω
    refine LifetimeLimit.limit h𝓕 r hr.isStoppingTime hr.mono _
      (fun n ↦ martingale_of_isLocalMartingale_of_bounded (hN n).toIsLocalMartingale (.of_forall fun ω t ↦ hb ω n t))
      (fun n ↦ (hN n).continuous) ⟨_, .of_forall hb⟩ fun i j hij ↦ ?_
    filter_upwards [hr.mono] with ω hm t
    simp only [stoppedProcess_stoppedProcess]
    refine stoppedProcess_congr_time ?_ t
    simp only [Pi.inf_apply]
    rw [min_left_comm, min_eq_left (hm hij)]
  choose L _ hL2 hL3 using key
  filter_upwards [ae_all_iff.2 fun T ↦ ae_all_iff.2 (hL2 T), ae_all_iff.2 hL3, hr.tendsto, hX] with ω e hc ht hx z hz
  obtain ⟨T, hT⟩ := exists_nat_gt z
  have hJ := Internal.StochasticEquations.continuous_integral_Ioc (integrableOn_path hx hg hC')
  refine ⟨_, ((((hc T).add hJ).tendsto z).mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t htz
  have htz' : t < z := htz
  have h1 : (t : WithTop ℝ≥0) < ζ ω := by rw [hz]; exact WithTop.coe_lt_coe.2 htz'
  obtain ⟨n, hn⟩ := (ht.eventually (Ioi_mem_nhds h1)).exists
  have hn' : (t : WithTop ℝ≥0) ≤ r n ω := le_of_lt hn
  have e1 : stoppedProcess (stoppedProcess (prim ζ X f g) (r n)) (fun _ ↦ ((T : ℝ≥0) : WithTop ℝ≥0)) t ω = prim ζ X f g t ω := by
    refine Eq.trans (stoppedProcess_eq_of_le ?_) (stoppedProcess_eq_of_le hn')
    exact WithTop.coe_le_coe.2 (htz'.trans hT).le
  have e2 : stoppedProcess (L T) (r n) t ω = L T t ω := stoppedProcess_eq_of_le hn'
  have e3 : prim ζ X f g t ω = L T t ω := e1.symm.trans ((e T n t).trans e2)
  change L T t ω + _ = _
  rw [← e3]
  exact sub_add_cancel _ _

end Limits

/-! ### The extended path -/

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
  {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- The increments along the killed path are the limits of the increments of the stopped compensated
process. -/
private lemma tendsto_inc {ζ : Ω → WithTop ℝ≥0} {X : ℝ≥0 → Ω → S} {r : ℕ → Ω → WithTop ℝ≥0} {ω : Ω} {f g : S → ℝ} (hf : Continuous f)
    (hfs : HasCompactSupport f) (hg : Continuous g) (hgs : HasCompactSupport g) {p : C(ℝ≥0, OnePoint S)}
    (hp : ∀ t, p t = killedProcess ζ X t ω) (h0 : 0 < ζ ω) (hr : Tendsto (fun n ↦ r n ω) atTop (𝓝 (ζ ω))) (hlt : ∀ n, r n ω < ζ ω) (t : ℝ≥0) :
    Tendsto (fun n ↦ stoppedProcess (prim ζ X f g) (r n) t ω - stoppedProcess (prim ζ X f g) (r n) 0 ω) atTop (𝓝 (inc f g t p)) := by
  have hcont : Continuous fun t ↦ inc f g t p := SpliceMartingale.continuous_J
    (.mkOfCompact ⟨_, continuous_elim hf hfs⟩) (.mkOfCompact ⟨_, continuous_elim hg hgs⟩) p
  have hin (u : ℝ≥0) (hu : (u : WithTop ℝ≥0) < ζ ω) : p u = (X u ω : OnePoint S) := by rw [hp, killedProcess, ite_eq_left hu]
  have hout (u : ℝ≥0) (hu : ¬ (u : WithTop ℝ≥0) < ζ ω) : p u = OnePoint.infty := by rw [hp, killedProcess, ite_eq_right hu]
  have hG : (fun s ↦ (p s).elim 0 g) = fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) < ζ ω then g (X s ω) else 0 := by
    funext s
    split_ifs with h
    · rw [hin s h]
      rfl
    · rw [hout s h]
      rfl
  have h1 (u : ℝ≥0) (hu : (u : WithTop ℝ≥0) < ζ ω) : prim ζ X f g u ω - prim ζ X f g 0 ω = inc f g u p := by
    rw [inc, hG, hin u hu, hin 0 h0, prim, prim, Set.Ioc_self, setIntegral_empty]
    change _ = f (X u ω) - f (X 0 ω) - _
    ring
  have h2 : inc f g (min (t : WithTop ℝ≥0) (ζ ω)).untopA p = inc f g t p := by
    cases hz : ζ ω with
    | top => rw [untopA_min_top]
    | coe z =>
      rw [untopA_min_coe]
      rcases le_total t z with h | h
      · rw [min_eq_left h]
      · have h3 (s : ℝ≥0) (hs : z ≤ s) : p s = OnePoint.infty := hout s (by rw [hz]; exact not_lt.2 (WithTop.coe_le_coe.2 hs))
        rw [min_eq_right h, inc, inc, h3 z le_rfl, h3 t h]
        congr 1
        refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc (Set.Ioc_subset_Ioc_right h) fun s hs ↦ ?_).symm
        have h4 : z ≤ s := by
          by_contra h5
          exact hs.2 ⟨hs.1.1, (not_le.1 h5).le⟩
        rw [h3 s h4]
        rfl
  have h3 : Tendsto (fun n ↦ (min (t : WithTop ℝ≥0) (r n ω)).untopA) atTop (𝓝 (min (t : WithTop ℝ≥0) (ζ ω)).untopA) := by
    have hne : min (t : WithTop ℝ≥0) (ζ ω) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
    exact (WithTop.tendsto_untopA (ι := ℝ≥0) hne).comp (tendsto_const_nhds.min hr)
  have h4 := (hcont.tendsto _).comp h3
  rw [h2] at h4
  refine h4.congr fun n ↦ ?_
  rw [stoppedProcess_zero_time]
  refine (h1 _ ?_).symm
  rw [coe_untopA_min]
  exact (min_le_right _ _).trans_lt (hlt n)

/-- A maximal solution `X` of the local martingale problem with smooth rates, sent to `∞` from its
lifetime `ζ` on, is almost surely a continuous path `Y` in `S ∪ {∞}`, and `Y` solves the martingale
problem of the smooth functions with compact support for all times. -/
theorem extend (h𝓕 : 𝓕.IsCompleteFor P) (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c)
    {ζ : Ω → WithTop ℝ≥0} {X : ℝ≥0 → Ω → S} (h : IsMaximalRateSolution D a c 𝓕 P ζ X) :
    ∃ Y : Ω → C(ℝ≥0, OnePoint S), Full D a c 𝓕 P Y ∧ ∀ᵐ ω ∂P, ∀ t, Y ω t = killedProcess ζ X t ω := by
  classical
  have : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have : SigmaCompactSpace S := sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨r, hr, hXr, hM⟩ := stopped h𝓕 h
  have hζ : IsStoppingTime 𝓕 ζ := isStoppingTime_of_isPredictableTime h𝓕 ⟨r, hr⟩
  have hXc : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) {t | (t : WithTop ℝ≥0) < ζ ω} := by
    filter_upwards [hr.tendsto, ae_all_iff.2 fun n ↦ (hXr n).continuous] with ω h1 h2 using continuousOn_of_stopped h1 h2
  have hop (f : C^∞⟮I, S; ℝ⟯) : Continuous (op D a c f) := (calculus D a c hc f).1.continuous
  have hbd (f : C^∞⟮I, S; ℝ⟯) (hf : HasCompactSupport f) :
      ∃ C C' : ℝ, 0 ≤ C' ∧ (∀ y, ‖f y‖ ≤ C) ∧ ∀ y, ‖op D a c f y‖ ≤ C' := by
    obtain ⟨C, hC⟩ := hf.exists_bound_of_continuous f.contMDiff.continuous
    obtain ⟨C', hC'⟩ := (hasCompactSupport_op D a c hc f hf).exists_bound_of_continuous (hop f)
    exact ⟨C, max C' 0, le_max_right _ _, hC, fun y ↦ (hC' y).trans (le_max_left _ _)⟩
  -- the killed path is continuous
  let K : CompactExhaustion S := CompactExhaustion.choice S
  choose q hq1 _ _ hq4 using fun n : ℕ ↦ SmoothCutoff.cutoff I (K.isCompact n) isOpen_univ (Set.subset_univ _)
  have hl : ∀ᵐ ω ∂P, ∀ (n : ℕ) (z : ℝ≥0), ζ ω = z → ∃ l, Tendsto (fun t ↦ q n (X t ω)) (𝓝[<] z) (𝓝 l) := by
    refine ae_all_iff.2 fun n ↦ ?_
    obtain ⟨C, C', h0, hC, hC'⟩ := hbd (q n) (hq1 n)
    exact leftLimit h𝓕 hr hXc (hop (q n)) hC h0 hC' (hM (q n))
  have hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ killedProcess ζ X t ω := by
    filter_upwards [hXc, hl, h.isManifoldExplosionTime] with ω h1 h2 h3
    refine continuous_killed h1 fun u hu ↦ ?_
    refine tendsto_infty (q := fun n ↦ q n) (h1.mono fun s hs ↦ ?_) (fun L hL ↦ ?_) hq1 (fun L hL ↦ ?_) fun n ↦ h2 n u hu
    · change (s : WithTop ℝ≥0) < ζ ω
      rw [hu]
      exact WithTop.coe_lt_coe.2 hs
    · obtain ⟨t, ht, htL⟩ := h3 (by rw [hu]; exact WithTop.coe_ne_top) L hL
      exact ⟨t, WithTop.coe_lt_coe.1 (hu ▸ ht), htL⟩
    · obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hL
      exact ⟨n, fun y hy ↦ (hq4 n).self_of_nhdsSet y (hn hy)⟩
  let Y : Ω → C(ℝ≥0, OnePoint S) := fun ω ↦
    if hω : Continuous fun t ↦ killedProcess ζ X t ω then ⟨_, hω⟩ else ContinuousMap.const _ OnePoint.infty
  have hY : ∀ᵐ ω ∂P, ∀ t, Y ω t = killedProcess ζ X t ω := by
    filter_upwards [hcont] with ω hω t
    simp only [Y, dite_eq_left hω]
    rfl
  refine ⟨Y, ⟨fun t ↦ ?_, ?_, fun f hf ↦ ?_⟩, hY⟩
  · exact Kallenberg.Internal.StochasticEquations.measurable_of_ae_eq_of_isCompleteFor h𝓕
      (measurable_killed h𝓕 hr hζ (fun n ↦ IsManifoldSemimartingale_adapted (hXr n)) t)
      (hY.mono fun ω hω ↦ hω t)
  · filter_upwards [hY] with ω hω
    refine isFellerPath_of_absorbed (Y ω).continuous fun t ht u hu ↦ ?_
    rw [hω, killedProcess] at ht ⊢
    split_ifs at ht with h1
    · exact absurd ht (OnePoint.coe_ne_infty _)
    · exact ite_eq_right fun h2 ↦ h1 ((WithTop.coe_le_coe.2 hu).trans_lt h2)
  -- the martingales
  obtain ⟨C, C', h0, hC, hC'⟩ := hbd f hf
  let M : ℕ → ℝ≥0 → Ω → ℝ := fun n ↦ stoppedProcess (prim ζ X f (op D a c f)) (r n)
  have hb (n : ℕ) (T : ℝ≥0) (ω : Ω) (t : ℝ≥0) (ht : t ≤ T) : |M n t ω| ≤ C + C' * T :=
    abs_prim_le ζ X hC h0 hC' ((Kallenberg.Internal.Compensator.untopA_min_le _ _).trans ht) ω
  have hMm (n : ℕ) : Martingale (M n) 𝓕 P := martingale_of_bounded h𝓕 (hM f n) fun T ↦ ⟨_, hb n T⟩
  let N : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ M n t ω - M n 0 ω
  have hN (n : ℕ) : Martingale (N n) 𝓕 P :=
    (hMm n).sub (martingale_const_fun 𝓕 P (f := M n 0) ((hMm n).stronglyMeasurable 0) ((hMm n).integrable 0))
  have hNb (n : ℕ) (t : ℝ≥0) (ω : Ω) : ‖N n t ω‖ ≤ (C + C' * t) + (C + C' * t) :=
    (norm_sub_le _ _).trans (add_le_add (hb n t ω t le_rfl) (hb n t ω 0 zero_le))
  have hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ N n t ω) atTop (𝓝 (inc f (op D a c f) t (Y ω))) := by
    filter_upwards [hY, h.pos, hr.tendsto, hr.lt] with ω h1 h2 h3 h4 t
    exact tendsto_inc f.contMDiff.continuous hf (hop f) (hasCompactSupport_op D a c hc f hf) h1 h2 h3 (h4 h2) t
  have hmeas (t : ℝ≥0) : Measurable[𝓕 t] fun ω ↦ inc f (op D a c f) t (Y ω) := by
    have h1 : Measurable[𝓕 t] fun ω ↦ limsup (fun n ↦ N n t ω) atTop := by
      let _ : MeasurableSpace Ω := 𝓕 t
      exact Measurable.limsup fun n ↦ ((hN n).stronglyMeasurable t).measurable
    exact Kallenberg.Internal.StochasticEquations.measurable_of_ae_eq_of_isCompleteFor h𝓕 h1
      (hlim.mono fun ω hω ↦ (hω t).limsup_eq.symm)
  have hint (t : ℝ≥0) : Integrable (fun ω ↦ inc f (op D a c f) t (Y ω)) P := by
    refine .of_bound ((hmeas t).mono (𝓕.le t) le_rfl).aestronglyMeasurable ((C + C' * t) + (C + C' * t)) ?_
    filter_upwards [hlim] with ω hω using le_of_tendsto' (hω t).norm fun n ↦ hNb n t ω
  refine ⟨fun t ↦ (hmeas t).stronglyMeasurable, fun s t hst ↦ ?_⟩
  have hfg (n : ℕ) : P[N n t | 𝓕 s] =ᵐ[P] P[N n s | 𝓕 s] := by
    rw [condExp_of_stronglyMeasurable (𝓕.le s) ((hN n).stronglyMeasurable s) ((hN n).integrable s)]
    exact (hN n).condExp_ae_eq hst
  have h1 := tendsto_condExp_unique (m := 𝓕 s) (μ := P) (fun n ↦ N n t) (fun n ↦ N n s) _ _ (fun n ↦ (hN n).integrable t)
    (fun n ↦ (hN n).integrable s) (hlim.mono fun ω hω ↦ hω t) (hlim.mono fun ω hω ↦ hω s) (fun _ ↦ (C + C' * t) + (C + C' * t))
    (integrable_const _) (fun _ ↦ (C + C' * s) + (C + C' * s)) (integrable_const _) (fun n ↦ .of_forall (hNb n t))
    (fun n ↦ .of_forall (hNb n s)) hfg
  rwa [condExp_of_stronglyMeasurable (𝓕.le s) (hmeas s).stronglyMeasurable (hint s)] at h1

end Extension

end Kallenberg.Internal.StochasticGeometry.KilledContinuity
