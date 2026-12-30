/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.LocalCharacteristics
public import Kallenberg.Internal.Semimartingales.GaussianPaths
-- `import all` for the private `IsCentered.charFun_eq`, `IsCentered.comp`, `IsClockOn.symm`, `isCentered_law`, `measurable_coord`
import all Kallenberg.Internal.Semimartingales.GaussianPaths
public import Kallenberg.Internal.Semimartingales.InitialMarks
public import Kallenberg.Internal.Semimartingales.JumpWindows
public import Kallenberg.Internal.Semimartingales.MatrixRoot
public import Kallenberg.Internal.Semimartingales.SiteKernel
import Kallenberg.Internal.BrownianCalculus.BrownianLinear
import Kallenberg.Internal.BrownianCalculus.GaussianDensityLocalization
import Kallenberg.Internal.BrownianCalculus.MarkedCompensators
import Kallenberg.Internal.BrownianCalculus.MartingaleMaps
import Kallenberg.Internal.BrownianCalculus.BrownianIntegralRepresentation
import Kallenberg.Internal.BrownianCalculus.TerminalIntegralsCompensators
import Kallenberg.Internal.BrownianCalculus.StoppedProcess
import Kallenberg.BrownianCalculus.TimeChange
import Kallenberg.StochasticCalculus.CovariationChecks
import Kallenberg.Internal.StochasticCalculus.Stopped
import Kallenberg.StochasticCalculus.LocalMartingales
import Kallenberg.StochasticCalculus.QuadraticVariation
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Auxiliary results: Unique conditional laws with known characteristics

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.TangentialConstruction`: if
the local characteristics of a semi-martingale are known at time `0`, then the joint law of its
continuous martingale part and of its jump measure, on every initial event, is the mixture of the
products of the Gaussian and the extended Poisson laws with these characteristics, see
`IncrementLaw.joint`.

For a linear combination `L` of the martingale part at finitely many times, with the final bracket
`q`, the process `exp (i L + [L] / 2 - q / 2)` is a bounded martingale, since `q` is known at time
`0`. Its real and imaginary parts give changes of measure that preserve the compensator of the jump
measure and the initial law. The law of the jump measure on the initial events is then the same
under both measures. -/

@[expose] public section

attribute [local instance] Kallenberg.Internal.Semimartingales.GaussianPaths.gaussianPathsMarkov Kallenberg.Internal.Semimartingales.SiteKernel.siteKernelMarkov

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales.IncrementLaw

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
variable {d : ℕ}
local notation "𝐄" => EuclideanSpace ℝ (Fin d)
local notation "𝐉" => ℝ≥0 × JumpVector 𝐄

/-! ### Linear combinations of a vector martingale at finitely many times -/

section Linear

/-- The covariation of two continuous local martingales stopped at deterministic times. -/
private lemma isCovariation_stop_stop (hf : 𝓕.IsCompleteFor P) {M N V : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hN : IsContinuousLocalMartingale 𝓕 P N) (hV : IsCovariation 𝓕 P M N V) (a b : ℝ≥0) :
    IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ M (min t a) ω) ∧
      IsCovariation 𝓕 P (fun t ω ↦ M (min t a) ω) (fun t ω ↦ N (min t b) ω) fun t ω ↦ V (min (min t a) b) ω := by
  have e (X : ℝ≥0 → Ω → ℝ) (c : ℝ≥0) : stoppedProcess X (fun _ ↦ (c : WithTop ℝ≥0)) = fun t ω ↦ X (min t c) ω :=
    funext fun t ↦ funext fun ω ↦ Internal.BrownianCalculus.stoppedProcess_const_apply X c t ω
  have ha : IsStoppingTime 𝓕 fun _ ↦ (a : WithTop ℝ≥0) := isStoppingTime_const 𝓕 a
  have hb : IsStoppingTime 𝓕 fun _ ↦ (b : WithTop ℝ≥0) := isStoppingTime_const 𝓕 b
  have hMa := Internal.StochasticCalculus.isContinuousLocalMartingale_stoppedProcess hf hM ha
  have h1 := (Kallenberg.isCovariation_stoppedProcess hf hM hN hV ha).1
  have h2 := (Kallenberg.isCovariation_stoppedProcess hf hN hMa (Kallenberg.isCovariation_comm.1 h1) hb).1
  have h3 := Kallenberg.isCovariation_comm.1 h2
  simp only [e] at hMa h3
  refine ⟨hMa, ?_⟩
  have e2 : (fun (t : ℝ≥0) (ω : Ω) ↦ V (min (min t a) b) ω) = fun t ω ↦ V (min (min t b) a) ω := by
    funext t ω
    rw [min_right_comm]
  rw [e2]
  exact h3

variable {κ : Type*} [Fintype κ]

/-- The linear combination of the coordinates `f k` at the times `T k`, stopped at `t`. -/
private noncomputable def comb (M : ℝ≥0 → Ω → 𝐄) (f : κ → ℝ≥0 × Fin d) (a : κ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k, a k * M (min t (f k).1) ω (f k).2

/-- The bracket of `comb`. -/
private noncomputable def bracket (C : ℝ≥0 → Ω → Fin d → Fin d → ℝ) (f : κ → ℝ≥0 × Fin d) (a : κ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k, ∑ l, a k * a l * C (min (min t (f k).1) (f l).1) ω (f k).2 (f l).2

private lemma isCovariation_comb (hf : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → 𝐄} {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ}
    (hM : ∀ i, IsContinuousLocalMartingale 𝓕 P fun t ω ↦ M t ω i)
    (hC : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) fun t ω ↦ C t ω i j) (f : κ → ℝ≥0 × Fin d) (a : κ → ℝ) :
    IsContinuousLocalMartingale 𝓕 P (comb M f a) ∧ IsCovariation 𝓕 P (comb M f a) (comb M f a) (bracket C f a) := by
  have h1 (k l : κ) := isCovariation_stop_stop hf (hM (f k).2) (hM (f l).2) (hC (f k).2 (f l).2) (f k).1 (f l).1
  have h2 (k : κ) : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ a k * M (min t (f k).1) ω (f k).2 :=
    IsContinuousLocalMartingale.const_mul (h1 k k).1 (a k)
  have h3 (k l : κ) := Internal.BrownianCalculus.isCovariation_const_mul (h1 k l).2 (a k) (a l)
  have h0 := Kallenberg.isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ)) measurable_const
  have hN := (Internal.BrownianCalculus.isCovariation_sum_left hf h2 h0.1
    (fun i ↦ Kallenberg.isCovariation_comm.1 (h0.2.2 _ (h2 i))) Finset.univ).1
  have h4 (k : κ) := (Internal.BrownianCalculus.isCovariation_sum_left hf h2 (h2 k)
    (fun l ↦ Kallenberg.isCovariation_comm.1 (h3 k l)) Finset.univ).2
  exact ⟨hN, (Internal.BrownianCalculus.isCovariation_sum_left hf h2 hN (fun k ↦ Kallenberg.isCovariation_comm.1 (h4 k)) Finset.univ).2⟩

/-- After the last time of the family, a linear combination is constant. -/
private lemma min_sup_eq (f : κ → ℝ≥0 × Fin d) {t : ℝ≥0} (ht : (Finset.univ.sup fun k ↦ (f k).1) ≤ t) (k : κ) :
    min t (f k).1 = (f k).1 :=
  min_eq_right ((Finset.le_sup (f := fun k ↦ (f k).1) (Finset.mem_univ k)).trans ht)

private lemma comb_eq (M : ℝ≥0 → Ω → 𝐄) (f : κ → ℝ≥0 × Fin d) (a : κ → ℝ) {t : ℝ≥0} (ht : (Finset.univ.sup fun k ↦ (f k).1) ≤ t)
    (ω : Ω) : comb M f a t ω = ∑ k, a k * M (f k).1 ω (f k).2 := by
  simp only [comb, min_sup_eq f ht]

private lemma bracket_eq (C : ℝ≥0 → Ω → Fin d → Fin d → ℝ) (f : κ → ℝ≥0 × Fin d) (a : κ → ℝ) {t : ℝ≥0}
    (ht : (Finset.univ.sup fun k ↦ (f k).1) ≤ t) (ω : Ω) :
    bracket C f a t ω = ∑ k, ∑ l, a k * a l * C (min (f k).1 (f l).1) ω (f k).2 (f l).2 := by
  simp only [bracket, min_sup_eq f ht]

end Linear

/-! ### Changes of measure that preserve the compensator -/

section Tilt

/-- The law of the jump measure on the initial events, for one event. -/
private lemma measure_inter_eq {ξ ν : Ω → Measure 𝐉} (hf : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ν) (hp : IsMarkedPointProcess ξ P)
    (h0 : Measurable[𝓕 0] ν) {D : Set Ω} (hD : MeasurableSet[𝓕 0] D) {B : Set (Measure 𝐉)} (hB : MeasurableSet B) :
    P (ξ ⁻¹' B ∩ D) = ∫⁻ ω in D, SiteKernel.law d (ν ω) B ∂P := by
  have hν : Measurable ν := h0.mono (𝓕.le 0) le_rfl
  have hξ : Measurable ξ := hc.source.measurable
  have h := congrArg (fun μ : Measure (Measure 𝐉) ↦ μ B) (InitialMarks.law hf hc hp h0 D hD)
  simp only [Measure.map_apply hξ hB, Measure.restrict_apply (hξ hB)] at h
  rw [h]
  exact Measure.bind_apply hB ((SiteKernel.law d).measurable.comp hν).aemeasurable

/-- A continuous martingale `U` with values in `[1/2, 3/2]`, with `U 0 = 1`, that is constant after
the time `T`, is orthogonal in the mean to the events of the jump measure on the initial events, if
the compensator is known at time `0`. -/
private lemma setIntegral_tilt {ξ ν : Ω → Measure 𝐉} (hf : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ν) (hp : IsMarkedPointProcess ξ P)
    (h0 : Measurable[𝓕 0] ν) {U : ℝ≥0 → Ω → ℝ} (hU : Martingale U 𝓕 P) (hl : ∀ᵐ ω ∂P, ∀ t, 1 / 2 ≤ U t ω)
    (hu : ∀ᵐ ω ∂P, ∀ t, U t ω ≤ 3 / 2) (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ U t ω) (h1 : ∀ᵐ ω ∂P, U 0 ω = 1) {T : ℝ≥0}
    (hT : ∀ ω, ∀ t, T ≤ t → U t ω = U T ω) {D : Set Ω} (hD : MeasurableSet[𝓕 0] D) {B : Set (Measure 𝐉)} (hB : MeasurableSet B) :
    ∫ ω in ξ ⁻¹' B ∩ D, U T ω ∂P = P.real (ξ ⁻¹' B ∩ D) := by
  have hUm : Measurable (U T) := ((hU.stronglyAdapted T).mono (𝓕.le T)).measurable
  have hUi := hU.integrable T
  have hinit {A : Set Ω} (hA : MeasurableSet[𝓕 0] A) : ∫ ω in A, U T ω ∂P = P.real A := by
    rw [← hU.setIntegral_eq zero_le hA, setIntegral_congr_ae (g := fun _ ↦ (1 : ℝ)) (𝓕.le 0 A hA) (h1.mono fun ω h _ ↦ h)]
    simp
  have hnn : 0 ≤ᵐ[P] U T := hl.mono fun ω h ↦ (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (h T)
  set Q := P.withDensity fun ω ↦ ENNReal.ofReal (U T ω) with hQ
  have hQa {A : Set Ω} (hA : MeasurableSet A) : Q A = ENNReal.ofReal (∫ ω in A, U T ω ∂P) := by
    rw [hQ, withDensity_apply _ hA, ofReal_integral_eq_lintegral_ofReal hUi.integrableOn (ae_restrict_of_ae hnn)]
  have hQ0 {A : Set Ω} (hA : MeasurableSet[𝓕 0] A) : Q A = P A := by
    rw [hQa (𝓕.le 0 A hA), hinit hA, ofReal_measureReal]
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hPQ : P ≪ Q := withDensity_absolutelyContinuous' hUm.ennreal_ofReal.aemeasurable
    (hl.mono fun ω h ↦ (ENNReal.ofReal_pos.2 ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (h T))).ne')
  have hQprob : IsProbabilityMeasure Q := ⟨by rw [hQ0 MeasurableSet.univ, measure_univ]⟩
  have hcQ : IsCompensatorMeasure 𝓕 Q ξ ν := Internal.BrownianCalculus.isCompensatorMeasure_withDensity_of_continuous hf hU
    (by norm_num : (0 : ℝ) < 1 / 2) hl hu hcont (Dinf := U T)
    (ae_of_all _ fun ω ↦ tendsto_const_nhds.congr' ((eventually_ge_atTop T).mono fun t ht ↦ (hT ω t ht).symm))
    (by simpa using hinit MeasurableSet.univ) hQ (Internal.BrownianCalculus.isLocallyIntegrableMeasure_of_isCompensatorMeasure hf hc) hc
  have hpQ : IsMarkedPointProcess ξ Q :=
    { measurable := hp.measurable
      ae_isBoundedlyFinite := hQP.ae_le hp.ae_isBoundedlyFinite
      ae_isPointMeasure := hQP.ae_le hp.ae_isPointMeasure
      ae_le_one := hQP.ae_le hp.ae_le_one }
  have hfQ : 𝓕.IsCompleteFor Q := Internal.BrownianCalculus.isCompleteFor_of_absolutelyContinuous hf hPQ hQP
  have htrim : Q.trim (𝓕.le 0) = P.trim (𝓕.le 0) := by
    refine @Measure.ext _ (𝓕 0) _ _ fun A hA ↦ ?_
    rw [trim_measurableSet_eq _ hA, trim_measurableSet_eq _ hA, hQ0 hA]
  have hLm : Measurable[𝓕 0] fun ω ↦ SiteKernel.law d (ν ω) B :=
    (Measure.measurable_coe hB).comp ((SiteKernel.law d).measurable.comp h0)
  have hE : MeasurableSet (ξ ⁻¹' B ∩ D) := (hc.source.measurable hB).inter (𝓕.le 0 D hD)
  have key : Q (ξ ⁻¹' B ∩ D) = P (ξ ⁻¹' B ∩ D) := by
    rw [measure_inter_eq hfQ hcQ hpQ h0 hD hB, measure_inter_eq hf hc hp h0 hD hB, ← setLIntegral_trim (𝓕.le 0) hLm hD, htrim,
      setLIntegral_trim (𝓕.le 0) hLm hD]
  rw [hQa hE] at key
  rw [measureReal_def, ← key, ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae hnn)]

/-- The initial variables have the same integrals on `ξ ⁻¹' B ∩ D` and with respect to the density
`SiteKernel.law d (ν ω) B` on `D`. -/
private lemma integral_initial_eq {ξ ν : Ω → Measure 𝐉} (hf : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ν)
    (hp : IsMarkedPointProcess ξ P) (h0 : Measurable[𝓕 0] ν) {D : Set Ω} (hD : MeasurableSet[𝓕 0] D) {B : Set (Measure 𝐉)}
    (hB : MeasurableSet B) {g : Ω → ℂ} (hg : StronglyMeasurable[𝓕 0] g) :
    ∫ ω in ξ ⁻¹' B ∩ D, g ω ∂P = ∫ ω, g ω ∂(P.restrict D).withDensity fun ω ↦ SiteKernel.law d (ν ω) B := by
  rw [integral_trim (𝓕.le 0) hg, integral_trim (𝓕.le 0) hg]
  congr 1
  refine @Measure.ext _ (𝓕 0) _ _ fun A hA ↦ ?_
  have hAm := 𝓕.le 0 A hA
  rw [trim_measurableSet_eq _ hA, trim_measurableSet_eq _ hA, Measure.restrict_apply hAm, withDensity_apply _ hAm,
    Measure.restrict_restrict hAm, ← measure_inter_eq hf hc hp h0 (hA.inter hD) hB]
  congr 1
  exact Set.inter_left_comm _ _ _

end Tilt

/-! ### The exponential martingale -/

section Exponential

variable {κ : Type*} [Fintype κ]

/-- On the events of the jump measure and the initial events, the characteristic function of a
linear combination of the martingale part is the mean of the Gaussian one. -/
private lemma setIntegral_exp_comb {ξ ν : Ω → Measure 𝐉} (hf : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ν)
    (hp : IsMarkedPointProcess ξ P) (h0 : Measurable[𝓕 0] ν) {M : ℝ≥0 → Ω → 𝐄} {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ}
    (hM : ∀ i, IsContinuousLocalMartingale 𝓕 P fun t ω ↦ M t ω i) (hM0 : ∀ i, ∀ᵐ ω ∂P, M 0 ω i = 0)
    (hC : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) fun t ω ↦ C t ω i j)
    (hC0 : ∀ t i j, Measurable[𝓕 0] fun ω ↦ C t ω i j) (f : κ → ℝ≥0 × Fin d) (a : κ → ℝ) {D : Set Ω}
    (hD : MeasurableSet[𝓕 0] D) {B : Set (Measure 𝐉)} (hB : MeasurableSet B) :
    ∫ ω in ξ ⁻¹' B ∩ D, Complex.exp (Complex.I * (∑ k, a k * M (f k).1 ω (f k).2 : ℝ)) ∂P =
      ∫ ω in ξ ⁻¹' B ∩ D,
        Complex.exp (-((∑ k, ∑ l, a k * a l * C (min (f k).1 (f l).1) ω (f k).2 (f l).2 : ℝ) : ℂ) / 2) ∂P := by
  obtain ⟨hL, hV⟩ := isCovariation_comb hf hM hC f a
  set T : ℝ≥0 := Finset.univ.sup fun k ↦ (f k).1 with hTdef
  set q : Ω → ℝ := fun ω ↦ ∑ k, ∑ l, a k * a l * C (min (f k).1 (f l).1) ω (f k).2 (f l).2 with hq
  have hLT (t : ℝ≥0) (ht : T ≤ t) (ω : Ω) := comb_eq M f a ht ω
  have hVT (t : ℝ≥0) (ht : T ≤ t) (ω : Ω) : bracket C f a t ω = q ω := bracket_eq C f a ht ω
  have hqm : Measurable[𝓕 0] q := Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun l _ ↦ (hC0 _ _ _).const_mul _
  have hL0 : ∀ᵐ ω ∂P, comb M f a 0 ω = 0 := by
    filter_upwards [ae_all_iff.2 hM0] with ω h
    simp [comb, h]
  have hZ := (Kallenberg.isContinuousLocalMartingale_complexExponential hf hL hL0 hV).1
  set Z := complexExponential (comb M f a) (bracket C f a) with hZdef
  let c : Ω → ℝ := fun ω ↦ Real.exp (-q ω / 2)
  have hcm : Measurable[𝓕 0] c := Real.measurable_exp.comp (hqm.neg.div_const 2)
  have hZT (t : ℝ≥0) (ht : T ≤ t) (ω : Ω) : Z t ω = Z T ω := by
    simp only [hZdef, complexExponential, hLT t ht, hLT T le_rfl, hVT t ht, hVT T le_rfl]
  have hbound : ∀ᵐ ω ∂P, ∀ t, c ω * ‖Z t ω‖ ≤ 1 := by
    filter_upwards [(Kallenberg.isCovariation_self_monotone hf hL).1 _ hV] with ω h t
    have h1 : bracket C f a t ω ≤ q ω := (h (le_max_left t T)).trans_eq (hVT _ (le_max_right t T) ω)
    have h2 : ‖Z t ω‖ = Real.exp (bracket C f a t ω / 2) := by
      simp [hZdef, complexExponential, Complex.norm_exp]
    rw [h2, ← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by linarith)
  -- one real coordinate of the exponential martingale
  have key (S : ℂ →L[ℝ] ℝ) (hS : ∀ z, |S z| ≤ ‖z‖) : (∀ t, Integrable (fun ω ↦ c ω * S (Z t ω)) P) ∧
      ∫ ω in ξ ⁻¹' B ∩ D, c ω * S (Z T ω) ∂P = ∫ ω in ξ ⁻¹' B ∩ D, c ω * S (Z 0 ω) ∂P := by
    have hN := Internal.BrownianCalculus.isContinuousLocalMartingale_comp_continuousLinearMap hZ S
    have hW1 := ((Kallenberg.isCovariation_const (P := P) (𝓕 := 𝓕) hcm).2.2 _ hN).isLocalMartingale
    simp only [sub_zero] at hW1
    have hb : ∀ᵐ ω ∂P, ∀ t, |c ω * S (Z t ω)| ≤ 1 := by
      filter_upwards [hbound] with ω h t
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (hS _) (Real.exp_pos _).le).trans (h t)
    have hW := Kallenberg.martingale_of_isLocalMartingale_of_bounded hW1 hb
    refine ⟨hW.integrable, ?_⟩
    have hW0 : Measurable[𝓕 0] fun ω ↦ c ω * S (Z 0 ω) := (hW.stronglyAdapted 0).measurable
    have hgm : StronglyMeasurable[𝓕 0] fun ω ↦ 1 - c ω * S (Z 0 ω) / 4 :=
      (measurable_const.sub (hW0.div_const 4)).stronglyMeasurable
    have hgi : Integrable (fun ω ↦ 1 - c ω * S (Z 0 ω) / 4) P := (integrable_const _).sub ((hW.integrable 0).div_const 4)
    have hU : Martingale (fun t ω ↦ (1 / 4 : ℝ) * (c ω * S (Z t ω)) + (1 - c ω * S (Z 0 ω) / 4)) 𝓕 P :=
      (hW.smul (1 / 4 : ℝ)).add (martingale_const_fun 𝓕 P (by rw [bot_eq_zero]; exact hgm) hgi)
    have h := setIntegral_tilt hf hc hp h0 hU ?_ ?_ ?_ ?_ (T := T) (fun ω t ht ↦ by rw [hZT t ht]) hD hB
    · rw [integral_add ((hW.integrable T).const_mul _).integrableOn hgi.integrableOn, integral_const_mul,
        integral_sub (integrable_const _) ((hW.integrable 0).div_const 4).integrableOn, integral_div] at h
      simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at h
      linarith
    · filter_upwards [hb] with ω h t
      have h1 := abs_le.1 (h t)
      have h2 := abs_le.1 (h 0)
      linarith [h1.1, h2.2]
    · filter_upwards [hb] with ω h t
      have h1 := abs_le.1 (h t)
      have h2 := abs_le.1 (h 0)
      linarith [h1.2, h2.1]
    · filter_upwards [hN.continuous] with ω h
      exact (continuous_const.mul (continuous_const.mul h)).add continuous_const
    · exact ae_of_all _ fun ω ↦ by ring
  obtain ⟨hre, hre'⟩ := key Complex.reCLM Complex.abs_re_le_norm
  obtain ⟨him, him'⟩ := key Complex.imCLM Complex.abs_im_le_norm
  have hFi (t : ℝ≥0) : Integrable (fun ω ↦ (c ω : ℂ) * Z t ω) P := by
    refine Integrable.re_im_iff.1 ⟨?_, ?_⟩
    · simpa using hre t
    · simpa using him t
  have hF : ∫ ω in ξ ⁻¹' B ∩ D, (c ω : ℂ) * Z T ω ∂P = ∫ ω in ξ ⁻¹' B ∩ D, (c ω : ℂ) * Z 0 ω ∂P := by
    have h1 (t : ℝ≥0) := Complex.reCLM.integral_comp_comm ((hFi t).integrableOn (s := ξ ⁻¹' B ∩ D))
    have h2 (t : ℝ≥0) := Complex.imCLM.integral_comp_comm ((hFi t).integrableOn (s := ξ ⁻¹' B ∩ D))
    simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h1 h2 hre' him'
    exact Complex.ext (by rw [← h1, ← h1, hre']) (by rw [← h2, ← h2, him'])
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)) (hF.trans (integral_congr_ae (ae_restrict_of_ae ?_)))
  · simp only [hZdef, complexExponential, hLT T le_rfl, hVT T le_rfl, c, Complex.ofReal_exp]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  · filter_upwards [hL0, hV.zero] with ω h1 h2
    simp only [hZdef, complexExponential, h1, h2, c, Complex.ofReal_exp]
    simp [hq]

end Exponential

/-! ### The Gaussian law -/

section Gaussian

/-- The characteristic function of finitely many coordinates of the Gaussian paths. -/
private lemma integral_exp_law {κ : Type*} [Fintype κ] {c : ℝ≥0 → Fin d → Fin d → ℝ} (hz : c 0 = 0) (hc : Continuous c)
    (hp : ∀ s t, s ≤ t → (Matrix.of (c t) - Matrix.of (c s)).PosSemidef) (f : κ → ℝ≥0 × Fin d) (a : κ → ℝ) :
    ∫ w, Complex.exp (Complex.I * (∑ k, a k * w (f k).1 (f k).2 : ℝ)) ∂GaussianPaths.law d c =
      Complex.exp (-((∑ k, ∑ l, a k * a l * c (min (f k).1 (f l).1) (f k).2 (f l).2 : ℝ) : ℂ) / 2) := by
  have h := ((GaussianPaths.isCentered_law ⟨hz, trivial, fun s _ t _ ↦ hp s t⟩ hc).comp f).charFun_eq (WithLp.toLp 2 a)
  have hm : Measurable fun w : C(ℝ≥0, 𝐄) ↦ (WithLp.toLp 2 fun k ↦ w (f k).1 (f k).2 : EuclideanSpace ℝ κ) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun k ↦ GaussianPaths.measurable_coord (f k))
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)] at h
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun w ↦ ?_)) h
  simp [PiLp.inner_apply, mul_comm]

/-- The coordinates of a path. -/
private def coords (x : ℝ≥0 → 𝐄) (p : ℝ≥0 × Fin d) : ℝ := x p.1 p.2

private lemma measurable_coords : Measurable (coords (d := d)) := measurable_pi_iff.2 fun p ↦
  (measurable_pi_apply p.2).comp ((WithLp.measurable_ofLp 2 _).comp (measurable_pi_apply p.1))

/-- A finite measure on the paths is determined by the integrals of the exponentials of the linear
combinations of finitely many coordinates. -/
private lemma ext_of_integral_exp {μ ρ : Measure (ℝ≥0 → 𝐄)} [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (h : ∀ (I : Finset (ℝ≥0 × Fin d)) (a : I → ℝ), ∫ x, Complex.exp (Complex.I * (∑ k, a k * x k.1.1 k.1.2 : ℝ)) ∂μ =
      ∫ x, Complex.exp (Complex.I * (∑ k, a k * x k.1.1 k.1.2 : ℝ)) ∂ρ) : μ = ρ := by
  have hu : Measurable fun (x : ℝ≥0 × Fin d → ℝ) (s : ℝ≥0) ↦ (WithLp.toLp 2 fun i ↦ x (s, i) : 𝐄) :=
    measurable_pi_iff.2 fun s ↦ (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i ↦ measurable_pi_apply (s, i))
  have hchar (π : Measure (ℝ≥0 → 𝐄)) (I : Finset (ℝ≥0 × Fin d)) (a : EuclideanSpace ℝ I) :
      charFun (((π.map coords).map I.restrict).map (MeasurableEquiv.toLp 2 (I → ℝ))) a =
        ∫ x, Complex.exp (Complex.I * (∑ k, a k * x k.1.1 k.1.2 : ℝ)) ∂π := by
    have hr : Measurable (I.restrict (π := fun _ : ℝ≥0 × Fin d ↦ ℝ)) := Finset.measurable_restrict I
    rw [Measure.map_map hr measurable_coords, Measure.map_map (by fun_prop) (hr.comp measurable_coords), charFun_apply,
      integral_map ((MeasurableEquiv.measurable _).comp (hr.comp measurable_coords)).aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [PiLp.inner_apply, mul_comm, coords]
  have h1 : μ.map coords = ρ.map coords := by
    refine IsProjectiveLimit.unique (P := fun I ↦ (ρ.map coords).map I.restrict) (fun I ↦ ?_) fun I ↦ rfl
    apply (MeasurableEquiv.toLp 2 (I → ℝ)).map_measurableEquiv_injective
    apply Measure.ext_of_charFun
    funext a
    exact (hchar μ I a).trans ((h I a).trans (hchar ρ I a).symm)
  have h2 := congrArg (Measure.map fun (x : ℝ≥0 × Fin d → ℝ) (s : ℝ≥0) ↦ (WithLp.toLp 2 fun i ↦ x (s, i) : 𝐄)) h1
  rw [Measure.map_map hu measurable_coords, Measure.map_map hu measurable_coords] at h2
  have e : (fun (x : ℝ≥0 × Fin d → ℝ) (s : ℝ≥0) ↦ (WithLp.toLp 2 fun i ↦ x (s, i) : 𝐄)) ∘ coords = id := rfl
  rwa [e, Measure.map_id, Measure.map_id] at h2

end Gaussian

/-! ### The joint law -/

private lemma measurable_exp_coords (I : Finset (ℝ≥0 × Fin d)) (a : I → ℝ) :
    Measurable fun x : ℝ≥0 → 𝐄 ↦ Complex.exp (Complex.I * (∑ k, a k * x k.1.1 k.1.2 : ℝ)) := by
  have h : Measurable fun x : ℝ≥0 → 𝐄 ↦ ∑ k, a k * x k.1.1 k.1.2 := Finset.measurable_sum _ fun k _ ↦
    ((measurable_pi_apply k.1).comp measurable_coords).const_mul (a k)
  exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h).const_mul Complex.I)

private lemma norm_exp_I_mul (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I x

/-- If the local characteristics `(ν, C, A)` of a semi-martingale are known at time `0`, then on
every initial event the continuous martingale part and the jump measure have as joint law the
mixture of the products of the Gaussian law with the matrix clock `C` and of the law of the extended
Poisson process with the intensity `ν`. -/
theorem joint {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ} {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hf : 𝓕.IsCompleteFor P)
    (hi : Measurable[𝓕 0] (characteristicTriple ν C A)) {ξ : Ω → Measure 𝐉}
    (he : ξ =ᵐ[P] jumpMeasure X) (hc : IsCompensatorMeasure 𝓕 P ξ ν) {M : ℝ≥0 → Ω → 𝐄}
    (hm : ∀ i, IsContinuousMartingalePart 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ M t ω i))
    (hv : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) (fun t ω ↦ C t ω i j)) (D : Set Ω)
    (hd : MeasurableSet[𝓕 0] D) :
    (P.restrict D).map (fun ω ↦ ((fun t ↦ M t ω), ξ ω)) =
      (P.restrict D).bind (fun ω ↦ ((Kallenberg.Internal.Semimartingales.GaussianPaths.law d (fun t ↦ C t ω)).map (fun w t ↦ w t)).prod
        (Kallenberg.Internal.Semimartingales.SiteKernel.law d (ν ω))) := by
  have hM (i : Fin d) := (hm i).isContinuousLocalMartingale
  have hν0 : Measurable[𝓕 0] ν := measurable_fst.comp hi
  have hCp0 : Measurable[𝓕 0] fun ω t ↦ C t ω := (measurable_fst.comp measurable_snd).comp hi
  have hev (t : ℝ≥0) (i j : Fin d) : Measurable fun c : ℝ≥0 → Fin d → Fin d → ℝ ↦ c t i j := by fun_prop
  have hC0 (t : ℝ≥0) (i j : Fin d) : Measurable[𝓕 0] fun ω ↦ C t ω i j := (hev t i j).comp hCp0
  have hν : Measurable ν := hν0.mono (𝓕.le 0) le_rfl
  have hCp : Measurable fun ω t ↦ C t ω := hCp0.mono (𝓕.le 0) le_rfl
  have hξ : Measurable ξ := hc.source.measurable
  have hMp : Measurable fun ω t ↦ M t ω := measurable_pi_iff.2 fun t ↦ by
    have h : Measurable fun ω ↦ WithLp.ofLp (M t ω) :=
      measurable_pi_iff.2 fun i ↦ (((hM i).stronglyAdapted t).mono (𝓕.le t)).measurable
    exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp h
  have hp : IsMarkedPointProcess ξ P := JumpWindows.point (fun i ↦ (hm i).isSemimartingale) hξ he
  -- the clock
  have hclock : ∀ᵐ ω ∂P, C 0 ω = 0 ∧ (Continuous fun t ↦ C t ω) ∧
      ∀ s t, s ≤ t → (Matrix.of (C t ω) - Matrix.of (C s ω)).PosSemidef := by
    filter_upwards [MatrixRoot.ae_posSemidef_sub hf hM hv, ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ (hv i j).continuous,
      ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ (hv i j).zero] with ω h1 h2 h3
    exact ⟨funext fun i ↦ funext fun j ↦ h3 i j, continuous_pi fun i ↦ continuous_pi fun j ↦ h2 i j, h1⟩
  -- the two kernels
  have hw : Measurable fun (w : C(ℝ≥0, 𝐄)) (t : ℝ≥0) ↦ w t := measurable_pi_iff.2 fun t ↦ ContinuousMap.measurable_eval t
  let G : Kernel Ω (ℝ≥0 → 𝐄) := ((GaussianPaths.law d).comap _ hCp).map fun w t ↦ w t
  let S : Kernel Ω (Measure 𝐉) := (SiteKernel.law d).comap _ hν
  have hGe (ω : Ω) : G ω = (GaussianPaths.law d fun t ↦ C t ω).map fun w t ↦ w t := by
    rw [Kernel.map_apply _ hw, Kernel.comap_apply]
  have hG : IsMarkovKernel G := Kernel.IsMarkovKernel.map _ hw
  have hGS : (fun ω ↦ ((GaussianPaths.law d (fun t ↦ C t ω)).map (fun w t ↦ w t)).prod (SiteKernel.law d (ν ω))) = ⇑(G ×ₖ S) := by
    funext ω
    rw [Kernel.prod_apply, hGe]
    rfl
  rw [hGS]
  refine Measure.ext_prod fun {s B} hs hB ↦ ?_
  have hS : Measurable fun ω ↦ SiteKernel.law d (ν ω) B := (Measure.measurable_coe hB).comp ((SiteKernel.law d).measurable.comp hν)
  set ρ := (P.restrict D).withDensity fun ω ↦ SiteKernel.law d (ν ω) B with hρ
  have hρf : IsFiniteMeasure ρ := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (measure_ne_top (P.restrict D) Set.univ) ?_)
    exact (lintegral_mono fun ω ↦ prob_le_one).trans_eq lintegral_one
  have hρP : ρ ≪ P := (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  -- the law of the path on the event `ξ ∈ B`
  have key : (P.restrict (ξ ⁻¹' B ∩ D)).map (fun ω t ↦ M t ω) = ρ.bind G := by
    refine ext_of_integral_exp fun I a ↦ ?_
    have hint : Integrable (fun x : ℝ≥0 → 𝐄 ↦ Complex.exp (Complex.I * (∑ k, a k * x k.1.1 k.1.2 : ℝ))) (ρ.bind G) :=
      Integrable.of_bound (measurable_exp_coords I a).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ (norm_exp_I_mul _).le)
    have hbind := Kernel.integral_comp (η := G) (κ := Kernel.const Unit ρ) (a := ())
      (f := fun x : ℝ≥0 → 𝐄 ↦ Complex.exp (Complex.I * (∑ k, a k * x k.1.1 k.1.2 : ℝ)))
      (by rw [Kernel.comp_apply, Kernel.const_apply]; exact hint)
    rw [Kernel.comp_apply, Kernel.const_apply] at hbind
    have hgm : StronglyMeasurable[𝓕 0] fun ω ↦
        Complex.exp (-((∑ k : I, ∑ l : I, a k * a l * C (min k.1.1 l.1.1) ω k.1.2 l.1.2 : ℝ) : ℂ) / 2) := by
      have h1 : Measurable[𝓕 0] fun ω ↦ ∑ k : I, ∑ l : I, a k * a l * C (min k.1.1 l.1.1) ω k.1.2 l.1.2 :=
        Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun l _ ↦ (hC0 _ _ _).const_mul _
      have h2 : Measurable fun x : ℝ ↦ Complex.exp (-(x : ℂ) / 2) := by fun_prop
      exact (h2.comp h1).stronglyMeasurable
    rw [integral_map hMp.aemeasurable (measurable_exp_coords I a).aestronglyMeasurable, hbind,
      setIntegral_exp_comb hf hc hp hν0 hM (fun i ↦ (hm i).zero) hv hC0 (fun k : I ↦ k.1) a hd hB,
      integral_initial_eq hf hc hp hν0 hd hB hgm]
    refine integral_congr_ae (hρP.ae_le ?_)
    filter_upwards [hclock] with ω hω
    rw [hGe, integral_map hw.aemeasurable (measurable_exp_coords I a).aestronglyMeasurable]
    exact (integral_exp_law hω.1 hω.2.1 hω.2.2 (fun k : I ↦ k.1) a).symm
  have h1 := congrArg (fun μ : Measure (ℝ≥0 → 𝐄) ↦ μ s) key
  simp only [Measure.map_apply hMp hs, Measure.restrict_apply (hMp hs)] at h1
  rw [Measure.map_apply (hMp.prodMk hξ) (hs.prod hB), Measure.restrict_apply ((hMp.prodMk hξ) (hs.prod hB)),
    Measure.bind_apply (hs.prod hB) (Kernel.aemeasurable _)]
  have e : (fun ω ↦ ((fun t ↦ M t ω), ξ ω)) ⁻¹' s ×ˢ B ∩ D = (fun ω t ↦ M t ω) ⁻¹' s ∩ (ξ ⁻¹' B ∩ D) := by
    ext ω
    simp [and_assoc]
  rw [e, h1, Measure.bind_apply hs (Kernel.aemeasurable _), hρ,
    lintegral_withDensity_eq_lintegral_mul _ hS (G.measurable_coe hs)]
  refine lintegral_congr fun ω ↦ ?_
  rw [Kernel.prod_apply, Measure.prod_prod, mul_comm]
  rfl

end Kallenberg.Internal.Semimartingales.IncrementLaw
