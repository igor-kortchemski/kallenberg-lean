/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PotentialTheory.PotentialLaplacian
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Kallenberg.Internal.Markov.MarkovProperty
public import Kallenberg.Feller.Compactification
public import Kallenberg.Feller.Dynkin
public import Kallenberg.Feller.Levy
public import Kallenberg.Internal.Feller.CompactifiedSemigroupChecks
public import Kallenberg.Internal.Feller.SmoothFunctionSpaceChecks
public import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.BrownianExitTimes

/-! # Auxiliary results: The zero-one law at time 0, and Dynkin's formula for Brownian motion

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.ExitTimes`.

Dynkin's formula is proved first for smooth functions with compact support, from the theory of
Feller processes, then for functions of class `C²` with compact support, by mollification, and last
for functions of class `C²` near a compact set which the path does not leave. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.PotentialTheory

/-! ### The zero-one law at time `0` -/

section ZeroOne

/-- Step for the zero-one law before Lemma 34.4 of [kallenberg2021], for a translation invariant
family with independent increments: an event of the right-continuous filtration at the time `0` has
probability `0` or `1` under each law `P_a`. -/
theorem measure_eq_zero_or_one_of_isTranslationFamily {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Q : Kernel E (ContinuousPath E)} (hQ : Kallenberg.Internal.LocalTime.IsTranslationFamily Q) (a : E)
    {A : Set (ContinuousPath E)} (hA : MeasurableSet[Filtration.pathRightCont Continuous 0] A) : Q a A = 0 ∨ Q a A = 1 := by
  have hMK := hQ.isMarkovKernel
  have hA' : MeasurableSet A := (Filtration.pathRightCont Continuous).le 0 _ hA
  have h := hQ.setLIntegral_shift_const a 0 hA (measurable_one.indicator hA')
  have hshift : ∀ ω : ContinuousPath E, ω.shift 0 = ω := fun ω ↦ Subtype.ext (funext fun t ↦ congrArg ω.1 (add_zero t))
  simp only [hshift, lintegral_indicator_one hA'] at h
  have h1 : (Q a).restrict A A = Q a A := by rw [Measure.restrict_apply hA', Set.inter_self]
  have h2 : ∫⁻ ω in A, Q (ω.1 0) A ∂Q a = Q a A * Q a A := by
    rw [← setLIntegral_const]
    exact lintegral_congr_ae (ae_restrict_of_ae ((hQ.ae_eval_zero a).mono fun ω hω ↦ by simp only [hω]))
  rw [h1, h2] at h
  rcases eq_or_ne (Q a A) 0 with h0 | h0
  · exact .inl h0
  · exact .inr ((ENNReal.mul_eq_left h0 (measure_ne_top _ _)).1 h.symm)

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}

/-- [kallenberg2021], before Lemma 34.4, the zero-one law of Blumenthal for Brownian motion: an
event of the right-continuous filtration at the time `0` has probability `0` or `1` under each law
`P_a`. -/
theorem measure_eq_zero_or_one_of_measurableSet_pathRightCont_zero (hQ : IsBrownianFamily Q) (a : EuclideanSpace ℝ (Fin d))
    {A : Set (ContinuousPath (EuclideanSpace ℝ (Fin d)))} (hA : MeasurableSet[Filtration.pathRightCont Continuous 0] A) :
    Q a A = 0 ∨ Q a A = 1 :=
  measure_eq_zero_or_one_of_isTranslationFamily (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ) a hA

/-- [kallenberg2021], before Lemma 34.4: for every point `a`, the probability `P_a {ζ_D = 0}` is `0`
or `1`. So a boundary point which is not regular satisfies `P_a {ζ_D = 0} = 0`. -/
theorem measure_domainExitTime_eq_zero_eq_zero_or_one {D : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (a : EuclideanSpace ℝ (Fin d)) :
    Q a {ω | domainExitTime D ω = 0} = 0 ∨ Q a {ω | domainExitTime D ω = 0} = 1 := by
  refine measure_eq_zero_or_one_of_measurableSet_pathRightCont_zero hQ a ?_
  have h : {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | domainExitTime D ω = 0} = {ω | domainExitTime D ω ≤ ((0 : ℝ≥0) : WithTop ℝ≥0)} :=
    Set.ext fun ω ↦ (nonpos_iff_eq_zero (a := domainExitTime D ω)).symm
  rw [h]
  exact isStoppingTime_domainExitTime hD 0

end ZeroOne

/-! ### Brownian motion as a Feller process -/

section Feller

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}

/-- Under the law `P_0`, the coordinate process is a Lévy process. -/
private lemma isLevyProcess_coordinates (hQ : IsBrownianFamily Q) :
    IsLevyProcess (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t - 0) (Q 0) := by
  have hB := hQ 0
  have hP : IsProbabilityMeasure (Q 0) := hB.iIndepFun.isProbabilityMeasure
  have hm (t : ℝ≥0) : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.1 t - 0 :=
    (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval t).sub_const 0
  refine ⟨?_, fun s t h ↦ ?_, Kallenberg.Internal.Brownian.hasIndepIncrements_of_isBrownianVec hB, fun t ε hε ↦ ?_⟩
  · filter_upwards [ae_all_iff.2 fun i ↦ (hB.isBrownianReal i).eval_zero_ae_eq_zero] with ω hω
    ext i
    exact hω i
  · have h1 := Kallenberg.Internal.Brownian.hasLaw_sub_of_isBrownianVec hB (le_self_add (a := s) (b := h))
    have h2 := Kallenberg.Internal.Brownian.hasLaw_sub_of_isBrownianVec hB (le_self_add (a := t) (b := h))
    rw [add_tsub_cancel_left] at h1 h2
    exact h1.identDistrib h2
  · refine tendsto_iff_seq_tendsto.2 fun u hu ↦ ?_
    exact tendstoInMeasure_of_tendsto_ae (fun n ↦ (hm (u n)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ((ω.2.sub continuous_const).tendsto t).comp hu) ε hε

/-- The semigroup of Brownian motion is a Feller semigroup, with generator `½ Δ` on the smooth
functions with compact support. -/
private lemma exists_brownian_semigroup (hQ : IsBrownianFamily Q) :
    ∃ U : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ), IsFellerSemigroup U ∧
      (∀ t f x, U t f x = ∫ ω, f (ω.1 t) ∂Q x) ∧
      ∀ f ∈ ZeroAtInftyContinuousMap.smoothSubmodule (EuclideanSpace ℝ (Fin d)),
        ∃ h : f ∈ (semigroupGenerator U).domain, ∀ x,
          semigroupGenerator U ⟨f, h⟩ x = 1 / 2 * Laplacian.laplacian (f : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hB := hQ 0
  have hL := isLevyProcess_coordinates hQ
  obtain ⟨U, hU, hUF, -⟩ := Kallenberg.IsLevyProcess.exists_isFellerSemigroup hL
  refine ⟨U, hUF, fun t f x ↦ ?_, (generator_brownian hB hU).2.2.2⟩
  have hfm : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ f (ω.1 t) :=
    f.continuous.measurable.comp (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval t)
  rw [hU, hT.eq_map_zero x, integral_map (Kallenberg.Internal.LocalTime.measurable_translatePath x).aemeasurable hfm.aestronglyMeasurable]
  simp only [sub_zero]
  rfl

/-- Under each Brownian law, the path, seen in the space with one more point, is a Feller process
for the right-continuous filtration, which is not completed. -/
private lemma isFellerProcess_brownian [MeasurableSpace (OnePoint (EuclideanSpace ℝ (Fin d)))]
    [BorelSpace (OnePoint (EuclideanSpace ℝ (Fin d)))] (hQ : IsBrownianFamily Q)
    {U : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ)} (hUF : IsFellerSemigroup U)
    (hU : ∀ t f x, U t f x = ∫ ω, f (ω.1 t) ∂Q x) (x : EuclideanSpace ℝ (Fin d)) :
    IsFellerProcess U (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ (ω.1 t : OnePoint (EuclideanSpace ℝ (Fin d))))
      (Filtration.pathRightCont Continuous) (Q x) := by
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hMK := hT.isMarkovKernel
  have hc : Measurable ((↑) : EuclideanSpace ℝ (Fin d) → OnePoint (EuclideanSpace ℝ (Fin d))) := OnePoint.continuous_coe.measurable
  have hm (t : ℝ≥0) : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ (ω.1 t : OnePoint (EuclideanSpace ℝ (Fin d))) :=
    hc.comp (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval t)
  have had (t : ℝ≥0) : Measurable[Filtration.pathRightCont Continuous t]
      fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ (ω.1 t : OnePoint (EuclideanSpace ℝ (Fin d))) :=
    hc.comp (Kallenberg.Internal.LocalTime.adapted_pathRightCont t)
  obtain ⟨μ, hμ, -⟩ := existsUnique_hasFellerKernels hUF
  have hμM (t : ℝ≥0) : IsMarkovKernel (μ t) := hμ.isTransitionSemigroup.isMarkovKernel t
  have hlaw (t : ℝ≥0) (y : EuclideanSpace ℝ (Fin d)) :
      (Q y).map (fun ω ↦ (ω.1 t : OnePoint (EuclideanSpace ℝ (Fin d)))) = μ t y := by
    have hp : IsProbabilityMeasure ((Q y).map fun ω ↦ (ω.1 t : OnePoint (EuclideanSpace ℝ (Fin d)))) :=
      (Measure.isProbabilityMeasure_map_iff (hm t).aemeasurable).2 (hMK.isProbabilityMeasure y)
    refine Kallenberg.Internal.Feller.ext_of_forall_integral_toOnePoint fun f ↦ ?_
    rw [integral_map (hm t).aemeasurable f.toOnePoint.continuous.measurable.aestronglyMeasurable, ← hμ.apply_eq, hU]
    simp only [ZeroAtInftyContinuousMap.toOnePoint_coe]
  refine ⟨hUF, μ, hμ, had, fun s t _ ↦ hμM (t - s), fun s t hst ↦ ?_⟩
  refine (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict ((Filtration.pathRightCont Continuous).le s) (had s) (hm t) (μ (t - s))).2
    fun A hA ↦ Measure.ext fun B hB ↦ ?_
  have h := hT.setLIntegral_shift_const x s hA (measurable_one.indicator (hm (t - s) hB))
  simp only [lintegral_indicator_one (hm (t - s) hB)] at h
  have h1 : (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ((fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      (ω.1 (t - s) : OnePoint (EuclideanSpace ℝ (Fin d)))) ⁻¹' B).indicator (1 : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) (ω.shift s)) =
      ((fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ (ω.1 t : OnePoint (EuclideanSpace ℝ (Fin d)))) ⁻¹' B).indicator 1 := by
    funext ω
    have h2 : (ω.shift s).1 (t - s) = ω.1 t := congrArg ω.1 (tsub_add_cancel_of_le hst)
    change B.indicator (1 : OnePoint (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) ((ω.shift s).1 (t - s) : EuclideanSpace ℝ (Fin d)) =
      B.indicator 1 (ω.1 t : OnePoint (EuclideanSpace ℝ (Fin d)))
    rw [h2]
  rw [h1, lintegral_indicator_one (hm t hB)] at h
  rw [Measure.map_apply (hm t) hB, Measure.bind_apply hB (μ (t - s)).aemeasurable, lintegral_map ((μ (t - s)).measurable_coe hB) (hm s), h]
  refine lintegral_congr fun ω ↦ ?_
  rw [← hlaw, Measure.map_apply (hm (t - s)) hB]

/-- Step for Dynkin's formula, for Brownian motion and a smooth function with compact support: if
the optional time `σ` for the right-continuous filtration, not completed, is almost surely bounded
by a constant, then `E_x f(X_σ) = f(x) + ½ E_x ∫_0^σ Δf(X_s) ds`. -/
theorem integral_eval_stoppingTime_eq_of_contDiff_top (hQ : IsBrownianFamily Q) (x : EuclideanSpace ℝ (Fin d))
    {σ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0} (hσ : IsStoppingTime (Filtration.pathRightCont Continuous) σ)
    (hbdd : IsAEBoundedTime (Q x) σ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hfc : HasCompactSupport f) :
    ∫ ω, f (ω.1 ((σ ω).untopD 0)) ∂Q x =
      f x + 1 / 2 * ∫ ω, ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < σ ω}, Laplacian.laplacian f (ω.1 s) ∂lebesgueNNReal ∂Q x := by
  let instMeas : MeasurableSpace (OnePoint (EuclideanSpace ℝ (Fin d))) := borel _
  have instBorel : BorelSpace (OnePoint (EuclideanSpace ℝ (Fin d))) := ⟨rfl⟩
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hP : IsProbabilityMeasure (Q x) := hT.isMarkovKernel.isProbabilityMeasure x
  obtain ⟨U, hUF, hU, hgen⟩ := exists_brownian_semigroup hQ
  let g : C₀(EuclideanSpace ℝ (Fin d), ℝ) := ⟨⟨f, hf.continuous⟩, hfc.is_zero_at_infty⟩
  obtain ⟨hg, hgA⟩ := hgen g (Kallenberg.Internal.Feller.smoothSubmodule_dense_and_hasCompactSupport_mem.2 g hf hfc)
  have hrc (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) : IsRightContinuous fun t ↦ (ω.1 t : OnePoint (EuclideanSpace ℝ (Fin d))) :=
    fun t ↦ (OnePoint.continuous_coe.comp ω.2).continuousWithinAt
  have h := integral_stoppedValue_eq_add_integral_generator (isFellerProcess_brownian hQ hUF hU x) hrc hσ hbdd ⟨g, hg⟩
  simp only [ZeroAtInftyContinuousMap.toOnePoint_coe, hgA] at h
  have h1 : ∫ ω, stoppedValueWithTop (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ g (ω.1 t)) (fun _ ↦ 0) σ ω ∂Q x =
      ∫ ω, f (ω.1 ((σ ω).untopD 0)) ∂Q x := by
    obtain ⟨u, hu⟩ := hbdd
    refine integral_congr_ae (hu.mono fun ω hω ↦ ?_)
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hω)
    simp only [stoppedValueWithTop, ← hr]
    rfl
  have h2 : ∫ ω, g (ω.1 0) ∂Q x = f x := by
    rw [integral_congr_ae ((hT.ae_eval_zero x).mono fun ω hω ↦ congrArg g hω), integral_const, probReal_univ, one_smul]
    rfl
  rw [h1, h2] at h
  rw [h]
  simp only [integral_const_mul]
  rfl

end Feller

/-! ### Pointwise limits with a common bound -/

section Limits

variable {d : ℕ}

/-- For an optional time `σ` and a measurable function `g`, the integral `∫_0^σ g(X_s) ds` is
strongly measurable. -/
theorem stronglyMeasurable_setIntegral_eval {σ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0}
    (hσ : IsStoppingTime (Filtration.pathRightCont Continuous) σ) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) :
    StronglyMeasurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < σ ω}, g (ω.1 s) ∂lebesgueNNReal := by
  have hsf : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hA : MeasurableSet {p : ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d)) | (p.1 : WithTop ℝ≥0) < σ p.2} :=
    measurableSet_lt (WithTop.measurable_coe.comp measurable_fst) (hσ.measurable'.comp measurable_snd)
  have hu : Measurable fun p : ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ g (p.2.1 p.1) :=
    hg.comp (measurable_uncurry_of_continuous_of_measurable
      (u := fun (t : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) (fun ω ↦ ω.2)
      Kallenberg.Internal.LocalTime.measurable_continuousPath_eval)
  have h1 := (hu.indicator hA).stronglyMeasurable.integral_prod_left' (μ := lebesgueNNReal)
  convert h1 using 1
  funext ω
  rw [← integral_indicator (Kallenberg.Internal.Feller.measurableSet_coe_lt (σ ω))]
  rfl

/-- The class of the pairs `(f, g)` with `E f(X_σ) = f(x) + ½ E ∫_0^σ g(X_s) ds` is closed under
limits of sequences with a common bound. -/
private lemma integral_eval_eq_of_tendsto {P : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    {x : EuclideanSpace ℝ (Fin d)} {σ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0}
    (hσ : IsStoppingTime (Filtration.pathRightCont Continuous) σ) (hbdd : IsAEBoundedTime P σ)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {F G : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hF : ∀ n, Continuous (F n)) (hG : ∀ n, Continuous (G n))
    {C C' : ℝ} (hFC : ∀ n y, |F n y| ≤ C) (hGC : ∀ n y, |G n y| ≤ C')
    (hFf : ∀ y, Tendsto (fun n ↦ F n y) atTop (𝓝 (f y))) (hGg : ∀ y, Tendsto (fun n ↦ G n y) atTop (𝓝 (g y)))
    (h : ∀ n, ∫ ω, F n (ω.1 ((σ ω).untopD 0)) ∂P =
      F n x + 1 / 2 * ∫ ω, ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < σ ω}, G n (ω.1 s) ∂lebesgueNNReal ∂P) :
    ∫ ω, f (ω.1 ((σ ω).untopD 0)) ∂P =
      f x + 1 / 2 * ∫ ω, ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < σ ω}, g (ω.1 s) ∂lebesgueNNReal ∂P := by
  obtain ⟨u, hu⟩ := hbdd
  have hsub : ∀ ω, σ ω ≤ u → {s : ℝ≥0 | (s : WithTop ℝ≥0) < σ ω} ⊆ Set.Iic u := by
    intro ω hω s hs
    have hsu : (s : WithTop ℝ≥0) ≤ u := (show (s : WithTop ℝ≥0) < σ ω from hs).le.trans hω
    exact Set.mem_Iic.2 (WithTop.coe_le_coe.1 hsu)
  have hfin : ∀ ω, σ ω ≤ u → lebesgueNNReal {s : ℝ≥0 | (s : WithTop ℝ≥0) < σ ω} < ∞ := fun ω hω ↦
    (measure_mono (hsub ω hω)).trans_lt (Kallenberg.Internal.Feller.lebesgueNNReal_Iic_lt_top u)
  have hC' : 0 ≤ C' := (abs_nonneg _).trans (hGC 0 x)
  have h1 : Tendsto (fun n ↦ ∫ ω, F n (ω.1 ((σ ω).untopD 0)) ∂P) atTop (𝓝 (∫ ω, f (ω.1 ((σ ω).untopD 0)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C) (fun n ↦ ?_) (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ hFC n _)
      (ae_of_all _ fun ω ↦ hFf _)
    exact ((hF n).measurable.comp (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval_time
      (hσ.measurable'.untopD 0))).aestronglyMeasurable
  have h2 : Tendsto (fun n ↦ ∫ ω, ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < σ ω}, G n (ω.1 s) ∂lebesgueNNReal ∂P) atTop
      (𝓝 (∫ ω, ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < σ ω}, g (ω.1 s) ∂lebesgueNNReal ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C' * lebesgueNNReal.real (Set.Iic u))
      (fun n ↦ (stronglyMeasurable_setIntegral_eval hσ (hG n).measurable).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ hu.mono fun ω hω ↦ ?_) (hu.mono fun ω hω ↦ ?_)
    · refine (norm_setIntegral_le_of_norm_le_const (hfin ω hω) fun s _ ↦ hGC n _).trans ?_
      exact mul_le_mul_of_nonneg_left (measureReal_mono (hsub ω hω) (Kallenberg.Internal.Feller.lebesgueNNReal_Iic_lt_top u).ne) hC'
    · have hfm : IsFiniteMeasure (lebesgueNNReal.restrict {s : ℝ≥0 | (s : WithTop ℝ≥0) < σ ω}) :=
        isFiniteMeasure_restrict.2 (hfin ω hω).ne
      exact tendsto_integral_of_dominated_convergence (fun _ ↦ C') (fun n ↦ ((hG n).comp ω.2).measurable.aestronglyMeasurable)
        (integrable_const _) (fun n ↦ ae_of_all _ fun s ↦ hGC n _) (ae_of_all _ fun s ↦ hGg _)
  refine tendsto_nhds_unique h1 ?_
  simp only [h]
  exact (hFf x).add (h2.const_mul _)

end Limits

/-! ### Mollification -/

section Mollify

open scoped Convolution

variable {d : ℕ}

/-- The Laplace operator as a sum of second partial derivatives. -/
private lemma laplacian_eq_sum_fderiv {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h) (y : EuclideanSpace ℝ (Fin d)) :
    Laplacian.laplacian h y = ∑ i, fderiv ℝ (fun z ↦ fderiv ℝ h z (EuclideanSpace.basisFun (Fin d) ℝ i)) y
      (EuclideanSpace.basisFun (Fin d) ℝ i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis h (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : DifferentiableAt ℝ (fderiv ℝ h) y := ((hh.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) y
  rw [iteratedFDeriv_two_apply, (h1.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.basisFun (Fin d) ℝ i) y)).fderiv]
  simp

/-- The derivative of a smooth function in a fixed direction is smooth, with one order less. -/
private lemma contDiff_fderiv_apply {n m : WithTop ℕ∞} {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ n h) (hmn : m + 1 ≤ n)
    (v : EuclideanSpace ℝ (Fin d)) : ContDiff ℝ m fun z ↦ fderiv ℝ h z v :=
  (hh.fderiv_right hmn).clm_apply contDiff_const

/-- The partial derivatives of a convolution. -/
private lemma fderiv_convolution_apply {φ h : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : LocallyIntegrable φ) (hh : ContDiff ℝ 1 h)
    (hc : HasCompactSupport h) (v : EuclideanSpace ℝ (Fin d)) :
    (fun y ↦ fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) y v) =
      φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun z ↦ fderiv ℝ h z v := by
  funext y
  rw [(hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hφ hh y).fderiv,
    convolution_precompR_apply _ hφ (hc.fderiv ℝ) (hh.continuous_fderiv one_ne_zero)]

/-- A function `f` of class `C²` with compact support is the limit of smooth functions `F n` with
compact support, whose Laplacians tend to that of `f`. The functions `F n` have a common bound, and
so have their Laplacians. -/
private lemma exists_smooth_approximation {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∃ F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ, (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F n)) ∧ (∀ n, HasCompactSupport (F n)) ∧
      (∃ C, ∀ n y, |F n y| ≤ C) ∧ (∃ C, ∀ n y, |Laplacian.laplacian (F n) y| ≤ C) ∧
      (∀ y, Tendsto (fun n ↦ F n y) atTop (𝓝 (f y))) ∧
      ∀ y, Tendsto (fun n ↦ Laplacian.laplacian (F n) y) atTop (𝓝 (Laplacian.laplacian f y)) := by
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := fun n ↦
    { rIn := 1 / (n + 1 : ℝ) / 2, rOut := 1 / (n + 1 : ℝ), rIn_pos := by positivity, rIn_lt_rOut := half_lt_self (by positivity) }
  let ψ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦ (φ n).normed volume
  have hψi (n : ℕ) : LocallyIntegrable (ψ n) := (φ n).continuous_normed.locallyIntegrable
  have hφ0 : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have key : ∀ h : EuclideanSpace ℝ (Fin d) → ℝ, Continuous h → HasCompactSupport h →
      (∃ C, ∀ n y, |(ψ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) y| ≤ C) ∧
        ∀ y, Tendsto (fun n ↦ (ψ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) y) atTop (𝓝 (h y)) := by
    intro h hh hhc
    obtain ⟨C, hC⟩ := hhc.exists_bound_of_continuous hh
    refine ⟨⟨C, fun n y ↦ ?_⟩, fun y ↦ ContDiffBump.convolution_tendsto_right_of_continuous hφ0 hh y⟩
    have h1 := dist_convolution_le (μ := volume) (x₀ := y) (z₀ := (0 : ℝ)) ((norm_nonneg _).trans (hC y)) (φ n).support_normed_eq.subset
      (φ n).nonneg_normed (φ n).integral_normed hh.aestronglyMeasurable fun z _ ↦ (dist_zero_right (h z)).trans_le (hC z)
    rwa [dist_zero_right] at h1
  let F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦ ψ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have hF (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F n) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed hf.continuous.locallyIntegrable
  let g : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i y ↦
    fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.basisFun (Fin d) ℝ i)) y (EuclideanSpace.basisFun (Fin d) ℝ i)
  have hg1 (i : Fin d) : ContDiff ℝ 1 fun z ↦ fderiv ℝ f z (EuclideanSpace.basisFun (Fin d) ℝ i) := contDiff_fderiv_apply hf (by norm_num) _
  have hgc (i : Fin d) : Continuous (g i) := (contDiff_fderiv_apply (m := 0) (hg1 i) (by norm_num) _).continuous
  have hgs (i : Fin d) : HasCompactSupport (g i) := (hfc.fderiv_apply ℝ _).fderiv_apply ℝ _
  have hL (n : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
      Laplacian.laplacian (F n) y = ∑ i, (ψ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g i) y := by
    rw [laplacian_eq_sum_fderiv ((hF n).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_convolution_apply (hψi n) (hf.of_le one_le_two) hfc]
    exact congrFun (fderiv_convolution_apply (hψi n) (hg1 i) (hfc.fderiv_apply ℝ _) _) y
  obtain ⟨hf1, hf2⟩ := key f hf.continuous hfc
  choose C hC using fun i ↦ (key (g i) (hgc i) (hgs i)).1
  refine ⟨F, hF, fun n ↦ (φ n).hasCompactSupport_normed.convolution _ hfc, hf1, ⟨∑ i, C i, fun n y ↦ ?_⟩, hf2, fun y ↦ ?_⟩
  · rw [hL]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hC i n y)
  · simp only [hL]
    rw [laplacian_eq_sum_fderiv hf]
    exact tendsto_finsetSum _ fun i _ ↦ (key (g i) (hgc i) (hgs i)).2 y

end Mollify

/-! ### Dynkin's formula for functions of class `C²` -/

section Dynkin

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}

/-- Step for Dynkin's formula, for Brownian motion and a function `f` of class `C²` with compact
support: if the optional time `σ` for the right-continuous filtration, not completed, is almost
surely bounded by a constant, then `E_x f(X_σ) = f(x) + ½ E_x ∫_0^σ Δf(X_s) ds`. -/
theorem integral_eval_stoppingTime_eq_of_contDiff_two (hQ : IsBrownianFamily Q) (x : EuclideanSpace ℝ (Fin d))
    {σ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0} (hσ : IsStoppingTime (Filtration.pathRightCont Continuous) σ)
    (hbdd : IsAEBoundedTime (Q x) σ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∫ ω, f (ω.1 ((σ ω).untopD 0)) ∂Q x =
      f x + 1 / 2 * ∫ ω, ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < σ ω}, Laplacian.laplacian f (ω.1 s) ∂lebesgueNNReal ∂Q x := by
  have hP : IsProbabilityMeasure (Q x) :=
    (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x
  obtain ⟨F, hF, hFc, ⟨C, hC⟩, ⟨C', hC'⟩, h1, h2⟩ := exists_smooth_approximation hf hfc
  exact integral_eval_eq_of_tendsto hσ hbdd (fun n ↦ (hF n).continuous)
    (fun n ↦ continuous_laplacian_of_contDiff ((hF n).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)))) hC hC' h1 h2
    fun n ↦ integral_eval_stoppingTime_eq_of_contDiff_top hQ x hσ hbdd (hF n) (hFc n)

open scoped Manifold in
/-- [kallenberg2021], Lemma 17.21 (ii) (Dynkin's formula), for Brownian motion, in a local form: let
`f` be of class `C²` on an open set `U`, and `K` a compact subset of `U`. If the optional time `σ`
for the right-continuous filtration, not completed, is almost surely bounded by a constant, and if
almost surely the path stays in `K` up to the time `σ`, included, then
`E_x f(X_σ) = f(x) + ½ E_x ∫_0^σ Δf(X_s) ds`. The values of `f` outside `U` play no role. -/
theorem integral_eval_stoppingTime_eq_of_contDiffOn (hQ : IsBrownianFamily Q) (x : EuclideanSpace ℝ (Fin d))
    {σ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0} (hσ : IsStoppingTime (Filtration.pathRightCont Continuous) σ)
    (hbdd : IsAEBoundedTime (Q x) σ) {K U : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 2 f U)
    (hσK : ∀ᵐ ω ∂Q x, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ σ ω → ω.1 s ∈ K) :
    ∫ ω, f (ω.1 ((σ ω).untopD 0)) ∂Q x =
      f x + 1 / 2 * ∫ ω, ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < σ ω}, Laplacian.laplacian f (ω.1 s) ∂lebesgueNNReal ∂Q x := by
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hP : IsProbabilityMeasure (Q x) := hT.isMarkovKernel.isProbabilityMeasure x
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (n := (2 : ℕ∞))
    hK.isClosed hKL
  have hχ : ContDiff ℝ 2 χ := χ.contMDiff.contDiff
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ χ y * f y
  have hF : ContDiff ℝ 2 F := by
    refine contDiff_iff_contDiffAt.2 fun y ↦ ?_
    by_cases hy : y ∈ U
    · exact hχ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hy))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h ↦ hy (hLU h)] with z hz
      exact mul_eq_zero_of_left (hχ0 z hz) _
  have hFc : HasCompactSupport F := HasCompactSupport.intro hL fun y hy ↦ mul_eq_zero_of_left (hχ0 y hy) _
  have hnear : ∀ y ∈ K, F =ᶠ[𝓝 y] f := fun y hy ↦ by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hχ1 y hy] with z hz
    exact (congrArg (· * f z) hz).trans (one_mul _)
  have hxK : x ∈ K := by
    obtain ⟨ω, h1, h2⟩ := (hσK.and (hT.ae_eval_zero x)).exists
    exact h2 ▸ h1 0 bot_le
  obtain ⟨u, hu⟩ := hbdd
  have h := integral_eval_stoppingTime_eq_of_contDiff_two hQ x hσ ⟨u, hu⟩ hF hFc
  have h1 : ∫ ω, F (ω.1 ((σ ω).untopD 0)) ∂Q x = ∫ ω, f (ω.1 ((σ ω).untopD 0)) ∂Q x := by
    refine integral_congr_ae ((hσK.and hu).mono fun ω hω ↦ ?_)
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hω.2)
    refine (hnear _ (hω.1 _ ?_)).eq_of_nhds
    rw [← hr]
    exact le_rfl
  have h2 : ∫ ω, ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < σ ω}, Laplacian.laplacian F (ω.1 s) ∂lebesgueNNReal ∂Q x =
      ∫ ω, ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < σ ω}, Laplacian.laplacian f (ω.1 s) ∂lebesgueNNReal ∂Q x := by
    refine integral_congr_ae (hσK.mono fun ω hω ↦ ?_)
    exact setIntegral_congr_fun (Kallenberg.Internal.Feller.measurableSet_coe_lt (σ ω)) fun s hs ↦
      (InnerProductSpace.laplacian_congr_nhds (hnear _ (hω s (le_of_lt hs)))).eq_of_nhds
  rw [h1, h2, (hnear x hxK).eq_of_nhds] at h
  exact h

end Dynkin

end Kallenberg.Internal.PotentialTheory
