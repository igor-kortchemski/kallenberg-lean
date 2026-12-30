/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.Internal.MalliavinCalculus.GaussianSplit
public import Kallenberg.Internal.MalliavinCalculus.ProcessRealization
public import Kallenberg.Internal.MalliavinCalculus.SmoothCore
public import Kallenberg.Internal.MalliavinCalculus.SmoothMoments
public import Kallenberg.Internal.MalliavinCalculus.SectionIsometry
public import Kallenberg.Internal.MalliavinCalculus.CoordinateGraph
import Kallenberg.Internal.MalliavinCalculus.TensorSections
import all Kallenberg.Internal.MalliavinCalculus.TensorSections -- private process-version helpers
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Auxiliary results: Conditioning through the graph limit

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GaussianConditioning`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u v w

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω} [MeasurableSpace T]
variable {μ : Measure T} {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}

/-- Replacing the random `L²` class in a process version by an almost surely equal class preserves
the process-version property. -/
private lemma isLpProcessVersion_congr_Y {X : T → Ω → ℝ} {Y Y' : Ω → Lp ℝ 2 μ}
    (h : IsLpProcessVersion ζ P X Y) (hae : Y' =ᵐ[P] Y) :
    IsLpProcessVersion ζ P X Y' := by
  refine ⟨h.1, h.2.1, ⟨h.2.2.1.1.ae_eq hae.symm, h.2.2.1.2.congr hae.symm⟩, ?_⟩
  intro φ
  filter_upwards [h.2.2.2 φ, hae] with ω hpair hY
  rw [hY]
  exact hpair

/-- A coefficient given by a bounded first partial derivative of a smooth cylinder is in the
Gaussian `L²` space. -/
private lemma memGaussianLp_partialDeriv [IsProbabilityMeasure P] {n : ℕ}
    (h : Fin n → Lp ℝ 2 μ) (hζm : ∀ k, Measurable (ζ k))
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (hb : ∃ C : ℝ, ∀ i x, ‖partialDeriv i f x‖ ≤ C) (i : Fin n) :
    MemGaussianLp ζ (fun ω ↦ partialDeriv i f (fun j ↦ ζ (h j) ω)) 2 P := by
  obtain ⟨C, hC⟩ := hb
  have hpartial_cont : Continuous (partialDeriv i f) := by
    change Continuous fun z ↦ fderiv ℝ f z (Pi.single i 1)
    exact (contDiff_one_iff_fderiv.mp hf).2.clm_apply continuous_const
  have hζ_process (j : Fin n) : Measurable[processMeasurableSpace ζ] (ζ (h j)) := by
    rw [measurable_iff_comap_le]
    exact le_iSup (fun k : Lp ℝ 2 μ ↦ MeasurableSpace.comap (ζ k) inferInstance) (h j)
  have hZ_process : Measurable[processMeasurableSpace ζ] (fun ω j ↦ ζ (h j) ω) := by
    exact @Measurable.of_eval Ω (Fin n) (fun _ ↦ ℝ) (processMeasurableSpace ζ)
      (fun _ ↦ inferInstance) (fun ω j ↦ ζ (h j) ω) hζ_process
  have hproc : AEStronglyMeasurable[processMeasurableSpace ζ]
      (fun ω ↦ partialDeriv i f (fun j ↦ ζ (h j) ω)) P :=
    (hpartial_cont.measurable.comp hZ_process).stronglyMeasurable.aestronglyMeasurable
  have hZ_meas : Measurable (fun ω : Ω ↦ fun j : Fin n ↦ ζ (h j) ω) :=
    measurable_pi_iff.2 (fun j ↦ hζm (h j))
  have hmeas : AEStronglyMeasurable (fun ω ↦ partialDeriv i f (fun j ↦ ζ (h j) ω)) P :=
    (hpartial_cont.measurable.comp hZ_meas).stronglyMeasurable.aestronglyMeasurable
  exact ⟨MemLp.of_bound hmeas C (Filter.Eventually.of_forall fun ω ↦ hC i _), hproc⟩

/-- Conditioning a Gaussian `L²` variable on the supported Gaussian σ-field keeps it in the Gaussian
`L²` space. -/
private lemma memGaussianLp_condExp [IsProbabilityMeasure P] {A : Set T} {g : Ω → ℝ}
    (hg : MemGaussianLp ζ g 2 P) :
    MemGaussianLp ζ (P[g | supportedGaussianMeasurableSpace μ ζ A]) 2 P := by
  refine ⟨MemLp.condExp (m := supportedGaussianMeasurableSpace μ ζ A) (μ := P)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hg.1, ?_⟩
  exact (stronglyMeasurable_condExp.mono supportedGaussianMeasurableSpace_le).aestronglyMeasurable

/-- The sectionwise contraction inequality for conditioning on the supported Gaussian σ-field: if
the difference of two processes equals the conditional expectation of a third process times the
indicator of `A` on every section, then its `L²(μ ⊗ P)` norm is bounded by that of the third
process. -/
private lemma eLpNorm_sub_le_condExp [SigmaFinite μ] [IsProbabilityMeasure P] {A : Set T}
    (hGm : supportedGaussianMeasurableSpace μ ζ A ≤ m) {X Y Z : T → Ω → ℝ}
    (hXY : MemLp (Function.uncurry (X - Y)) 2 (μ.prod P))
    (hZ : MemLp (Function.uncurry Z) 2 (μ.prod P))
    (hZsec : ∀ t, MemLp (Z t) 2 P)
    (hae : ∀ t, (fun ω ↦ X t ω - Y t ω) =ᵐ[P]
      fun ω ↦ P[Z t | supportedGaussianMeasurableSpace μ ζ A] ω * A.indicator 1 t) :
    eLpNorm (Function.uncurry (X - Y)) 2 (μ.prod P) ≤
      eLpNorm (Function.uncurry Z) 2 (μ.prod P) := by
  have hpow_XY : eLpNorm (Function.uncurry (X - Y)) 2 (μ.prod P) ^ (2 : ℝ) =
      ∫⁻ t, ∫⁻ ω, ‖X t ω - Y t ω‖ₑ ^ (2 : ℝ) ∂P ∂μ := by
    have hmeasXY : AEMeasurable
        (fun p : T × Ω ↦ ‖Function.uncurry (X - Y) p‖ₑ ^ (2 : ℝ)) (μ.prod P) := by
      have h1 := hXY.aestronglyMeasurable.aemeasurable.enorm
      simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, ENNReal.rpow_natCast]
        using h1.pow_const 2
    rw [show eLpNorm (Function.uncurry (X - Y)) 2 (μ.prod P) ^ (2 : ℝ) =
        ∫⁻ p : T × Ω, ‖Function.uncurry (X - Y) p‖ₑ ^ (2 : ℝ) ∂(μ.prod P) from by
      simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num)
        hXY.aestronglyMeasurable]
    rw [lintegral_prod _ hmeasXY]
    apply lintegral_congr
    intro t
    apply lintegral_congr
    intro ω
    rfl
  have hpow_Z : eLpNorm (Function.uncurry Z) 2 (μ.prod P) ^ (2 : ℝ) =
      ∫⁻ t, ∫⁻ ω, ‖Z t ω‖ₑ ^ (2 : ℝ) ∂P ∂μ := by
    have hmeasZ : AEMeasurable
        (fun p : T × Ω ↦ ‖Function.uncurry Z p‖ₑ ^ (2 : ℝ)) (μ.prod P) := by
      have h1 := hZ.aestronglyMeasurable.aemeasurable.enorm
      simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, ENNReal.rpow_natCast]
        using h1.pow_const 2
    rw [show eLpNorm (Function.uncurry Z) 2 (μ.prod P) ^ (2 : ℝ) =
        ∫⁻ p : T × Ω, ‖Function.uncurry Z p‖ₑ ^ (2 : ℝ) ∂(μ.prod P) from by
      simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num)
        hZ.aestronglyMeasurable]
    rw [lintegral_prod _ hmeasZ]
    apply lintegral_congr
    intro t
    apply lintegral_congr
    intro ω
    rfl
  have hinner (t : T) :
      ∫⁻ ω, ‖X t ω - Y t ω‖ₑ ^ (2 : ℝ) ∂P ≤ ∫⁻ ω, ‖Z t ω‖ₑ ^ (2 : ℝ) ∂P := by
    calc
      ∫⁻ ω, ‖X t ω - Y t ω‖ₑ ^ (2 : ℝ) ∂P
          ≤ ∫⁻ ω, ‖P[Z t | supportedGaussianMeasurableSpace μ ζ A] ω‖ₑ ^ (2 : ℝ) ∂P := by
            refine lintegral_mono_ae ?_
            filter_upwards [hae t] with ω hω
            rw [hω, enorm_mul]
            have hc : ‖A.indicator (1 : T → ℝ) t‖ₑ ≤ 1 := by
              by_cases ht : t ∈ A <;> simp [ht]
            calc
              (‖P[Z t | supportedGaussianMeasurableSpace μ ζ A] ω‖ₑ *
                    ‖A.indicator (1 : T → ℝ) t‖ₑ) ^ (2 : ℝ)
                  = ‖P[Z t | supportedGaussianMeasurableSpace μ ζ A] ω‖ₑ ^ (2 : ℝ) *
                      ‖A.indicator (1 : T → ℝ) t‖ₑ ^ (2 : ℝ) :=
                    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
              _ ≤ ‖P[Z t | supportedGaussianMeasurableSpace μ ζ A] ω‖ₑ ^ (2 : ℝ) * 1 := by
                    gcongr
                    simpa using ENNReal.rpow_le_rpow hc (by norm_num : (0 : ℝ) ≤ 2)
              _ = ‖P[Z t | supportedGaussianMeasurableSpace μ ζ A] ω‖ₑ ^ (2 : ℝ) := by simp
      _ ≤ ∫⁻ ω, ‖Z t ω‖ₑ ^ (2 : ℝ) ∂P := by
            have hcond_pow : ∫⁻ ω, ‖P[Z t | supportedGaussianMeasurableSpace μ ζ A] ω‖ₑ ^ (2 : ℝ) ∂P =
                eLpNorm (P[Z t | supportedGaussianMeasurableSpace μ ζ A]) 2 P ^ (2 : ℝ) := by
              simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (μ := P) (by norm_num)
                ((stronglyMeasurable_condExp (μ := P) (m := supportedGaussianMeasurableSpace μ ζ A)
                  (f := Z t)).mono hGm).aestronglyMeasurable).symm
            have hZ_pow : ∫⁻ ω, ‖Z t ω‖ₑ ^ (2 : ℝ) ∂P =
                eLpNorm (Z t) 2 P ^ (2 : ℝ) := by
              simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (μ := P) (by norm_num)
                (hZsec t).aestronglyMeasurable).symm
            rw [hcond_pow, hZ_pow]
            exact ENNReal.rpow_le_rpow
              (eLpNorm_condExp_le_eLpNorm (m := supportedGaussianMeasurableSpace μ ζ A) (μ := P) (f := Z t) (p := 2) (by norm_num))
              (by norm_num)
  have houter_le : ∫⁻ t, ∫⁻ ω, ‖X t ω - Y t ω‖ₑ ^ (2 : ℝ) ∂P ∂μ ≤
      ∫⁻ t, ∫⁻ ω, ‖Z t ω‖ₑ ^ (2 : ℝ) ∂P ∂μ :=
    lintegral_mono hinner
  rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2), hpow_XY, hpow_Z]
  exact houter_le

/-- A sequence of `L²` functions whose pairwise `eLpNorm` differences are controlled by a sequence
tending to zero admits an `L²` limit, with convergence in `eLpNorm`. -/
private lemma exists_tendsto_of_eLpNorm_le_add {F : Type v}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : ℕ → Ω → F}
    (hf : ∀ n, MemLp (f n) 2 P) {A : ℕ → ℝ≥0∞} (hA : Tendsto A atTop (𝓝 0))
    (hbound : ∀ n m, eLpNorm (fun ω ↦ f n ω - f m ω) 2 P ≤ A n + A m) :
    ∃ f₀ : Ω → F, MemLp f₀ 2 P ∧
      Tendsto (fun n ↦ eLpNorm (fun ω ↦ f n ω - f₀ ω) 2 P) atTop (𝓝 0) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let u : ℕ → Lp F 2 P := fun n ↦ (hf n).toLp (f n)
  have hpair : Tendsto (fun p : ℕ × ℕ ↦
      eLpNorm ((u p.1 : Ω → F) - (u p.2 : Ω → F)) 2 P) atTop (𝓝 0) := by
    have hsum0 : Tendsto (fun p : ℕ × ℕ ↦ A p.1 + A p.2) atTop (𝓝 0) := by
      have h := (hA.comp tendsto_fst).add (hA.comp tendsto_snd)
      rw [prod_atTop_atTop_eq] at h
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum0
      (fun _ ↦ zero_le) fun p ↦ ?_
    have heq : eLpNorm ((u p.1 : Ω → F) - (u p.2 : Ω → F)) 2 P =
        eLpNorm (fun ω ↦ f p.1 ω - f p.2 ω) 2 P := by
      apply eLpNorm_congr_ae
      filter_upwards [(hf p.1).coeFn_toLp, (hf p.2).coeFn_toLp] with ω h1 h2
      dsimp only [u]
      simp only [Pi.sub_apply, h1, h2]
    rw [heq]
    exact hbound p.1 p.2
  have hcs : CauchySeq u :=
    (Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm u).2 hpair
  obtain ⟨uLim, huLim⟩ := cauchySeq_tendsto_of_complete hcs
  let f₀ : Ω → F := (uLim : Ω → F)
  have hf₀ : MemLp f₀ 2 P := Lp.memLp uLim
  have huLp : Tendsto (fun n ↦ eLpNorm ((u n : Ω → F) - f₀) 2 P) atTop (𝓝 0) := by
    have huLim' : Tendsto u atTop (𝓝 ((Lp.memLp uLim).toLp f₀)) := by
      rwa [Lp.toLp_coeFn]
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm u f₀ (Lp.memLp uLim)).1 huLim'
  have hf₀lim : Tendsto (fun n ↦ eLpNorm (fun ω ↦ f n ω - f₀ ω) 2 P) atTop (𝓝 0) := by
    refine huLp.congr' (Eventually.of_forall fun n => ?_)
    apply eLpNorm_congr_ae
    filter_upwards [(hf n).coeFn_toLp] with ω h1
    dsimp only [u]
    simp only [Pi.sub_apply, h1]
  exact ⟨f₀, hf₀, hf₀lim⟩

/-- [kallenberg2021], Corollary 21.11: conditioning on the coordinates supported in `A` preserves
the `L²` derivative domain. The derivative admits a jointly measurable representative `V`; for
almost every time `t`, it is almost surely the conditional expectation of `U t` times the indicator
of `A`. The exceptional event may depend on `t`, since the conditional expectations are chosen
separately for each time. -/
theorem hasMalliavinDerivativeProcess_condExp {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω}
    [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {ξ : Ω → ℝ} {U : T → Ω → ℝ}
    (hξ : HasMalliavinDerivativeProcess ζ P ξ U) {A : Set T} (hA : MeasurableSet A) :
    ∃ V : T → Ω → ℝ,
      HasMalliavinDerivativeProcess ζ P (P[ξ | supportedGaussianMeasurableSpace μ ζ A]) V ∧
      ∀ᵐ t ∂μ, ∀ᵐ ω ∂P, V t ω =
        (P[U t | supportedGaussianMeasurableSpace μ ζ A] ω) * A.indicator 1 t := by
  classical
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hGm : supportedGaussianMeasurableSpace μ ζ A ≤ m :=
    supportedGaussianMeasurableSpace_le.trans (processMeasurableSpace_le hζm)
  rcases hξ with ⟨W, hWder, hUproc⟩
  rcases hWder with ⟨hξmem, hWmem, ξs, Ws, hsm, hξlim, hWlim⟩
  have hsm_keep := hsm
  choose d h f hf hb hξeq hWeq using hsm
  choose y En hyE hy_eq hE_eq using fun n ↦ GaussianSplit.split hζ hζm hA (h n) (hf n) (hb n)
  let cderiv : ∀ n, Fin (d n) → Ω → ℝ := fun n i ω ↦
    partialDeriv i (f n) (fun j ↦ ζ (h n j) ω)
  let c : ∀ n, Fin (d n) → Ω → ℝ := fun n i ↦
    P[cderiv n i | supportedGaussianMeasurableSpace μ ζ A]
  let a : ∀ n, Fin (d n) → Lp ℝ 2 μ := fun n i ↦
    ((Lp.memLp (h n i)).indicator hA.nullMeasurableSet).toLp _
  let u : ℕ → T → Ω → ℝ := fun n t ω ↦ ∑ i, h n i t * cderiv n i ω
  let vaux : ℕ → T → Ω → ℝ := fun n t ω ↦ ∑ i, a n i t * c n i ω
  let v : ℕ → T → Ω → ℝ := fun n t ω ↦ ∑ i, (c n i ω * h n i t) * A.indicator 1 t
  have hEn (n : ℕ) : En n =ᵐ[P] fun ω ↦ ∑ i, c n i ω • a n i := by
    simpa [c, a, cderiv] using hE_eq n
  have hy_cond (n : ℕ) : y n =ᵐ[P] P[ξs n | supportedGaussianMeasurableSpace μ ζ A] := by
    refine (hy_eq n).trans ?_
    exact condExp_congr_ae (m := supportedGaussianMeasurableSpace μ ζ A) (μ := P)
      (Filter.EventuallyEq.of_eq (hξeq n).symm)
  have hder (n : ℕ) : HasMalliavinDerivative ζ P 2 (y n) (En n) :=
    hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ (by simp) (hyE n)
  have hξs_mem (n : ℕ) : MemLp (ξs n) 2 P :=
    (hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ (by simp)
      (hsm_keep n)).1.1
  have hcderiv_mem (n : ℕ) (i : Fin (d n)) : MemGaussianLp ζ (cderiv n i) 2 P :=
    memGaussianLp_partialDeriv (h n) hζm (hf n) (hb n) i
  have hu (n : ℕ) : IsLpProcessVersion ζ P (u n) (Ws n) := by
    have hsum := isLpProcessVersion_finsetSum (Finset.univ : Finset (Fin (d n)))
      (X := fun i t ω ↦ h n i t * cderiv n i ω)
      (Y := fun i ω ↦ cderiv n i ω • h n i)
      (fun i _ ↦ CoordinateGraph.rank (h n i) (hcderiv_mem n i))
    rw [hWeq n]
    simpa [u, cderiv] using hsum
  have hu_mem (n : ℕ) (t : T) : MemLp (u n t) 2 P := by
    have hsum : MemLp (fun ω ↦ ∑ i, h n i t * cderiv n i ω) 2 P := by
      apply memLp_finsetSum
      intro i _
      exact (hcderiv_mem n i).1.const_mul (h n i t)
    simpa [u] using hsum
  have hc_mem (n : ℕ) (i : Fin (d n)) : MemGaussianLp ζ (c n i) 2 P :=
    memGaussianLp_condExp (hcderiv_mem n i)
  have hvaux (n : ℕ) : IsLpProcessVersion ζ P (vaux n) (fun ω ↦ ∑ i, c n i ω • a n i) := by
    have hsum := isLpProcessVersion_finsetSum (Finset.univ : Finset (Fin (d n)))
      (X := fun i t ω ↦ a n i t * c n i ω)
      (Y := fun i ω ↦ c n i ω • a n i)
      (fun i _ ↦ CoordinateGraph.rank (a n i) (hc_mem n i))
    simpa [vaux] using hsum
  have hv_ae (n : ℕ) : Function.uncurry (v n) =ᵐ[μ.prod P] Function.uncurry (vaux n) := by
    have ha_ind (i : Fin (d n)) :
        a n i =ᵐ[μ] fun t ↦ h n i t * A.indicator 1 t := by
      filter_upwards [((Lp.memLp (h n i)).indicator hA.nullMeasurableSet).coeFn_toLp] with t ht
      rw [ht]
      by_cases hmem : t ∈ A <;> simp [hmem]
    have hprod : ∀ᵐ p ∂(μ.prod P), ∀ i : Fin (d n),
        a n i p.1 = h n i p.1 * A.indicator 1 p.1 := by
      rw [eventually_all]
      intro i
      exact Measure.quasiMeasurePreserving_fst.ae (ha_ind i)
    filter_upwards [hprod] with p hp
    simp only [Function.uncurry, v, vaux]
    apply Finset.sum_congr rfl
    intro i _
    rw [hp i]
    ring
  have hv (n : ℕ) : IsLpProcessVersion ζ P (v n) (En n) :=
    isLpProcessVersion_congr_ae (isLpProcessVersion_congr_Y (hvaux n) (hEn n)) (hv_ae n).symm
  have hv_eq (n : ℕ) (t : T) : (fun ω ↦ v n t ω) =ᵐ[P]
      fun ω ↦ (P[u n t | supportedGaussianMeasurableSpace μ ζ A] ω) * A.indicator 1 t := by
    have hsum_cond : P[u n t | supportedGaussianMeasurableSpace μ ζ A] =ᵐ[P]
        fun ω ↦ ∑ i, h n i t * c n i ω := by
      have hint (i : Fin (d n)) : Integrable (fun ω ↦ h n i t * cderiv n i ω) P :=
        ((hcderiv_mem n i).1.const_mul (h n i t)).integrable one_le_two
      have hc1 := condExp_finsetSum (μ := P) (m := supportedGaussianMeasurableSpace μ ζ A)
        (s := Finset.univ) (f := fun i ω ↦ h n i t * cderiv n i ω) (fun i _ => hint i)
      have hsmul (i : Fin (d n)) :
          P[fun ω ↦ h n i t * cderiv n i ω | supportedGaussianMeasurableSpace μ ζ A] =ᵐ[P]
            fun ω ↦ h n i t * c n i ω := by
        have hcs := condExp_smul (μ := P) (m := supportedGaussianMeasurableSpace μ ζ A)
          (c := h n i t) (f := cderiv n i)
        have hfun1 : (h n i t) • cderiv n i = fun ω ↦ h n i t * cderiv n i ω := by
          funext ω
          simp [Pi.smul_apply, smul_eq_mul]
        have hfun2 : (h n i t) • P[cderiv n i | supportedGaussianMeasurableSpace μ ζ A] =
            fun ω ↦ h n i t * c n i ω := by
          funext ω
          simp [c, Pi.smul_apply, smul_eq_mul]
        rw [hfun1, hfun2] at hcs
        exact hcs
      have hc1' : P[u n t | supportedGaussianMeasurableSpace μ ζ A] =ᵐ[P]
          ∑ i ∈ Finset.univ, P[fun ω ↦ h n i t * cderiv n i ω |
            supportedGaussianMeasurableSpace μ ζ A] := by
        have hsumfun : u n t = ∑ i ∈ Finset.univ, (fun ω ↦ h n i t * cderiv n i ω) := by
          funext ω
          simp [u, Finset.sum_apply]
        refine (condExp_congr_ae (m := supportedGaussianMeasurableSpace μ ζ A) (μ := P)
          (Filter.EventuallyEq.of_eq hsumfun)).trans ?_
        exact hc1
      filter_upwards [hc1', (eventually_all_finset Finset.univ).2 (fun i _ => hsmul i)]
        with ω h1 h2
      rw [h1, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      exact h2 i (Finset.mem_univ i)
    filter_upwards [hsum_cond] with ω hω
    simp only [v]
    rw [hω, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hdiff (n m : ℕ) (t : T) :
      (fun ω ↦ (v n - v m) t ω) =ᵐ[P]
        fun ω ↦ (P[(u n - u m) t | supportedGaussianMeasurableSpace μ ζ A] ω) *
          A.indicator 1 t := by
    have hsub : P[(u n - u m) t | supportedGaussianMeasurableSpace μ ζ A] =ᵐ[P]
        P[u n t | supportedGaussianMeasurableSpace μ ζ A] -
          P[u m t | supportedGaussianMeasurableSpace μ ζ A] := by
      have h := condExp_sub (μ := P) (m := supportedGaussianMeasurableSpace μ ζ A)
        ((hu_mem n t).integrable one_le_two) ((hu_mem m t).integrable one_le_two)
      simpa [Pi.sub_apply] using h
    filter_upwards [hv_eq n t, hv_eq m t, hsub] with ω h1 h2 h3
    simp only [Pi.sub_apply]
    rw [h1, h2]
    simp only [Pi.sub_apply] at h3
    rw [h3]
    ring
  have hu_norm (n : ℕ) :
      eLpNorm (Function.uncurry (u n) - Function.uncurry U) 2 (μ.prod P) =
        eLpNorm (Ws n - W) 2 P :=
    ProcessRealization.norm_sub (hu n) hUproc
  have hu_tend : Tendsto
      (fun n ↦ eLpNorm (Function.uncurry (u n) - Function.uncurry U) 2 (μ.prod P))
      atTop (𝓝 0) := by
    refine hWlim.congr' (Eventually.of_forall fun n => ?_)
    exact (hu_norm n).symm
  have hEn_bound (n m : ℕ) :
      eLpNorm (fun ω ↦ En n ω - En m ω) 2 P ≤
        eLpNorm (Function.uncurry (u n) - Function.uncurry U) 2 (μ.prod P) +
        eLpNorm (Function.uncurry (u m) - Function.uncurry U) 2 (μ.prod P) := by
    have hnorm := ProcessRealization.norm_sub (hv n) (hv m)
    have hXY : MemLp (Function.uncurry (v n - v m)) 2 (μ.prod P) := by
      rw [show Function.uncurry (v n - v m) =
        Function.uncurry (v n) - Function.uncurry (v m) from rfl]
      exact (hv n).1.sub (hv m).1
    have hZ : MemLp (Function.uncurry ((u n) - (u m))) 2 (μ.prod P) := by
      rw [show Function.uncurry (u n - u m) =
        Function.uncurry (u n) - Function.uncurry (u m) from rfl]
      exact (hu n).1.sub (hu m).1
    have hcontr := eLpNorm_sub_le_condExp hGm (X := v n) (Y := v m) (Z := u n - u m)
      hXY hZ (fun t ↦ (hu_mem n t).sub (hu_mem m t)) (hdiff n m)
    have htri : eLpNorm (Function.uncurry (u n) - Function.uncurry (u m)) 2 (μ.prod P) ≤
        eLpNorm (Function.uncurry (u n) - Function.uncurry U) 2 (μ.prod P) +
        eLpNorm (Function.uncurry (u m) - Function.uncurry U) 2 (μ.prod P) := by
      have hfun : Function.uncurry (u n) - Function.uncurry (u m) =
          (Function.uncurry (u n) - Function.uncurry U) -
            (Function.uncurry (u m) - Function.uncurry U) := by
        funext p
        simp only [Function.uncurry, Pi.sub_apply]
        ring
      rw [hfun]
      exact eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    calc
      eLpNorm (fun ω ↦ En n ω - En m ω) 2 P
          = eLpNorm (Function.uncurry (v n) - Function.uncurry (v m)) 2 (μ.prod P) := hnorm.symm
      _ = eLpNorm (Function.uncurry (v n - v m)) 2 (μ.prod P) := rfl
      _ ≤ eLpNorm (Function.uncurry (u n - u m)) 2 (μ.prod P) := hcontr
      _ = eLpNorm (Function.uncurry (u n) - Function.uncurry (u m)) 2 (μ.prod P) := rfl
      _ ≤ _ := htri
  have hEn_mem (n : ℕ) : MemLp (En n) 2 P := (hder n).2.1.1
  obtain ⟨E, hE_mem, hE_lim⟩ := exists_tendsto_of_eLpNorm_le_add (f := En) hEn_mem hu_tend
    (fun n m => by simpa [Pi.sub_apply] using hEn_bound n m)
  have hy_tend : Tendsto
      (fun n ↦ eLpNorm (fun ω ↦ y n ω - P[ξ | supportedGaussianMeasurableSpace μ ζ A] ω) 2 P)
      atTop (𝓝 0) := by
    have hbound (n : ℕ) : eLpNorm
        (fun ω ↦ y n ω - P[ξ | supportedGaussianMeasurableSpace μ ζ A] ω) 2 P ≤
          eLpNorm (fun ω ↦ ξs n ω - ξ ω) 2 P := by
      have h1 : P[ξs n | supportedGaussianMeasurableSpace μ ζ A] -
          P[ξ | supportedGaussianMeasurableSpace μ ζ A] =ᵐ[P]
            P[(ξs n - ξ) | supportedGaussianMeasurableSpace μ ζ A] := by
        have h := condExp_sub (μ := P) (m := supportedGaussianMeasurableSpace μ ζ A)
          ((hξs_mem n).integrable one_le_two) (hξmem.1.integrable one_le_two)
        simpa [Pi.sub_apply] using h.symm
      calc
        eLpNorm (fun ω ↦ y n ω - P[ξ | supportedGaussianMeasurableSpace μ ζ A] ω) 2 P
            = eLpNorm (P[ξs n | supportedGaussianMeasurableSpace μ ζ A] -
                P[ξ | supportedGaussianMeasurableSpace μ ζ A]) 2 P := by
              apply eLpNorm_congr_ae
              filter_upwards [hy_cond n] with ω hω
              simp only [Pi.sub_apply]
              rw [hω]
        _ = eLpNorm (P[(ξs n - ξ) | supportedGaussianMeasurableSpace μ ζ A]) 2 P := by
              apply eLpNorm_congr_ae
              exact h1
        _ ≤ eLpNorm (fun ω ↦ ξs n ω - ξ ω) 2 P :=
              eLpNorm_condExp_le_eLpNorm _ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hξlim
      (fun _ ↦ zero_le) hbound
  have hHD : HasMalliavinDerivative ζ P 2 (P[ξ | supportedGaussianMeasurableSpace μ ζ A]) E :=
    SmoothCore.closed hζm (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) y En
      (P[ξ | supportedGaussianMeasurableSpace μ ζ A]) E
      hder hy_tend hE_lim
  obtain ⟨V, hVproc⟩ := ProcessRealization.realize hζm hHD.2.1
  refine ⟨V, ⟨E, hHD, hVproc⟩, ?_⟩
  let Fv : ℕ → Lp ℝ 2 (μ.prod P) := fun n => (hv n).1.toLp (Function.uncurry (v n))
  let FvLim : Lp ℝ 2 (μ.prod P) := hVproc.1.toLp (Function.uncurry V)
  let Fu : ℕ → Lp ℝ 2 (μ.prod P) := fun n => (hu n).1.toLp (Function.uncurry (u n))
  let FuLim : Lp ℝ 2 (μ.prod P) := hUproc.1.toLp (Function.uncurry U)
  have hFv_tend : Tendsto Fv atTop (𝓝 FvLim) := by
    have hv_norm (n : ℕ) :
        eLpNorm (Function.uncurry (v n) - Function.uncurry V) 2 (μ.prod P) =
          eLpNorm (En n - E) 2 P :=
      ProcessRealization.norm_sub (hv n) hVproc
    have hlim : Tendsto
        (fun n ↦ eLpNorm (Function.uncurry (v n) - Function.uncurry V) 2 (μ.prod P))
        atTop (𝓝 0) := by
      refine hE_lim.congr' (Eventually.of_forall fun n => ?_)
      exact (hv_norm n).symm
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => Function.uncurry (v n))
      (fun n => (hv n).1) (Function.uncurry V) hVproc.1).2 hlim
  have hFu_tend : Tendsto Fu atTop (𝓝 FuLim) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => Function.uncurry (u n))
      (fun n => (hu n).1) (Function.uncurry U) hUproc.1).2 hu_tend
  obtain ⟨e, he⟩ := SectionIsometry.sections μ P
  let Fve : ℕ → Lp (Lp ℝ 2 P) 2 μ := fun n => e (Fv n)
  let FvLe : Lp (Lp ℝ 2 P) 2 μ := e FvLim
  let Fue : ℕ → Lp (Lp ℝ 2 P) 2 μ := fun n => e (Fu n)
  let FuLe : Lp (Lp ℝ 2 P) 2 μ := e FuLim
  have hFve_tend : Tendsto Fve atTop (𝓝 FvLe) :=
    (e.continuous.tendsto FvLim).comp hFv_tend
  have hFue_tend : Tendsto Fue atTop (𝓝 FuLe) :=
    (e.continuous.tendsto FuLim).comp hFu_tend
  have hFve_im : TendstoInMeasure μ (fun n t => (Fve n : T → Lp ℝ 2 P) t) atTop
      (FvLe : T → Lp ℝ 2 P) := tendstoInMeasure_of_tendsto_Lp hFve_tend
  obtain ⟨ns1, hns1_mono, hns1_ae⟩ := hFve_im.exists_seq_tendsto_ae
  have hFue_tend1 : Tendsto (fun k => Fue (ns1 k)) atTop (𝓝 FuLe) :=
    hFue_tend.comp hns1_mono.tendsto_atTop
  have hFue_im1 : TendstoInMeasure μ (fun k t => (Fue (ns1 k) : T → Lp ℝ 2 P) t) atTop
      (FuLe : T → Lp ℝ 2 P) := tendstoInMeasure_of_tendsto_Lp hFue_tend1
  obtain ⟨ns2, hns2_mono, hns2_ae⟩ := hFue_im1.exists_seq_tendsto_ae
  let ns : ℕ → ℕ := fun k => ns1 (ns2 k)
  have hns_mono : StrictMono ns := hns1_mono.comp hns2_mono
  have hFve_ns_ae : ∀ᵐ t ∂μ, Tendsto (fun k => (Fve (ns k) : T → Lp ℝ 2 P) t) atTop
      (𝓝 ((FvLe : T → Lp ℝ 2 P) t)) := by
    filter_upwards [hns1_ae] with t ht
    exact ht.comp hns2_mono.tendsto_atTop
  have hFue_ns_ae : ∀ᵐ t ∂μ, Tendsto (fun k => (Fue (ns k) : T → Lp ℝ 2 P) t) atTop
      (𝓝 ((FuLe : T → Lp ℝ 2 P) t)) := hns2_ae
  have hv_sec (n : ℕ) : ∀ᵐ t ∂μ, (fun ω ↦ v n t ω) =ᵐ[P] (Fve n t : Ω → ℝ) := by
    filter_upwards [Measure.ae_ae_of_ae_prod (μ := μ) (ν := P) (hv n).1.coeFn_toLp, he (Fv n)]
      with t h1 h2
    filter_upwards [h1, h2] with ω h1ω h2ω
    have h1' : v n t ω = Fv n (t, ω) := by simpa [Function.uncurry] using h1ω.symm
    have h2' : Fv n (t, ω) = Fve n t ω := by simpa [Fve] using h2ω
    exact h1'.trans h2'
  have hu_sec (n : ℕ) : ∀ᵐ t ∂μ, (fun ω ↦ u n t ω) =ᵐ[P] (Fue n t : Ω → ℝ) := by
    filter_upwards [Measure.ae_ae_of_ae_prod (μ := μ) (ν := P) (hu n).1.coeFn_toLp, he (Fu n)]
      with t h1 h2
    filter_upwards [h1, h2] with ω h1ω h2ω
    have h1' : u n t ω = Fu n (t, ω) := by simpa [Function.uncurry] using h1ω.symm
    have h2' : Fu n (t, ω) = Fue n t ω := by simpa [Fue] using h2ω
    exact h1'.trans h2'
  have hV_sec : ∀ᵐ t ∂μ, (fun ω ↦ V t ω) =ᵐ[P] (FvLe t : Ω → ℝ) := by
    filter_upwards [Measure.ae_ae_of_ae_prod (μ := μ) (ν := P) hVproc.1.coeFn_toLp, he FvLim]
      with t h1 h2
    filter_upwards [h1, h2] with ω h1ω h2ω
    have h1' : V t ω = FvLim (t, ω) := by simpa [Function.uncurry] using h1ω.symm
    have h2' : FvLim (t, ω) = FvLe t ω := by simpa [FvLe] using h2ω
    exact h1'.trans h2'
  have hU_sec : ∀ᵐ t ∂μ, (fun ω ↦ U t ω) =ᵐ[P] (FuLe t : Ω → ℝ) := by
    filter_upwards [Measure.ae_ae_of_ae_prod (μ := μ) (ν := P) hUproc.1.coeFn_toLp, he FuLim]
      with t h1 h2
    filter_upwards [h1, h2] with ω h1ω h2ω
    have h1' : U t ω = FuLim (t, ω) := by simpa [Function.uncurry] using h1ω.symm
    have h2' : FuLim (t, ω) = FuLe t ω := by simpa [FuLe] using h2ω
    exact h1'.trans h2'
  have hU_mem_ae : ∀ᵐ t ∂μ, MemLp (U t) 2 P := by
    filter_upwards [hU_sec] with t ht
    exact (Lp.memLp (FuLe t)).ae_eq ht.symm
  have hGood : ∀ᵐ t ∂μ,
      (∀ n, (fun ω ↦ v n t ω) =ᵐ[P] (Fve n t : Ω → ℝ)) ∧
      (∀ n, (fun ω ↦ u n t ω) =ᵐ[P] (Fue n t : Ω → ℝ)) ∧
      (fun ω ↦ V t ω) =ᵐ[P] (FvLe t : Ω → ℝ) ∧
      (fun ω ↦ U t ω) =ᵐ[P] (FuLe t : Ω → ℝ) ∧
      MemLp (U t) 2 P ∧
      Tendsto (fun k => (Fve (ns k) : T → Lp ℝ 2 P) t) atTop
        (𝓝 ((FvLe : T → Lp ℝ 2 P) t)) ∧
      Tendsto (fun k => (Fue (ns k) : T → Lp ℝ 2 P) t) atTop
        (𝓝 ((FuLe : T → Lp ℝ 2 P) t)) := by
    have h1 : ∀ᵐ t ∂μ, ∀ n, (fun ω ↦ v n t ω) =ᵐ[P] (Fve n t : Ω → ℝ) := ae_all_iff.2 hv_sec
    have h2 : ∀ᵐ t ∂μ, ∀ n, (fun ω ↦ u n t ω) =ᵐ[P] (Fue n t : Ω → ℝ) := ae_all_iff.2 hu_sec
    filter_upwards [h1, h2, hV_sec, hU_sec, hU_mem_ae, hFve_ns_ae, hFue_ns_ae]
      with t ht1 ht2 ht3 ht4 ht5 ht6 ht7
    exact ⟨ht1, ht2, ht3, ht4, ht5, ht6, ht7⟩
  filter_upwards [hGood] with t ht
  rcases ht with ⟨hv_sec_t, hu_sec_t, hV_sec_t, hU_sec_t, hU_mem_t, hFve_t, hFue_t⟩
  have hv_conv : Tendsto (fun k => eLpNorm (fun ω ↦ v (ns k) t ω - V t ω) 2 P) atTop (𝓝 0) := by
    have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k => Fve (ns k) t) (FvLe t)).1 hFve_t
    refine hLp.congr' (Eventually.of_forall fun k => ?_)
    apply eLpNorm_congr_ae
    filter_upwards [hv_sec_t (ns k), hV_sec_t] with ω h1 h2
    simp only [Pi.sub_apply]
    rw [h1, h2]
  have hu_conv : Tendsto (fun k => eLpNorm (fun ω ↦ u (ns k) t ω - U t ω) 2 P) atTop (𝓝 0) := by
    have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k => Fue (ns k) t) (FuLe t)).1 hFue_t
    refine hLp.congr' (Eventually.of_forall fun k => ?_)
    apply eLpNorm_congr_ae
    filter_upwards [hu_sec_t (ns k), hU_sec_t] with ω h1 h2
    simp only [Pi.sub_apply]
    rw [h1, h2]
  have hproj_conv : Tendsto (fun k => eLpNorm (fun ω ↦
      (P[u (ns k) t | supportedGaussianMeasurableSpace μ ζ A] ω) * A.indicator 1 t -
      (P[U t | supportedGaussianMeasurableSpace μ ζ A] ω) * A.indicator 1 t) 2 P)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_conv
      (fun _ ↦ zero_le) (fun k => ?_)
    have hcond_sub :
        eLpNorm (fun ω ↦ P[u (ns k) t | supportedGaussianMeasurableSpace μ ζ A] ω -
            P[U t | supportedGaussianMeasurableSpace μ ζ A] ω) 2 P ≤
          eLpNorm (fun ω ↦ u (ns k) t ω - U t ω) 2 P := by
      have hce : P[(u (ns k) t) - (U t) | supportedGaussianMeasurableSpace μ ζ A] =ᵐ[P]
          P[u (ns k) t | supportedGaussianMeasurableSpace μ ζ A] -
            P[U t | supportedGaussianMeasurableSpace μ ζ A] :=
        condExp_sub (μ := P) (m := supportedGaussianMeasurableSpace μ ζ A)
          ((hu_mem (ns k) t).integrable one_le_two) (hU_mem_t.integrable one_le_two)
      calc
        eLpNorm (fun ω ↦ P[u (ns k) t | supportedGaussianMeasurableSpace μ ζ A] ω -
            P[U t | supportedGaussianMeasurableSpace μ ζ A] ω) 2 P
            = eLpNorm (P[(u (ns k) t) - (U t) |
                supportedGaussianMeasurableSpace μ ζ A]) 2 P := by
              apply eLpNorm_congr_ae
              filter_upwards [hce] with ω hω
              simp only [Pi.sub_apply] at hω ⊢
              exact hω.symm
        _ ≤ eLpNorm (fun ω ↦ u (ns k) t ω - U t ω) 2 P :=
              eLpNorm_condExp_le_eLpNorm _ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hfactor : (fun ω ↦
        (P[u (ns k) t | supportedGaussianMeasurableSpace μ ζ A] ω) * A.indicator 1 t -
        (P[U t | supportedGaussianMeasurableSpace μ ζ A] ω) * A.indicator 1 t) =
        fun ω ↦ (P[u (ns k) t | supportedGaussianMeasurableSpace μ ζ A] ω -
          P[U t | supportedGaussianMeasurableSpace μ ζ A] ω) * A.indicator 1 t := by
      funext ω
      ring
    rw [hfactor]
    calc
      eLpNorm (fun ω ↦ (P[u (ns k) t | supportedGaussianMeasurableSpace μ ζ A] ω -
          P[U t | supportedGaussianMeasurableSpace μ ζ A] ω) * A.indicator 1 t) 2 P
          ≤ eLpNorm (fun ω ↦ P[u (ns k) t | supportedGaussianMeasurableSpace μ ζ A] ω -
              P[U t | supportedGaussianMeasurableSpace μ ζ A] ω) 2 P := by
            have hmeas0 : AEStronglyMeasurable
                (fun ω ↦ (P[u (ns k) t | supportedGaussianMeasurableSpace μ ζ A] ω -
                  P[U t | supportedGaussianMeasurableSpace μ ζ A] ω) * A.indicator 1 t) P := by
              have hm1 := (stronglyMeasurable_condExp (μ := P)
                (m := supportedGaussianMeasurableSpace μ ζ A)
                (f := u (ns k) t)).mono hGm
              have hm2 := (stronglyMeasurable_condExp (μ := P)
                (m := supportedGaussianMeasurableSpace μ ζ A)
                (f := U t)).mono hGm
              exact (hm1.sub hm2).aestronglyMeasurable.mul_const _
            apply eLpNorm_mono hmeas0
            intro ω
            rw [norm_mul]
            have hc : ‖A.indicator (1 : T → ℝ) t‖ ≤ 1 := by
              by_cases htA : t ∈ A <;> simp [htA]
            have hmul := mul_le_mul_of_nonneg_left hc
              (norm_nonneg (P[u (ns k) t | supportedGaussianMeasurableSpace μ ζ A] ω -
                P[U t | supportedGaussianMeasurableSpace μ ζ A] ω))
            simpa using hmul
      _ ≤ eLpNorm (fun ω ↦ u (ns k) t ω - U t ω) 2 P := hcond_sub
  have hmiddle_zero (k : ℕ) :
      eLpNorm (fun ω ↦ v (ns k) t ω -
          (P[u (ns k) t | supportedGaussianMeasurableSpace μ ζ A] ω) * A.indicator 1 t) 2 P = 0 := by
    rw [eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
    filter_upwards [hv_eq (ns k) t] with ω hω
    rw [hω, sub_self]
    rfl
  have hconst_le (k : ℕ) :
      eLpNorm (fun ω ↦ V t ω -
          (P[U t | supportedGaussianMeasurableSpace μ ζ A] ω) * A.indicator 1 t) 2 P ≤
        eLpNorm (fun ω ↦ V t ω - v (ns k) t ω) 2 P +
        eLpNorm (fun ω ↦ (P[u (ns k) t | supportedGaussianMeasurableSpace μ ζ A] ω) *
            A.indicator 1 t -
          (P[U t | supportedGaussianMeasurableSpace μ ζ A] ω) * A.indicator 1 t) 2 P := by
    have hfun : (fun ω ↦ V t ω -
        (P[U t | supportedGaussianMeasurableSpace μ ζ A] ω) * A.indicator 1 t) =
        (fun ω ↦ V t ω - v (ns k) t ω) +
        (fun ω ↦ v (ns k) t ω -
          (P[u (ns k) t | supportedGaussianMeasurableSpace μ ζ A] ω) * A.indicator 1 t) +
        (fun ω ↦ (P[u (ns k) t | supportedGaussianMeasurableSpace μ ζ A] ω) * A.indicator 1 t -
          (P[U t | supportedGaussianMeasurableSpace μ ζ A] ω) * A.indicator 1 t) := by
      funext ω
      simp only [Pi.add_apply]
      ring
    rw [hfun]
    calc
      eLpNorm ((fun ω ↦ V t ω - v (ns k) t ω) +
          (fun ω ↦ v (ns k) t ω -
            (P[u (ns k) t | supportedGaussianMeasurableSpace μ ζ A] ω) * A.indicator 1 t) +
          (fun ω ↦ (P[u (ns k) t | supportedGaussianMeasurableSpace μ ζ A] ω) * A.indicator 1 t -
            (P[U t | supportedGaussianMeasurableSpace μ ζ A] ω) * A.indicator 1 t)) 2 P
          ≤ eLpNorm ((fun ω ↦ V t ω - v (ns k) t ω) +
              (fun ω ↦ v (ns k) t ω -
                (P[u (ns k) t | supportedGaussianMeasurableSpace μ ζ A] ω) *
                  A.indicator 1 t)) 2 P +
            eLpNorm (fun ω ↦ (P[u (ns k) t | supportedGaussianMeasurableSpace μ ζ A] ω) *
                A.indicator 1 t -
              (P[U t | supportedGaussianMeasurableSpace μ ζ A] ω) * A.indicator 1 t) 2 P :=
            eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      _ ≤ (eLpNorm (fun ω ↦ V t ω - v (ns k) t ω) 2 P +
            eLpNorm (fun ω ↦ v (ns k) t ω -
              (P[u (ns k) t | supportedGaussianMeasurableSpace μ ζ A] ω) *
                A.indicator 1 t) 2 P) +
            eLpNorm (fun ω ↦ (P[u (ns k) t | supportedGaussianMeasurableSpace μ ζ A] ω) *
                A.indicator 1 t -
              (P[U t | supportedGaussianMeasurableSpace μ ζ A] ω) * A.indicator 1 t) 2 P := by
            gcongr
            exact eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      _ = eLpNorm (fun ω ↦ V t ω - v (ns k) t ω) 2 P +
            eLpNorm (fun ω ↦ (P[u (ns k) t | supportedGaussianMeasurableSpace μ ζ A] ω) *
                A.indicator 1 t -
              (P[U t | supportedGaussianMeasurableSpace μ ζ A] ω) * A.indicator 1 t) 2 P := by
            rw [hmiddle_zero k]
            simp
  have hVeql_zero : eLpNorm (fun ω ↦ V t ω -
      (P[U t | supportedGaussianMeasurableSpace μ ζ A] ω) * A.indicator 1 t) 2 P = 0 := by
    have hbound_tend : Tendsto (fun k =>
        eLpNorm (fun ω ↦ V t ω - v (ns k) t ω) 2 P +
        eLpNorm (fun ω ↦ (P[u (ns k) t | supportedGaussianMeasurableSpace μ ζ A] ω) *
            A.indicator 1 t -
          (P[U t | supportedGaussianMeasurableSpace μ ζ A] ω) * A.indicator 1 t) 2 P)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => eLpNorm (fun ω ↦ V t ω - v (ns k) t ω) 2 P) atTop (𝓝 0) := by
        have hneg : (fun k ↦ eLpNorm (fun ω ↦ V t ω - v (ns k) t ω) 2 P) =
            fun k ↦ eLpNorm (fun ω ↦ v (ns k) t ω - V t ω) 2 P := by
          funext k
          have hfun : (fun ω ↦ V t ω - v (ns k) t ω) =
              -(fun ω ↦ v (ns k) t ω - V t ω) := by
            funext ω
            simp only [Pi.neg_apply]
            ring
          rw [hfun, eLpNorm_neg]
        rw [hneg]
        exact hv_conv
      simpa using h1.add hproj_conv
    have hle := le_of_tendsto_of_tendsto tendsto_const_nhds hbound_tend
      (Eventually.of_forall fun k => hconst_le k)
    exact le_antisymm hle zero_le
  rw [eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)] at hVeql_zero
  filter_upwards [hVeql_zero] with ω hω
  exact sub_eq_zero.mp hω

end

end Kallenberg.Internal.MalliavinCalculus
