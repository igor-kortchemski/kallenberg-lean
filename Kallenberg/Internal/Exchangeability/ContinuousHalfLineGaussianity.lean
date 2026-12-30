/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.GaussianProcesses
public import Kallenberg.Brownian.PathProperties
public import Kallenberg.Internal.Brownian.GaussianProcesses
public import Kallenberg.Internal.Brownian.GaussianIndependentIncrements
public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Internal.Exchangeability.BridgePaths
public import Kallenberg.Internal.Exchangeability.BridgeRationalExtension
public import Kallenberg.Internal.Exchangeability.ConditionalProductLaws
public import Kallenberg.Internal.Exchangeability.GaussianDriverChecks
public import Kallenberg.Internal.Exchangeability.MixedLevyProcesses
public import Kallenberg.Internal.Exchangeability.IncrementSymmetryChecks
public import Kallenberg.Internal.FunctionalConvergence.TransferSequenceGluing
public import Kallenberg.Internal.LevyProcesses.ConvergenceInMeasure
public import Kallenberg.Internal.LevyProcesses.EuclideanLine
public import Kallenberg.Internal.LevyProcesses.RationalTimes
public import Mathlib.Probability.IdentDistribIndep
public import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # Auxiliary results: continuous exchangeable processes on the half-line

* `isExchangeableProcess_iff_exists_isBrownianReal_of_continuous`: a real process on `ℝ≥0` with
  continuous paths is exchangeable iff it is of the form `α t + σ B_t`, for a Brownian motion `B`
  independent of `(α, σ)`. By Bühlmann's theorem, an exchangeable process is a mixture of Lévy
  processes. Almost all of these have continuous paths, so they are Gaussian, with the drift and the
  variance of their value at the time `1`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.LevyProcesses
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Exchangeability

/-! ### A Brownian motion is exchangeable -/

private lemma isExchangeableProcess_of_isBrownianReal {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    IsExchangeableProcess B P := by
  have hBm (t : ℝ≥0) : AEMeasurable (B t) P := hB.toIsPreBrownianReal.aemeasurable t
  have hBc (t : ℝ≥0) : TendstoInMeasure P B (𝓝 t) (B t) :=
    tendstoInMeasure_of_ae_tendsto hBm (hB.cont.mono fun _ hω ↦ hω.tendsto t)
  have hL : IsLevyProcess B P := ⟨hB.eval_zero_ae_eq_zero,
    Kallenberg.Internal.Brownian.hasStationaryIncrements_of_isPreBrownianReal hB.toIsPreBrownianReal, hB.hasIndepIncrements, hBc⟩
  refine ⟨hL.zero, hBc, fun n s t h hst ↦ ?_⟩
  have hinc := iIndepFun_increments_of_isLevyProcess hL hst
  rintro _ ⟨π, rfl⟩ _ ⟨π', rfl⟩
  exact IdentDistrib.pi (fun i ↦ hinc.2 (π i) (π' i)) (hinc.1.precomp π.injective) (hinc.1.precomp π'.injective)

/-! ### Continuous Lévy processes -/

private lemma eq_mul_one_of_continuous_additive {f : ℝ≥0 → ℝ}
    (hf0 : f 0 = 0) (hadd : ∀ s t : ℝ≥0, f (s + t) = f s + f t) (hf : Continuous f) :
    ∀ t : ℝ≥0, f t = (t : ℝ) * f 1 := by
  have hnsmul : ∀ (n : ℕ) (x : ℝ≥0), f ((n : ℝ≥0) * x) = (n : ℝ) * f x := by
    intro n
    induction n with
    | zero =>
        intro x
        simp [hf0]
    | succ n ih =>
        intro x
        rw [Nat.cast_succ, add_mul, one_mul, hadd, ih x]
        push_cast
        ring
  have hq : ∀ q : ℚ≥0, f (q : ℝ≥0) = ((q : ℝ≥0) : ℝ) * f 1 := by
    intro q
    have hd : (q.den : ℝ≥0) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have hdR : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have hmul : (q.den : ℝ≥0) * (q : ℝ≥0) = (q.num : ℝ≥0) := by
      rw [Kallenberg.Internal.LevyProcesses.nnratCast_eq_mul_inv q]
      rw [← mul_assoc, mul_comm (q.den : ℝ≥0) (q.num : ℝ≥0), mul_assoc,
        mul_inv_cancel₀ hd, mul_one]
    have h1 := hnsmul q.den (q : ℝ≥0)
    rw [hmul] at h1
    have hnum : f (q.num : ℝ≥0) = (q.num : ℝ) * f 1 := by
      have := hnsmul q.num 1
      simpa [mul_one, one_mul] using this
    rw [hnum] at h1
    have hqR : ((q : ℝ≥0) : ℝ) = (q.num : ℝ) * (q.den : ℝ)⁻¹ := by
      have h := congrArg (fun x : ℝ≥0 => (x : ℝ))
        (Kallenberg.Internal.LevyProcesses.nnratCast_eq_mul_inv q)
      simpa [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast] using h
    calc
      f (q : ℝ≥0) = (q.den : ℝ)⁻¹ * ((q.den : ℝ) * f (q : ℝ≥0)) := by
        field_simp [hdR]
      _ = (q.den : ℝ)⁻¹ * ((q.num : ℝ) * f 1) := by rw [← h1]
      _ = ((q.num : ℝ) * (q.den : ℝ)⁻¹) * f 1 := by ring
      _ = ((q : ℝ≥0) : ℝ) * f 1 := by rw [hqR]
  intro t
  have hqseq : Tendsto (fun k : ℕ => f (ratSeq t k : ℝ≥0)) atTop (𝓝 (f t)) :=
    (hf.tendsto t).comp (tendsto_ratSeq t)
  have hlim : Tendsto (fun k : ℕ => ((ratSeq t k : ℝ≥0) : ℝ) * f 1) atTop
      (𝓝 ((t : ℝ) * f 1)) :=
    (tendsto_coe_ratSeq t).mul tendsto_const_nhds
  have heq : (fun k : ℕ => f (ratSeq t k : ℝ≥0)) =
      fun k : ℕ => ((ratSeq t k : ℝ≥0) : ℝ) * f 1 := by
    funext k
    exact hq (ratSeq t k)
  rw [heq] at hqseq
  exact tendsto_nhds_unique hqseq hlim

/-- An enumeration of the nonnegative rational numbers. -/
private noncomputable def denseRat : ℕ → ℚ≥0 := Classical.choose (exists_surjective_nat ℚ≥0)

private lemma denseRat_dense : DenseRange (fun n ↦ (denseRat n : ℝ≥0)) := by
  have h : Function.Surjective denseRat := Classical.choose_spec (exists_surjective_nat ℚ≥0)
  have h1 := denseRange_nnratCast
  unfold DenseRange at h1 ⊢
  rw [← h.range_comp fun q : ℚ≥0 ↦ (q : ℝ≥0)] at h1
  exact h1

private lemma isGaussianProcess_prod_const_one {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Θ → ℝ} (hWm : ∀ t, Measurable (W t))
    (hWg : IsGaussianProcess W P) :
    IsGaussianProcess (fun (t : ℝ≥0) (θ : Θ) ↦ ((1 : ℝ), W t θ)) P := by
  refine ⟨fun J ↦ ?_⟩
  let Wres : Θ → J → ℝ := fun θ ↦ J.restrict (W · θ)
  have hWres : Measurable Wres := measurable_pi_iff.2 fun i ↦ hWm (i : ℝ≥0)
  let ν : Measure (J → ℝ) := P.map Wres
  have hν : IsGaussian ν := by simpa [ν] using (hWg.hasGaussianLaw J).isGaussian_map
  let c : J → ℝ × ℝ := fun _ ↦ (1, 0)
  let L : (J → ℝ) →L[ℝ] (J → ℝ × ℝ) :=
    { toFun := fun x i ↦ (0, x i)
      map_add' := by
        intro x y
        funext i
        exact Prod.ext (by simp) (by simp [Pi.add_apply])
      map_smul' := by
        intro r x
        funext i
        exact Prod.ext (by simp) (by simp [Pi.smul_apply]) }
  have hL : Measurable L := L.continuous.measurable
  have h1 : IsGaussian (ν.map L) := isGaussian_map_of_measurable hL
  have h2 : IsGaussian ((ν.map L).map (fun y ↦ c + y)) := inferInstance
  have htrans : Measurable fun y : J → ℝ × ℝ ↦ c + y := measurable_const.add measurable_id
  have hfun : (fun θ : Θ ↦ J.restrict (fun t : ℝ≥0 ↦ ((1 : ℝ), W t θ))) =
      (fun y : J → ℝ × ℝ ↦ c + y) ∘ L ∘ Wres := by
    funext θ i
    simp [L, c, Wres]
  have heq : P.map (fun θ : Θ ↦ J.restrict (fun t : ℝ≥0 ↦ ((1 : ℝ), W t θ))) =
      (ν.map L).map (fun y ↦ c + y) := by
    calc
      P.map (fun θ : Θ ↦ J.restrict (fun t : ℝ≥0 ↦ ((1 : ℝ), W t θ)))
          = P.map ((fun y : J → ℝ × ℝ ↦ c + y) ∘ L ∘ Wres) := by rw [hfun]
      _ = (P.map (L ∘ Wres)).map (fun y : J → ℝ × ℝ ↦ c + y) :=
            (Measure.map_map htrans (hL.comp hWres)).symm
      _ = (ν.map L).map (fun y : J → ℝ × ℝ ↦ c + y) := by
            rw [(Measure.map_map hL hWres).symm]
  refine ⟨?_, ?_⟩
  · have hm : Measurable (fun θ : Θ ↦ J.restrict (fun t : ℝ≥0 ↦ ((1 : ℝ), W t θ))) :=
      (Finset.measurable_restrict J).comp
        (measurable_pi_iff.2 fun t ↦ measurable_const.prodMk (hWm t))
    exact hm.aemeasurable
  · change IsGaussian (P.map (fun θ : Θ ↦ J.restrict (fun t : ℝ≥0 ↦ ((1 : ℝ), W t θ))))
    rw [heq]
    exact h2

private lemma isGaussianProcess_const_add_mul {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Θ → ℝ} (hWm : ∀ t, Measurable (W t))
    (hWg : IsGaussianProcess W P) (a0 s0 : ℝ) :
    IsGaussianProcess (fun (t : ℝ≥0) (θ : Θ) ↦ a0 * (t : ℝ) + s0 * W t θ) P := by
  have hpair := isGaussianProcess_prod_const_one hWm hWg
  let L : ℝ≥0 → (ℝ × ℝ) →L[ℝ] ℝ := fun t ↦
    { toFun := fun p ↦ a0 * (t : ℝ) * p.1 + s0 * p.2
      map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add]; ring
      map_smul' := by
        intro r x
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
        ring
      cont := by fun_prop }
  have h := hpair.comp_left L
  refine h.congr (fun t ↦ ae_of_all _ fun θ ↦ ?_)
  simp [L]

private abbrev Line : Type := EuclideanSpace ℝ (Fin 1)

private abbrev PathLine : Type := ℝ≥0 → EuclideanSpace ℝ (Fin 1)

private abbrev DriverSpace : Type := ℝ × ℝ × C(ℝ≥0, ℝ)

private noncomputable def condMean (ν : Measure PathLine) : ℝ :=
  (∫⁻ x, ENNReal.ofReal ((x 1) 0) ∂ν).toReal -
    (∫⁻ x, ENNReal.ofReal (-(x 1) 0) ∂ν).toReal

private noncomputable def condVar (ν : Measure PathLine) : ℝ :=
  ENNReal.toReal (∫⁻ x, ENNReal.ofReal (((x 1) 0 - condMean ν) ^ 2) ∂ν)

private noncomputable def condSd (ν : Measure PathLine) : ℝ := Real.sqrt (condVar ν)

private theorem exists_identDistrib_gaussian_of_isLevyProcess
    (μ : Measure PathLine) [IsProbabilityMeasure μ]
    (hZ : IsLevyProcess (fun (t : ℝ≥0) (x : PathLine) ↦ x t) μ)
    (hgood : μ {x : PathLine | IsRatUniformContinuous (fun q : ℚ≥0 ↦ x (q : ℝ≥0))} = 1)
    {Θ : Type*} [MeasurableSpace Θ] (P_W : Measure Θ) [IsProbabilityMeasure P_W]
    (W : ℝ≥0 → Θ → ℝ) (hW : IsBrownianReal W P_W) (hWm : ∀ t, Measurable (W t)) :
    IdentDistrib (fun (x : PathLine) (n : ℕ) ↦ (x (denseRat n : ℝ≥0)) 0)
      (fun θ (n : ℕ) ↦ condMean μ * ((denseRat n : ℝ≥0) : ℝ) +
        condSd μ * W (denseRat n : ℝ≥0) θ) μ P_W := by
  let Z : ℝ≥0 → PathLine → Line := fun t x ↦ x t
  have hZm : ∀ t, Measurable (Z t) := fun t ↦ measurable_pi_apply t
  let a0 : ℝ := condMean μ
  let s0 : ℝ := condSd μ
  let Y : ℝ≥0 → PathLine → Line := fun t x ↦ extendRat (fun q : ℚ≥0 ↦ Z (q : ℝ≥0) x) t
  have hratMeas : Measurable fun (x : PathLine) (q : ℚ≥0) ↦ Z (q : ℝ≥0) x :=
    measurable_pi_iff.2 fun q ↦ hZm (q : ℝ≥0)
  have hYm : ∀ t, Measurable (Y t) := fun t ↦
    (measurable_extendRat (E := Line) t).comp hratMeas
  have hAmeas : MeasurableSet {x : PathLine | IsRatUniformContinuous (fun q : ℚ≥0 ↦ Z (q : ℝ≥0) x)} :=
    measurableSet_isRatUniformContinuous.preimage hratMeas
  have hAae : ∀ᵐ x ∂μ, IsRatUniformContinuous (fun q : ℚ≥0 ↦ Z (q : ℝ≥0) x) := by
    change {x : PathLine | IsRatUniformContinuous (fun q : ℚ≥0 ↦ Z (q : ℝ≥0) x)} ∈ ae μ
    rw [mem_ae_iff_prob_eq_one hAmeas]
    exact hgood
  have hYcont : ∀ᵐ x ∂μ, Continuous fun t ↦ Y t x := by
    filter_upwards [hAae] with x hx
    exact continuous_extendRat hx
  have hrat_eq (q : ℚ≥0) : Y (q : ℝ≥0) =ᵐ[μ] Z (q : ℝ≥0) := by
    filter_upwards [hAae] with x hx
    exact extendRat_coe hx q
  have hYver : ∀ t : ℝ≥0, Y t =ᵐ[μ] Z t := by
    intro t
    have hseqZ : TendstoInMeasure μ (fun k x ↦ Z ((ratSeq t k : ℝ≥0)) x) atTop (Z t) :=
      (hZ.tendstoInMeasure t).comp (tendsto_ratSeq t)
    have hseqY : TendstoInMeasure μ (fun k x ↦ Y (ratSeq t k : ℝ≥0) x) atTop (Y t) := by
      have hae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ Y (ratSeq t k : ℝ≥0) x) atTop (𝓝 (Y t x)) := by
        filter_upwards [hAae] with x hx
        have hconv := tendsto_extendRat (E := Line) hx t
        have heq : (fun k ↦ Y (ratSeq t k : ℝ≥0) x) =
            fun k ↦ Z (ratSeq t k : ℝ≥0) x := by
          funext k
          exact extendRat_coe hx (ratSeq t k)
        simpa [Y, heq] using hconv
      exact Kallenberg.Internal.LevyProcesses.tendstoInMeasure_of_ae_tendsto
        (fun k ↦ (hYm _).aemeasurable) hae
    have hseqZ' : TendstoInMeasure μ (fun k x ↦ Y (ratSeq t k : ℝ≥0) x) atTop (Z t) :=
      hseqZ.congr (fun k ↦ (hrat_eq (ratSeq t k)).symm) (Filter.EventuallyEq.refl (ae μ) (Z t))
    exact tendstoInMeasure_ae_unique hseqY hseqZ'
  have hYzero : ∀ᵐ x ∂μ, Y 0 x = 0 := by
    filter_upwards [hYver 0, hZ.zero] with x h1 h2
    rw [h1]
    exact h2
  have hYindep : HasIndepIncrements Y μ := by
    intro n τ hτ
    have hcongr : ∀ i : Fin n, (fun x ↦ Y (τ i.succ) x - Y (τ i.castSucc) x) =ᵐ[μ]
        fun x ↦ Z (τ i.succ) x - Z (τ i.castSucc) x := fun i ↦
      (hYver _).sub (hYver _)
    exact (iIndepFun_congr hcongr).2 (hZ.hasIndepIncrements n τ hτ)
  obtain ⟨hYgauss, b, aM, hbcont, hacont, hapos, hincrLaw⟩ :=
    Kallenberg.isGaussianWithIncrementLaws_of_hasIndepIncrements hYm hYzero hYcont hYindep
  let b0 : ℝ≥0 → Line := fun t ↦ b t - b 0
  let A0 : ℝ≥0 → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ aM t - aM 0
  have hb0_cont : Continuous b0 := hbcont.sub continuous_const
  have hA0_cont : Continuous A0 := hacont.sub continuous_const
  have hb0_0 : b0 0 = 0 := by simp [b0]
  have hA0_0 : A0 0 = 0 := by simp [A0]
  have hA0_psd (s t : ℝ≥0) (hst : s ≤ t) : (A0 t - A0 s).PosSemidef := by
    have heq : A0 t - A0 s = aM t - aM s := by
      simp only [A0]
      abel
    rw [heq]
    exact hapos s t hst
  have hYstat : HasStationaryIncrements Y μ := by
    intro s t h
    have hsub_ae (u v : ℝ≥0) : (fun x ↦ Y u x - Y v x) =ᵐ[μ]
        fun x ↦ Z u x - Z v x := (hYver u).sub (hYver v)
    have h1 : IdentDistrib (fun x ↦ Y (s + h) x - Y s x)
        (fun x ↦ Z (s + h) x - Z s x) μ μ :=
      IdentDistrib.of_ae_eq ((hYm (s + h)).sub (hYm s)).aemeasurable (hsub_ae (s + h) s)
    have h2 : IdentDistrib (fun x ↦ Y (t + h) x - Y t x)
        (fun x ↦ Z (t + h) x - Z t x) μ μ :=
      IdentDistrib.of_ae_eq ((hYm (t + h)).sub (hYm t)).aemeasurable (hsub_ae (t + h) t)
    exact h1.trans ((hZ.hasStationaryIncrements s t h).trans h2.symm)
  have hLaw_eq (s t : ℝ≥0) (hst : s < t) :
      multivariateGaussian (b0 t - b0 s) (A0 t - A0 s) =
        multivariateGaussian (b0 (t - s)) (A0 (t - s)) := by
    have hN1 : HasLaw (fun x ↦ Y t x - Y s x)
        (multivariateGaussian (b t - b s) (aM t - aM s)) μ := hincrLaw s t hst
    have hN2 : HasLaw (fun x ↦ Y (t - s) x - Y 0 x)
        (multivariateGaussian (b (t - s) - b 0) (aM (t - s) - aM 0)) μ :=
      hincrLaw 0 (t - s) (tsub_pos_of_lt hst)
    have hsame : IdentDistrib (fun x ↦ Y t x - Y s x)
        (fun x ↦ Y (t - s) x - Y 0 x) μ μ := by
      have h := hYstat s 0 (t - s)
      have hsadd : s + (t - s) = t := add_tsub_cancel_of_le hst.le
      simpa [hsadd] using h
    have hN2a : HasLaw (fun x ↦ Y t x - Y s x)
        (multivariateGaussian (b (t - s) - b 0) (aM (t - s) - aM 0)) μ :=
      ⟨(hYm t |>.sub (hYm s)).aemeasurable, by
        rw [hsame.map_eq, hN2.map_eq]⟩
    have hEq := hN1.map_eq.symm.trans hN2a.map_eq
    convert hEq using 2 <;> simp [b0, A0]
  have hmean_eq (s t : ℝ≥0) (hst : s < t) : b0 t - b0 s = b0 (t - s) := by
    have hEq := hLaw_eq s t hst
    have h := congrArg (fun ν : Measure Line ↦ ∫ z, z ∂ν) hEq
    have h1 : (∫ z, z ∂multivariateGaussian (b0 t - b0 s) (A0 t - A0 s)) = b0 t - b0 s :=
      integral_id_multivariateGaussian
    have h2 : (∫ z, z ∂multivariateGaussian (b0 (t - s)) (A0 (t - s))) = b0 (t - s) :=
      integral_id_multivariateGaussian
    rw [h1, h2] at h
    exact h
  have hvar_eq (s t : ℝ≥0) (hst : s < t) :
      (A0 t - A0 s) 0 0 = (A0 (t - s)) 0 0 := by
    have hEq := hLaw_eq s t hst
    have hPSD1 : (A0 t - A0 s).PosSemidef := hA0_psd s t hst.le
    have hPSD2 : (A0 (t - s)).PosSemidef := by simpa [hA0_0] using hA0_psd 0 (t - s) zero_le
    have hcoord : gaussianReal ((b0 t - b0 s) 0) ((A0 t - A0 s) 0 0).toNNReal =
        gaussianReal ((b0 (t - s)) 0) ((A0 (t - s)) 0 0).toNNReal := by
      have h1 := (measurePreserving_eval_multivariateGaussian (μ := b0 t - b0 s) hPSD1 (i := 0)).map_eq
      have h2 := (measurePreserving_eval_multivariateGaussian (μ := b0 (t - s)) hPSD2 (i := 0)).map_eq
      rw [← h1, ← h2, hEq]
    have hnn := (gaussianReal_ext_iff.mp hcoord).2
    have hd1 : 0 ≤ (A0 t - A0 s) 0 0 := hPSD1.diag_nonneg
    have hd2 : 0 ≤ (A0 (t - s)) 0 0 := hPSD2.diag_nonneg
    have h := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hnn
    rw [Real.coe_toNNReal _ hd1, Real.coe_toNNReal _ hd2] at h
    exact h
  have hb0_add : ∀ s t : ℝ≥0, b0 (s + t) = b0 s + b0 t := by
    intro s t
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with ht0 | ht
    · subst ht0
      simp [hb0_0]
    · have h := hmean_eq s (s + t) (lt_add_of_pos_right s ht)
      rw [add_tsub_cancel_left] at h
      rw [sub_eq_iff_eq_add] at h
      simpa [add_comm] using h
  let V : ℝ≥0 → ℝ := fun t ↦ (A0 t) 0 0
  have hV0 : V 0 = 0 := by simp [V, A0]
  have hVadd : ∀ s t : ℝ≥0, V (s + t) = V s + V t := by
    intro s t
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with ht0 | ht
    · subst ht0
      simp [hV0]
    · have h := hvar_eq s (s + t) (lt_add_of_pos_right s ht)
      rw [add_tsub_cancel_left] at h
      have h' : V (s + t) - V s = V t := by
        simpa [V] using h
      rw [sub_eq_iff_eq_add] at h'
      simpa [add_comm] using h'
  have hVcont : Continuous V := by
    dsimp [V]
    exact (continuous_apply 0).comp ((continuous_apply 0).comp hA0_cont)
  have hV_lin (t : ℝ≥0) : V t = (t : ℝ) * V 1 :=
    eq_mul_one_of_continuous_additive hV0 hVadd hVcont t
  let m0 : ℝ≥0 → ℝ := fun t ↦ (b0 t) 0
  have hm0_cont : Continuous m0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp hb0_cont
  have hm0_add : ∀ s t : ℝ≥0, m0 (s + t) = m0 s + m0 t := by
    intro s t
    simp [m0, hb0_add s t]
  have hm0_0 : m0 0 = 0 := by simp [m0, hb0_0]
  have hm0_lin (t : ℝ≥0) : m0 t = (t : ℝ) * m0 1 :=
    eq_mul_one_of_continuous_additive hm0_0 hm0_add hm0_cont t
  let Yr : ℝ≥0 → PathLine → ℝ := fun t x ↦ (Y t x) 0
  have hYr_gauss : IsGaussianProcess Yr μ :=
    hYgauss.comp_left (fun _ ↦ EuclideanSpace.proj (𝕜 := ℝ) 0)
  have hYr_meas (t : ℝ≥0) : Measurable (Yr t) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp (hYm t)
  have hLawYr (t : ℝ≥0) (ht : 0 < t) :
      HasLaw (Yr t) (gaussianReal (m0 t) ((V t).toNNReal)) μ := by
    have hconv : (fun x ↦ Y t x) =ᵐ[μ] (fun x ↦ Y t x - Y 0 x) := by
      filter_upwards [hYzero] with x hx
      simp [hx]
    have hbase : HasLaw (fun x ↦ Y t x) (multivariateGaussian (b0 t) (A0 t)) μ := by
      have h := (hincrLaw 0 t ht).congr hconv
      simpa [b0, A0] using h
    have hPSD : (A0 t).PosSemidef := by simpa [A0] using hapos 0 t (zero_le : (0 : ℝ≥0) ≤ t)
    have hcomp : HasLaw (fun x ↦ (Y t x) 0)
        ((multivariateGaussian (b0 t) (A0 t)).map (fun z : Line ↦ z 0)) μ := by
      refine ⟨?_, ?_⟩
      · exact (show Measurable fun z : Line ↦ z 0 by fun_prop).comp_aemeasurable hbase.aemeasurable
      · rw [← hbase.map_eq]
        change μ.map ((fun z : Line ↦ z 0) ∘ Y t) = (μ.map (Y t)).map (fun z : Line ↦ z 0)
        rw [Measure.map_map (g := fun z : Line ↦ z 0) (f := Y t)
          (by fun_prop : Measurable fun z : Line ↦ z 0) (hYm t)]
    have hmap := (measurePreserving_eval_multivariateGaussian (μ := b0 t) hPSD (i := 0)).map_eq
    rw [hmap] at hcomp
    simpa [Yr, m0, V] using hcomp
  have hrat1ae : ∀ᵐ x ∂μ, Y 1 x = Z 1 x := by
    filter_upwards [hrat_eq (1 : ℚ≥0)] with x hx
    simpa using hx
  have hrat1 : Yr 1 =ᵐ[μ] fun x : PathLine ↦ (x 1) 0 := by
    filter_upwards [hrat1ae] with x hx
    exact congrArg (fun z : Line ↦ z 0) hx
  have hYr_int : Integrable (Yr 1) μ :=
    (hYr_gauss.hasGaussianLaw_eval 1).memLp_two.integrable one_le_two
  have hg_int : Integrable (fun x : PathLine ↦ (x 1) 0) μ := hYr_int.congr hrat1
  have hcondMean : condMean μ = ∫ x : PathLine, (x 1) 0 ∂μ :=
    (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg_int).symm
  have hm0_1 : m0 1 = a0 := by
    have h1 : ∫ x, Yr 1 x ∂μ = m0 1 := by
      rw [(hLawYr 1 (by norm_num)).integral_eq, integral_id_gaussianReal]
    have h2 : ∫ x, Yr 1 x ∂μ = ∫ x : PathLine, (x 1) 0 ∂μ :=
      integral_congr_ae hrat1
    exact h1.symm.trans (h2.trans hcondMean.symm)
  have hmeanYr (t : ℝ≥0) : ∫ x, Yr t x ∂μ = (t : ℝ) * a0 := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with ht0 | ht
    · subst ht0
      have hzero : Yr 0 =ᵐ[μ] fun _ : PathLine ↦ (0 : ℝ) := by
        filter_upwards [hYzero] with x hx
        simp [Yr, hx]
      rw [integral_congr_ae hzero, integral_zero]
      simp
    · have hlaw := hLawYr t ht
      rw [hlaw.integral_eq, integral_id_gaussianReal]
      rw [hm0_lin t, hm0_1]
  have hV1_nonneg : 0 ≤ V 1 := by
    have hpsd : (A0 1).PosSemidef := by simpa [hA0_0] using hA0_psd 0 1 zero_le
    have h : 0 ≤ (A0 1) 0 0 := hpsd.diag_nonneg
    simpa [V] using h
  have hVarYr1 : Var[Yr 1; μ] = V 1 := by
    have ht1 : (0 : ℝ≥0) < 1 := by norm_num
    have hlaw := hLawYr 1 ht1
    have h := hlaw.variance_eq
    rw [variance_id_gaussianReal, Real.coe_toNNReal _ hV1_nonneg] at h
    exact h
  have hcondVar : condVar μ = Var[fun x : PathLine ↦ (x 1) 0; μ] := by
    rw [condVar, variance, evariance, ← hcondMean]
    congr 1
    apply lintegral_congr
    intro x
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hV1_eq_s0sq : V 1 = s0 ^ 2 := by
    have hV1_cond : V 1 = condVar μ :=
      (hVarYr1.symm.trans (variance_congr hrat1)).trans hcondVar.symm
    have hcondVar_nonneg : 0 ≤ condVar μ := by
      rw [hcondVar]
      exact variance_nonneg _ _
    rw [hV1_cond, show s0 = Real.sqrt (condVar μ) from rfl]
    exact (Real.sq_sqrt hcondVar_nonneg).symm
  have hVt_nonneg (t : ℝ≥0) : 0 ≤ V t := by
    have hpsd : (A0 t).PosSemidef := by simpa [hA0_0] using hA0_psd 0 t zero_le
    have h : 0 ≤ (A0 t) 0 0 := hpsd.diag_nonneg
    simpa [V] using h
  have hcovYr_self (t : ℝ≥0) : cov[Yr t, Yr t; μ] = (t : ℝ) * (s0 ^ 2) := by
    rw [covariance_self (hYr_meas t).aemeasurable]
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with ht0 | ht
    · subst ht0
      have hzero : Yr 0 =ᵐ[μ] fun _ : PathLine ↦ (0 : ℝ) := by
        filter_upwards [hYzero] with x hx
        simp [Yr, hx]
      rw [variance_congr hzero]
      change Var[(0 : PathLine → ℝ); μ] = (0 : ℝ) * (s0 ^ 2)
      rw [variance_zero]
      simp
    · have hlaw := hLawYr t ht
      have h := hlaw.variance_eq
      rw [variance_id_gaussianReal, Real.coe_toNNReal _ (hVt_nonneg t)] at h
      rw [hV_lin t, hV1_eq_s0sq] at h
      exact h
  have hcovYr_le (s t : ℝ≥0) (hst : s ≤ t) :
      cov[Yr s, Yr t; μ] = (min (s : ℝ) (t : ℝ)) * (s0 ^ 2) := by
    have hmin : min (s : ℝ) (t : ℝ) = (s : ℝ) := by
      rw [min_eq_left]
      exact_mod_cast hst
    rw [hmin]
    have hind_vec : IndepFun (Y s) (fun x ↦ Y t x - Y s x) μ :=
      hYindep.indepFun_eval_sub (zero_le : (0 : ℝ≥0) ≤ s) hst hYzero
    have hind_real : IndepFun (Yr s) (fun x ↦ Yr t x - Yr s x) μ := by
      have hL : Measurable fun z : Line ↦ z 0 := by fun_prop
      have h := hind_vec.comp hL hL
      simpa [Yr, Function.comp_def, WithLp.ofLp_sub, Pi.sub_apply] using h
    have hmlp_s : MemLp (Yr s) 2 μ := (hYr_gauss.hasGaussianLaw_eval s).memLp_two
    have hmlp_t : MemLp (Yr t) 2 μ := (hYr_gauss.hasGaussianLaw_eval t).memLp_two
    have hmlp_diff : MemLp (fun x ↦ Yr t x - Yr s x) 2 μ := hmlp_t.sub hmlp_s
    let Zfun : PathLine → ℝ := fun x ↦ Yr t x - Yr s x
    have hmlp_Z : MemLp Zfun 2 μ := by simpa [Zfun] using hmlp_diff
    have hzero_cov : cov[Yr s, Zfun; μ] = 0 :=
      hind_real.covariance_eq_zero hmlp_s hmlp_Z
    have hsplit : (Yr t : PathLine → ℝ) = Yr s + Zfun := by
      funext x
      simp [Zfun]
    rw [hsplit, covariance_add_right (X := Yr s) (Y := Yr s) (Z := Zfun)
      hmlp_s hmlp_s hmlp_Z, hzero_cov, add_zero]
    exact hcovYr_self s
  have hcovYr (s t : ℝ≥0) :
      cov[Yr s, Yr t; μ] = (min (s : ℝ) (t : ℝ)) * (s0 ^ 2) := by
    rcases le_total s t with hst | hts
    · exact hcovYr_le s t hst
    · rw [covariance_comm]
      simpa [min_comm] using hcovYr_le t s hts
  let Zaff : ℝ≥0 → Θ → ℝ := fun t θ ↦ a0 * (t : ℝ) + s0 * W t θ
  have hWpre : IsPreBrownianReal W P_W := hW.toIsPreBrownianReal
  have hZaff_meas (t : ℝ≥0) : Measurable (Zaff t) := by
    dsimp [Zaff]
    exact measurable_const.add (measurable_const.mul (hWm t))
  have hZaff_gauss : IsGaussianProcess Zaff P_W :=
    isGaussianProcess_const_add_mul hWm hWpre.isGaussianProcess a0 s0
  have hZaff_mean (t : ℝ≥0) : ∫ θ, Zaff t θ ∂P_W = a0 * (t : ℝ) := by
    dsimp [Zaff]
    rw [integral_add (integrable_const _) ((hWpre.integrable_eval t).const_mul s0)]
    rw [integral_const, integral_const_mul, hWpre.integral_eval t]
    simp
  have hZaff_cov (s t : ℝ≥0) :
      cov[Zaff s, Zaff t; P_W] = (min (s : ℝ) (t : ℝ)) * (s0 ^ 2) := by
    have hWs_int : Integrable (fun θ ↦ s0 * W s θ) P_W :=
      (hWpre.integrable_eval s).const_mul s0
    have hWt_int : Integrable (fun θ ↦ s0 * W t θ) P_W :=
      (hWpre.integrable_eval t).const_mul s0
    have h1 : cov[Zaff s, Zaff t; P_W] =
        cov[fun θ ↦ s0 * W s θ, fun θ ↦ s0 * W t θ; P_W] := by
      dsimp [Zaff]
      rw [covariance_const_add_left hWs_int, covariance_const_add_right hWt_int]
    rw [h1, covariance_const_mul_left, covariance_const_mul_right]
    have hcovW : cov[fun θ ↦ W s θ, fun θ ↦ W t θ; P_W] = min (s : ℝ) (t : ℝ) := by
      have h := hWpre.covariance_fun_eval s t
      simpa [NNReal.coe_min] using h
    rw [hcovW]
    ring
  have hident_proc : IdentDistrib (fun x t ↦ Yr t x) (fun θ t ↦ Zaff t θ) μ P_W :=
    Kallenberg.Internal.Brownian.identDistrib_of_covariance_eq
      (fun t ↦ hYr_meas t) (fun t ↦ hZaff_meas t) hYr_gauss hZaff_gauss
      (fun t ↦ by rw [hmeanYr t, hZaff_mean t]; ring)
      (fun s t ↦ by rw [hcovYr s t, hZaff_cov s t])
  let D : ℕ → ℝ≥0 := fun n ↦ (denseRat n : ℝ≥0)
  have hmapD : Measurable fun f : ℝ≥0 → ℝ ↦ fun n ↦ f (D n) :=
    measurable_pi_iff.2 fun n ↦ measurable_pi_apply (D n)
  have hseq := hident_proc.comp hmapD
  have hleft_ae : (fun (x : PathLine) (n : ℕ) ↦ Yr (D n) x) =ᵐ[μ]
      fun (x : PathLine) (n : ℕ) ↦ (Z (D n) x) 0 := by
    have hratD : ∀ᵐ x ∂μ, ∀ n : ℕ, Yr (D n) x = (Z (D n) x) 0 := by
      refine ae_all_iff.2 fun n ↦ ?_
      have hq : ∀ᵐ x ∂μ, Y (D n) x = Z (D n) x := by
        filter_upwards [hrat_eq (denseRat n)] with x hx
        simpa [D] using hx
      filter_upwards [hq] with x hx
      exact congrArg (fun z : Line ↦ z 0) hx
    filter_upwards [hratD] with x hx
    funext n
    exact hx n
  have hZcoord_meas : Measurable fun (x : PathLine) (n : ℕ) ↦ (Z (D n) x) 0 :=
    measurable_pi_iff.2 fun n ↦ by
      exact (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp (hZm (D n))
  have hleft : IdentDistrib (fun (x : PathLine) (n : ℕ) ↦ (Z (D n) x) 0)
      (fun (x : PathLine) (n : ℕ) ↦ Yr (D n) x) μ μ :=
    IdentDistrib.of_ae_eq hZcoord_meas.aemeasurable hleft_ae.symm
  have hres := hleft.trans hseq
  simpa [Zaff, D, a0, s0, Function.comp_def] using hres

private lemma integral_eq_of_hasConditionalLaw {Ω S : Type*} {𝓘 m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] (h𝓘 : 𝓘 ≤ m) {Y : Ω → S} (hY : Measurable[m] Y)
    {ν : Ω → Measure S} (hν : Measurable[𝓘] ν) (hν1 : ∀ ω, IsProbabilityMeasure (ν ω))
    (h : HasConditionalLaw 𝓘 Y ν P) {G : Set Ω} (hG : MeasurableSet[𝓘] G)
    {g : S → ℝ} (hg : Measurable g) {c : ℝ} (hc : ∀ y, ‖g y‖ ≤ c) :
    ∫ ω in G, g (Y ω) ∂P = ∫ ω in G, ∫ y, g y ∂ν ω ∂P := by
  let k : Kernel Ω S := ⟨ν, hν.mono h𝓘 le_rfl⟩
  have hk : IsMarkovKernel k := ⟨hν1⟩
  have h1 : (P.restrict G).map Y = (P.restrict G ⊗ₘ k).snd := by
    ext B hB
    rw [Measure.map_apply hY hB, Measure.restrict_apply (hY hB), Set.inter_comm,
      (hasConditionalLaw_iff_measure_inter_eq h𝓘 hY.aemeasurable hν (ae_of_all _ hν1)).1 h B hB G hG,
      Measure.snd_apply hB, ← Set.univ_prod, Measure.compProd_apply_prod .univ hB, Measure.restrict_univ]
    rfl
  have h2 : ∫ y, g y ∂(P.restrict G ⊗ₘ k).snd = ∫ ω in G, ∫ y, g y ∂k ω ∂P := by
    rw [Measure.snd, integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable]
    exact Measure.integral_compProd (.of_bound (hg.comp measurable_snd).aestronglyMeasurable c
      (ae_of_all _ fun p ↦ hc p.2))
  rw [← h1, integral_map hY.aemeasurable hg.aestronglyMeasurable] at h2
  exact h2

private lemma isBrownianReal_of_identDistrib_continuousMap {Ω Ω₁ : Type*}
    {m : MeasurableSpace Ω} {m₁ : MeasurableSpace Ω₁} {P : Measure Ω} {P₁ : Measure Ω₁}
    {W : Ω → C(ℝ≥0, ℝ)} {W₁ : Ω₁ → C(ℝ≥0, ℝ)}
    (h : IdentDistrib W W₁ P P₁) (h₁ : IsPreBrownianReal (fun t ω ↦ W₁ ω t) P₁) :
    IsBrownianReal (fun t ω ↦ W ω t) P where
  toIsPreBrownianReal :=
    { hasLaw := fun J ↦ by
        have hr : Measurable fun w : C(ℝ≥0, ℝ) ↦ J.restrict (fun t ↦ w t) :=
          Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (i : ℝ≥0)
        have hJ := h.comp hr
        exact ⟨hJ.aemeasurable_fst, hJ.map_eq.trans (h₁.hasLaw J).map_eq⟩ }
  cont := ae_of_all _ fun ω ↦ (W ω).continuous

private lemma exists_kernel_of_isConditionallyLevyProcess {Ω : Type u} [instΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hXm : ∀ t, @Measurable Ω (EuclideanSpace ℝ (Fin 1)) instΩ _ (X t)) (𝓘 : MeasurableSpace Ω)
    (h : IsConditionallyLevyProcess 𝓘 X P) :
    ∃ (κ : Ω → Measure (ℝ≥0 → EuclideanSpace ℝ (Fin 1))),
      @Measurable Ω _ instΩ _ κ ∧
      (∀ ω, IsLevyProcess (fun (t : ℝ≥0) (x : ℝ≥0 → EuclideanSpace ℝ (Fin 1)) ↦ x t) (κ ω)) ∧
      (∀ ω, IsProbabilityMeasure (κ ω)) ∧
      (∀ B : Set (ℝ≥0 → EuclideanSpace ℝ (Fin 1)), MeasurableSet B →
        P ((fun ω t ↦ X t ω) ⁻¹' B) = ∫⁻ ω, κ ω B ∂P) ∧
      (∀ (g : (ℝ≥0 → EuclideanSpace ℝ (Fin 1)) → ℝ), Measurable g → ∀ c : ℝ,
        (∀ y, ‖g y‖ ≤ c) →
        ∫ ω, g (fun t ↦ X t ω) ∂P = ∫ ω, ∫ y, g y ∂κ ω ∂P) := by
  obtain ⟨hle, κ, hκm, hκL, hlaw⟩ := h
  have hXpath : @Measurable Ω (ℝ≥0 → EuclideanSpace ℝ (Fin 1)) instΩ _ (fun ω t ↦ X t ω) :=
    (@measurable_pi_iff Ω ℝ≥0 (fun _ : ℝ≥0 ↦ EuclideanSpace ℝ (Fin 1)) instΩ _
      (fun ω t ↦ X t ω)).2 hXm
  have hPκ (ω : Ω) : IsProbabilityMeasure (κ ω) :=
    ((hκL ω).hasIndepIncrements 0 (fun _ ↦ (0 : ℝ≥0)) (fun _ _ _ ↦ le_rfl)).isProbabilityMeasure
  have hκm' : @Measurable Ω (Measure (ℝ≥0 → EuclideanSpace ℝ (Fin 1))) instΩ _ κ :=
    hκm.mono hle le_rfl
  have hmeasure : ∀ B : Set (ℝ≥0 → EuclideanSpace ℝ (Fin 1)), MeasurableSet B →
      P ((fun ω t ↦ X t ω) ⁻¹' B) = ∫⁻ ω, κ ω B ∂P := by
    intro B hB
    have h1 := (hasConditionalLaw_iff_measure_inter_eq (m := instΩ) (𝓖 := 𝓘) hle
      hXpath.aemeasurable hκm (ae_of_all _ hPκ)).1 hlaw B hB Set.univ MeasurableSet.univ
    simpa using h1
  refine ⟨κ, hκm', hκL, hPκ, hmeasure, ?_⟩
  intro g hg c hc
  simpa only [setIntegral_univ] using
    integral_eq_of_hasConditionalLaw (m := instΩ) (𝓘 := 𝓘) hle hXpath hκm hPκ hlaw .univ hg hc

private lemma exists_kernel_of_exists_isConditionallyLevyProcess {Ω : Type u} [instΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hXm : ∀ t, @Measurable Ω (EuclideanSpace ℝ (Fin 1)) instΩ _ (X t))
    (h : ∃ 𝓘 : MeasurableSpace Ω, IsConditionallyLevyProcess 𝓘 X P) :
    ∃ (κ : Ω → Measure (ℝ≥0 → EuclideanSpace ℝ (Fin 1))),
      @Measurable Ω _ instΩ _ κ ∧
      (∀ ω, IsLevyProcess (fun (t : ℝ≥0) (x : ℝ≥0 → EuclideanSpace ℝ (Fin 1)) ↦ x t) (κ ω)) ∧
      (∀ ω, IsProbabilityMeasure (κ ω)) ∧
      (∀ B : Set (ℝ≥0 → EuclideanSpace ℝ (Fin 1)), MeasurableSet B →
        P ((fun ω t ↦ X t ω) ⁻¹' B) = ∫⁻ ω, κ ω B ∂P) ∧
      (∀ (g : (ℝ≥0 → EuclideanSpace ℝ (Fin 1)) → ℝ), Measurable g → ∀ c : ℝ,
        (∀ y, ‖g y‖ ≤ c) →
        ∫ ω, g (fun t ↦ X t ω) ∂P = ∫ ω, ∫ y, g y ∂κ ω ∂P) := by
  obtain ⟨𝓘, hcond⟩ := h
  exact @exists_kernel_of_isConditionallyLevyProcess Ω instΩ P _ X hXm 𝓘 hcond

private theorem exists_isBrownianReal_representation_of_isExchangeableProcess
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, Measurable (X t))
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) (hXex : IsExchangeableProcess X P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
      (α σ : Ω' → ℝ) (B : ℝ≥0 → Ω' → ℝ), IsProbabilityMeasure P' ∧
        MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable α ∧ Measurable σ ∧
        IsBrownianReal B P' ∧ IndepFun (fun ω ↦ (α ω, σ ω)) (fun ω t ↦ B t ω) P' ∧
        ∀ᵐ ω ∂P', ∀ t : ℝ≥0, X t (π ω) = α ω * (t : ℝ) + σ ω * B t ω := by
  let Xe : ℝ≥0 → Ω → Line := fun t ω ↦ toEuclideanOne (X t ω)
  have hXem : ∀ t, Measurable (Xe t) := fun t ↦ measurable_toEuclideanOne.comp (hX t)
  have hXeex : IsExchangeableProcess Xe P := isExchangeableProcess_realToEuclidean hXex
  have hXecont : ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 ↦ Xe t ω := by
    filter_upwards [hXc] with ω hω
    exact continuous_toEuclideanOne.comp hω
  have hcond_exists : ∃ 𝓘 : MeasurableSpace Ω, IsConditionallyLevyProcess 𝓘 Xe P :=
    ((isExchangeableProcess_isMixedLevyProcess_tfae (d := 1) hXem).out 1 4).mp hXeex
  obtain ⟨κ, hκm, hκL, hPκ, hκmeasure, hκmix⟩ :=
    exists_kernel_of_exists_isConditionallyLevyProcess (P := P) (X := Xe) hXem hcond_exists
  let A : Set PathLine := {x | IsRatUniformContinuous (fun q : ℚ≥0 ↦ x (q : ℝ≥0))}
  have hAmeas : MeasurableSet A :=
    measurableSet_isRatUniformContinuous.preimage (measurable_pi_iff.2 fun q : ℚ≥0 ↦ measurable_pi_apply (q : ℝ≥0))
  have hXepath : Measurable fun ω t ↦ Xe t ω := measurable_pi_iff.2 hXem
  have hA_P : P ((fun ω t ↦ Xe t ω) ⁻¹' A) = 1 := by
    have hae : ((fun ω t ↦ Xe t ω) ⁻¹' A) ∈ ae P := by
      filter_upwards [hXecont] with ω hω
      exact isRatUniformContinuous_of_continuous hω
    exact (mem_ae_iff_prob_eq_one (hXepath hAmeas)).1 hae
  have hκA : ∀ᵐ ω ∂P, κ ω A = 1 := by
    have h1 : ∫⁻ ω, κ ω A ∂P = 1 := by
      have h2 := hκmeasure A hAmeas
      simpa [hA_P] using h2.symm
    have hf : Measurable fun ω : Ω ↦ κ ω A := (Measure.measurable_coe hAmeas).comp hκm
    have hle1 : ∀ ω, κ ω A ≤ 1 := fun ω ↦ by
      calc κ ω A ≤ κ ω Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := by rw [measure_univ]
    have hfin : ∫⁻ ω, κ ω A ∂P ≠ ∞ := by
      rw [h1]
      exact ENNReal.one_ne_top
    have hzero : ∫⁻ ω, ((1 : ℝ≥0∞) - κ ω A) ∂P = 0 := by
      rw [lintegral_sub hf hfin (ae_of_all _ hle1)]
      simp [h1]
    have hmeas1 : Measurable fun ω : Ω ↦ (1 : ℝ≥0∞) - κ ω A := by
      convert (measurable_const.sub hf : Measurable ((fun _ : Ω ↦ (1 : ℝ≥0∞)) - fun ω ↦ κ ω A)) using 1
    have hae0 : ∀ᵐ ω ∂P, ((1 : ℝ≥0∞) - κ ω A) = 0 :=
      (lintegral_eq_zero_iff hmeas1).1 hzero
    filter_upwards [hae0] with ω hω
    have hge : (1 : ℝ≥0∞) ≤ κ ω A := (tsub_eq_zero_iff_le).1 hω
    exact le_antisymm (hle1 ω) hge
  let g : PathLine → ℝ := fun x ↦ (x 1) 0
  have hgm : Measurable g :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp (measurable_pi_apply 1)
  let K : Kernel Ω PathLine := ⟨κ, hκm⟩
  have hKprob : IsMarkovKernel K := ⟨hPκ⟩
  let aRaw : Ω → ℝ := fun ω ↦
    (∫⁻ x, ENNReal.ofReal (g x) ∂K ω).toReal -
      (∫⁻ x, ENNReal.ofReal (-g x) ∂K ω).toReal
  let vRaw : Ω → ℝ := fun ω ↦
    ENNReal.toReal (∫⁻ x, ENNReal.ofReal ((g x - aRaw ω) ^ 2) ∂K ω)
  let σRaw : Ω → ℝ := fun ω ↦ Real.sqrt (vRaw ω)
  have hlin1 : Measurable fun ω ↦ ∫⁻ x, ENNReal.ofReal (g x) ∂K ω :=
    Measurable.lintegral_kernel (κ := K) (ENNReal.measurable_ofReal.comp hgm)
  have hlin2 : Measurable fun ω ↦ ∫⁻ x, ENNReal.ofReal (-g x) ∂K ω :=
    Measurable.lintegral_kernel (κ := K) (ENNReal.measurable_ofReal.comp hgm.neg)
  have haRaw : Measurable aRaw := (hlin1.ennreal_toReal).sub (hlin2.ennreal_toReal)
  have hjoint : Measurable fun p : Ω × PathLine ↦ ENNReal.ofReal ((g p.2 - aRaw p.1) ^ 2) :=
    ENNReal.measurable_ofReal.comp
      (((hgm.comp measurable_snd).sub (haRaw.comp measurable_fst)).pow_const 2)
  have hvlin : Measurable fun ω ↦ ∫⁻ x, ENNReal.ofReal ((g x - aRaw ω) ^ 2) ∂K ω :=
    Measurable.lintegral_kernel_prod_right' (κ := K) hjoint
  have hvRaw : Measurable vRaw := hvlin.ennreal_toReal
  have hσRaw : Measurable σRaw := Real.continuous_sqrt.measurable.comp hvRaw
  obtain ⟨Θ, mΘ, P_W, W, hP_W, hWm, -, hWc, hW⟩ := Kallenberg.Internal.Brownian.exists_isBrownianVec_continuous 1
  have hproj : Continuous fun x : Line ↦ x 0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  let W₁ : Θ → C(ℝ≥0, ℝ) := fun θ ↦ ⟨fun t ↦ W t θ 0, hproj.comp (hWc θ)⟩
  have hW₁m : Measurable W₁ := ContinuousMap.measurable_iff_eval.2 fun t ↦ hproj.measurable.comp (hWm t)
  let Wpath : ℝ≥0 → Θ → ℝ := fun t θ ↦ W₁ θ t
  have hWpathm : ∀ t, Measurable (Wpath t) := fun t ↦
    (ContinuousMap.measurable_eval t).comp hW₁m
  have hWpath : IsBrownianReal Wpath P_W := hW.isBrownianReal 0
  let D : ℕ → ℝ≥0 := fun n ↦ (denseRat n : ℝ≥0)
  have hD_dense : DenseRange D := denseRat_dense
  let P₀ : Measure (Ω × Θ) := P.prod P_W
  have hP₀ : IsProbabilityMeasure P₀ := by
    dsimp [P₀]
    infer_instance
  let V₀ : Ω × Θ → DriverSpace := fun p ↦ (aRaw p.1, σRaw p.1, W₁ p.2)
  have hV₀_meas : Measurable V₀ := by
    dsimp [V₀]
    exact (haRaw.comp measurable_fst).prodMk
      ((hσRaw.comp measurable_fst).prodMk (hW₁m.comp measurable_snd))
  let Φ : ℝ≥0 → DriverSpace → ℝ := fun t v ↦ v.1 * (t : ℝ) + v.2.1 * v.2.2 t
  have hΦm : ∀ t : ℝ≥0, Measurable (Φ t) := by
    intro t
    dsimp [Φ]
    have h2 : Measurable fun v : DriverSpace ↦ v.2.1 := measurable_fst.comp measurable_snd
    have h3 : Measurable fun v : DriverSpace ↦ v.2.2 t :=
      (ContinuousMap.measurable_eval t).comp (measurable_snd.comp measurable_snd)
    exact (measurable_fst.mul_const _).add (h2.mul h3)
  have hpoint (ω : Ω) (hω : κ ω A = 1) :
      IdentDistrib (fun x (n : ℕ) ↦ (x (denseRat n : ℝ≥0)) 0)
        (fun θ (n : ℕ) ↦ aRaw ω * ((denseRat n : ℝ≥0) : ℝ) +
          σRaw ω * Wpath (denseRat n : ℝ≥0) θ) (κ ω) P_W := by
    have h := exists_identDistrib_gaussian_of_isLevyProcess (κ ω) (hκL ω) hω P_W Wpath hWpath hWpathm
    simpa [aRaw, vRaw, σRaw, condMean, condVar, condSd, K] using h
  have hDseq (t : ℝ≥0) : ∃ n : ℕ → ℕ, Tendsto (fun k ↦ D (n k)) atTop (𝓝 t) := by
    have hmem : t ∈ closure (Set.range D) := hD_dense t
    obtain ⟨s, hs, hst⟩ := mem_closure_iff_seq_limit.1 hmem
    choose n hn using hs
    refine ⟨n, ?_⟩
    simpa [hn] using hst
  have hcont : ∀ t : ℝ≥0, ∃ n : ℕ → ℕ,
      TendstoInMeasure P (fun k ω ↦ X (D (n k)) ω) atTop (fun ω ↦ X t ω) ∧
      TendstoInMeasure P₀ (fun k p ↦ Φ (D (n k)) (V₀ p)) atTop (fun p ↦ Φ t (V₀ p)) := by
    intro t
    obtain ⟨n, hn⟩ := hDseq t
    refine ⟨n, ?_, ?_⟩
    · have hae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ X (D (n k)) ω) atTop (𝓝 (X t ω)) := by
        filter_upwards [hXc] with ω hω
        exact (hω.tendsto t).comp hn
      exact Kallenberg.Internal.LevyProcesses.tendstoInMeasure_of_ae_tendsto
        (fun k ↦ (hX _).aemeasurable) hae
    · have hae : ∀ᵐ p ∂P₀,
          Tendsto (fun k ↦ Φ (D (n k)) (V₀ p)) atTop (𝓝 (Φ t (V₀ p))) := by
        filter_upwards with p
        have h1 : Tendsto (fun k ↦ ((D (n k) : ℝ≥0) : ℝ)) atTop (𝓝 (t : ℝ)) :=
          NNReal.tendsto_coe.mpr hn
        have h2 : Tendsto (fun k ↦ W₁ p.2 (D (n k))) atTop (𝓝 (W₁ p.2 t)) :=
          ((W₁ p.2).continuous.tendsto t).comp hn
        have h3 := (tendsto_const_nhds (x := aRaw p.1)).mul h1 |>.add
          ((tendsto_const_nhds (x := σRaw p.1)).mul h2)
        simpa [Φ, V₀] using h3
      exact Kallenberg.Internal.LevyProcesses.tendstoInMeasure_of_ae_tendsto
        (fun k ↦ ((hΦm _).comp hV₀_meas).aemeasurable) hae
  let Xseq : Ω → ℕ → ℝ := fun ω n ↦ X (D n) ω
  let Yseq : Ω × Θ → ℕ → ℝ := fun p n ↦ Φ (D n) (V₀ p)
  have hXseqm : Measurable Xseq := measurable_pi_iff.2 fun n ↦ hX (D n)
  have hYseqm : Measurable Yseq := measurable_pi_iff.2 fun n ↦ (hΦm _).comp hV₀_meas
  have hident_seq : IdentDistrib Xseq Yseq P P₀ := by
    refine Kallenberg.Internal.Supplements.identDistrib_path_of_forall_finset hXseqm.aemeasurable
      hYseqm.aemeasurable (fun J ↦ ?_)
    let XJ : Ω → J → ℝ := fun ω ↦ J.restrict (Xseq ω)
    let YJ : Ω × Θ → J → ℝ := fun p ↦ J.restrict (Yseq p)
    have hXJm : Measurable XJ := (Finset.measurable_restrict J).comp hXseqm
    have hYJm : Measurable YJ := (Finset.measurable_restrict J).comp hYseqm
    refine ⟨hXJm.aemeasurable, hYJm.aemeasurable, ?_⟩
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map hXJm.aemeasurable f.continuous.measurable.aestronglyMeasurable,
      integral_map hYJm.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    let gJ : PathLine → ℝ := fun x ↦ f (fun j : J ↦ (x (D j)) 0)
    have hmapJ : Measurable fun x : PathLine ↦ fun j : J ↦ (x (D j)) 0 :=
      measurable_pi_iff.2 fun j ↦
        (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp
          (measurable_pi_apply (D j))
    have hgJ : Measurable gJ := f.continuous.measurable.comp hmapJ
    have hcJ : ∀ x, ‖gJ x‖ ≤ ‖f‖ := fun x ↦ f.norm_coe_le_norm _
    have hXint : ∫ ω, f (XJ ω) ∂P = ∫ ω, gJ (fun t ↦ Xe t ω) ∂P := by
      congr 1
    have hPint : ∫ ω, gJ (fun t ↦ Xe t ω) ∂P = ∫ ω, ∫ x, gJ x ∂κ ω ∂P :=
      hκmix gJ hgJ ‖f‖ hcJ
    have hint_eq (ω : Ω) (hω : κ ω A = 1) :
        ∫ x, gJ x ∂κ ω = ∫ θ, f (YJ (ω, θ)) ∂P_W := by
      have hmapJ : Measurable fun y : ℕ → ℝ ↦ fun j : J ↦ y (j : ℕ) :=
        measurable_pi_iff.2 fun j : J ↦ measurable_pi_apply (j : ℕ)
      have hJident := (hpoint ω hω).comp hmapJ
      have hf := hJident.comp f.continuous.measurable
      have hint := hf.integral_eq
      have hYJ_eq : ∀ θ : Θ, YJ (ω, θ) =
          fun j : J ↦ aRaw ω * ((D (j : ℕ) : ℝ≥0) : ℝ) +
            σRaw ω * Wpath (D (j : ℕ)) θ := by
        intro θ
        rfl
      simp_rw [hYJ_eq]
      simpa [gJ, D, Wpath, Function.comp_def] using hint
    have hmix : ∫ ω, ∫ x, gJ x ∂κ ω ∂P =
        ∫ ω, ∫ θ, f (YJ (ω, θ)) ∂P_W ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hκA] with ω hω
      exact hint_eq ω hω
    have hprod_bound : ∀ p : Ω × Θ, ‖f (YJ p)‖ ≤ ‖f‖ :=
      fun p ↦ f.norm_coe_le_norm _
    have hprod_int : Integrable (fun p : Ω × Θ ↦ f (YJ p)) P₀ :=
      Integrable.of_bound (f.continuous.measurable.comp hYJm).aestronglyMeasurable ‖f‖
        (ae_of_all _ hprod_bound)
    have hF := integral_prod (fun p : Ω × Θ ↦ f (YJ p)) hprod_int
    exact hXint.trans (hPint.trans (hmix.trans hF.symm))
  have hΦm' := hΦm
  have hident : IdentDistrib (fun ω n ↦ X (D n) ω)
      (fun p n ↦ Φ (D n) (V₀ p)) P P₀ := hident_seq

  obtain ⟨Ω', m', P', π, V', hP', hMP, hsurj, hV'm, hV'law, heq⟩ :=
    exists_extension_eq_comp_of_tendstoInMeasure
      (T := ℝ≥0) (E := ℝ) (X := X) (D := D) (V := DriverSpace)
      (Ω₀ := Ω × Θ) (P₀ := P₀) (V₀ := V₀)
      hX hV₀_meas hΦm' hident hcont
  let α : Ω' → ℝ := fun p ↦ (V' p).1
  let σ : Ω' → ℝ := fun p ↦ (V' p).2.1
  let Bpath : Ω' → C(ℝ≥0, ℝ) := fun p ↦ (V' p).2.2
  let B : ℝ≥0 → Ω' → ℝ := fun t p ↦ Bpath p t
  have hαm : Measurable α := measurable_fst.comp hV'm
  have hσm : Measurable σ := (measurable_fst.comp measurable_snd).comp hV'm
  have hBpathm : Measurable Bpath := (measurable_snd.comp measurable_snd).comp hV'm
  have hV'pair_law : IdentDistrib
      (fun p : Ω' ↦ ((α p, σ p), Bpath p))
      (fun p : Ω × Θ ↦ ((aRaw p.1, σRaw p.1), W₁ p.2)) P' P₀ := by
    have hmap : Measurable fun v : DriverSpace ↦ ((v.1, v.2.1), v.2.2) :=
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)
    have h := hV'law.comp hmap
    simpa [α, σ, Bpath, V₀, Function.comp_def] using h
  have hB_ident : IdentDistrib Bpath W₁ P' P_W :=
    (hV'pair_law.comp measurable_snd).trans ((identDistrib_id_of_measurePreserving measurePreserving_snd).comp hW₁m).symm
  have hB_real : IsBrownianReal B P' :=
    isBrownianReal_of_identDistrib_continuousMap hB_ident hWpath.toIsPreBrownianReal
  have hprod_indep : IndepFun (fun p : Ω × Θ ↦ (aRaw p.1, σRaw p.1))
      (fun p : Ω × Θ ↦ W₁ p.2) P₀ := by
    have h := indepFun_prod (μ := P) (ν := P_W)
      (X := fun ω : Ω ↦ (aRaw ω, σRaw ω)) (Y := fun θ : Θ ↦ W₁ θ)
      (haRaw.prodMk hσRaw) hW₁m
    simpa [P₀] using h
  have hpair_indep : IndepFun (fun p : Ω' ↦ (α p, σ p)) Bpath P' := by
    have h := indepFun_of_identDistrib_pair (μ := P₀) (μ' := P') hprod_indep hV'pair_law.symm
    exact h
  have hB_indep : IndepFun (fun p : Ω' ↦ (α p, σ p)) (fun p t ↦ B t p) P' := by
    have hpath : Measurable fun w : C(ℝ≥0, ℝ) ↦ (fun t : ℝ≥0 ↦ w t) :=
      measurable_pi_iff.2 fun t ↦ ContinuousMap.measurable_eval t
    have h := hpair_indep.comp measurable_id hpath
    simpa [B, Function.comp_def] using h
  have hcontX' : ∀ᵐ p ∂P', Continuous fun t : ℝ≥0 ↦ X t (π p) :=
    hMP.quasiMeasurePreserving.ae hXc
  have hD_eq : ∀ᵐ p ∂P', ∀ n : ℕ, X (D n) (π p) = α p * (D n : ℝ) + σ p * B (D n) p := by
    have h0 : ∀ᵐ p ∂P', ∀ n : ℕ, X (D n) (π p) = Φ (D n) (V' p) := by
      refine ae_all_iff.2 fun n ↦ ?_
      exact heq (D n)
    filter_upwards [h0] with p hp n
    simpa [Φ, α, σ, B] using hp n
  have hforall : ∀ᵐ p ∂P', ∀ t : ℝ≥0, X t (π p) = α p * (t : ℝ) + σ p * B t p := by
    filter_upwards [hcontX', hD_eq] with p hpX hpD
    intro t
    obtain ⟨n, hn⟩ := hDseq t
    have hXlim : Tendsto (fun k ↦ X (D (n k)) (π p)) atTop (𝓝 (X t (π p))) :=
      (hpX.tendsto t).comp hn
    have hBc : Continuous fun s : ℝ≥0 ↦ B s p := (Bpath p).continuous
    have h1 : Tendsto (fun k ↦ ((D (n k) : ℝ≥0) : ℝ)) atTop (𝓝 (t : ℝ)) :=
      NNReal.tendsto_coe.mpr hn
    have h2 : Tendsto (fun k ↦ B (D (n k)) p) atTop (𝓝 (B t p)) :=
      (hBc.tendsto t).comp hn
    have hRlim : Tendsto (fun k ↦ α p * (D (n k) : ℝ) + σ p * B (D (n k)) p) atTop
        (𝓝 (α p * (t : ℝ) + σ p * B t p)) :=
      ((tendsto_const_nhds (x := α p)).mul h1).add
        ((tendsto_const_nhds (x := σ p)).mul h2)
    have hRlim' : Tendsto (fun k ↦ X (D (n k)) (π p)) atTop
        (𝓝 (α p * (t : ℝ) + σ p * B t p)) := by
      convert hRlim using 1
      funext k
      exact hpD (n k)
    exact tendsto_nhds_unique hXlim hRlim'
  exact ⟨Ω', m', P', π, α, σ, B, hP', hMP, hsurj, hαm, hσm, hB_real, hB_indep, hforall⟩

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- [kallenberg2021], after Theorem 27.10: a real process on `ℝ≥0` with almost surely continuous
paths is exchangeable iff on some extension `X_t = α t + σ B_t` almost surely for all `t`, where `B`
is a Brownian motion independent of the pair `(α, σ)`. -/
theorem isExchangeableProcess_iff_exists_isBrownianReal_of_continuous [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}
    (hX : ∀ t, Measurable (X t)) (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) :
    IsExchangeableProcess X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (α σ : Ω' → ℝ) (B : ℝ≥0 → Ω' → ℝ),
        IsProbabilityMeasure P' ∧
        MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable α ∧ Measurable σ ∧ IsBrownianReal B P' ∧
          IndepFun (fun ω ↦ (α ω, σ ω)) (fun ω t ↦ B t ω) P' ∧
          ∀ᵐ ω ∂P', ∀ t, X t (π ω) = α ω * t + σ ω * B t ω := by
  constructor
  · intro hXex
    exact exists_isBrownianReal_representation_of_isExchangeableProcess hX hXc hXex
  · rintro ⟨Ω', m', P', π, α, σ, B, hP', hMP, hsurj, hαm, hσm, hB, hind, heq⟩
    let Y : ℝ≥0 → Ω' → ℝ := fun t ω ↦ α ω * (t : ℝ) + σ ω * B t ω
    have hYex : IsExchangeableProcess Y P' :=
      isExchangeableProcess_add_mul (c := fun t : ℝ≥0 ↦ (t : ℝ)) NNReal.continuous_coe NNReal.coe_zero
        (fun s t hst ↦ by rw [dist_comm, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))])
        hαm hσm (isExchangeableProcess_of_isBrownianReal hB) (fun t ↦ hB.toIsPreBrownianReal.aemeasurable t) hB.cont hind
    have hXY : IsVersion P' (fun t ω ↦ X t (π ω)) Y := by
      intro t
      filter_upwards [heq] with ω hω
      exact hω t
    have hYX : IsVersion P' Y (fun t ω' ↦ X t (π ω')) := fun t ↦ (hXY t).symm
    have hcomp : IsExchangeableProcess (fun t ω' ↦ X t (π ω')) P' :=
      isExchangeableProcess_of_isVersion hYX hYex
    exact isExchangeableProcess_of_comp_measurePreserving hMP hX hcomp

end Kallenberg.Internal.Exchangeability
