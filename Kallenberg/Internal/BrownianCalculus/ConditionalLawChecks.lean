/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.Conditioning.ConditionalIndependence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Kallenberg.Internal.Brownian.GaussianProcesses
public import Kallenberg.Internal.PointProcesses.CoxProcessCounts
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.PoissonLaplaceMoments

/-! # Auxiliary results

Project checks of the conditional notions, and a criterion of conditional independence by
characteristic functions.

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.DefinitionChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Kallenberg.Internal.BrownianCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Check of `HasConditionalLaw`: for the trivial σ-field and a law that is not random, it is the
law of `Y`. -/
theorem hasConditionalLaw_bot_iff {S : Type*} [MeasurableSpace S] {Y : Ω → S} {ν : Measure S} [IsProbabilityMeasure ν] :
    HasConditionalLaw ⊥ Y (fun _ ↦ ν) P ↔ HasLaw Y ν P := by
  constructor
  · rintro ⟨hY, hcond⟩
    refine ⟨hY, ?_⟩
    ext B hB
    rw [Measure.map_apply_of_aemeasurable hY hB]
    have h := hcond B hB
    rw [condExp_bot] at h
    have hreal : P.real (Y ⁻¹' B) = ν.real B := by
      have hconst : (∫ ω, (Y ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P) = ν.real B := by
        simpa [Filter.EventuallyEq, eventually_const] using h
      calc P.real (Y ⁻¹' B) = ∫ ω, (Y ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
            rw [integral_indicator₀ (hY.nullMeasurableSet_preimage hB)]
            simp [Measure.real]
        _ = ν.real B := hconst
    rw [← ofReal_measureReal (μ := P) (s := Y ⁻¹' B),
      ← ofReal_measureReal (μ := ν) (s := B), hreal]
  · rintro ⟨hY, hmap⟩
    refine ⟨hY, ?_⟩
    intro B hB
    rw [condExp_bot]
    rw [Filter.EventuallyEq, eventually_const]
    have hreal : P.real (Y ⁻¹' B) = ν.real B := by
      calc P.real (Y ⁻¹' B) = (P.map Y).real B := by
            exact (map_measureReal_apply_of_aemeasurable hY hB).symm
        _ = ν.real B := by rw [hmap]
    calc (∫ ω, (Y ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P) = P.real (Y ⁻¹' B) := by
          rw [integral_indicator₀ (hY.nullMeasurableSet_preimage hB)]
          simp [Measure.real]
      _ = ν.real B := hreal

/-- Check of `HasConditionalLaw`: for a probability kernel `κ` from `(Ω, 𝓖)`, it is Mathlib's
`HasCondDistrib` for the conditioning variable `id : (Ω, m) → (Ω, 𝓖)`, the form used in Chapter 8.
-/
theorem hasConditionalLaw_iff_hasCondDistrib {S : Type*} [MeasurableSpace S] {𝓖 : MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ m) {Y : Ω → S}
    {κ : @Kernel Ω S 𝓖 _} [@IsMarkovKernel Ω S 𝓖 _ κ] :
    HasConditionalLaw 𝓖 Y (fun ω ↦ κ ω) P ↔ @HasCondDistrib Ω Ω S m 𝓖 _ Y id κ P := by
  constructor
  · rintro ⟨hY, hcond⟩
    refine ⟨(measurable_id.mono le_rfl h𝓖).aemeasurable.prodMk hY, ?_⟩
    refine Measure.ext_prod ?_
    intro A B hA hB
    have hA_m : MeasurableSet[m] A := h𝓖 A hA
    let idG : Ω → Ω := id
    have hid : AEMeasurable idG P := (measurable_id.mono le_rfl h𝓖).aemeasurable
    have hpair : AEMeasurable (fun ω : Ω => (idG ω, Y ω)) P := hid.prodMk hY
    rw [Measure.map_apply_of_aemeasurable hpair (hA.prod hB)]
    have hpre : (fun ω : Ω => (idG ω, Y ω)) ⁻¹' (A ×ˢ B) = A ∩ Y ⁻¹' B := by
      ext ω; simp [idG, Set.mem_prod]
    rw [hpre]
    rw [← ofReal_measureReal (μ := P) (s := A ∩ Y ⁻¹' B),
      ← ofReal_measureReal (μ := @Measure.compProd Ω S 𝓖 _ (@Measure.map Ω Ω m 𝓖 (@id Ω) P) κ) (s := A ×ˢ B)]
    congr 1
    have hprod : (@Measure.compProd Ω S 𝓖 _ (@Measure.map Ω Ω m 𝓖 (@id Ω) P) κ).real (A ×ˢ B) =
        ∫ ω in A, (κ ω).real B ∂P := by
      have h1 := Kallenberg.Internal.PointProcesses.real_compProd_apply_prod
        (μ := @Measure.map Ω Ω m 𝓖 (@id Ω) P) (κ := κ) hA hB
      rw [h1]
      have hf : AEStronglyMeasurable (fun y : Ω => (κ y).real B)
          (@Measure.map Ω Ω m 𝓖 (@id Ω) P) := by
        have hmeas : Measurable[𝓖] (fun ω : Ω => (κ ω).real B) := by
          have h := (Kernel.measurable_coe κ hB).ennreal_toReal
          simpa [Measure.real] using h
        exact (hmeas.aemeasurable (μ := @Measure.map Ω Ω m 𝓖 (@id Ω) P)).aestronglyMeasurable
      have h2 : ∫ y in A, (κ y).real B ∂(@Measure.map Ω Ω m 𝓖 (@id Ω) P) =
          ∫ x in (@id Ω) ⁻¹' A, (κ (@id Ω x)).real B ∂P :=
        @setIntegral_map Ω ℝ m _ _ P Ω 𝓖 (@id Ω) (fun y => (κ y).real B) A hA hf hid
      simpa using h2
    rw [hprod]
    have hint : Integrable (fun ω => (Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω) P :=
      (integrable_const (1 : ℝ)).indicator₀ (hY.nullMeasurableSet_preimage hB)
    have hcondB := hcond B hB
    have hIntEq : ∫ ω in A, (κ ω).real B ∂P =
        ∫ ω in A, (MeasureTheory.condExp 𝓖 P (fun ω : Ω => (Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω)) ω ∂P := by
      apply setIntegral_congr_ae hA_m
      filter_upwards [hcondB] with ω hω _
      exact hω.symm
    rw [hIntEq, setIntegral_condExp h𝓖 hint hA]
    rw [← integral_indicator hA_m]
    have hind : (fun ω => A.indicator ((Y ⁻¹' B).indicator (fun _ => (1 : ℝ))) ω) =
        (A ∩ Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) := by
      ext ω
      by_cases hω : ω ∈ A <;> by_cases hω' : ω ∈ Y ⁻¹' B <;> simp [Set.indicator, hω, hω']
    rw [hind]
    have hnull : @NullMeasurableSet Ω m (A ∩ Y ⁻¹' B) P :=
      hA_m.nullMeasurableSet.inter (hY.nullMeasurableSet_preimage hB)
    rw [integral_indicator₀ hnull]
    simp [Measure.real]
  · rintro ⟨hpair, hmap⟩
    have hY : AEMeasurable Y P := hpair.snd
    refine ⟨hY, ?_⟩
    intro B hB
    let g : Ω → ℝ := fun ω => (κ ω).real B
    have hg_meas : Measurable[𝓖] g := by
      have h := (Kernel.measurable_coe κ hB).ennreal_toReal
      simpa [g, Measure.real] using h
    have hg_bdd : ∀ ω, |g ω| ≤ 1 := by
      intro ω
      have hle : (κ ω).real B ≤ 1 := by
        have h := measureReal_mono (μ := κ ω) (Set.subset_univ B)
        simpa [Measure.real, measure_univ] using h
      rw [abs_of_nonneg (measureReal_nonneg (μ := κ ω) (s := B))]
      exact hle
    have hf : Integrable (fun ω : Ω => (Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω) P :=
      (integrable_const (1 : ℝ)).indicator₀ (hY.nullMeasurableSet_preimage hB)
    have hgm : AEStronglyMeasurable[𝓖] g P := hg_meas.aestronglyMeasurable
    have hgm_P : AEStronglyMeasurable[m] g P := (hg_meas.mono h𝓖 le_rfl).aestronglyMeasurable
    have hint_g : Integrable g P := by
      refine (integrable_const (1 : ℝ)).mono hgm_P ?_
      filter_upwards with ω
      simpa [Real.norm_eq_abs] using hg_bdd ω
    have hmain : ∀ s : Set Ω, MeasurableSet[𝓖] s →
        ∫ x in s, g x ∂P = ∫ x in s, (fun ω : Ω => (Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω) x ∂P := by
      intro s hs
      have hs_m : MeasurableSet[m] s := h𝓖 s hs
      have hrect : P.real (s ∩ Y ⁻¹' B) = ∫ x in s, g x ∂P := by
        have hreal := congrArg (fun μ => Measure.real μ (s ×ˢ B)) hmap
        rw [map_measureReal_apply_of_aemeasurable hpair (hs.prod hB)] at hreal
        have hpre : (fun ω : Ω => (@id Ω ω, Y ω)) ⁻¹' (s ×ˢ B) = s ∩ Y ⁻¹' B := by
          ext ω; simp [Set.mem_prod]
        rw [hpre] at hreal
        have hprod : (@Measure.compProd Ω S 𝓖 _ (@Measure.map Ω Ω m 𝓖 (@id Ω) P) κ).real (s ×ˢ B) =
            ∫ x in s, g x ∂P := by
          have h1 := Kallenberg.Internal.PointProcesses.real_compProd_apply_prod
            (μ := @Measure.map Ω Ω m 𝓖 (@id Ω) P) (κ := κ) hs hB
          rw [h1]
          have hf2 : AEStronglyMeasurable g (@Measure.map Ω Ω m 𝓖 (@id Ω) P) :=
            (hg_meas.aemeasurable (μ := @Measure.map Ω Ω m 𝓖 (@id Ω) P)).aestronglyMeasurable
          have hid : AEMeasurable (@id Ω) P := (measurable_id.mono le_rfl h𝓖).aemeasurable
          have h2 : ∫ y in s, g y ∂(@Measure.map Ω Ω m 𝓖 (@id Ω) P) =
              ∫ x in (@id Ω) ⁻¹' s, g (@id Ω x) ∂P :=
            @setIntegral_map Ω ℝ m _ _ P Ω 𝓖 (@id Ω) g s hs hf2 hid
          simpa [g] using h2
        rw [hprod] at hreal
        exact hreal
      have hind : ∫ x in s, (fun ω : Ω => (Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω) x ∂P =
          P.real (s ∩ Y ⁻¹' B) := by
        rw [← integral_indicator hs_m]
        have hind' : (fun ω : Ω => s.indicator ((Y ⁻¹' B).indicator (fun _ => (1 : ℝ))) ω) =
            (s ∩ Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) := by
          ext ω
          by_cases hω : ω ∈ s <;> by_cases hω' : ω ∈ Y ⁻¹' B <;> simp [Set.indicator, hω, hω']
        rw [hind']
        have hnull : @NullMeasurableSet Ω m (s ∩ Y ⁻¹' B) P :=
          hs_m.nullMeasurableSet.inter (hY.nullMeasurableSet_preimage hB)
        rw [integral_indicator₀ hnull]
        simp [Measure.real]
      rw [hind]
      exact hrect.symm
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq h𝓖 hf ?_ ?_ hgm
    · intro s _ _
      exact hint_g.integrableOn
    · intro s hs _
      exact hmain s hs

/-- Check of `IsConditionallyCenteredGaussian`: for a covariance that is not random, and for the
trivial σ-field, it says that `X` is a centered Gaussian process with this covariance. -/
theorem isConditionallyCenteredGaussian_bot_iff {T : Type*} {X : T → Ω → ℝ} {ρ : T → T → ℝ} (hρ : ∀ s t, ρ s t = ρ t s) :
    IsConditionallyCenteredGaussian ⊥ X (fun s t _ ↦ ρ s t) P ↔
      IsGaussianProcess X P ∧ (∀ t, ∫ ω, X t ω ∂P = 0) ∧ ∀ s t, cov[X s, X t; P] = ρ s t := by
  classical
  constructor
  · intro h
    have hcharY : ∀ (J : Finset T) (c : T → ℝ) (u : ℝ),
        charFun (P.map (fun ω => ∑ t ∈ J, c t * X t ω)) u =
          Complex.exp (-(1 / 2) * (u ^ 2 * ∑ s ∈ J, ∑ t ∈ J, c s * c t * ρ s t)) := by
      intro J c u
      have hY : AEMeasurable (fun ω => ∑ t ∈ J, c t * X t ω) P := by
        refine Finset.aemeasurable_fun_sum J ?_
        intro t _
        exact (h.aemeasurable t).const_mul (c t)
      rw [charFun_apply, integral_map hY (by fun_prop)]
      have hc := h.condExp_exp J (fun t => u * c t)
      rw [condExp_bot] at hc
      have hconst : (∫ ω, Complex.exp (Complex.I * (∑ t ∈ J, (u * c t) * X t ω : ℝ)) ∂P) =
          Complex.exp (-(1 / 2) * ∑ s ∈ J, ∑ t ∈ J, (u * c s) * (u * c t) * ρ s t) := by
        simpa [Filter.EventuallyEq, eventually_const] using hc
      calc ∫ x : Ω, Complex.exp (((inner ℝ (∑ t ∈ J, c t * X t x) u) : ℝ) * Complex.I) ∂P
          = ∫ ω, Complex.exp (Complex.I * (∑ t ∈ J, (u * c t) * X t ω : ℝ)) ∂P := by
            apply integral_congr_ae
            filter_upwards with ω
            congr 1
            rw [RCLike.inner_apply]
            rw [show (starRingEnd ℝ) (∑ t ∈ J, c t * X t ω) = ∑ t ∈ J, c t * X t ω from by simp]
            rw [mul_comm]
            have hsum : u * (∑ t ∈ J, c t * X t ω) = ∑ t ∈ J, u * c t * X t ω := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun t _ => by ring
            rw [hsum]
          _ = Complex.exp (-(1 / 2) * ∑ s ∈ J, ∑ t ∈ J, (u * c s) * (u * c t) * ρ s t) := hconst
          _ = Complex.exp (-(1 / 2) * (u ^ 2 * ∑ s ∈ J, ∑ t ∈ J, c s * c t * ρ s t)) := by
            congr 1
            congr 1
            push_cast
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            ring
    have hQ_nonneg : ∀ (J : Finset T) (c : T → ℝ),
        0 ≤ ∑ s ∈ J, ∑ t ∈ J, c s * c t * ρ s t := by
      intro J c
      let Y : Ω → ℝ := fun ω => ∑ t ∈ J, c t * X t ω
      have hnorm : ‖charFun (P.map Y) 1‖ ≤ 1 := norm_charFun_le_one _
      rw [hcharY J c 1, Complex.norm_exp, Real.exp_le_one_iff] at hnorm
      have hnorm' : -(1 / 2 : ℝ) * (1 ^ 2 * ∑ s ∈ J, ∑ t ∈ J, c s * c t * ρ s t) ≤ 0 := by
        simpa using hnorm
      linarith
    have hlaw : ∀ (J : Finset T) (c : T → ℝ),
        let Y : Ω → ℝ := fun ω => ∑ t ∈ J, c t * X t ω
        let Q : ℝ := ∑ s ∈ J, ∑ t ∈ J, c s * c t * ρ s t
        P.map Y = gaussianReal 0 (NNReal.mk Q (hQ_nonneg J c)) ∧
        (∫ ω, Y ω ∂P = 0) ∧ Var[Y; P] = Q ∧ MemLp Y 2 P := by
      intro J c
      dsimp only
      set Y : Ω → ℝ := fun ω => ∑ t ∈ J, c t * X t ω
      set Q : ℝ := ∑ s ∈ J, ∑ t ∈ J, c s * c t * ρ s t
      have hY : AEMeasurable Y P := by
        refine Finset.aemeasurable_fun_sum J ?_
        intro t _
        exact (h.aemeasurable t).const_mul (c t)
      have hQ : 0 ≤ Q := hQ_nonneg J c
      have hmap : P.map Y = gaussianReal 0 (NNReal.mk Q hQ) := by
        apply Measure.ext_of_charFun
        funext u
        rw [hcharY J c u, charFun_gaussianReal]
        congr 1
        simp only [Complex.ofReal_zero]
        rw [NNReal.coe_mk]
        have hQcast : ((Q : ℝ) : ℂ) =
            ∑ x ∈ J, ∑ x_1 ∈ J, ((c x * c x_1 * ρ x x_1 : ℝ) : ℂ) := by
          dsimp only [Q]
          push_cast
          rfl
        rw [hQcast]
        ring
      refine ⟨hmap, ?_, ?_, ?_⟩
      · calc ∫ ω, Y ω ∂P = ∫ x : ℝ, x ∂(P.map Y) :=
              (integral_map (μ := P) (φ := Y) (f := (id : ℝ → ℝ)) hY aestronglyMeasurable_id).symm
          _ = ∫ x : ℝ, x ∂gaussianReal 0 (NNReal.mk Q hQ) := by rw [hmap]
          _ = 0 := by simp [integral_id_gaussianReal]
      · rw [← variance_id_map hY, hmap, variance_id_gaussianReal, NNReal.coe_mk]
      · have hgauss : IsGaussian (P.map Y) := by
          rw [hmap]
          infer_instance
        have hmemid : MemLp id 2 (P.map Y) := IsGaussian.memLp_two_id
        have h2 := (memLp_map_measure_iff aestronglyMeasurable_id hY).mp hmemid
        simpa using h2
    have hmean : ∀ t, ∫ ω, X t ω ∂P = 0 := by
      intro t
      have h1 := (hlaw {t} (fun _ => 1)).2.1
      simpa using h1
    have hmem (t : T) : MemLp (X t) 2 P := by
      have h1 := (hlaw {t} (fun _ => 1)).2.2.2
      simpa using h1
    have hvar_self : ∀ t, Var[X t; P] = ρ t t := by
      intro t
      have h1 := (hlaw {t} (fun _ => 1)).2.2.1
      simpa using h1
    have hcov : ∀ s t, cov[X s, X t; P] = ρ s t := by
      intro s t
      by_cases hst : s = t
      · subst t
        rw [covariance_self (h.aemeasurable s), hvar_self s]
      · have hst' : s ≠ t := hst
        have h1 := (hlaw {s, t} (fun _ => 1)).2.2.1
        have hfun : (fun ω => ∑ u ∈ ({s, t} : Finset T), (1 : ℝ) * X u ω) =
            fun ω => X s ω + X t ω := by
          funext ω
          rw [Finset.sum_pair hst]
          ring
        rw [hfun] at h1
        have hQval : ∑ x ∈ ({s, t} : Finset T), ∑ y ∈ ({s, t} : Finset T),
            (1 : ℝ) * 1 * ρ x y = ρ s s + 2 * ρ s t + ρ t t := by
          rw [Finset.sum_pair hst]
          rw [Finset.sum_pair hst, Finset.sum_pair hst, hρ t s]
          ring
        rw [hQval] at h1
        have hvadd := variance_fun_add (μ := P) (X := X s) (Y := X t) (hmem s) (hmem t)
        rw [hvar_self s, hvar_self t] at hvadd
        rw [hvadd] at h1
        linarith
    refine ⟨?_, hmean, hcov⟩
    rw [Kallenberg.Internal.Brownian.isGaussianProcess_iff_linearCombination]
    intro n t c
    let J : Finset T := Finset.univ.image t
    let c' : T → ℝ := fun r => ∑ i : Fin n, if t i = r then c i else 0
    have hfun : (fun ω => ∑ i : Fin n, c i * X (t i) ω) =
        (fun ω => ∑ u ∈ J, c' u * X u ω) := by
      funext ω
      simp only [J, c']
      calc ∑ i : Fin n, c i * X (t i) ω
          = ∑ i : Fin n, ∑ u ∈ Finset.univ.image t, (if t i = u then c i else 0) * X u ω := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_eq_single (t i)]
              · simp
              · intro u _ hne; simp [hne.symm]
              · intro hnot; exact absurd (Finset.mem_image_of_mem t (Finset.mem_univ i)) hnot
        _ = ∑ u ∈ Finset.univ.image t, ∑ i : Fin n, (if t i = u then c i else 0) * X u ω := by
              rw [Finset.sum_comm]
        _ = ∑ u ∈ Finset.univ.image t, (∑ i : Fin n, if t i = u then c i else 0) * X u ω := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_mul]
    rw [hfun]
    have hmap := (hlaw J c').1
    have hmeas : AEMeasurable (fun ω => ∑ u ∈ J, c' u * X u ω) P := by
      refine Finset.aemeasurable_fun_sum J ?_
      intro u _
      exact (h.aemeasurable u).const_mul (c' u)
    refine ⟨hmeas, ?_⟩
    rw [hmap]
    infer_instance
  · rintro ⟨hX, hmean, hcov⟩
    refine ⟨hX.aemeasurable, ?_⟩
    intro J c
    rw [condExp_bot]
    filter_upwards with ω
    let Y : Ω → ℝ := fun ω => ∑ t ∈ J, c t * X t ω
    let Q : ℝ := ∑ s ∈ J, ∑ t ∈ J, c s * c t * ρ s t
    have hYlaw : HasGaussianLaw Y P := by
      have hsm := hX.smul c
      have hsum := hsm.hasGaussianLaw_fun_sum (I := J)
      simpa [Y, smul_eq_mul] using hsum
    have hIntY : ∫ ω, Y ω ∂P = 0 := by
      have hint : ∀ t ∈ J, Integrable (fun ω => c t * X t ω) P := by
        intro t _
        exact (hX.hasGaussianLaw_eval t).integrable.const_mul (c t)
      calc ∫ ω, Y ω ∂P = ∫ ω, ∑ t ∈ J, c t * X t ω ∂P := rfl
        _ = ∑ t ∈ J, ∫ ω, c t * X t ω ∂P := integral_finsetSum J hint
        _ = ∑ t ∈ J, c t * ∫ ω, X t ω ∂P := by
              refine Finset.sum_congr rfl fun t _ => integral_const_mul _ _
        _ = 0 := by simp [hmean]
    have hvarY : Var[Y; P] = Q := by
      have hmem : ∀ t ∈ J, MemLp (fun ω => c t * X t ω) 2 P := by
        intro t _
        exact (hX.hasGaussianLaw_eval t).memLp_two.const_mul (c t)
      have h1 := variance_fun_sum' (μ := P) (X := fun t ω => c t * X t ω) hmem
      calc Var[Y; P] = Var[fun ω => ∑ t ∈ J, c t * X t ω; P] := rfl
        _ = ∑ s ∈ J, ∑ t ∈ J, cov[fun ω => c s * X s ω, fun ω => c t * X t ω; P] := h1
        _ = ∑ s ∈ J, ∑ t ∈ J, c s * c t * ρ s t := by
              refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
              rw [covariance_const_mul_left, covariance_const_mul_right, hcov s t]
              ring
        _ = Q := rfl
    have hYmeas : AEMeasurable Y P :=
      Finset.aemeasurable_fun_sum J (fun t _ => (hX.aemeasurable t).const_mul (c t))
    have hchar := hYlaw.charFun_map_eq 1
    have hL : charFun (P.map Y) 1 =
        ∫ ω, Complex.exp (Complex.I * (Y ω : ℝ)) ∂P := by
      rw [charFun_apply, integral_map hYmeas (by fun_prop)]
      apply integral_congr_ae
      filter_upwards with ω
      congr 1
      rw [RCLike.inner_apply]
      simp
      ring
    rw [hL] at hchar
    have hmean' : (∫ ω, inner ℝ (1 : ℝ) (Y ω) ∂P : ℝ) = 0 := by
      have hfun : (fun ω => inner ℝ (1 : ℝ) (Y ω)) = Y := by
        funext ω
        rw [RCLike.inner_apply]
        simp
      rw [hfun, hIntY]
    have hvar' : Var[fun ω => inner ℝ (1 : ℝ) (Y ω); P] = Q := by
      have hfun : (fun ω => inner ℝ (1 : ℝ) (Y ω)) = Y := by
        funext ω
        rw [RCLike.inner_apply]
        simp
      rw [hfun, hvarY]
    rw [hmean', hvar'] at hchar
    change ∫ ω, Complex.exp (Complex.I * (Y ω : ℝ)) ∂P = Complex.exp (-(1 / 2) * (Q : ℂ))
    rw [hchar]
    congr 1
    push_cast
    ring

private lemma exists_coeff_finset {T : Type*} (s : Finset T) (L : StrongDual ℝ (s → ℝ)) :
    ∃ c : s → ℝ, ∀ x : s → ℝ, L x = ∑ t : s, c t * x t := by
  classical
  refine ⟨fun t => L (Pi.single (M := fun _ : s => ℝ) t (1 : ℝ)), fun x => ?_⟩
  have hx : x = ∑ t : s, x t • Pi.single (M := fun _ : s => ℝ) t (1 : ℝ) := by
    ext u
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul]
  ring

omit [IsProbabilityMeasure P] in
private lemma condExp_bdd_one {𝓖 : MeasurableSpace Ω} {H : Set Ω} :
    ∀ᵐ ω ∂P, |((P⟦H | 𝓖⟧) ω)| ≤ 1 := by
  have hb : ∀ᵐ ω ∂P, |(H.indicator (fun _ => (1 : ℝ)) ω)| ≤ (1 : ℝ≥0) := by
    filter_upwards with ω
    by_cases h : ω ∈ H <;> simp [Set.indicator, h]
  simpa using ae_bdd_abs_condExp_of_ae_bdd_abs (μ := P) (m := 𝓖) hb

omit [IsProbabilityMeasure P] in
private lemma condExp_nonneg_one {𝓖 : MeasurableSpace Ω} {H : Set Ω} :
    0 ≤ᵐ[P] (P⟦H | 𝓖⟧) := by
  refine condExp_nonneg (μ := P) (m := 𝓖) ?_
  filter_upwards with ω
  by_cases h : ω ∈ H <;> simp [Set.indicator, h]

private lemma finite_withDensity_condExp_indicator
    {𝓖 : MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ m) {G H : Set Ω}
    (_hG : MeasurableSet[𝓖] G) :
    IsFiniteMeasure (P.withDensity (fun ω => G.indicator (fun ω => ENNReal.ofReal ((P⟦H | 𝓖⟧) ω)) ω)) := by
  have hcond_meas : Measurable[m] (fun ω => (P⟦H | 𝓖⟧) ω) :=
    (stronglyMeasurable_condExp (μ := P) (m := 𝓖) (f := H.indicator (fun _ => (1 : ℝ)))).mono h𝓖 |>.measurable
  have hρ_le_one : ∀ᵐ ω ∂P,
      G.indicator (fun ω => ENNReal.ofReal ((P⟦H | 𝓖⟧) ω)) ω ≤ 1 := by
    filter_upwards [condExp_bdd_one (𝓖 := 𝓖) (H := H)] with ω hω
    by_cases h : ω ∈ G
    · simp only [Set.indicator_of_mem h]
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (abs_le.mp hω).2
    · simp [Set.indicator_of_notMem h]
  apply isFiniteMeasure_withDensity
  refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
  calc ∫⁻ ω, G.indicator (fun ω => ENNReal.ofReal ((P⟦H | 𝓖⟧) ω)) ω ∂P
      ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := lintegral_mono_ae hρ_le_one
    _ = 1 := by simp

private lemma real_withDensity_condExp_indicator
    {𝓖 : MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ m) {G H : Set Ω}
    (hG : MeasurableSet[𝓖] G) (_hH : MeasurableSet[m] H) {C : Set Ω} (hC : MeasurableSet[m] C) :
    let ρ : Ω → ℝ≥0∞ := fun ω => G.indicator (fun ω => ENNReal.ofReal ((P⟦H | 𝓖⟧) ω)) ω
    (P.withDensity ρ).real C = ∫ ω in G ∩ C, (P⟦H | 𝓖⟧) ω ∂P := by
  classical
  intro ρ
  have hG_m : MeasurableSet[m] G := h𝓖 G hG
  have hcond_meas : Measurable[m] (fun ω => (P⟦H | 𝓖⟧) ω) :=
    (stronglyMeasurable_condExp (μ := P) (m := 𝓖) (f := H.indicator (fun _ => (1 : ℝ)))).mono h𝓖 |>.measurable
  have hρ_meas : Measurable[m] ρ := (ENNReal.measurable_ofReal.comp hcond_meas).indicator hG_m
  have hρ_lt_top : ∀ᵐ ω ∂P, ρ ω < ∞ := by
    filter_upwards [condExp_bdd_one (𝓖 := 𝓖) (H := H)] with ω hω
    by_cases h : ω ∈ G
    · simp only [ρ, Set.indicator_of_mem h]
      exact ENNReal.ofReal_lt_top
    · simp [ρ, Set.indicator_of_notMem h]
  have : IsFiniteMeasure (P.withDensity ρ) := finite_withDensity_condExp_indicator h𝓖 hG
  have hstep : (P.withDensity ρ).real C = ∫ x in C, (1 : ℝ) ∂(P.withDensity ρ) := by
    rw [setIntegral_const]
    simp
  rw [hstep, ← integral_indicator hC]
  rw [@integral_withDensity_eq_integral_toReal_smul Ω ℝ m P _ _ ρ hρ_meas hρ_lt_top (fun x => C.indicator (fun _ => (1 : ℝ)) x)]
  have htoReal : ∀ᵐ ω ∂P,
      (ρ ω).toReal * C.indicator (fun _ => (1 : ℝ)) ω =
        (G.indicator (fun ω => (P⟦H | 𝓖⟧) ω) ω) * C.indicator (fun _ => (1 : ℝ)) ω := by
    filter_upwards [condExp_nonneg_one (𝓖 := 𝓖) (H := H)] with ω hω
    by_cases h : ω ∈ G
    · simp [ρ, Set.indicator, h, ENNReal.toReal_ofReal hω]
    · simp [ρ, Set.indicator, h]
  simp only [smul_eq_mul]
  rw [integral_congr_ae htoReal]
  have hfun : (fun a : Ω => G.indicator (fun ω => (P⟦H | 𝓖⟧) ω) a *
      C.indicator (fun _ => (1 : ℝ)) a) =
      (G ∩ C).indicator (fun ω => (P⟦H | 𝓖⟧) ω) := by
    funext a
    by_cases hGω : a ∈ G <;> by_cases hCω : a ∈ C <;> simp [Set.indicator, hGω, hCω]
  rw [hfun, integral_indicator (hG_m.inter hC)]

private lemma pushforward_cylinder_eq
    {T : Type*} {X : T → Ω → ℝ} {𝓖 : MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ m)
    (hX : ∀ t, Measurable[m] (X t))
    {A : Set Ω} (hA : MeasurableSet[𝓖] A)
    {H : Set Ω} (hH : MeasurableSet[m] H)
    (hchar : ∀ (J : Finset T) (c : T → ℝ),
      P[fun ω => Complex.exp (Complex.I * ∑ t ∈ J, (c t * X t ω : ℝ)) * (H.indicator (fun _ => (1 : ℂ)) ω) | 𝓖] =ᵐ[P]
        fun ω => (P[fun ω => Complex.exp (Complex.I * ∑ t ∈ J, (c t * X t ω : ℝ)) | 𝓖]) ω *
          ((P⟦H | 𝓖⟧) ω))
    (s : Finset T) :
    let Xs : Ω → (s → ℝ) := fun ω t => X t ω
    let μ1 : @Measure Ω m := P.restrict (A ∩ H)
    let ρ : Ω → ℝ≥0∞ := fun ω => A.indicator (fun ω => ENNReal.ofReal ((P⟦H | 𝓖⟧) ω)) ω
    let μ2 : @Measure Ω m := P.withDensity ρ
    @Measure.map Ω (s → ℝ) m _ Xs μ1 = @Measure.map Ω (s → ℝ) m _ Xs μ2 := by
  classical
  intro Xs μ1 ρ μ2
  let ν1 : Measure (s → ℝ) := @Measure.map Ω (s → ℝ) m _ Xs μ1
  let ν2 : Measure (s → ℝ) := @Measure.map Ω (s → ℝ) m _ Xs μ2
  change ν1 = ν2
  have hA_m : MeasurableSet[m] A := h𝓖 A hA
  have hAH : MeasurableSet[m] (A ∩ H) := hA_m.inter hH
  have hXs_meas : Measurable[m] Xs :=
    @Measurable.of_eval Ω s (fun _ : s => ℝ) m _ Xs (fun t => hX (t : T))
  have hcond_meas : Measurable[m] (fun ω => (P⟦H | 𝓖⟧) ω) := by
    exact (stronglyMeasurable_condExp (μ := P) (m := 𝓖)
      (f := H.indicator (fun _ => (1 : ℝ)))).mono h𝓖 |>.measurable
  have hρ_meas : Measurable[m] ρ := by
    exact (ENNReal.measurable_ofReal.comp hcond_meas).indicator hA_m
  have hρ_lt_top : ∀ᵐ ω ∂P, ρ ω < ∞ := by
    filter_upwards [condExp_bdd_one (𝓖 := 𝓖) (H := H)] with ω hω
    by_cases h : ω ∈ A
    · simp only [ρ, Set.indicator_of_mem h]
      exact ENNReal.ofReal_lt_top
    · simp [ρ, Set.indicator_of_notMem h]
  have hρ_le_one : ∀ᵐ ω ∂P, ρ ω ≤ 1 := by
    filter_upwards [condExp_bdd_one (𝓖 := 𝓖) (H := H)] with ω hω
    by_cases h : ω ∈ A
    · simp only [ρ, Set.indicator_of_mem h]
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (abs_le.mp hω).2
    · simp [ρ, Set.indicator_of_notMem h]
  have hlinf : ∫⁻ ω, ρ ω ∂P ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
    calc ∫⁻ ω, ρ ω ∂P ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := lintegral_mono_ae hρ_le_one
      _ = 1 := by simp
  have : IsFiniteMeasure μ2 := isFiniteMeasure_withDensity hlinf
  apply Measure.ext_of_charFunDual
  funext L
  obtain ⟨c, hc⟩ := exists_coeff_finset s L
  let cT : T → ℝ := fun t => if h : t ∈ s then c ⟨t, h⟩ else 0
  let Efun : Ω → ℂ := fun ω => Complex.exp (L (Xs ω) * Complex.I)
  have hEfun_meas : Measurable[m] Efun := by
    exact Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp (L.continuous.measurable.comp hXs_meas)).mul
        measurable_const)
  have hF_cont : Continuous (fun x : s → ℝ => Complex.exp (L x * Complex.I)) := by
    fun_prop
  have hEfun : ∀ ω, Efun ω = Complex.exp (Complex.I * ∑ t ∈ s, cT t * X t ω) := by
    intro ω
    simp only [Efun]
    have hsum : ∑ t : s, c t * Xs ω t = ∑ t : s, cT (t : T) * X (t : T) ω := by
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [cT, t.2, Xs]
    rw [← Finset.sum_coe_sort s (fun t : T => cT t * X t ω), ← hsum, ← hc (Xs ω)]
    rw [mul_comm]
  have hchar_s := hchar s cT
  have h1 : (fun ω => Complex.exp (Complex.I * ∑ t ∈ s, cT t * X t ω) *
      (H.indicator (fun _ => (1 : ℂ)) ω)) =
      (fun ω => Efun ω * (H.indicator (fun _ => (1 : ℂ)) ω)) := by
    funext ω; rw [hEfun ω]
  have h2 : (fun ω => Complex.exp (Complex.I * ∑ t ∈ s, cT t * X t ω)) = Efun := by
    funext ω; exact (hEfun ω).symm
  rw [h1, h2] at hchar_s
  have hcond_eq : P[fun ω => Efun ω * (H.indicator (fun _ => (1 : ℂ)) ω) | 𝓖] =ᵐ[P]
      fun ω => (P[fun ω => Efun ω | 𝓖]) ω * ((P⟦H | 𝓖⟧) ω) := hchar_s
  have hint_f : Integrable (fun ω => Efun ω * (H.indicator (fun _ => (1 : ℂ)) ω)) P := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact (hEfun_meas.mul (measurable_const.indicator hH)).aestronglyMeasurable
    · filter_upwards with ω
      by_cases h : ω ∈ H
      · simp [Set.indicator, h, Efun, Complex.norm_exp]
      · simp [Set.indicator, h]
  have hint_g : Integrable Efun P := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact hEfun_meas.aestronglyMeasurable
    · filter_upwards with ω
      simp [Efun, Complex.norm_exp]
  have hIntA : ∫ ω in A, Efun ω * (H.indicator (fun _ => (1 : ℂ)) ω) ∂P =
      ∫ ω in A, (P[fun ω => Efun ω | 𝓖]) ω * ((P⟦H | 𝓖⟧) ω) ∂P := by
    rw [← setIntegral_condExp h𝓖 hint_f hA]
    refine setIntegral_congr_ae (h𝓖 A hA) ?_
    filter_upwards [hcond_eq] with ω hω _
    exact hω
  -- Compute charFunDual ν1
  have hChar1 : charFunDual ν1 L = ∫ ω in A ∩ H, Efun ω ∂P := by
    rw [charFunDual_apply]
    change ∫ x : s → ℝ, Complex.exp (L x * Complex.I) ∂ν1 = ∫ ω in A ∩ H, Efun ω ∂P
    rw [show ν1 = @Measure.map Ω (s → ℝ) m _ Xs μ1 from rfl]
    rw [integral_map hXs_meas.aemeasurable hF_cont.aestronglyMeasurable]
  -- Rewrite hIntA LHS as charFunDual ν1
  have hL : ∫ ω in A, Efun ω * (H.indicator (fun _ => (1 : ℂ)) ω) ∂P =
      ∫ ω in A ∩ H, Efun ω ∂P := by
    rw [← integral_indicator (h𝓖 A hA)]
    rw [← integral_indicator hAH]
    refine integral_congr_ae ?_
    filter_upwards with ω
    by_cases hAω : ω ∈ A <;> by_cases hHω : ω ∈ H <;> simp [Set.indicator, hAω, hHω]
  -- Pull-out to relate RHS of hIntA to ∫ g * Efun
  let g : Ω → ℝ := fun ω => A.indicator (fun ω => (P⟦H | 𝓖⟧) ω) ω
  have hg_meas : AEStronglyMeasurable[𝓖] g P := by
    exact ((stronglyMeasurable_condExp (μ := P) (m := 𝓖)
      (f := H.indicator (fun _ => (1 : ℝ)))).indicator hA).aestronglyMeasurable
  have hg_meas_m : AEStronglyMeasurable[m] g P := by
    exact (hcond_meas.indicator hA_m).aestronglyMeasurable
  have hg_bdd_ae : ∀ᵐ ω ∂P, |g ω| ≤ 1 := by
    filter_upwards [condExp_bdd_one (𝓖 := 𝓖) (H := H)] with ω hω
    by_cases h : ω ∈ A
    · simp [g, Set.indicator, h, hω]
    · simp [g, Set.indicator, h]
  -- Pull-out step
  have hg_int : Integrable g P := by
    refine (integrable_const (1 : ℝ)).mono' hg_meas_m ?_
    filter_upwards [hg_bdd_ae] with ω hω
    simpa [Real.norm_eq_abs] using hω
  have hgE_int : Integrable (g • Efun) P := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact hg_meas_m.smul hEfun_meas.aestronglyMeasurable
    · filter_upwards [hg_bdd_ae] with ω hω
      calc ‖(g • Efun) ω‖ = ‖g ω • Efun ω‖ := rfl
        _ = |g ω| * ‖Efun ω‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * 1 := by
            have hE : ‖Efun ω‖ = 1 := by simp [Efun]
            rw [hE, mul_one]
            simpa using hω
        _ = 1 := by norm_num
  have hpull := condExp_smul_of_aestronglyMeasurable_left (μ := P) (m := 𝓖)
    (f := g) (g := Efun) hg_meas hgE_int hint_g
  have hR1 : ∫ ω in A, (P[fun ω => Efun ω | 𝓖]) ω * ((P⟦H | 𝓖⟧) ω) ∂P =
      ∫ ω, (g ω : ℂ) * Efun ω ∂P := by
    have hstep1 : ∫ ω in A, (P[fun ω => Efun ω | 𝓖]) ω * ((P⟦H | 𝓖⟧) ω) ∂P =
        ∫ ω, (g ω : ℂ) * (P[fun ω => Efun ω | 𝓖]) ω ∂P := by
      rw [← integral_indicator (h𝓖 A hA)]
      refine integral_congr_ae ?_
      filter_upwards with ω
      by_cases hAω : ω ∈ A <;> simp [g, Set.indicator, hAω, mul_comm]
    rw [hstep1]
    calc ∫ ω, (g ω : ℂ) * (P[fun ω => Efun ω | 𝓖]) ω ∂P
        = ∫ ω, (g ω • (P[fun ω => Efun ω | 𝓖]) ω) ∂P := by
            refine integral_congr_ae ?_
            filter_upwards with ω
            simp [Complex.real_smul]
      _ = ∫ ω, (P[fun ω => g ω • Efun ω | 𝓖]) ω ∂P := by
            exact (integral_congr_ae hpull).symm
      _ = ∫ ω, (g ω • Efun ω) ∂P := by
            rw [integral_condExp h𝓖]
      _ = ∫ ω, (g ω : ℂ) * Efun ω ∂P := by
            refine integral_congr_ae ?_
            filter_upwards with ω
            simp [Complex.real_smul]
  -- Compare charFunDual ν1 and ν2
  have hChar2 : charFunDual ν2 L = ∫ ω, (g ω : ℂ) * Efun ω ∂P := by
    rw [charFunDual_apply]
    change ∫ x : s → ℝ, Complex.exp (L x * Complex.I) ∂ν2 = ∫ ω, (g ω : ℂ) * Efun ω ∂P
    rw [show ν2 = @Measure.map Ω (s → ℝ) m _ Xs μ2 from rfl]
    rw [integral_map hXs_meas.aemeasurable hF_cont.aestronglyMeasurable]
    change ∫ ω, Efun ω ∂μ2 = ∫ ω, (g ω : ℂ) * Efun ω ∂P
    rw [show μ2 = P.withDensity ρ from rfl]
    rw [@integral_withDensity_eq_integral_toReal_smul Ω ℂ m P _ _ ρ hρ_meas hρ_lt_top Efun]
    refine integral_congr_ae ?_
    filter_upwards [condExp_nonneg_one (𝓖 := 𝓖) (H := H)] with ω hω
    by_cases hAω : ω ∈ A
    · simp [ρ, g, Set.indicator, hAω, ENNReal.toReal_ofReal hω, Complex.real_smul]
    · simp [ρ, g, Set.indicator, hAω]
  rw [hChar1, hChar2]
  calc ∫ ω in A ∩ H, Efun ω ∂P
      = ∫ ω in A, Efun ω * (H.indicator (fun _ => (1 : ℂ)) ω) ∂P := hL.symm
    _ = ∫ ω in A, (P[fun ω => Efun ω | 𝓖]) ω * ((P⟦H | 𝓖⟧) ω) ∂P := hIntA
    _ = ∫ ω, (g ω : ℂ) * Efun ω ∂P := hR1

private lemma isPiSystem_preimage_cylinders {T : Type*} (Xall : Ω → T → ℝ) :
    IsPiSystem (Set.preimage Xall '' measurableCylinders (fun _ : T => ℝ)) := by
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ ⟨ω, hω⟩
  refine ⟨s ∩ t, (isPiSystem_measurableCylinders (α := fun _ : T => ℝ)) s hs t ht ⟨Xall ω, hω⟩, ?_⟩
  rw [Set.preimage_inter]

private lemma generateFrom_preimage_cylinders {T : Type*} (Xall : Ω → T → ℝ) :
    MeasurableSpace.generateFrom (Set.preimage Xall '' measurableCylinders (fun _ : T => ℝ)) =
      MeasurableSpace.comap Xall inferInstance := by
  rw [← MeasurableSpace.comap_generateFrom, generateFrom_measurableCylinders]

private lemma condExp_sup_eq_of_hchar
    {T : Type*} {X : T → Ω → ℝ} {𝓖 : MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ m)
    (hX : ∀ t, Measurable[m] (X t))
    {H : Set Ω} (hH : MeasurableSet[m] H)
    (hchar : ∀ (J : Finset T) (c : T → ℝ),
      P[fun ω => Complex.exp (Complex.I * ∑ t ∈ J, (c t * X t ω : ℝ)) * (H.indicator (fun _ => (1 : ℂ)) ω) | 𝓖] =ᵐ[P]
        fun ω => (P[fun ω => Complex.exp (Complex.I * ∑ t ∈ J, (c t * X t ω : ℝ)) | 𝓖]) ω *
          ((P⟦H | 𝓖⟧) ω)) :
    (P⟦H | MeasurableSpace.comap (fun ω t => X t ω) inferInstance ⊔ 𝓖⟧) =ᵐ[P] (P⟦H | 𝓖⟧) := by
  classical
  let Xall : Ω → T → ℝ := fun ω t => X t ω
  let 𝓕 : MeasurableSpace Ω := MeasurableSpace.comap Xall inferInstance
  have hXall : Measurable[m] Xall :=
    @Measurable.of_eval Ω T (fun _ : T => ℝ) m _ Xall (fun t => hX t)
  have h𝓕 : 𝓕 ≤ m := hXall.comap_le
  let Ccyl : Set (Set Ω) := Set.preimage Xall '' measurableCylinders (fun _ : T => ℝ)
  have hCpi : IsPiSystem Ccyl := isPiSystem_preimage_cylinders Xall
  have hCgen : MeasurableSpace.generateFrom Ccyl = 𝓕 := generateFrom_preimage_cylinders Xall
  have hInter : ∀ G C, MeasurableSet[𝓖] G → MeasurableSet[𝓕] C →
      ∫ ω in G ∩ C, (P⟦H | 𝓖⟧) ω ∂P = ∫ ω in G ∩ C, (H.indicator (fun _ => (1 : ℝ))) ω ∂P := by
    intro G C hG hC
    have hG_m : MeasurableSet[m] G := h𝓖 G hG
    have hC_m : MeasurableSet[m] C := h𝓕 C hC
    let μ1 : @Measure Ω m := P.restrict (G ∩ H)
    let ρ : Ω → ℝ≥0∞ := fun ω => G.indicator (fun ω => ENNReal.ofReal ((P⟦H | 𝓖⟧) ω)) ω
    let μ2 : @Measure Ω m := P.withDensity ρ
    have : IsFiniteMeasure μ2 := finite_withDensity_condExp_indicator h𝓖 hG
    have hμeq_cyl : ∀ C' ∈ Ccyl, μ1 C' = μ2 C' := by
      intro C' hC'
      obtain ⟨D, hD, rfl⟩ := hC'
      obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders D).mp hD
      let Xs : Ω → s → ℝ := fun ω t => X t ω
      have hXs_meas : Measurable[m] Xs :=
        @Measurable.of_eval Ω s (fun _ : s => ℝ) m _ Xs (fun t => hX (t : T))
      have hpush := pushforward_cylinder_eq (P := P) (m := m) h𝓖 hX hG hH hchar s
      dsimp only at hpush
      have hval := congrArg (fun ν : Measure (s → ℝ) => ν S) hpush
      rw [Measure.map_apply hXs_meas hS, Measure.map_apply hXs_meas hS] at hval
      change μ1 (Xs ⁻¹' S) = μ2 (Xs ⁻¹' S) at hval
      have hpre : Xall ⁻¹' cylinder s S = Xs ⁻¹' S := rfl
      rw [hpre]
      exact hval
    have h_univ : μ1 Set.univ = μ2 Set.univ := by
      rw [← ofReal_measureReal (μ := μ1) (s := Set.univ),
        ← ofReal_measureReal (μ := μ2) (s := Set.univ)]
      congr 1
      have h2 := real_withDensity_condExp_indicator (P := P) h𝓖 hG hH
        (C := (Set.univ : Set Ω)) MeasurableSet.univ
      dsimp only at h2
      change μ2.real Set.univ = ∫ ω in G ∩ Set.univ, (P⟦H | 𝓖⟧) ω ∂P at h2
      rw [Set.inter_univ] at h2
      rw [h2]
      have h1 : μ1.real Set.univ = P.real (G ∩ H) := by
        simp [μ1]
      rw [h1]
      rw [setIntegral_condExp h𝓖 ((integrable_const (1 : ℝ)).indicator hH) hG]
      rw [← integral_indicator hG_m]
      have hfun : (fun ω => G.indicator (H.indicator (fun _ => (1 : ℝ))) ω) =
          (G ∩ H).indicator (fun _ => (1 : ℝ)) := by
        funext ω
        by_cases hGω : ω ∈ G <;> by_cases hHω : ω ∈ H <;> simp [Set.indicator, hGω, hHω]
      rw [hfun, integral_indicator (hG_m.inter hH), setIntegral_const]
      simp
    have hμeq : ∀ C', MeasurableSet[𝓕] C' → μ1 C' = μ2 C' := by
      intro C' hC'
      exact MeasureTheory.ext_on_measurableSpace_of_generate_finite (m₀ := m)
        (μ := μ1) (ν := μ2) Ccyl hμeq_cyl h𝓕 hCgen.symm hCpi h_univ hC'
    have heqC : μ1 C = μ2 C := hμeq C hC
    have hμ1 : μ1.real C = P.real (G ∩ H ∩ C) := by
      rw [measureReal_restrict_apply hC_m]
      congr 1
      ext x
      simp [and_assoc, and_comm]
    have hμ2 : μ2.real C = ∫ ω in G ∩ C, (P⟦H | 𝓖⟧) ω ∂P := by
      have h := real_withDensity_condExp_indicator (P := P) h𝓖 hG hH hC_m
      dsimp only at h
      change μ2.real C = ∫ ω in G ∩ C, (P⟦H | 𝓖⟧) ω ∂P at h
      exact h
    have hreal : P.real (G ∩ H ∩ C) = ∫ ω in G ∩ C, (P⟦H | 𝓖⟧) ω ∂P := by
      rw [← hμ1, ← hμ2]
      exact congrArg ENNReal.toReal heqC
    rw [← hreal]
    rw [← integral_indicator (hG_m.inter hC_m)]
    have hfun : (fun ω => (G ∩ C).indicator (H.indicator (fun _ => (1 : ℝ))) ω) =
        (G ∩ H ∩ C).indicator (fun _ => (1 : ℝ)) := by
      funext ω
      by_cases hGω : ω ∈ G <;> by_cases hCω : ω ∈ C <;> by_cases hHω : ω ∈ H <;>
        simp [Set.indicator, hGω, hCω, hHω]
    rw [hfun, integral_indicator ((hG_m.inter hH).inter hC_m), setIntegral_const]
    simp [Set.inter_assoc]
  have hIntIntegral : ∀ A, MeasurableSet[𝓕 ⊔ 𝓖] A →
      ∫ ω in A, (P⟦H | 𝓖⟧) ω ∂P = ∫ ω in A, (H.indicator (fun _ => (1 : ℝ))) ω ∂P := by
    intro A hA
    exact Kallenberg.Internal.Conditioning.setIntegral_eq_of_forall_inter (P := P) h𝓕 h𝓖
      (integrable_condExp) ((integrable_const (1 : ℝ)).indicator hH)
      (fun F G hF hG => by simpa [Set.inter_comm] using hInter G F hG hF) hA
  have hSup : 𝓕 ⊔ 𝓖 ≤ m := sup_le h𝓕 h𝓖
  have hgm : AEStronglyMeasurable[𝓕 ⊔ 𝓖] (P⟦H | 𝓖⟧) P :=
    StronglyMeasurable.aestronglyMeasurable
      ((stronglyMeasurable_condExp (μ := P) (m := 𝓖)
        (f := H.indicator (fun _ => (1 : ℝ)))).mono le_sup_right)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hSup ((integrable_const (1 : ℝ)).indicator hH) ?_ ?_ hgm
  · intro s _ _
    exact integrable_condExp.integrableOn
  · intro A hA _
    exact hIntIntegral A hA

private lemma condExp_sup_eq_of_forall
    {T : Type*} {X : T → Ω → ℝ} {𝓖 𝓗 : MeasurableSpace Ω} {𝒞 : Set (Set Ω)}
    (h𝓖 : 𝓖 ≤ m) (h𝓗 : 𝓗 ≤ m)
    (hX : ∀ t, Measurable[m] (X t))
    (hCpi : IsPiSystem 𝒞) (hCgen : MeasurableSpace.generateFrom 𝒞 = 𝓗)
    (hcond : ∀ (J : Finset T) (c : T → ℝ) (H : Set Ω), H ∈ 𝒞 →
      P[fun ω => Complex.exp (Complex.I * ∑ t ∈ J, (c t * X t ω : ℝ)) * (H.indicator (fun _ => (1 : ℂ)) ω) | 𝓖] =ᵐ[P]
        fun ω => (P[fun ω => Complex.exp (Complex.I * ∑ t ∈ J, (c t * X t ω : ℝ)) | 𝓖]) ω *
          ((P⟦H | 𝓖⟧) ω)) :
    ∀ H, MeasurableSet[𝓗] H →
      (P⟦H | MeasurableSpace.comap (fun ω t => X t ω) inferInstance ⊔ 𝓖⟧) =ᵐ[P] (P⟦H | 𝓖⟧) := by
  classical
  let 𝓕 : MeasurableSpace Ω := MeasurableSpace.comap (fun ω t => X t ω) inferInstance
  have hXall : Measurable[m] (fun ω t => X t ω) :=
    @Measurable.of_eval Ω T (fun _ : T => ℝ) m _ (fun ω t => X t ω) (fun t => hX t)
  have h𝓕 : 𝓕 ≤ m := hXall.comap_le
  have hm1 : 𝓕 ⊔ 𝓖 ≤ m := sup_le h𝓕 h𝓖
  have hm2 : 𝓖 ≤ m := h𝓖
  let C : ∀ H : Set Ω, MeasurableSet[𝓗] H → Prop := fun H _ =>
    (P⟦H | 𝓕 ⊔ 𝓖⟧) =ᵐ[P] (P⟦H | 𝓖⟧)
  refine MeasurableSpace.induction_on_inter (m := 𝓗) (C := C) hCgen.symm hCpi ?_ ?_ ?_ ?_
  · simp [C]
  · intro H hH
    have hH𝓗 : MeasurableSet[𝓗] H := by
      rw [← hCgen]
      exact MeasurableSpace.measurableSet_generateFrom hH
    have hHm : MeasurableSet[m] H := h𝓗 H hH𝓗
    exact condExp_sup_eq_of_hchar (P := P) (m := m) h𝓖 hX hHm (fun J c => hcond J c H hH)
  · intro H hHm hC
    have hH_m : MeasurableSet[m] H := h𝓗 H hHm
    have hcompl_eq : ∀ (m' : MeasurableSpace Ω), m' ≤ m →
        P[fun ω => Hᶜ.indicator (fun _ => (1 : ℝ)) ω | m'] =ᵐ[P]
          fun ω => 1 - (P[fun ω => H.indicator (fun _ => (1 : ℝ)) ω | m']) ω := by
      intro m' hm'
      have hH_int : Integrable (fun ω => H.indicator (fun _ => (1 : ℝ)) ω) P :=
        (integrable_const (1 : ℝ)).indicator hH_m
      have hfun : (fun ω => Hᶜ.indicator (fun _ => (1 : ℝ)) ω) =
          (fun ω => (1 : ℝ) - H.indicator (fun _ => (1 : ℝ)) ω) := by
        funext ω
        by_cases h : ω ∈ H <;> simp [Set.indicator, h]
      rw [hfun]
      have hsub := condExp_sub (μ := P)
        (f := fun _ : Ω => (1 : ℝ)) (g := fun ω => H.indicator (fun _ => (1 : ℝ)) ω)
        (integrable_const (1 : ℝ)) hH_int m'
      have hconst := condExp_const (μ := P) (m := m') (m₀ := m) hm' (1 : ℝ)
      have hsub' : P[fun ω => (1 : ℝ) - H.indicator (fun _ => (1 : ℝ)) ω | m'] =ᵐ[P]
          fun ω => (1 : ℝ) - (P[fun ω => H.indicator (fun _ => (1 : ℝ)) ω | m']) ω := by
        filter_upwards [hsub] with ω hω
        change P[fun ω => (1 : ℝ) - H.indicator (fun _ => (1 : ℝ)) ω | m'] ω =
          P[fun _ : Ω => (1 : ℝ) | m'] ω -
            P[fun ω => H.indicator (fun _ => (1 : ℝ)) ω | m'] ω at hω
        rw [hω, congrFun hconst ω]
      filter_upwards [hsub'] with ω hω
      rw [hω]
    have e1 := hcompl_eq (𝓕 ⊔ 𝓖) hm1
    have e2 := hcompl_eq 𝓖 hm2
    filter_upwards [e1, e2, hC] with ω h1 h2 hCω
    rw [h1, h2, hCω]
  · intro f hdisj hfm hC
    let ind : ℕ → Ω → ℝ := fun i => (f i).indicator (fun _ => (1 : ℝ))
    have hfm_m : ∀ i, MeasurableSet[m] (f i) := fun i => h𝓗 (f i) (hfm i)
    have hfun : (fun ω => (⋃ i, f i).indicator (fun _ => (1 : ℝ)) ω) =
        fun ω => ∑' i, ind i ω := by
      funext ω
      by_cases h : ∃ i, ω ∈ f i
      · obtain ⟨i0, hi0⟩ := h
        have hmem : ω ∈ (⋃ i, f i) := Set.mem_iUnion.2 ⟨i0, hi0⟩
        have hother : ∀ i ≠ i0, ind i ω = 0 := by
          intro i hi
          have hnot : ω ∉ f i := by
            intro hmem_i
            exact (Set.disjoint_left.mp (hdisj hi) hmem_i) hi0
          simp [ind, hnot]
        rw [Set.indicator_of_mem hmem, tsum_eq_single i0]
        · simp [ind, hi0]
        · intro i hi
          exact hother i hi
      · push Not at h
        have hnot : ω ∉ (⋃ i, f i) := by
          simpa [Set.mem_iUnion] using h
        rw [Set.indicator_of_notMem hnot]
        have hz : (fun i => ind i ω) = fun _ => (0 : ℝ) := by
          funext i
          simp [ind, h i]
        rw [hz, tsum_zero]
    have hmeass : ∀ i, AEStronglyMeasurable[m] (ind i) P := by
      intro i
      exact (measurable_const.indicator (hfm_m i)).aestronglyMeasurable
    have hterm : ∀ i, ∫⁻ ω, ‖ind i ω‖ₑ ∂P = P (f i) := by
      intro i
      have hcoe : (fun ω => ‖ind i ω‖ₑ) = (f i).indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext ω
        by_cases h : ω ∈ f i <;> simp [ind, Set.indicator, h]
      rw [hcoe]
      change ∫⁻ a, (f i).indicator (fun _ => (1 : ℝ≥0∞)) a ∂P = P (f i)
      exact lintegral_indicator_one (hfm_m i)
    have hsum_fin : ∑' i, ∫⁻ ω, ‖ind i ω‖ₑ ∂P ≠ ∞ := by
      simp_rw [hterm]
      rw [← measure_iUnion hdisj hfm_m]
      exact measure_ne_top P _
    have h1 := condExp_tsum (μ := P) (m := 𝓕 ⊔ 𝓖) (f := ind) hmeass hsum_fin
    have h2 := condExp_tsum (μ := P) (m := 𝓖) (f := ind) hmeass hsum_fin
    have htsum_ae : ∀ᵐ ω ∂P,
        ∑' i, (P[fun ω => ind i ω | 𝓕 ⊔ 𝓖]) ω = ∑' i, (P[fun ω => ind i ω | 𝓖]) ω := by
      filter_upwards [ae_all_iff.2 (fun i => hC i)] with ω hω
      exact tsum_congr fun i => hω i
    have h1' : P[fun ω => (⋃ i, f i).indicator (fun _ => (1 : ℝ)) ω | 𝓕 ⊔ 𝓖] =ᵐ[P]
        fun ω => ∑' i, (P[fun ω => ind i ω | 𝓕 ⊔ 𝓖]) ω := by
      rw [hfun]
      simpa [ind] using h1
    have h2' : P[fun ω => (⋃ i, f i).indicator (fun _ => (1 : ℝ)) ω | 𝓖] =ᵐ[P]
        fun ω => ∑' i, (P[fun ω => ind i ω | 𝓖]) ω := by
      rw [hfun]
      simpa [ind] using h2
    filter_upwards [h1', h2', htsum_ae] with ω e1 e2 esum
    rw [e1, esum, e2]

/-- If the conditional characteristic functions of finite real linear combinations of
a process `X` factorize against a π-system `𝒞` generating `𝓗`, then `𝓗` and `σ(X)` are
conditionally independent given `𝓖`. -/
theorem condIndepField_of_forall_condExp
    {T : Type*} {X : T → Ω → ℝ} {𝓖 𝓗 : MeasurableSpace Ω} {𝒞 : Set (Set Ω)}
    (h𝓖 : 𝓖 ≤ m) (h𝓗 : 𝓗 ≤ m)
    (hX : ∀ t, Measurable[m] (X t))
    (hCpi : IsPiSystem 𝒞) (hCgen : MeasurableSpace.generateFrom 𝒞 = 𝓗)
    (hcond : ∀ (J : Finset T) (c : T → ℝ) (H : Set Ω), H ∈ 𝒞 →
      P[fun ω => Complex.exp (Complex.I * ∑ t ∈ J, (c t * X t ω : ℝ)) * (H.indicator (fun _ => (1 : ℂ)) ω) | 𝓖] =ᵐ[P]
        fun ω => (P[fun ω => Complex.exp (Complex.I * ∑ t ∈ J, (c t * X t ω : ℝ)) | 𝓖]) ω *
          ((P⟦H | 𝓖⟧) ω)) :
    CondIndepField 𝓖 (MeasurableSpace.comap (fun ω t => X t ω) inferInstance) 𝓗 P := by
  let 𝓕 : MeasurableSpace Ω := MeasurableSpace.comap (fun ω t => X t ω) inferInstance
  have hXall : Measurable[m] (fun ω t => X t ω) :=
    @Measurable.of_eval Ω T (fun _ : T => ℝ) m _ (fun ω t => X t ω) (fun t => hX t)
  have h𝓕 : 𝓕 ≤ m := hXall.comap_le
  rw [Kallenberg.Internal.Conditioning.condIndepField_iff_condExp_sup_ae_eq h𝓕 h𝓖 h𝓗]
  exact condExp_sup_eq_of_forall (P := P) (m := m) h𝓖 h𝓗 hX hCpi hCgen hcond

variable {S : Type*} [MeasurableSpace S]

private lemma expNeg_oneSubExpNeg_mul_eq (r : NNReal) (k : ℕ) :
    ENNReal.expNeg (ENNReal.oneSubExpNeg (k : ℝ≥0∞) * (r : ℝ≥0∞)) =
      Real.exp ((r : ℝ) * (Real.exp (-(k : ℝ)) - 1)) := by
  have hk : ENNReal.expNeg (k : ℝ≥0∞) = Real.exp (-(k : ℝ)) := by
    rw [show (k : ℝ≥0∞) = ((k : ℝ≥0) : ℝ≥0∞) by simp, ENNReal.expNeg_coe]
    simp
  have hnonneg : 0 ≤ 1 - Real.exp (-(k : ℝ)) := by
    have := Real.exp_le_one_iff.mpr (show -(k : ℝ) ≤ 0 by simp)
    linarith
  have hone : ENNReal.oneSubExpNeg (k : ℝ≥0∞) =
      ENNReal.ofReal (1 - Real.exp (-(k : ℝ))) := by
    rw [Kallenberg.Internal.PointProcesses.oneSubExpNeg_eq_ofReal, hk]
  have hmul : ENNReal.oneSubExpNeg (k : ℝ≥0∞) * (r : ℝ≥0∞) =
      ENNReal.ofReal ((1 - Real.exp (-(k : ℝ))) * (r : ℝ)) := by
    rw [hone, show (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) by simp,
      ENNReal.ofReal_mul hnonneg]
  rw [hmul, ENNReal.expNeg_ofReal (mul_nonneg hnonneg r.coe_nonneg)]
  congr 1
  ring

private lemma integral_expNeg_pow_poissonMap (r : NNReal) (k : ℕ) :
    ∫ x : ℝ≥0∞, ENNReal.expNeg x ^ k ∂((poissonMeasure r).map (fun n : ℕ => (n : ℝ≥0∞))) =
      Real.exp ((r : ℝ) * (Real.exp (-(k : ℝ)) - 1)) := by
  have hm : Measurable (fun n : ℕ => (n : ℝ≥0∞)) := measurable_of_countable _
  have hf : AEStronglyMeasurable (fun x : ℝ≥0∞ => ENNReal.expNeg x ^ k)
      ((poissonMeasure r).map (fun n : ℕ => (n : ℝ≥0∞))) := by
    exact ((Kallenberg.Internal.PointProcesses.measurable_expNeg.pow_const k).aestronglyMeasurable)
  rw [integral_map hm.aemeasurable hf]
  exact ProbabilityTheory.integral_expNeg_pow_poissonMeasure r k

private lemma laplace_of_isConditionallyPoisson {η : Ω → Measure S} {μ : Measure S}
    (h : IsConditionallyPoisson ⊥ η (fun _ ↦ μ) P) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂η ω) ∂P =
      ENNReal.expNeg (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ) := by
  have hcond := h.condExp_expNeg f hf
  rw [condExp_bot] at hcond
  have hconst : ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂η ω) ∂P =
      ENNReal.expNeg (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂μ) := by
    simpa [Filter.EventuallyEq, eventually_const] using hcond
  calc ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂η ω) ∂P
      = ENNReal.expNeg (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂μ) := hconst
    _ = ENNReal.expNeg (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ) := by
        congr 1
        exact lintegral_congr fun s => (Kallenberg.Internal.PointProcesses.oneSubExpNeg_eq_ofReal (f s)).symm

/-- The integral of a constant multiple of the indicator of `B` is that multiple of the mass of `B`.
-/
theorem lintegral_indicator_mul_eq {ν : Measure S} {B : Set S} (hB : MeasurableSet B)
    (c : ℝ≥0∞) :
    ∫⁻ s, c * B.indicator (fun _ => (1 : ℝ≥0∞)) s ∂ν = c * ν B := by
  rw [lintegral_const_mul c (measurable_const.indicator hB),
    lintegral_indicator_const hB (1 : ℝ≥0∞)]
  simp

private lemma lintegral_oneSubExpNeg_disjoint_sum {μ : Measure S} {n : ℕ}
    (B : Fin n → Set S) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) (k : Fin n → ℕ) :
    ∫⁻ s, ENNReal.oneSubExpNeg
      (∑ i, (k i : ℝ≥0∞) * (B i).indicator (fun _ => (1 : ℝ≥0∞)) s) ∂μ =
      ∑ i, ENNReal.oneSubExpNeg (k i : ℝ≥0∞) * μ (B i) := by
  classical
  have hpoint : ∀ s : S, ENNReal.oneSubExpNeg
      (∑ i, (k i : ℝ≥0∞) * (B i).indicator (fun _ => (1 : ℝ≥0∞)) s) =
      ∑ i, (B i).indicator (fun _ => ENNReal.oneSubExpNeg (k i : ℝ≥0∞)) s := by
    intro s
    by_cases hs : ∃ i, s ∈ B i
    · obtain ⟨i0, hi0⟩ := hs
      have hsum : ∑ i, (k i : ℝ≥0∞) * (B i).indicator (fun _ => (1 : ℝ≥0∞)) s =
          (k i0 : ℝ≥0∞) := by
        rw [Finset.sum_eq_single i0]
        · simp [hi0]
        · intro i _ hne
          have hnot : s ∉ B i := by
            intro hmem
            exact Set.disjoint_left.mp (hdisj (Ne.symm hne)) hi0 hmem
          simp [hnot]
        · intro hnot
          exact absurd (Finset.mem_univ i0) hnot
      rw [hsum, Finset.sum_eq_single i0]
      · simp [hi0]
      · intro i _ hne
        have hnot : s ∉ B i := by
          intro hmem
          exact Set.disjoint_left.mp (hdisj (Ne.symm hne)) hi0 hmem
        simp [hnot]
      · intro hnot
        exact absurd (Finset.mem_univ i0) hnot
    · push Not at hs
      have hsum : ∑ i, (k i : ℝ≥0∞) * (B i).indicator (fun _ => (1 : ℝ≥0∞)) s = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [hs i]
      rw [hsum, Kallenberg.Internal.PointProcesses.oneSubExpNeg_zero]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [hs i]
  calc ∫⁻ s, ENNReal.oneSubExpNeg
        (∑ i, (k i : ℝ≥0∞) * (B i).indicator (fun _ => (1 : ℝ≥0∞)) s) ∂μ
      = ∫⁻ s, ∑ i, (B i).indicator (fun _ => ENNReal.oneSubExpNeg (k i : ℝ≥0∞)) s ∂μ := by
          exact lintegral_congr hpoint
    _ = ∑ i, ∫⁻ s, (B i).indicator (fun _ => ENNReal.oneSubExpNeg (k i : ℝ≥0∞)) s ∂μ := by
          refine lintegral_finsetSum Finset.univ ?_
          intro i _
          exact measurable_const.indicator (hB i)
    _ = ∑ i, ENNReal.oneSubExpNeg (k i : ℝ≥0∞) * μ (B i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact lintegral_indicator_const (hB i) (ENNReal.oneSubExpNeg (k i : ℝ≥0∞))

private lemma integral_prod_expNeg_pow_eq_of_isConditionallyPoisson
    {η : Ω → Measure S} {μ : Measure S}
    (h : IsConditionallyPoisson ⊥ η (fun _ ↦ μ) P)
    {n : ℕ} (B : Fin n → Set S) (hB : ∀ i, MeasurableSet (B i))
    (hfin : ∀ i, μ (B i) ≠ ∞) (hdisj : Pairwise (Function.onFun Disjoint B))
    (k : Fin n → ℕ) :
    ∫ ω, ∏ i, ENNReal.expNeg (η ω (B i)) ^ k i ∂P =
      ∏ i, Real.exp (((μ (B i)).toNNReal : ℝ) * (Real.exp (-(k i : ℝ)) - 1)) := by
  classical
  let f : S → ℝ≥0∞ := fun s =>
    ∑ i, (k i : ℝ≥0∞) * (B i).indicator (fun _ => (1 : ℝ≥0∞)) s
  have hf : Measurable f := by
    refine Finset.measurable_sum Finset.univ fun i _ => ?_
    exact measurable_const.mul (measurable_const.indicator (hB i))
  have hpoint : ∀ ω, ENNReal.expNeg (∫⁻ s, f s ∂η ω) =
      ∏ i, ENNReal.expNeg (η ω (B i)) ^ k i := by
    intro ω
    have hlin : ∫⁻ s, f s ∂η ω = ∑ i, (k i : ℝ≥0∞) * η ω (B i) := by
      dsimp only [f]
      rw [lintegral_finsetSum Finset.univ ?_]
      · refine Finset.sum_congr rfl fun i _ => lintegral_indicator_mul_eq (hB i) _
      · intro i _
        exact measurable_const.mul (measurable_const.indicator (hB i))
    rw [hlin, ENNReal.expNeg_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ENNReal.expNeg_nat_mul]
  calc ∫ ω, ∏ i, ENNReal.expNeg (η ω (B i)) ^ k i ∂P
      = ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂η ω) ∂P := by
          exact integral_congr_ae (Eventually.of_forall fun ω => (hpoint ω).symm)
    _ = ENNReal.expNeg (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ) :=
          laplace_of_isConditionallyPoisson h hf
    _ = ENNReal.expNeg (∑ i, ENNReal.oneSubExpNeg (k i : ℝ≥0∞) * μ (B i)) := by
          rw [lintegral_oneSubExpNeg_disjoint_sum B hB hdisj k]
    _ = ∏ i, ENNReal.expNeg (ENNReal.oneSubExpNeg (k i : ℝ≥0∞) * μ (B i)) := by
          rw [ENNReal.expNeg_sum]
    _ = ∏ i, Real.exp (((μ (B i)).toNNReal : ℝ) * (Real.exp (-(k i : ℝ)) - 1)) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← ENNReal.coe_toNNReal (hfin i)]
          exact expNeg_oneSubExpNeg_mul_eq ((μ (B i)).toNNReal) (k i)

private lemma measure_ext_of_expNeg_pow_eq {μ ν : Measure ℝ≥0∞}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ k : ℕ, ∫ x, ENNReal.expNeg x ^ k ∂μ = ∫ x, ENNReal.expNeg x ^ k ∂ν) :
    μ = ν := by
  let μP : ProbabilityMeasure ℝ≥0∞ := ⟨μ, inferInstance⟩
  let νP : ProbabilityMeasure ℝ≥0∞ := ⟨ν, inferInstance⟩
  have ht : Tendsto (fun _ : ℕ => μP) atTop (𝓝 νP) := by
    rw [ENNReal.tendsto_probabilityMeasure_iff_expNeg_pow]
    intro k
    change Tendsto (fun _ : ℕ => ∫ x, ENNReal.expNeg x ^ k ∂μ) atTop
      (𝓝 (∫ x, ENNReal.expNeg x ^ k ∂ν))
    rw [h k]
    exact tendsto_const_nhds
  have hEq2 : μP = νP := tendsto_nhds_unique tendsto_const_nhds ht
  exact congrArg Subtype.val hEq2

private lemma hasLaw_apply_of_isConditionallyPoisson
    {η : Ω → Measure S} {μ : Measure S} [SigmaFinite μ]
    (h : IsConditionallyPoisson ⊥ η (fun _ ↦ μ) P)
    {B : Set S} (hB : MeasurableSet B) (hfin : μ B ≠ ∞) :
    HasLaw (fun ω => η ω B) ((poissonMeasure (μ B).toNNReal).map fun n : ℕ => (n : ℝ≥0∞)) P := by
  have hX : AEMeasurable (fun ω => η ω B) P :=
    ((Measure.measurable_coe hB).comp h.measurable).aemeasurable
  refine ⟨hX, ?_⟩
  let Q : Measure ℝ≥0∞ := (poissonMeasure (μ B).toNNReal).map fun n : ℕ => (n : ℝ≥0∞)
  apply measure_ext_of_expNeg_pow_eq
  intro k
  have h1 : ∫ x : ℝ≥0∞, ENNReal.expNeg x ^ k ∂(P.map (fun ω => η ω B)) =
      ∫ ω, ENNReal.expNeg (η ω B) ^ k ∂P := by
    exact integral_map hX (by
      exact ((Kallenberg.Internal.PointProcesses.measurable_expNeg.pow_const k).aestronglyMeasurable))
  have h2 : ∫ x : ℝ≥0∞, ENNReal.expNeg x ^ k ∂Q =
      Real.exp (((μ B).toNNReal : ℝ) * (Real.exp (-(k : ℝ)) - 1)) := by
    exact integral_expNeg_pow_poissonMap (μ B).toNNReal k
  have h3 : ∫ ω, ENNReal.expNeg (η ω B) ^ k ∂P =
      Real.exp (((μ B).toNNReal : ℝ) * (Real.exp (-(k : ℝ)) - 1)) := by
    have hm := integral_prod_expNeg_pow_eq_of_isConditionallyPoisson h
      (fun _ : Fin 1 => B) (fun _ => hB) (fun _ => hfin)
      (by intro i j hij; exact (hij (Subsingleton.elim i j)).elim) (fun _ => k)
    simpa using hm
  rw [h1, h2, h3]

private lemma expNeg_injective : Function.Injective ENNReal.expNeg := by
  intro x y h
  exact Kallenberg.Internal.LimitTheorems.extendedExpNeg_injective h

/-- A probability measure on `[0, ∞]ⁿ` is determined by the integrals of the monomials in the
functions `exp (-x i)`. -/
theorem measure_ext_of_expNeg_monomial_eq {n : ℕ}
    {μ ν : Measure (Fin n → ℝ≥0∞)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ k : Fin n → ℕ,
      ∫ x, ∏ i, ENNReal.expNeg (x i) ^ k i ∂μ =
      ∫ x, ∏ i, ENNReal.expNeg (x i) ^ k i ∂ν) :
    μ = ν := by
  let E := Fin n → ℝ≥0∞
  let fi : Fin n → E →ᵇ ℝ := fun i =>
    ENNReal.expNegBCF.compContinuous (ContinuousMap.eval i)
  have hfi_apply : ∀ (i : Fin n) (x : E), fi i x = ENNReal.expNeg (x i) := by
    intro i x
    rfl
  let F : Set (E →ᵇ ℝ) := Set.range fi
  let A : StarSubalgebra ℝ (E →ᵇ ℝ) :=
    { toSubalgebra := Algebra.adjoin ℝ F
      star_mem' := by
        intro g _
        have hstar : star g = g := by
          ext x
          simp
        rwa [hstar] }
  have hsep : (A.map (BoundedContinuousFunction.toContinuousMapStarₐ ℝ)).SeparatesPoints := by
    intro x y hxy
    have hne : ∃ i : Fin n, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    obtain ⟨i, hi⟩ := hne
    have hmem : fi i ∈ A := by
      show fi i ∈ Algebra.adjoin ℝ F
      exact Algebra.subset_adjoin ⟨i, rfl⟩
    refine ⟨BoundedContinuousFunction.toContinuousMapStarₐ ℝ (fi i), ?_, ?_⟩
    · refine ⟨BoundedContinuousFunction.toContinuousMapStarₐ ℝ (fi i), ?_, rfl⟩
      exact (StarSubalgebra.mem_map (S := A)
        (f := BoundedContinuousFunction.toContinuousMapStarₐ ℝ)).2 ⟨fi i, hmem, rfl⟩
    · intro h'
      have h'' : fi i x = fi i y := h'
      rw [hfi_apply, hfi_apply] at h''
      exact hi (expNeg_injective h'')
  -- monomials in the closure
  have hmem_close : ∀ g ∈ Submonoid.closure F, ∃ k : Fin n → ℕ, g = ∏ i, (fi i) ^ k i := by
    intro g hg
    induction hg using Submonoid.closure_induction with
    | one => exact ⟨fun _ => 0, by simp⟩
    | mul x y hx hy ihx ihy =>
        obtain ⟨kx, rfl⟩ := ihx
        obtain ⟨ky, rfl⟩ := ihy
        refine ⟨kx + ky, ?_⟩
        simp [Finset.prod_mul_distrib, pow_add]
    | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        refine ⟨fun j => if j = i then 1 else 0, ?_⟩
        classical
        simp
  have hclose_int : ∀ g ∈ Submonoid.closure F,
      ∫ x, g x ∂μ = ∫ x, g x ∂ν := by
    intro g hg
    obtain ⟨k, rfl⟩ := hmem_close g hg
    have hfun : (fun x : E => (∏ i, (fi i) ^ k i) x) =
        fun x : E => ∏ i, ENNReal.expNeg (x i) ^ k i := by
      funext x
      simp [hfi_apply]
    rw [hfun]
    exact h k
  have hA_int : ∀ g ∈ A, ∫ x, g x ∂μ = ∫ x, g x ∂ν := by
    intro g hg
    have hg' : g ∈ Algebra.adjoin ℝ F := hg
    have hgspan : g ∈ Submodule.span ℝ (Submonoid.closure F) := by
      rwa [← Algebra.adjoin_eq_span]
    refine Submodule.span_induction (p := fun g _ => ∫ x, g x ∂μ = ∫ x, g x ∂ν)
      ?_ ?_ ?_ ?_ hgspan
    · intro x hx
      exact hclose_int x hx
    · simp
    · intro x y _ _ hx hy
      have hxint : Integrable x μ := BoundedContinuousFunction.integrable (μ := μ) x
      have hyint : Integrable y μ := BoundedContinuousFunction.integrable (μ := μ) y
      have hxint' : Integrable x ν := BoundedContinuousFunction.integrable (μ := ν) x
      have hyint' : Integrable y ν := BoundedContinuousFunction.integrable (μ := ν) y
      change ∫ x_1, (x x_1 + y x_1) ∂μ = ∫ x_1, (x x_1 + y x_1) ∂ν
      rw [integral_add hxint hyint, integral_add hxint' hyint', hx, hy]
    · intro c x _ hx
      change ∫ x_1, c * x x_1 ∂μ = ∫ x_1, c * x x_1 ∂ν
      rw [integral_const_mul, integral_const_mul, hx]
  let μP : ProbabilityMeasure E := ⟨μ, inferInstance⟩
  let νP : ProbabilityMeasure E := ⟨ν, inferInstance⟩
  have ht := ProbabilityMeasure.tendsto_of_tight_of_separatesPoints ℝ
    (𝓕 := Filter.atTop) (μ := fun _ : ℕ => μP) (μ₀ := νP)
    (IsTightMeasureSet.of_compactSpace) hsep ?_
  · have h1 : Tendsto (fun _ : ℕ => μP) atTop (𝓝 νP) := ht
    have h2 : Tendsto (fun _ : ℕ => μP) atTop (𝓝 μP) := tendsto_const_nhds
    have hEq : μP = νP := tendsto_nhds_unique h2 h1
    exact congrArg Subtype.val hEq
  · intro g hg
    have hEq : ∫ x, g x ∂(μP : Measure E) = ∫ x, g x ∂(νP : Measure E) := hA_int g hg
    rw [hEq]
    exact tendsto_const_nhds

private lemma hasLaw_pi_of_isConditionallyPoisson
    {η : Ω → Measure S} {μ : Measure S} [SigmaFinite μ]
    (h : IsConditionallyPoisson ⊥ η (fun _ ↦ μ) P)
    {n : ℕ} (B : Fin n → Set S) (hB : ∀ i, MeasurableSet (B i))
    (hfin : ∀ i, μ (B i) ≠ ∞) (hdisj : Pairwise (Function.onFun Disjoint B)) :
    HasLaw (fun ω i => η ω (B i))
      (Measure.pi (fun i => (poissonMeasure (μ (B i)).toNNReal).map fun m : ℕ => (m : ℝ≥0∞))) P := by
  classical
  let X : Ω → Fin n → ℝ≥0∞ := fun ω i => η ω (B i)
  have hX : AEMeasurable X P := AEMeasurable.of_eval fun i =>
    ((Measure.measurable_coe (hB i)).comp h.measurable).aemeasurable
  refine ⟨hX, ?_⟩
  let Q : Fin n → Measure ℝ≥0∞ := fun i =>
    (poissonMeasure (μ (B i)).toNNReal).map (fun m : ℕ => (m : ℝ≥0∞))
  apply measure_ext_of_expNeg_monomial_eq
  intro k
  have hL : ∫ x : Fin n → ℝ≥0∞, ∏ i, ENNReal.expNeg (x i) ^ k i ∂(P.map X) =
      ∫ ω, ∏ i, ENNReal.expNeg (η ω (B i)) ^ k i ∂P := by
    have hmeas : Measurable (fun x : Fin n → ℝ≥0∞ => ∏ i, ENNReal.expNeg (x i) ^ k i) := by
      refine Finset.measurable_prod Finset.univ fun i _ => ?_
      exact (Kallenberg.Internal.PointProcesses.measurable_expNeg.comp (measurable_pi_apply i)).pow_const (k i)
    rw [integral_map hX hmeas.aestronglyMeasurable]
  have hR : ∫ x : Fin n → ℝ≥0∞, ∏ i, ENNReal.expNeg (x i) ^ k i ∂(Measure.pi Q) =
      ∏ i, Real.exp (((μ (B i)).toNNReal : ℝ) * (Real.exp (-(k i : ℝ)) - 1)) := by
    rw [integral_fintype_prod_eq_prod (f := fun i x => ENNReal.expNeg x ^ k i) (μ := Q)]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact integral_expNeg_pow_poissonMap (μ (B i)).toNNReal (k i)
  rw [hL, hR]
  exact integral_prod_expNeg_pow_eq_of_isConditionallyPoisson h B hB hfin hdisj k

private lemma isPoissonProcess_of_isConditionallyPoisson_bot
    {η : Ω → Measure S} {μ : Measure S} [SigmaFinite μ]
    (h : IsConditionallyPoisson ⊥ η (fun _ ↦ μ) P) : IsPoissonProcess η μ P := by
  refine ⟨h.measurable, inferInstance, ?_, ?_⟩
  · intro B hB hfin
    exact hasLaw_apply_of_isConditionallyPoisson h hB hfin
  · intro n B hB hfin hdisj
    have hlaw_pi := hasLaw_pi_of_isConditionallyPoisson h B hB hfin hdisj
    have hmarg : ∀ i, HasLaw (fun ω => η ω (B i))
        ((poissonMeasure (μ (B i)).toNNReal).map fun m : ℕ => (m : ℝ≥0∞)) P :=
      fun i => hasLaw_apply_of_isConditionallyPoisson h (hB i) (hfin i)
    exact (iIndepFun_iff_hasLaw_pi_pi hmarg).mpr hlaw_pi

omit [IsProbabilityMeasure P] in
private lemma lintegral_expNegENN_poisson_apply
    {ξ : Ω → Measure S} {μ : Measure S}
    (hξ : IsPoissonProcess ξ μ P) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, Kallenberg.Internal.PointProcesses.expNegENN (∫⁻ s, f s ∂ξ ω) ∂P =
      Kallenberg.Internal.PointProcesses.expNegENN (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ) := by
  have hP : IsProbabilityMeasure P := Kallenberg.Internal.PointProcesses.isProbabilityMeasure_of_isPoissonProcess hξ
  have h := Kallenberg.Internal.PointProcesses.lintegral_oneSubExpNeg_poisson hξ hf
  let F : Ω → ℝ≥0∞ := fun ω => Kallenberg.Internal.PointProcesses.expNegENN (∫⁻ s, f s ∂ξ ω)
  let E : ℝ≥0∞ := Kallenberg.Internal.PointProcesses.expNegENN (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ)
  have hFmeas : Measurable F := by
    have hFfun : F = fun ω => ENNReal.ofReal (ENNReal.expNeg (∫⁻ s, f s ∂ξ ω)) := by
      funext ω
      exact Kallenberg.Internal.PointProcesses.expNegENN_eq_ofReal_expNeg _
    rw [hFfun]
    exact ENNReal.measurable_ofReal.comp
      (Kallenberg.Internal.PointProcesses.measurable_expNeg.comp
        ((Measure.measurable_lintegral hf).comp hξ.measurable))
  have hFle : ∀ ω, F ω ≤ 1 := fun ω => Kallenberg.Internal.PointProcesses.expNegENN_le_one _
  have hEle : E ≤ 1 := Kallenberg.Internal.PointProcesses.expNegENN_le_one _
  have hFfin_le : ∫⁻ ω, F ω ∂P ≤ 1 := by
    calc ∫⁻ ω, F ω ∂P ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := lintegral_mono hFle
      _ = 1 := by simp
  have hFfin : ∫⁻ ω, F ω ∂P ≠ ∞ := ne_of_lt (lt_of_le_of_lt hFfin_le ENNReal.one_lt_top)
  have hsub := lintegral_sub (μ := P) (f := fun _ : Ω => (1 : ℝ≥0∞)) (g := F)
    hFmeas hFfin (Eventually.of_forall hFle)
  have h1 : (∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P) = 1 := by simp
  rw [h1] at hsub
  have hEq : (1 : ℝ≥0∞) - ∫⁻ ω, F ω ∂P = 1 - E := by
    calc (1 : ℝ≥0∞) - ∫⁻ ω, F ω ∂P = ∫⁻ ω, (1 - F ω) ∂P := hsub.symm
      _ = ∫⁻ ω, (∫⁻ s, f s ∂ξ ω).oneSubExpNeg ∂P := by
            refine lintegral_congr fun ω => ?_
            rw [Kallenberg.Internal.PointProcesses.oneSubExpNeg_eq_expNegENN]
      _ = (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ).oneSubExpNeg := h
      _ = 1 - E := by
            rw [Kallenberg.Internal.PointProcesses.oneSubExpNeg_eq_expNegENN]
  have hEqR := congrArg ENNReal.toReal hEq
  rw [ENNReal.toReal_sub_of_le hFfin_le ENNReal.one_ne_top,
      ENNReal.toReal_sub_of_le hEle ENNReal.one_ne_top] at hEqR
  norm_num at hEqR
  have hEfin : E ≠ ∞ := ne_of_lt (lt_of_le_of_lt hEle ENNReal.one_lt_top)
  exact (ENNReal.toReal_eq_toReal_iff' hFfin hEfin).mp (by linarith)

private lemma isConditionallyPoisson_of_isPoissonProcess
    {η : Ω → Measure S} {μ : Measure S} [SigmaFinite μ]
    (hη : IsPoissonProcess η μ P) :
    IsConditionallyPoisson ⊥ η (fun _ ↦ μ) P := by
  refine ⟨hη.measurable, ?_⟩
  intro f hf
  rw [condExp_bot]
  filter_upwards with ω
  rw [show (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂μ) =
      ∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ from
      lintegral_congr fun s => (Kallenberg.Internal.PointProcesses.oneSubExpNeg_eq_ofReal (f s)).symm]
  have hP : IsProbabilityMeasure P := Kallenberg.Internal.PointProcesses.isProbabilityMeasure_of_isPoissonProcess hη
  let A : Ω → ℝ := fun ω => ENNReal.expNeg (∫⁻ s, f s ∂η ω)
  let B : ℝ := ENNReal.expNeg (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ)
  have hAmeas : Measurable A := by
    exact Kallenberg.Internal.PointProcesses.measurable_expNeg.comp
      ((Measure.measurable_lintegral hf).comp hη.measurable)
  have hAle : ∀ ω, A ω ≤ 1 := fun ω => Kallenberg.Internal.PointProcesses.expNeg_le_one _
  have hAint : Integrable A P := by
    refine (integrable_const (1 : ℝ)).mono' hAmeas.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Kallenberg.Internal.PointProcesses.expNeg_nonneg _)]
    exact hAle ω
  have hAne : 0 ≤ᵐ[P] A := Eventually.of_forall fun ω => Kallenberg.Internal.PointProcesses.expNeg_nonneg _
  have hofReal := ofReal_integral_eq_lintegral_ofReal hAint hAne
  have hlin := lintegral_expNegENN_poisson_apply hη hf
  have hofReal' : ∫⁻ ω, ENNReal.ofReal (A ω) ∂P =
      ∫⁻ ω, Kallenberg.Internal.PointProcesses.expNegENN (∫⁻ s, f s ∂η ω) ∂P := by
    refine lintegral_congr fun ω => ?_
    exact (Kallenberg.Internal.PointProcesses.expNegENN_eq_ofReal_expNeg _).symm
  have hofRealB : ENNReal.ofReal B =
      Kallenberg.Internal.PointProcesses.expNegENN (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ) :=
    (Kallenberg.Internal.PointProcesses.expNegENN_eq_ofReal_expNeg _).symm
  have hofEq : ENNReal.ofReal (∫ ω, A ω ∂P) = ENNReal.ofReal B := by
    rw [hofReal, hofReal', hlin, ← hofRealB]
  have hAnonneg : 0 ≤ ∫ ω, A ω ∂P :=
    integral_nonneg fun ω => Kallenberg.Internal.PointProcesses.expNeg_nonneg _
  have hBnonneg : 0 ≤ B := Kallenberg.Internal.PointProcesses.expNeg_nonneg _
  exact (ENNReal.ofReal_eq_ofReal_iff hAnonneg hBnonneg).mp hofEq

/-- Check of `IsConditionallyPoisson`: for an intensity that is not random, σ-finite, and for the
trivial σ-field, it is the usual Poisson process. -/
theorem isConditionallyPoisson_bot_iff {S : Type*} [MeasurableSpace S] {η : Ω → Measure S} {μ : Measure S} [SigmaFinite μ] :
    IsConditionallyPoisson ⊥ η (fun _ ↦ μ) P ↔ IsPoissonProcess η μ P := by
  constructor
  · exact isPoissonProcess_of_isConditionallyPoisson_bot
  · intro h
    exact isConditionallyPoisson_of_isPoissonProcess h

end Kallenberg.Internal.BrownianCalculus

