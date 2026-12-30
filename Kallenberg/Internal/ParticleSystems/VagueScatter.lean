/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsSmoothing
public import Kallenberg.ParticleSystems.MotionLaws
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.PointProcesses.LaplaceTransforms
import Kallenberg.Internal.PointProcesses.Laplace
import Kallenberg.Internal.ErgodicTheory.StationaryMeasureTranslationFlow
import Kallenberg.ErgodicTheory.InvariantSmoothing
import Kallenberg.Internal.ParticleSystems.LaplaceError
import Kallenberg.Internal.ParticleSystems.SmallArrivals
import Kallenberg.Internal.VagueConvergence.CoxTransformContinuity
import Kallenberg.Internal.VagueConvergence.LaplaceConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Probability.IdentDistrib

/-! # Auxiliary results: Vague convergence to the mixed Poisson law

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.InvariantScattering`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

namespace VagueScatter

/-- If `X n` converges to `Z` in measure in the topology of `[0, ∞]`, then `E e^{-X n} → E e^{-Z}`.
-/
theorem expected {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ≥0∞} {Z : Ω → ℝ≥0∞} (hm : ∀ n, Measurable (X n))
    (h : TendstoInMeasureENNReal X atTop Z P) :
    Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (X n ω) ∂P) atTop
      (𝓝 (∫ ω, ENNReal.expNeg (Z ω) ∂P)) := by
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have h' : TendstoInMeasure P (fun i ω ↦ ENNReal.expNeg (X i ω)) atTop
      (fun ω ↦ ENNReal.expNeg (Z ω)) := h
  have hsub : TendstoInMeasure P (fun n ω ↦ ENNReal.expNeg (X (ns n) ω)) atTop
      (fun ω ↦ ENNReal.expNeg (Z ω)) :=
    h'.comp hns
  obtain ⟨ms, -, hms⟩ := hsub.exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have hF : ∀ i, AEStronglyMeasurable (fun ω ↦ ENNReal.expNeg (X (ns (ms i)) ω)) P :=
    fun i ↦ (Kallenberg.Internal.PointProcesses.measurable_expNeg.comp (hm (ns (ms i)))).aestronglyMeasurable
  have h_bound : ∀ i, ∀ᵐ ω ∂P, ‖ENNReal.expNeg (X (ns (ms i)) ω)‖ ≤ 1 := fun i ↦
    Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Kallenberg.Internal.PointProcesses.expNeg_nonneg _)]
      exact Kallenberg.Internal.PointProcesses.expNeg_le_one _
  have hint := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun i ω ↦ ENNReal.expNeg (X (ns (ms i)) ω))
    (f := fun ω ↦ ENNReal.expNeg (Z ω)) (bound := fun _ ↦ 1)
    hF (integrable_const 1) h_bound hms
  simpa using hint

end VagueScatter

section Scattering

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*}
  {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {d : ℕ} [NeZero d]
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {ξ' : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))}
  {ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))} {ζ η : Ω' → Measure (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Corollary 30.13 (i) (Dobrushin): vague convergence of a stationary point
process scattered by weakly asymptotically invariant displacements to the mixed Poisson law directed
by its sample intensity. -/
theorem tendstoInLawVague_of_isKernelTransform_displacementKernel (hξ : IsStationaryRandomMeasure ξ P)
    (hfin : ∀ᵐ ω ∂P, sampleIntensity ξ P ω < ∞) (hξ' : ∀ n, IsKernelTransform (ξ' n) ξ (displacementKernel (ν n)) P)
    (hζ : IsCoxProcess ζ η P') (hη : IdentDistrib η (fun ω ↦ sampleIntensity ξ P ω • volume) P' P)
    (hν : Measure.IsWeaklyAsymptoticallyInvariant volume ν atTop) :
    TendstoInLawVague ξ' atTop ζ (fun _ ↦ P) P' := by
  classical
  have hP' : IsProbabilityMeasure P' := by
    refine ⟨?_⟩
    have h := hη.measure_mem_eq (s := Set.univ) MeasurableSet.univ
    simpa using h
  have hνprob : ∀ n, IsProbabilityMeasure (ν n) := fun n ↦
    isMarkovKernel_displacementKernel_iff.mp (hξ' n).isMarkovKernel
  have hκ (n : ℕ) : IsMarkovKernel (displacementKernel (ν n)) := (hξ' n).isMarkovKernel
  refine Kallenberg.Internal.VagueConvergence.tendstoInLawVague_of_laplace
    (fun n ↦ (hξ' n).target.toIsRandomMeasure)
    (Kallenberg.isPointProcess_of_isCoxProcess hζ).toIsRandomMeasure (c := 1) one_pos ?_
  intro f hf hfc
  let fE : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun s ↦ (f s : ℝ≥0∞)
  have hfE : Measurable fE := hf.continuous.measurable.coe_nnreal_ennreal
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0 := fun s ↦ Real.toNNReal (1 - Real.exp (-(f s : ℝ)))
  have hg : IsVagueTestFunction g := by
    simpa [g] using Kallenberg.Internal.VagueConvergence.isVagueTestFunction_oneSubExpNeg_add hf
      (Kallenberg.Internal.VagueConvergence.isVagueTestFunction_zero (S := EuclideanSpace ℝ (Fin d)))
  have hgE : Measurable fun s : EuclideanSpace ℝ (Fin d) ↦ (g s : ℝ≥0∞) :=
    hg.continuous.measurable.coe_nnreal_ennreal
  have hcond_n (n : ℕ) :
      P[fun ω ↦ ENNReal.expNeg (∫⁻ t, fE t ∂ξ' n ω) | MeasurableSpace.comap ξ inferInstance] =ᵐ[P]
        fun ω ↦ ENNReal.expNeg (∫⁻ s,
          ENNReal.negLog (∫ t, ENNReal.expNeg (fE t) ∂displacementKernel (ν n) s) ∂ξ ω) :=
    Kallenberg.condExp_expNeg_of_isKernelTransform (hξ' n) hfE
  have hL_eq (n : ℕ) :
      ∫ ω, ENNReal.expNeg (∫⁻ t, fE t ∂ξ' n ω) ∂P =
        ∫ ω, ENNReal.expNeg (∫⁻ s,
          ENNReal.negLog (∫ t, ENNReal.expNeg (fE t) ∂displacementKernel (ν n) s) ∂ξ ω) ∂P :=
    Kallenberg.Internal.PointProcesses.integral_expNeg_eq_of_condExp hξ.measurable (hcond_n n)
  have hCox : ∫ ω, ENNReal.expNeg (∫⁻ s, fE s ∂ζ ω) ∂P' =
      ∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂η ω) ∂P' := by
    have h := Kallenberg.Internal.VagueConvergence.integral_expNeg_add_of_isCoxProcess hζ hf
      (Kallenberg.Internal.VagueConvergence.isVagueTestFunction_zero (S := EuclideanSpace ℝ (Fin d)))
    simpa [fE, g, add_zero] using h
  have htrans : ∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂η ω) ∂P' =
      ∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂(sampleIntensity ξ P ω • volume)) ∂P := by
    let u : Measure (EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun μ ↦ ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂μ)
    have hu : Measurable u :=
      Kallenberg.Internal.PointProcesses.measurable_expNeg.comp (Measure.measurable_lintegral hgE)
    have hcomp := hη.comp hu
    simpa [u, Function.comp_def] using hcomp.integral_eq
  have hTIV : TendstoInMeasureENNReal
      (fun n ω ↦ ∫⁻ s, (g s : ℝ≥0∞) ∂(ξ ω ∗ ν n)) atTop
      (fun ω ↦ ∫⁻ s, (g s : ℝ≥0∞) ∂(sampleIntensity ξ P ω • volume)) P :=
    Kallenberg.tendstoInMeasureVague_conv_sampleIntensity_smul_volume hξ hfin hν g hg
  have hM_meas (n : ℕ) : Measurable fun ω ↦ ∫⁻ s, (g s : ℝ≥0∞) ∂(ξ ω ∗ ν n) :=
    (Measure.measurable_lintegral hgE).comp
      ((Kallenberg.Internal.ErgodicTheory.measurable_conv_right (ν n)).comp hξ.measurable)
  have hM_lim : Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂(ξ ω ∗ ν n)) ∂P) atTop
      (𝓝 (∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂(sampleIntensity ξ P ω • volume)) ∂P)) :=
    VagueScatter.expected hM_meas hTIV
  have he : ∀ B : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet B → Bornology.IsBounded B →
      Tendsto (fun n ↦ ⨆ x : EuclideanSpace ℝ (Fin d), ν n ((x + ·) ⁻¹' B)) atTop (𝓝 0) :=
    fun B hm hb ↦ Kallenberg.Internal.ParticleSystems.SmallArrivals.escape (h := Or.inl hν) hm hb
  have hclose := Kallenberg.Internal.ParticleSystems.LaplaceError.close (P := P) hξ.measurable he
    hf.continuous.measurable hf.isBounded_support
  have h_ofReal_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (1 - ENNReal.expNeg (fE x)) = (g x : ℝ≥0∞) := by
    intro x
    change ENNReal.ofReal (1 - ENNReal.expNeg ((f x : ℝ≥0) : ℝ≥0∞)) =
      (Real.toNNReal (1 - Real.exp (-(f x : ℝ))) : ℝ≥0∞)
    rw [ENNReal.expNeg_coe, ← ENNReal.ofNNReal_toNNReal]
  have hM_eq (n : ℕ) :
      ∫ ω, ENNReal.expNeg (∫⁻ y,
          ENNReal.ofReal (1 - ENNReal.expNeg (fE y)) ∂(ξ ω ∗ ν n)) ∂P =
        ∫ ω, ENNReal.expNeg (∫⁻ y, (g y : ℝ≥0∞) ∂(ξ ω ∗ ν n)) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [lintegral_congr h_ofReal_eq]
  have hK_lim : Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s,
      ENNReal.negLog (∫ t, ENNReal.expNeg (fE t) ∂displacementKernel (ν n) s) ∂ξ ω) ∂P) atTop
      (𝓝 (∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂(sampleIntensity ξ P ω • volume)) ∂P)) := by
    have hsum : Tendsto (fun n ↦
        (∫ ω, ENNReal.expNeg (∫⁻ s,
          ENNReal.negLog (∫ t, ENNReal.expNeg (fE t) ∂displacementKernel (ν n) s) ∂ξ ω) ∂P) -
        ∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂(ξ ω ∗ ν n)) ∂P) atTop (𝓝 0) := by
      simpa [fE, hM_eq] using hclose
    simpa [sub_add_cancel] using hsum.add hM_lim
  have hL_lim : Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, fE s ∂ξ' n ω) ∂P) atTop
      (𝓝 (∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂(sampleIntensity ξ P ω • volume)) ∂P)) := by
    simpa [hL_eq] using hK_lim
  simpa [fE, hCox, htrans] using hL_lim

end Scattering

end Kallenberg.Internal.ParticleSystems
