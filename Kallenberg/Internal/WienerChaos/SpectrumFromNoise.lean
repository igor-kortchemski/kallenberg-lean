/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.DefinitionsSpectral
public import Kallenberg.Internal.WienerChaos.TrigKernel
public import Kallenberg.Internal.WienerChaos.NoiseDifference
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Auxiliary results: The process defined by complex Wiener integrals

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.SpectralRepresentation`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

universe u

namespace Kallenberg.Internal.WienerChaos.SpectrumFromNoise

/-- A negation-invariant measure on `ℝ` has a real-valued characteristic function. -/
private lemma charFun_eq_conj {μ : Measure ℝ} [μ.IsNegInvariant] (t : ℝ) :
    (starRingEnd ℂ) (charFun μ t) = charFun μ t := by
  have hmap : Measure.map (fun x : ℝ => (-1) * x) μ = μ := by
    simpa only [neg_one_mul] using Measure.map_neg_eq_self μ
  rw [← charFun_neg t, ← neg_one_mul t, ← charFun_map_mul (-1) t, hmap]

/-- For a negation-invariant measure on `ℝ`, the characteristic function is the cast of its real
part. -/
private lemma ofReal_re_charFun {μ : Measure ℝ} [μ.IsNegInvariant] (t : ℝ) :
    (((charFun μ t).re : ℝ) : ℂ) = charFun μ t :=
  Complex.conj_eq_iff_re.mp (charFun_eq_conj t)

end Kallenberg.Internal.WienerChaos.SpectrumFromNoise

namespace Kallenberg.Internal.WienerChaos

/-- [kallenberg2021], Proposition 14.19: for a finite symmetric measure `μ` and a complex isonormal
Gaussian process `ζ` on `L²(μ)`, the process `Y_t = Re ∫ e^{itx} dζ_x` is centered Gaussian and
has spectral measure `μ`. -/
theorem isGaussianProcess_and_hasSpectralMeasure_re_complexWienerIntegral {Ω : Type u}
    {m : MeasurableSpace Ω} {P : Measure Ω} {μ : Measure ℝ}
    [IsFiniteMeasure μ] [μ.IsNegInvariant] {ζ : Lp ℝ 2 μ → Ω → ℂ} (hζ : IsComplexIsonormal ζ P) :
    let Y : ℝ → Ω → ℝ := fun t ω ↦ (complexWienerIntegral ζ (fun x : ℝ ↦ Complex.exp (Complex.I * t * x)) ω).re
    IsGaussianProcess Y P ∧ (∀ t, ∫ ω, Y t ω ∂P = 0) ∧ HasSpectralMeasure Y μ P := by
  intro Y
  classical
  obtain ⟨C, S, hGram, heval⟩ := Kallenberg.Internal.WienerChaos.TrigKernel.coordinates.{u} μ
  let W : WithLp 2 (Lp ℝ 2 μ × Lp ℝ 2 μ) → Ω → ℝ :=
    fun q ω ↦ (ζ q.fst ω).re - (ζ q.snd ω).im
  have hW : IsIsonormal W P :=
    Kallenberg.Internal.WienerChaos.NoiseDifference.pair
      (A := fun h ω ↦ (ζ h ω).re) (B := fun h ω ↦ (ζ h ω).im)
      hζ.isIsonormal_re hζ.isIsonormal_im hζ.indepFun
  let z : ℝ → WithLp 2 (Lp ℝ 2 μ × Lp ℝ 2 μ) := fun t ↦ WithLp.toLp 2 (C t, S t)
  have hY_apply (t : ℝ) : Y t = W (z t) := by
    funext ω
    dsimp only [Y, W, z]
    rw [heval ζ t ω]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  have hYeq : Y = W ∘ z := funext hY_apply
  have hYgauss : IsGaussianProcess Y P := by
    rw [hYeq]
    exact hW.isGaussianProcess.comp_right z
  have hYcenter : ∀ t, ∫ ω, Y t ω ∂P = 0 := by
    intro t
    rw [hY_apply t]
    exact hW.integral_eval (z t)
  have hPprob : IsProbabilityMeasure P := hYgauss.isProbabilityMeasure
  have hYmemLp : ∀ t, MemLp (Y t) 2 P := fun t => (hYgauss.hasGaussianLaw_eval t).memLp_two
  refine ⟨hYgauss, hYcenter, ?_⟩
  refine ⟨inferInstance, hYmemLp, inferInstance, ?_⟩
  intro s t
  have hcov : cov[Y s, Y (s + t); P] = inner ℝ (z s) (z (s + t)) := by
    rw [hY_apply s, hY_apply (s + t)]
    exact hW.covariance_eval (z s) (z (s + t))
  have hinner : inner ℝ (z s) (z (s + t)) = (charFun μ t).re := by
    have h1 : inner ℝ (z s) (z (s + t)) =
        inner ℝ (C s) (C (s + t)) + inner ℝ (S s) (S (s + t)) := by
      dsimp only [z]
      rw [WithLp.prod_inner_apply]
    rw [h1]
    simpa only [add_sub_cancel_left] using hGram s (s + t)
  rw [hcov, hinner]
  exact SpectrumFromNoise.ofReal_re_charFun t

end Kallenberg.Internal.WienerChaos
