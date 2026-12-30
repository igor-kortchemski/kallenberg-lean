/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.Internal.StochasticCalculus.ComplexSemimartingaleCalculus

/-! # Complex martingale helpers -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The real part of a strongly adapted complex process is strongly adapted. -/
theorem stronglyAdapted_re_complex {M : ℝ≥0 → Ω → ℂ} (hM : StronglyAdapted 𝓕 M) :
    StronglyAdapted 𝓕 (fun t ω ↦ (M t ω).re) := by
  intro t
  exact (Complex.measurable_re.comp (hM t).measurable).stronglyMeasurable

/-- The imaginary part of a strongly adapted complex process is strongly adapted. -/
theorem stronglyAdapted_im_complex {M : ℝ≥0 → Ω → ℂ} (hM : StronglyAdapted 𝓕 M) :
    StronglyAdapted 𝓕 (fun t ω ↦ (M t ω).im) := by
  intro t
  exact (Complex.measurable_im.comp (hM t).measurable).stronglyMeasurable

/-- A complex process is strongly adapted if its real and imaginary parts are strongly adapted. -/
theorem stronglyAdapted_complex_of_re_im {M : ℝ≥0 → Ω → ℂ}
    (hre : StronglyAdapted 𝓕 fun t ω ↦ (M t ω).re)
    (him : StronglyAdapted 𝓕 fun t ω ↦ (M t ω).im) :
    StronglyAdapted 𝓕 M := by
  intro t
  have h1 : Measurable[𝓕 t] (fun ω ↦ (M t ω).re) := (hre t).measurable
  have h2 : Measurable[𝓕 t] (fun ω ↦ (M t ω).im) := (him t).measurable
  have hpair : Measurable[𝓕 t] (fun ω ↦ ((M t ω).re, (M t ω).im)) := h1.prodMk h2
  have hcont : Continuous fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by fun_prop
  have hmeas : Measurable[𝓕 t] (fun ω ↦ (M t ω).re + (M t ω).im * Complex.I) :=
    hcont.measurable.comp hpair
  have hEq : (fun ω ↦ (M t ω).re + (M t ω).im * Complex.I) = M t := by
    funext ω
    exact Complex.re_add_im (M t ω)
  rw [hEq] at hmeas
  exact hmeas.stronglyMeasurable

/-- The real part of a complex martingale is a martingale. -/
theorem martingale_complex_re_of_martingale {M : ℝ≥0 → Ω → ℂ}
    (hM : Martingale M 𝓕 P) :
    Martingale (fun t ω ↦ (M t ω).re) 𝓕 P := by
  refine ⟨stronglyAdapted_re_complex hM.stronglyAdapted, fun i j hij ↦ ?_⟩
  have h := Complex.reCLM.comp_condExp_comm (m := 𝓕 i) (hM.integrable j)
  have hM' := hM.condExp_ae_eq hij
  filter_upwards [h, hM'] with ω hω hMω
  change (P[M j | 𝓕 i] ω).re = P[fun ω ↦ (M j ω).re | 𝓕 i] ω at hω
  rw [← hω, hMω]

/-- The imaginary part of a complex martingale is a martingale. -/
theorem martingale_complex_im_of_martingale {M : ℝ≥0 → Ω → ℂ}
    (hM : Martingale M 𝓕 P) :
    Martingale (fun t ω ↦ (M t ω).im) 𝓕 P := by
  refine ⟨stronglyAdapted_im_complex hM.stronglyAdapted, fun i j hij ↦ ?_⟩
  have h := Complex.imCLM.comp_condExp_comm (m := 𝓕 i) (hM.integrable j)
  have hM' := hM.condExp_ae_eq hij
  filter_upwards [h, hM'] with ω hω hMω
  change (P[M j | 𝓕 i] ω).im = P[fun ω ↦ (M j ω).im | 𝓕 i] ω at hω
  rw [← hω, hMω]

/-- A strongly adapted complex process is a martingale if its real and imaginary parts are
martingales. -/
theorem martingale_of_re_im {M : ℝ≥0 → Ω → ℂ} (hMstrong : StronglyAdapted 𝓕 M)
    (hre : Martingale (fun t ω ↦ (M t ω).re) 𝓕 P)
    (him : Martingale (fun t ω ↦ (M t ω).im) 𝓕 P) :
    Martingale M 𝓕 P := by
  refine ⟨hMstrong, fun i j hij ↦ ?_⟩
  have hcomplex_int : Integrable (M j) P :=
    Integrable.re_im_iff.mp ⟨hre.integrable j, him.integrable j⟩
  have h1 := Complex.reCLM.comp_condExp_comm (m := 𝓕 i) hcomplex_int
  have h2 := Complex.imCLM.comp_condExp_comm (m := 𝓕 i) hcomplex_int
  have h3 := hre.condExp_ae_eq hij
  have h4 := him.condExp_ae_eq hij
  filter_upwards [h1, h2, h3, h4] with ω h1ω h2ω h3ω h4ω
  apply Complex.ext
  · change (P[M j | 𝓕 i] ω).re = P[fun ω ↦ (M j ω).re | 𝓕 i] ω at h1ω
    rw [h1ω, h3ω]
  · change (P[M j | 𝓕 i] ω).im = P[fun ω ↦ (M j ω).im | 𝓕 i] ω at h2ω
    rw [h2ω, h4ω]

/-- The real part of a complex local martingale is a local martingale. -/
theorem isLocalMartingale_re_of_complex {M : ℝ≥0 → Ω → ℂ} (hM : IsLocalMartingale 𝓕 P M) :
    IsLocalMartingale 𝓕 P (fun t ω ↦ (M t ω).re) := by
  obtain ⟨τ, hτ, hm⟩ := hM.exists_localizing
  refine ⟨stronglyAdapted_re_complex hM.stronglyAdapted, τ, hτ, fun n ↦ ?_⟩
  simpa only [Pi.sub_apply, Complex.sub_re, stoppedProcess_comp] using
    martingale_complex_re_of_martingale (hm n)

/-- The imaginary part of a complex local martingale is a local martingale. -/
theorem isLocalMartingale_im_of_complex {M : ℝ≥0 → Ω → ℂ} (hM : IsLocalMartingale 𝓕 P M) :
    IsLocalMartingale 𝓕 P (fun t ω ↦ (M t ω).im) := by
  obtain ⟨τ, hτ, hm⟩ := hM.exists_localizing
  refine ⟨stronglyAdapted_im_complex hM.stronglyAdapted, τ, hτ, fun n ↦ ?_⟩
  simpa only [Pi.sub_apply, Complex.sub_im, stoppedProcess_comp] using
    martingale_complex_im_of_martingale (hm n)

/-- The real part of a complex continuous local martingale is a continuous local martingale. -/
theorem isContinuousLocalMartingale_re_of_complex {M : ℝ≥0 → Ω → ℂ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) :
    IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (M t ω).re) :=
  { toIsLocalMartingale := isLocalMartingale_re_of_complex hM.toIsLocalMartingale
    continuous := hM.continuous.mono fun _ hω ↦ Complex.continuous_re.comp hω }

/-- The imaginary part of a complex continuous local martingale is a continuous local martingale. -/
theorem isContinuousLocalMartingale_im_of_complex {M : ℝ≥0 → Ω → ℂ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) :
    IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (M t ω).im) :=
  { toIsLocalMartingale := isLocalMartingale_im_of_complex hM.toIsLocalMartingale
    continuous := hM.continuous.mono fun _ hω ↦ Complex.continuous_im.comp hω }

/-- A strongly adapted complex process is a local martingale if its real and imaginary parts are
continuous local martingales. -/
theorem isLocalMartingale_complex_of_re_im [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℂ}
    (hMstrong : StronglyAdapted 𝓕 M)
    (hre : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ (M t ω).re)
    (him : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ (M t ω).im) :
    IsLocalMartingale 𝓕 P M := by
  obtain ⟨τ₁, hτ₁, hmτ₁⟩ := hre.toIsLocalMartingale.exists_localizing
  obtain ⟨τ₂, hτ₂, hmτ₂⟩ := him.toIsLocalMartingale.exists_localizing
  have hρ : IsLocalizingSequence 𝓕 (min τ₁ τ₂) P := hτ₁.min hτ₂
  refine ⟨hMstrong, min τ₁ τ₂, hρ, fun n ↦ ?_⟩
  have hrc_re : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ (M t ω).re :=
    hre.continuous.mono fun ω hω ↦ hω.isRightContinuous
  have hrc_im : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ (M t ω).im :=
    him.continuous.mono fun ω hω ↦ hω.isRightContinuous
  have hmn_re : Martingale (fun t ω ↦ stoppedProcess (fun t ω ↦ (M t ω).re) ((min τ₁ τ₂) n) t ω -
      (fun t ω ↦ (M t ω).re) 0 ω) 𝓕 P :=
    Kallenberg.Internal.StochasticCalculus.martingale_stoppedProcess_sub_initial_of_le h𝓕 hrc_re (hmτ₁ n)
      (hρ.isStoppingTime n) (fun ω ↦ min_le_left _ _)
  have hmn_im : Martingale (fun t ω ↦ stoppedProcess (fun t ω ↦ (M t ω).im) ((min τ₁ τ₂) n) t ω -
      (fun t ω ↦ (M t ω).im) 0 ω) 𝓕 P :=
    Kallenberg.Internal.StochasticCalculus.martingale_stoppedProcess_sub_initial_of_le h𝓕 hrc_im (hmτ₂ n)
      (hρ.isStoppingTime n) (fun ω ↦ min_le_right _ _)
  have hmn_strong : StronglyAdapted 𝓕 (fun t ω ↦ stoppedProcess M ((min τ₁ τ₂) n) t ω - M 0 ω) := by
    have hsr := Kallenberg.Internal.StochasticCalculus.stronglyAdapted_stoppedProcess_of_rc h𝓕
      hre.stronglyAdapted hrc_re (hρ.isStoppingTime n)
    have hsi := Kallenberg.Internal.StochasticCalculus.stronglyAdapted_stoppedProcess_of_rc h𝓕
      him.stronglyAdapted hrc_im (hρ.isStoppingTime n)
    have hsc := stronglyAdapted_complex_of_re_im hsr hsi
    have hM0 : StronglyAdapted 𝓕 (fun t ω ↦ M 0 ω) :=
      fun t ↦ (hMstrong 0).mono (𝓕.mono zero_le)
    exact hsc.sub hM0
  refine martingale_of_re_im hmn_strong ?_ ?_
  · simpa only [Pi.sub_apply, Complex.sub_re, stoppedProcess_comp] using hmn_re
  · simpa only [Pi.sub_apply, Complex.sub_im, stoppedProcess_comp] using hmn_im

/-- A complex process whose real and imaginary parts are continuous local martingales is a
continuous local martingale. -/
theorem isContinuousLocalMartingale_of_re_im [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℂ}
    (hMstrong : StronglyAdapted 𝓕 M)
    (hre : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ (M t ω).re)
    (him : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ (M t ω).im) :
    IsContinuousLocalMartingale 𝓕 P M := by
  refine ⟨isLocalMartingale_complex_of_re_im h𝓕 hMstrong hre him, ?_⟩
  filter_upwards [hre.continuous, him.continuous] with ω hreω himω
  have hpair : Continuous fun t ↦ ((M t ω).re, (M t ω).im) := hreω.prodMk himω
  have hcont : Continuous fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by fun_prop
  have hcomp : Continuous fun t ↦ (M t ω).re + (M t ω).im * Complex.I := hcont.comp hpair
  have hfun : (fun t ↦ (M t ω).re + (M t ω).im * Complex.I) = fun t ↦ M t ω := by
    funext t
    exact Complex.re_add_im (M t ω)
  rwa [hfun] at hcomp

end Kallenberg.Internal.BrownianCalculus
