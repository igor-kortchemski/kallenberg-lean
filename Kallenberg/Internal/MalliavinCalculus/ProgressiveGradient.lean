/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.BrownianFiltration
import all Kallenberg.Internal.BrownianCalculus.BrownianFiltration -- private completion and measurability helpers
public import Kallenberg.Internal.MalliavinCalculus.RawGradient
public import Kallenberg.MalliavinCalculus.ProcessGraphs

/-! # Auxiliary results: Derivatives under completed adaptation

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.AdaptedDerivatives`.

A variable that is measurable for the completed past of a Brownian motion is almost surely equal to
one that is measurable for the past without completion. The version of the derivative obtained for
the latter filtration is progressive for the former, which is larger. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.MalliavinCalculus

variable {Ω : Type u} {m : MeasurableSpace Ω}

/-- A process with a parameter that is progressive for a filtration, jointly with the parameter, is
so for every larger filtration. -/
private theorem isParamProgressive_mono {S : Type*} [MeasurableSpace S] {𝓕 𝓖 : Filtration ℝ≥0 m} (h : ∀ t, 𝓕 t ≤ 𝓖 t)
    {V : S → ℝ≥0 → Ω → ℝ} (hV : IsParamProgressive 𝓕 V) : IsParamProgressive 𝓖 V := fun t ↦
  (hV t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (h t))) le_rfl

/-- The complete filtration induced by a process is, at every time, the completion of the σ-field
that the process generates up to this time. -/
private theorem eq_completionWithin_induced {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 m}
    (h𝓕 : IsCompleteInducedFiltration 𝓕 P B) (hBm : ∀ t, Measurable (B t)) (s : ℝ≥0) :
    𝓕 s = P.completionWithin (Filtration.induced B hBm s) ((Filtration.induced B hBm).le s) :=
  (h𝓕.eq_sup s).trans
    (Internal.BrownianCalculus.completionWithin_eq_sup_generateFrom_null ((Filtration.induced B hBm).le s)).symm

/-- [kallenberg2021], Corollary 21.13: let `X` be an adapted process whose `L²`-valued version is
Malliavin differentiable in the Hilbert-valued sense. Then almost every `X_s` is differentiable, and
the derivatives `D_t X_s = W t s` have one jointly measurable square-integrable version that is
progressive in `s`, jointly with the parameter `t`, and vanishes for all `s ≤ t` and every sample
point. -/
theorem exists_memMalliavinSobolevProcess_isParamProgressive_of_adapted {ζ : Lp ℝ 2 lebesgueNNReal → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 m}
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) (hB : IsBrownianReal B P)
    (hBζ : ∀ t, B t =ᵐ[P] ζ (indicatorConstLp (s := Set.Ioc (0 : ℝ≥0) t) 2 measurableSet_Ioc (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp) (1 : ℝ)))
    (h𝓕 : IsCompleteInducedFiltration 𝓕 P B) {X : ℝ≥0 → Ω → ℝ} {Y : Ω → Lp ℝ 2 lebesgueNNReal}
    (hX : IsLpProcessVersion ζ P X Y) (hY : ∃ Z, HasMalliavinDerivativeHilbertValued ζ P 2 Y Z) (hXa : Adapted 𝓕 X) :
    ∃ W : ℝ≥0 → ℝ≥0 → Ω → ℝ, MemMalliavinSobolevProcess ζ P X Y W ∧ IsParamProgressive 𝓕 W ∧
      ∀ t s : ℝ≥0, s ≤ t → ∀ ω : Ω, W t s ω = 0 := by
  have hBm : ∀ t, Measurable (B t) := Internal.BrownianCalculus.measurable_of_isCompleteInducedFiltration h𝓕
  have hXr (s : ℝ≥0) : AEStronglyMeasurable[Filtration.induced B hBm s] (X s) P := by
    have hs := hXa s
    rw [eq_completionWithin_induced h𝓕 hBm s] at hs
    obtain ⟨g, hg, hXg⟩ := (Measure.measurable_completionWithin_iff _ ((Filtration.induced B hBm).le s) P (X s)).1 hs
    exact ⟨g, hg.stronglyMeasurable, hXg⟩
  obtain ⟨W, hW, hWp, hW0⟩ := RawGradient.raw hζ hζm hB hBζ hBm rfl hX hY hXr
  refine ⟨W, hW, isParamProgressive_mono (fun s ↦ ?_) hWp, hW0⟩
  rw [eq_completionWithin_induced h𝓕 hBm s]
  exact P.le_completionWithin _ ((Filtration.induced B hBm).le s)

end Kallenberg.Internal.MalliavinCalculus
