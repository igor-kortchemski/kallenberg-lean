/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.NNRat.Encodable
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Topology.Order.Cadlag
public import Kallenberg.Measure.Definitions
public import Kallenberg.Martingale.Definitions
public import Kallenberg.Markov.Definitions
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! # Path spaces, shifts and the strong Markov property: definitions

[kallenberg2021], 11.8 and 11.9. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions: spaces of paths, iterated optional times -/

namespace MeasureTheory

section Paths

variable (S : Type*) [TopologicalSpace S]

/-- [kallenberg2021], before Proposition 11.8: the space `C_S` of continuous paths from `ℝ≥0` to
`S`. For a measurable space `S`, its σ-field is the trace of the product σ-field of `ℝ≥0 → S`. -/
abbrev ContinuousPath : Type _ := {x : ℝ≥0 → S // Continuous x}

/-- [kallenberg2021], before Proposition 11.8: the space `D_S` of right-continuous paths with left
limits from `ℝ≥0` to `S`. For a measurable space `S`, its σ-field is the trace of the product
σ-field of `ℝ≥0 → S`. No topology is used on this space. -/
abbrev CadlagPath : Type _ := {x : ℝ≥0 → S // IsCadlag x}

variable {S}

/-- [kallenberg2021], before Proposition 11.8: the shift `θ_t` on continuous paths. -/
def ContinuousPath.shift (t : ℝ≥0) (x : ContinuousPath S) : ContinuousPath S :=
  ⟨shiftPath t x.1, x.2.comp (continuous_id.add continuous_const)⟩

/-- [kallenberg2021], before Proposition 11.8: the shift `θ_t` on right-continuous paths with left
limits. -/
def CadlagPath.shift (t : ℝ≥0) (x : CadlagPath S) : CadlagPath S :=
  ⟨shiftPath t x.1, by
    have hc (a : ℝ≥0) : Tendsto (fun s : ℝ≥0 ↦ s + t) (𝓝 a) (𝓝 (a + t)) :=
      (continuous_id.add continuous_const).tendsto a
    refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
    · exact (x.2.isRightContinuous (a + t)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨(hc a).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun s hs ↦ add_lt_add_left (Set.mem_Ioi.1 hs) t⟩)
    · obtain ⟨l, hl⟩ := x.2.tendsto_nhdsLT (a + t)
      exact ⟨l, hl.comp (tendsto_nhdsWithin_iff.2 ⟨(hc a).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun s hs ↦ add_lt_add_left (Set.mem_Iio.1 hs) t⟩)⟩⟩

example (x : CadlagPath S) (s t : ℝ≥0) : (x.shift t).1 s = x.1 (s + t) := rfl

example (x : ContinuousPath S) (s t : ℝ≥0) : (x.shift t).1 s = x.1 (s + t) := rfl

end Paths

/-- [kallenberg2021], Proposition 11.8: on a set of paths `{x // C x}`, with times in `ℝ≥0`, the
right-continuous filtration `𝓕⁺`, where `𝓕` is induced by the coordinate process. -/
noncomputable def Filtration.pathRightCont {S : Type*} [MeasurableSpace S] (C : (ℝ≥0 → S) → Prop) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace {x : ℝ≥0 → S // C x}) :=
  (Filtration.induced (fun (t : ℝ≥0) (x : {x : ℝ≥0 → S // C x}) ↦ x.1 t)
    fun t ↦ (measurable_pi_apply t).comp measurable_subtype_coe).rightCont

/-- [kallenberg2021], before Proposition 11.8: the random time `γ = σ + τ ∘ θ_σ` on a space `E` of
paths with shifts `θ`, equal to `⊤` where `σ = ⊤`. -/
def iteratedTime {E ι : Type*} [Add ι] (θ : ι → E → E) (σ τ : E → WithTop ι) (x : E) : WithTop ι :=
  WithTop.recTopCoe (C := fun _ ↦ WithTop ι) ⊤ (fun t : ι ↦ ↑t + τ (θ t x)) (σ x)

end MeasureTheory

/-! ### Definitions: the strong Markov property -/

namespace ProbabilityTheory

/-- [kallenberg2021], Proposition 11.9: the strong Markov property of `X` at the time `τ`, for the
σ-field `𝓖` at this time and the kernel `Q`, `x ↦ P_x`, on the path space `ι → S`. For every
measurable set `A` of paths, `P(θ_τ X ∈ A | 𝓖) = P_{X_τ}(A)` a.s. on `{τ < ∞}`. The function `σ`
only names the finite values of `τ`, so nothing depends on a value at `⊤`. Meant for `𝓖` contained
in the ambient σ-field and for measurable events `{θ_τ X ∈ A, τ < ∞}`. The type `Measure[m] Ω` says
that `P` is a measure on the ambient σ-field `m`, not on `𝓖`. -/
def HasStrongMarkovAt {Ω ι S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] [Add ι]
    (X : ι → Ω → S) (Q : Kernel S (ι → S)) (τ : Ω → WithTop ι) (𝓖 : MeasurableSpace Ω)
    (P : Measure[m] Ω) : Prop :=
  ∀ (σ : Ω → ι) ⦃A : Set (ι → S)⦄, MeasurableSet A → (∀ ω, τ ω ≠ ⊤ → τ ω = σ ω) →
    ∀ᵐ ω ∂P, τ ω ≠ ⊤ →
      (P⟦{ω | shiftPath (σ ω) (fun t ↦ X t ω) ∈ A ∧ τ ω ≠ ⊤} | 𝓖⟧) ω = (Q (X (σ ω) ω)).real A

end ProbabilityTheory
