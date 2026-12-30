/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Internal.Exchangeability.UniformFamilyChecks

/-! # Independent uniform families and measure-preserving maps

[kallenberg2021], 27.3, 27.4. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u v

namespace Kallenberg

/-! ### Checks of the uniform families and of the functions that preserve a measure in the last argument
-/

section Uniform

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Check of `IsUniformFamily`: the law of the whole family is the product of copies of Lebesgue
measure on `[0, 1]`. -/
theorem isUniformFamily_iff_hasLaw_infinitePi {ι : Type*} {ξ : ι → Ω → I} (hξ : ∀ i, Measurable (ξ i)) :
    IsUniformFamily ξ P ↔ HasLaw (fun ω i ↦ ξ i ω) (Measure.infinitePi fun _ : ι ↦ (volume : Measure I)) P := by
  exact Kallenberg.Internal.Exchangeability.isUniformFamily_iff_hasLaw_infinitePi hξ

/-- Check of `IsUniformFamily`, for one variable `α` and a sequence `ζ`: `α` and all the `ζ j` are
uniform, the `ζ j` are independent, and `α` is independent of the sequence `ζ`. -/
theorem isUniformFamily_option_elim_iff {α : Ω → I} {ζ : ℕ → Ω → I} :
    IsUniformFamily (fun o : Option ℕ ↦ o.elim α ζ) P ↔
      Measurable α ∧ HasLaw α volume P ∧ IsUniformFamily ζ P ∧ IndepFun α (fun ω j ↦ ζ j ω) P := by
  exact Kallenberg.Internal.Exchangeability.isUniformFamily_option_elim_iff

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- Check of `IsFiberwiseMeasurePreserving`: the map `(a, b) ↦ (a, f (a, b))` sends `μ ⊗ ν` to
`μ ⊗ ρ`, for every `μ`. -/
theorem measurePreserving_prodMk_of_isFiberwiseMeasurePreserving {f : α × β → γ} {ν : Measure β} {ρ : Measure γ} [SFinite ν]
    (hf : IsFiberwiseMeasurePreserving f ν ρ) (μ : Measure α) [SFinite μ] :
    MeasurePreserving (fun p : α × β ↦ (p.1, f p)) (μ.prod ν) (μ.prod ρ) := by
  exact Kallenberg.Internal.Exchangeability.measurePreserving_prodMk_of_isFiberwiseMeasurePreserving hf μ

/-- Check of `IsFiberwiseMeasurePreserving`: the exceptional null sets can be removed. If
`b ↦ f (a, b)` sends `ν` to `ρ` for almost every `a`, then `f` can be changed for the `a` in a null
set so that this holds for every `a`. -/
theorem exists_isFiberwiseMeasurePreserving_of_ae {f : α × β → γ} (hf : Measurable f) {μ : Measure α} [NeZero μ] {ν : Measure β}
    {ρ : Measure γ}
    (h : ∀ᵐ a ∂μ, ν.map (fun b ↦ f (a, b)) = ρ) :
    ∃ g : α × β → γ, IsFiberwiseMeasurePreserving g ν ρ ∧ ∀ᵐ a ∂μ, ∀ b, g (a, b) = f (a, b) := by
  exact Kallenberg.Internal.Exchangeability.exists_isFiberwiseMeasurePreserving_of_ae hf h

/-- Check of `IsFiberwiseMeasurePreserving`: `(a, x) ↦ max a x` does not preserve Lebesgue measure
in `x`, while `(a, x) ↦ x` does. -/
theorem isFiberwiseMeasurePreserving_snd_and_not_isFiberwiseMeasurePreserving_max :
    IsFiberwiseMeasurePreserving (fun p : I × I ↦ p.2) volume volume ∧
      ¬ IsFiberwiseMeasurePreserving (fun p : I × I ↦ max p.1 p.2) volume volume := by
  exact Kallenberg.Internal.Exchangeability.isFiberwiseMeasurePreserving_snd_and_not_isFiberwiseMeasurePreserving_max

end Uniform

end Kallenberg

