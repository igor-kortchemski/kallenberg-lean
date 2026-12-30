/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.ErgodicTheory.ConstantRatePotentials
public import Kallenberg.Internal.ErgodicTheory.CadlagPathShift
public import Kallenberg.Internal.ErgodicTheory.FellerKernelMeasurability
public import Kallenberg.Internal.ErgodicTheory.ConservativeFellerPathLaws
public import Kallenberg.Internal.ErgodicTheory.ConservativeFellerMarkov

/-! # Potentials and conservative Feller families

[kallenberg2021], 26.13. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### Checks of the definitions: potentials -/

section ChecksPotentials

variable {S Ω : Type*} [MeasurableSpace S] {m : MeasurableSpace Ω} {X : ℝ≥0 → Ω → S} {P : Kernel S Ω}

/-- [kallenberg2021], before Lemma 26.13: for a constant `a ≥ 0`, the potential `U_a` is the
resolvent of the semigroup of the transition kernels `P_x(X_t ∈ ·)`. -/
theorem ratePotential_const [IsMarkovKernel P] (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2) (a : ℝ≥0) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ratePotential X P (fun _ ↦ a) f = semigroupResolvent (fun t ↦ P.map (X t)) a f := by
  exact Kallenberg.Internal.ErgodicTheory.ratePotential_const hX a hf

/-- [kallenberg2021], formula (15) of Chapter 26: the kernel `Q_x B = U_h (h 1_B)(x)` exists and is
unique, and `Q f = U_h (h f)` for all measurable `f ≥ 0`. -/
theorem existsUnique_isRatePotentialKernel [IsMarkovKernel P] (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2) {h : S → ℝ≥0∞} (hh : Measurable h) :
    (∃! Q : Kernel S S, IsRatePotentialKernel X P h Q) ∧
      ∀ Q : Kernel S S, IsRatePotentialKernel X P h Q → ∀ f : S → ℝ≥0∞, Measurable f → ∀ x,
        Q.transitionOpENNReal f x = ratePotential X P h (fun y ↦ h y * f y) x := by
  exact Kallenberg.Internal.ErgodicTheory.existsUnique_isRatePotentialKernel hX hh

end ChecksPotentials

/-! ### Checks of the definitions: conservative Feller processes, densities, recurrence -/

section ChecksFeller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
  {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)} {ρ : Measure S}

/-- Check of `IsConservativeFellerFamily`: every conservative Feller semigroup has a unique family
of laws on the space of right-continuous paths with left limits in `S`. -/
theorem existsUnique_isConservativeFellerFamily (hκ : IsFellerTransitionSemigroup κ) :
    ∃! P : Kernel S (CadlagPath S), IsConservativeFellerFamily κ P := by
  exact Kallenberg.Internal.ErgodicTheory.existsUnique_isConservativeFellerFamily hκ

/-- Check of `IsConservativeFellerFamily`: comparison with the canonical laws `Q` on `S ∪ {∞}` of
Chapter 17, for the same semigroup `T` on `C₀(S)`. For `x ∈ S`, the laws `P_x` and `Q_x` agree, as
laws of paths in `S ∪ {∞}`. -/
theorem map_eq_of_isFellerFamily [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    {Q : Kernel (OnePoint S) (FellerPath S)} (hQ : IsFellerFamily T Q) (hP : IsConservativeFellerFamily κ P)
    (hT : ∀ t f x, T t f x = (κ t).transitionOp f x) (x : S) :
    (P x).map (fun ω t ↦ (ω.1 t : OnePoint S)) = (Q x).map Subtype.val := by
  exact Kallenberg.Internal.ErgodicTheory.map_eq_of_isFellerFamily hQ hP hT x

/-- Check of `IsConservativeFellerFamily`: the laws are a Markov family in the sense of Chapter 29,
for the right-continuous filtration, and `κ_t(x, ·)` is the law of `X_t` under `P_x`. -/
theorem isMarkovFamily_of_isConservativeFellerFamily (hP : IsConservativeFellerFamily κ P) :
    IsMarkovFamily (fun t (ω : CadlagPath S) ↦ ω.1 t) (Filtration.pathRightCont IsCadlag) CadlagPath.shift P ∧
      ∀ t, κ t = P.map fun ω ↦ ω.1 t := by
  exact Kallenberg.Internal.ErgodicTheory.isMarkovFamily_of_isConservativeFellerFamily hP

/-- The space of right-continuous paths with left limits has the properties used in Theorem 26.10
and Lemma 26.13: the evaluations and the shifts are measurable in the pair of the time and the path,
the shifts are surjective, and the filtration generates the σ-field. -/
theorem measurable_eval_and_shift_cadlagPath :
    (Measurable fun p : ℝ≥0 × CadlagPath S ↦ p.2.1 p.1) ∧ (Measurable fun p : ℝ≥0 × CadlagPath S ↦ p.2.shift p.1) ∧
      (∀ t, Function.Surjective (CadlagPath.shift t : CadlagPath S → CadlagPath S)) ∧
      ⨆ t, (Filtration.pathRightCont (S := S) IsCadlag) t = (inferInstance : MeasurableSpace (CadlagPath S)) := by
  exact Kallenberg.Internal.ErgodicTheory.measurable_eval_and_shift_cadlagPath

/-- The transition kernels of a conservative Feller semigroup are measurable in the pair of the time
and the state. -/
theorem measurable_uncurry_of_isFellerTransitionSemigroup (hκ : IsFellerTransitionSemigroup κ) {B : Set S} (hB : MeasurableSet B) :
    Measurable fun p : ℝ≥0 × S ↦ κ p.1 p.2 B := by
  exact Kallenberg.Internal.ErgodicTheory.measurable_uncurry_of_isFellerTransitionSemigroup hκ hB

/-- For `a > 0` and `f ≥ 0` in `C₀(S)`, the resolvent on functions with values in `[0, ∞]` is the
resolvent of Chapter 17. -/
theorem semigroupResolvent_eq_fellerResolvent {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (hT : IsFellerSemigroup T) (hκ : IsFellerTransitionSemigroup κ)
    (hTκ : ∀ t f x, T t f x = (κ t).transitionOp f x) {a : ℝ≥0} (ha : 0 < a) {f : C₀(S, ℝ)} (hf : ∀ x, 0 ≤ f x) (x : S) :
    semigroupResolvent κ a (fun y ↦ ENNReal.ofReal (f y)) x = ENNReal.ofReal (fellerResolvent T a f x) := by
  exact Kallenberg.Internal.ErgodicTheory.semigroupResolvent_eq_fellerResolvent hT hκ hTκ ha hf x

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ≥0 → Ω → S}

end ChecksFeller

end Kallenberg

