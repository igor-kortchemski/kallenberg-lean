/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.GibbsKernelFiniteness
public import Kallenberg.Internal.PalmMeasures.GibbsKernelConditioning
public import Kallenberg.Internal.PalmMeasures.GibbsPointInsertion
public import Kallenberg.Internal.PalmMeasures.PapangelouKernelFiniteness
public import Kallenberg.Internal.PalmMeasures.PapangelouOuterConditioning
public import Kallenberg.Internal.PalmMeasures.GibbsPapangelouEquality
public import Kallenberg.Internal.PalmMeasures.VoidConditionTailDensity
public import Kallenberg.Internal.PalmMeasures.CoxProcessCriterion
public import Kallenberg.Internal.PalmMeasures.FinitePalmGibbsDuality
public import Kallenberg.Internal.PalmMeasures.ReducedPalmConditioning

/-! # Gibbs and Papangelou kernels, conditioning and Cox processes

[kallenberg2021], 31.14 to 31.20. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### Gibbs and Papangelou kernels, 31.14 to 31.17 -/

section Gibbs

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
  [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} {G : Kernel (BoundedlyFiniteMeasure S) (BoundedlyFiniteMeasure S)}
  {g : Kernel (BoundedlyFiniteMeasure S) S}

/-- [kallenberg2021], Lemma 31.14 (i) and (ii): almost surely, the Gibbs kernel `Γ` of a point
process gives no mass to the infinite measures, and `Γ{μ B = μ S = n} < ∞` for all bounded sets `B`
and all `n` together. -/
theorem ae_gibbsKernel_eq_zero_and_lt_top (hξ : IsPointProcess ξ P) (hG : IsGibbsKernel G ξ P) :
    ∀ᵐ ω ∂P, G (ξ ω).boundedlyFiniteVersion {μ | (μ : Measure S) Set.univ = ∞} = 0 ∧
      ∀ B, Bornology.IsBounded B → ∀ n : ℕ,
        G (ξ ω).boundedlyFiniteVersion {μ | (μ : Measure S) B = n ∧ (μ : Measure S) Set.univ = n} < ∞ := by
  exact Kallenberg.Internal.PalmMeasures.ae_gibbsKernel_eq_zero_and_lt_top hξ hG

/-- [kallenberg2021], Lemma 31.14 (iii): for a simple point process `ξ`, almost surely, `Γ`-almost
every measure `μ` has no point in common with `ξ`: `∫ μ(supp ξ) Γ(dμ) = 0`. The support of `ξ` is
the set of its atoms. -/
theorem ae_lintegral_apply_atoms_gibbsKernel_eq_zero (hξ : IsPointProcess ξ P) (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hG : IsGibbsKernel G ξ P) :
    ∀ᵐ ω ∂P, ∫⁻ μ, (μ : Measure S) (ξ ω).atoms ∂(G (ξ ω).boundedlyFiniteVersion) = 0 := by
  exact Kallenberg.Internal.PalmMeasures.ae_lintegral_apply_atoms_gibbsKernel_eq_zero hξ hsimple hG

/-- [kallenberg2021], Theorem 31.15 (i): for a bounded measurable set `B` and `f ≥ 0`,
`E ∫ Γ(dμ) f(ξ + μ) 1{ξ B = μ Bᶜ = 0} = E{f(ξ); P(ξ B = 0 | 1_{Bᶜ} ξ) > 0}`. -/
theorem lintegral_gibbsKernel_add_eq (hξ : IsPointProcess ξ P) (hG : IsGibbsKernel G ξ P) {B : Set S} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) {f : Measure S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in {ω | ξ ω B = 0}, ∫⁻ μ in {μ | (μ : Measure S) Bᶜ = 0}, f (ξ ω + μ) ∂(G (ξ ω).boundedlyFiniteVersion) ∂P =
      ∫⁻ ω in {ω | 0 < condVoidProb ξ B P ω}, f (ξ ω) ∂P := by
  exact Kallenberg.Internal.PalmMeasures.lintegral_gibbsKernel_add_eq hξ hG hB hBb hf

/-- [kallenberg2021], Theorem 31.15 (ii): almost surely on `{ξ B = 0}`, the restriction of the Gibbs
kernel to `{μ Bᶜ = 0}` is the conditional law of `1_B ξ` given `1_{Bᶜ} ξ`, divided by
`P(ξ B = 0 | 1_{Bᶜ} ξ)`. The kernel `κ` is any version of this conditional law. -/
theorem ae_restrict_gibbsKernel_eq (hξ : IsPointProcess ξ P) (hG : IsGibbsKernel G ξ P) {B : Set S} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) {κ : Kernel (Measure S) (BoundedlyFiniteMeasure S)} [IsMarkovKernel κ]
    (hκ : HasCondDistrib (fun ω ↦ ((ξ ω).restrict B).boundedlyFiniteVersion) (fun ω ↦ (ξ ω).restrict Bᶜ) κ P) :
    ∀ᵐ ω ∂P, ξ ω B = 0 → (G (ξ ω).boundedlyFiniteVersion).restrict {μ | (μ : Measure S) Bᶜ = 0} =
      (condVoidProb ξ B P ω)⁻¹ • κ ((ξ ω).restrict Bᶜ) := by
  exact Kallenberg.Internal.PalmMeasures.ae_restrict_gibbsKernel_eq hξ hG hB hBb hκ

/-- [kallenberg2021], Theorem 31.15 (iii), outer conditioning: almost surely on `{ξ B = 0}`, the
conditional law of `1_B ξ` given `1_{Bᶜ} ξ` is `Γ(· | μ Bᶜ = 0)`. The mass of the condition is
finite and not `0`. -/
theorem ae_condDistrib_eq_cond_gibbsKernel (hξ : IsPointProcess ξ P) (hG : IsGibbsKernel G ξ P) {B : Set S} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) {κ : Kernel (Measure S) (BoundedlyFiniteMeasure S)} [IsMarkovKernel κ]
    (hκ : HasCondDistrib (fun ω ↦ ((ξ ω).restrict B).boundedlyFiniteVersion) (fun ω ↦ (ξ ω).restrict Bᶜ) κ P) :
    ∀ᵐ ω ∂P, ξ ω B = 0 → G (ξ ω).boundedlyFiniteVersion {μ | (μ : Measure S) Bᶜ = 0} ≠ 0 ∧
      G (ξ ω).boundedlyFiniteVersion {μ | (μ : Measure S) Bᶜ = 0} ≠ ∞ ∧
      κ ((ξ ω).restrict Bᶜ) = (G (ξ ω).boundedlyFiniteVersion)[|{μ | (μ : Measure S) Bᶜ = 0}] := by
  exact Kallenberg.Internal.PalmMeasures.ae_condDistrib_eq_cond_gibbsKernel hξ hG hB hBb hκ

/-- [kallenberg2021], Corollary 31.16, first assertions: the Papangelou kernel of a point process is
almost surely finite on bounded sets, and, if the process is simple, it almost surely gives no mass
to the points of `ξ`. -/
theorem ae_isBoundedlyFinite_papangelouKernel_and_apply_atoms (hξ : IsPointProcess ξ P) (hg : IsPapangelouKernel g ξ P) :
    (∀ᵐ ω ∂P, (g (ξ ω).boundedlyFiniteVersion).IsBoundedlyFinite) ∧
      ((∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) → ∀ᵐ ω ∂P, g (ξ ω).boundedlyFiniteVersion (ξ ω).atoms = 0) := by
  exact Kallenberg.Internal.PalmMeasures.ae_isBoundedlyFinite_papangelouKernel_and_apply_atoms hξ hg

/-- [kallenberg2021], Corollary 31.16 (i): almost surely on `{ξ B = 0}`, the restriction to `B` of
the Papangelou kernel is `E(1_B ξ; ξ B = 1 | 1_{Bᶜ} ξ) / P(ξ B = 0 | 1_{Bᶜ} ξ)`. The kernel `κ` is
any version of the conditional law of `1_B ξ` given `1_{Bᶜ} ξ`. -/
theorem ae_restrict_papangelouKernel_eq (hξ : IsPointProcess ξ P) (hg : IsPapangelouKernel g ξ P) {B : Set S} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) {κ : Kernel (Measure S) (BoundedlyFiniteMeasure S)} [IsMarkovKernel κ]
    (hκ : HasCondDistrib (fun ω ↦ ((ξ ω).restrict B).boundedlyFiniteVersion) (fun ω ↦ (ξ ω).restrict Bᶜ) κ P) :
    ∀ᵐ ω ∂P, ξ ω B = 0 → (g (ξ ω).boundedlyFiniteVersion).restrict B =
      (condVoidProb ξ B P ω)⁻¹ •
        ((κ ((ξ ω).restrict Bᶜ)).restrict {μ | (μ : Measure S) Set.univ = 1}).bind fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S) := by
  exact Kallenberg.Internal.PalmMeasures.ae_restrict_papangelouKernel_eq hξ hg hB hBb hκ

/-- [kallenberg2021], Corollary 31.16 (ii): let `τ` be the only point of `ξ` in `B` when `ξ B = 1`,
and let `l` be a conditional law of `τ` given `1_{Bᶜ} ξ`, under `P(· | ξ B = 1)`. Almost surely on
`{ξ B = 0, η B > 0}`, where `η` is the Papangelou kernel, this law is `1_B η / η B`. -/
theorem ae_condDistrib_eq_cond_papangelouKernel (hξ : IsPointProcess ξ P) (hg : IsPapangelouKernel g ξ P) {B : Set S}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) {τ : Ω → S} (hτ : Measurable τ)
    (hτB : ∀ᵐ ω ∂P, ξ ω B = 1 → (ξ ω).restrict B = Measure.dirac (τ ω)) {l : Kernel (Measure S) S} [IsMarkovKernel l]
    (hl : HasCondDistrib τ (fun ω ↦ (ξ ω).restrict Bᶜ) l P[|{ω | ξ ω B = 1}]) :
    ∀ᵐ ω ∂P, ξ ω B = 0 → 0 < g (ξ ω).boundedlyFiniteVersion B →
      l ((ξ ω).restrict Bᶜ) = (g (ξ ω).boundedlyFiniteVersion)[|B] := by
  exact Kallenberg.Internal.PalmMeasures.ae_condDistrib_eq_cond_papangelouKernel hξ hg hB hBb hτ hτB hl

/-- [kallenberg2021], Lemma 31.17 (i): under condition (Σ), the right-hand side of Theorem 31.15 (i)
is `E f(ξ)`. The process need not be simple. -/
theorem lintegral_gibbsKernel_add_eq_of_hasPosCondVoidProb (hξ : IsPointProcess ξ P) (hG : IsGibbsKernel G ξ P)
    (hpos : HasPosCondVoidProb ξ P) {B : Set S} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) {f : Measure S → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ω in {ω | 0 < condVoidProb ξ B P ω}, f (ξ ω) ∂P = ∫⁻ ω, f (ξ ω) ∂P ∧
      ∫⁻ ω in {ω | ξ ω B = 0}, ∫⁻ μ in {μ | (μ : Measure S) Bᶜ = 0}, f (ξ ω + μ) ∂(G (ξ ω).boundedlyFiniteVersion) ∂P =
        ∫⁻ ω, f (ξ ω) ∂P := by
  exact Kallenberg.Internal.PalmMeasures.lintegral_gibbsKernel_add_eq_of_hasPosCondVoidProb hξ hG hpos hB hBb hf

/-- [kallenberg2021], Lemma 31.17 (ii): for a simple point process that satisfies condition (Σ),
equality holds in the relations (9) and (10) that define the Gibbs and Papangelou kernels: they
disintegrate the whole compound and reduced Campbell measures. -/
theorem compProd_gibbsKernel_eq_and_compProd_papangelouKernel_eq (hξ : IsPointProcess ξ P)
    (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hpos : HasPosCondVoidProb ξ P) (hG : IsGibbsKernel G ξ P)
    (hg : IsPapangelouKernel g ξ P) :
    (P.map fun ω ↦ (ξ ω).boundedlyFiniteVersion) ⊗ₘ G = (compoundCampbellMeasure ξ P).map Prod.swap ∧
      (P.map fun ω ↦ (ξ ω).boundedlyFiniteVersion) ⊗ₘ g = (reducedCampbellMeasure ξ P).map Prod.swap := by
  exact Kallenberg.Internal.PalmMeasures.compProd_gibbsKernel_eq_and_compProd_papangelouKernel_eq hξ hsimple hpos hG hg

set_option linter.unusedSectionVars false in
omit [StandardBorelSpace S] in
/-- [kallenberg2021], Lemma 31.17 (iii): under condition (Σ), an event `A` that depends only on
`1_{Bᶜ} ξ`, and that contains `{ξ B = 0}` up to a null event, has probability `1`. The process need
not be simple. -/
theorem measure_eq_one_of_hasPosCondVoidProb (hξ : IsPointProcess ξ P) (hpos : HasPosCondVoidProb ξ P) {B : Set S} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.comap (fun ω ↦ (ξ ω).restrict Bᶜ) inferInstance] A) (hAB : ∀ᵐ ω ∂P, ξ ω B = 0 → ω ∈ A) :
    P A = 1 := by
  exact Kallenberg.Internal.PalmMeasures.measure_eq_one_of_hasPosCondVoidProb hξ.measurable hpos hB hBb hA hAB

/-! ### Invariance and Cox processes, 31.18 -/

/-- [kallenberg2021], Theorem 31.18: let `ξ` be a `T`-marked point process on `ℝ` that satisfies
condition (Σ), and let `ν` be a random measure on `T`. Then `ξ` is a Cox process directed by `λ ⊗ ν`
iff `λ ⊗ ν` is its Papangelou kernel. -/
theorem isCoxProcess_volume_prod_iff_ae_papangelouKernel_eq {T : Type*} [MeasurableSpace T] [StandardBorelSpace T] [Bornology T]
    [LocalizedSpace T] {ζ : Ω → Measure (ℝ × T)} (hζ : IsMarkedPointProcess ζ P) (hpos : HasPosCondVoidProb ζ P) {ν : Ω → Measure T}
    (hν : IsRandomMeasure ν P) {h : Kernel (BoundedlyFiniteMeasure (ℝ × T)) (ℝ × T)} (hh : IsPapangelouKernel h ζ P) :
    IsCoxProcess ζ (fun ω ↦ (volume : Measure ℝ).prod (ν ω).boundedlyFiniteVersion) P ↔
      ∀ᵐ ω ∂P, h (ζ ω).boundedlyFiniteVersion = (volume : Measure ℝ).prod (ν ω).boundedlyFiniteVersion := by
  exact Kallenberg.Internal.PalmMeasures.isCoxProcess_volume_prod_iff_ae_papangelouKernel_eq hζ hpos hν hh

/-! ### Palm-Gibbs duality and inner conditioning, 31.19 and 31.20 -/

/-- [kallenberg2021], Proposition 31.19: for a point process `ξ` that is almost surely finite, with
Gibbs kernel `G` and reduced Palm kernel `Q`, almost surely `0 < Q(ξ, {0}) < ∞` and
`G(ξ, ·) = Q(ξ, ·) / Q(ξ, {0})`. -/
theorem ae_gibbsKernel_eq_normalized_reducedPalmKernel (hξ : IsPointProcess ξ P) (hfin : ∀ᵐ ω ∂P, ξ ω Set.univ < ∞) (hG : IsGibbsKernel G ξ P)
    {Q : Kernel (BoundedlyFiniteMeasure S) (BoundedlyFiniteMeasure S)} {ν : Measure (BoundedlyFiniteMeasure S)}
    (hQ : IsReducedPalmKernel Q ν ξ P) :
    ∀ᵐ ω ∂P, Q (ξ ω).boundedlyFiniteVersion {μ | (μ : Measure S) = 0} ≠ 0 ∧ Q (ξ ω).boundedlyFiniteVersion {μ | (μ : Measure S) = 0} ≠ ∞ ∧
      G (ξ ω).boundedlyFiniteVersion =
        (Q (ξ ω).boundedlyFiniteVersion {μ | (μ : Measure S) = 0})⁻¹ • Q (ξ ω).boundedlyFiniteVersion := by
  exact Kallenberg.Internal.PalmMeasures.ae_gibbsKernel_eq_normalized_reducedPalmKernel hξ hfin hG hQ

/-- [kallenberg2021], Corollary 31.20, inner conditioning: for a point process `ξ` with reduced Palm
kernel `Q`, and a bounded measurable set `B`, almost surely `0 < Q_{1_B ξ}{μ B = 0} < ∞`, and the
conditional law of `1_{Bᶜ} ξ` given `1_B ξ` is `Q_{1_B ξ}(· | μ B = 0)`. The kernel `κ` is any
version of this conditional law. -/
theorem ae_condDistrib_eq_cond_reducedPalmKernel (hξ : IsPointProcess ξ P)
    {Q : Kernel (BoundedlyFiniteMeasure S) (BoundedlyFiniteMeasure S)} {ν : Measure (BoundedlyFiniteMeasure S)}
    (hQ : IsReducedPalmKernel Q ν ξ P) {B : Set S} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    {κ : Kernel (Measure S) (BoundedlyFiniteMeasure S)} [IsMarkovKernel κ]
    (hκ : HasCondDistrib (fun ω ↦ ((ξ ω).restrict Bᶜ).boundedlyFiniteVersion) (fun ω ↦ (ξ ω).restrict B) κ P) :
    ∀ᵐ ω ∂P, Q ((ξ ω).restrict B).boundedlyFiniteVersion {μ | (μ : Measure S) B = 0} ≠ 0 ∧
      Q ((ξ ω).restrict B).boundedlyFiniteVersion {μ | (μ : Measure S) B = 0} ≠ ∞ ∧
      κ ((ξ ω).restrict B) = (Q ((ξ ω).restrict B).boundedlyFiniteVersion)[|{μ | (μ : Measure S) B = 0}] := by
  exact Kallenberg.Internal.PalmMeasures.ae_condDistrib_eq_cond_reducedPalmKernel hξ hQ hB hBb hκ

end Gibbs

end Kallenberg

