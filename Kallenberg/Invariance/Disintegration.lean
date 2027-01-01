/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Invariance.Groups
public import Kallenberg.Kernel.Disintegration
public import Kallenberg.Measure.Localized
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.Measure.Real
public import Kallenberg.Internal.Measure.InvariantDisintegration

/-! # Invariant kernels and disintegrations

[kallenberg2021], 3.13 to 3.16. -/

@[expose] public section

open scoped Classical ENNReal NNReal Topology MeasureTheory
open Set Filter Function
open MeasureTheory ProbabilityTheory
open ProbabilityTheory.Kernel

set_option linter.unusedSectionVars false

namespace Kallenberg

open MeasureTheory.Measure

section KernelDisintegration

variable {G S T : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [MeasurableSpace S] [MulAction G S] [MeasurableSMul₂ G S]
  [MeasurableSpace T] [MulAction G T] [MeasurableSMul₂ G T]
  (lam : Measure G) [SigmaFinite lam] [lam.IsMulLeftInvariant] [NeZero lam]

/-- [kallenberg2021], Lemma 3.13, with the s-finite kernel class made explicit: joint invariance is
almost-everywhere equivariance of the kernel rows. -/
theorem _root_.MeasureTheory.Measure.smulInvariantMeasure_compProd_iff [StandardBorelSpace S] [StandardBorelSpace T]
    (ν : Measure S) [SigmaFinite ν] [SMulInvariantMeasure G S ν]
    (κ : Kernel S T) [IsSFiniteKernel κ] :
    SMulInvariantMeasure G (S × T) (ν ⊗ₘ κ) ↔
      ∀ r : G, ∀ᵐ s ∂ν, κ (r • s) = (κ s).map (r • ·) := by
  exact Kallenberg.Internal.Measure.smulInvariantMeasure_compProd_iff ν κ

/-- [kallenberg2021], Theorem 3.14 (i), with stronger witnesses (the base measure is equivalent to
the first marginal; the kernel is s-finite and jointly σ-finite): an invariant σ-finite
disintegration exists. -/
theorem _root_.MeasureTheory.Measure.HasNormalizing.exists_isEquivariant_eq_compProd [StandardBorelSpace S] [StandardBorelSpace T]
    (hproper : lam.HasNormalizing S) (ρ : Measure (S × T)) [SigmaFinite ρ]
    [SMulInvariantMeasure G (S × T) ρ] :
    ∃ (ν : Measure S) (κ : Kernel S T), SigmaFinite ν ∧ SMulInvariantMeasure G S ν ∧
      (ν ≪ ρ.fst ∧ ρ.fst ≪ ν) ∧ IsSFiniteKernel κ ∧ IsJointlySigmaFinite κ ∧
      κ.IsEquivariant G ∧ ρ = ν ⊗ₘ κ := by
  exact Kallenberg.Internal.Measure.exists_invariant_disintegration_of_proper lam hproper ρ

/-- [kallenberg2021], Theorem 3.14 (ii), modified statement: on the group factor the base is Haar
measure, and the invariant disintegration kernel is unique and given by both the unit- mass-set
formula on `B × T` and the normalized-weight formula. -/
theorem _root_.MeasureTheory.Measure.exists_isEquivariant_eq_compProd_and_unique [StandardBorelSpace T]
    (ρ : Measure (G × T)) [SigmaFinite ρ] [SMulInvariantMeasure G (G × T) ρ] :
    ∃ κ : Kernel G T, IsSFiniteKernel κ ∧ IsJointlySigmaFinite κ ∧ κ.IsEquivariant G ∧
      ρ = lam ⊗ₘ κ ∧
      (∀ (B : Set G), MeasurableSet B → lam B = 1 → ∀ (r : G) (f : T → ℝ≥0∞),
        Measurable f → (∫⁻ t, f t ∂(κ r)) =
          ∫⁻ q : G × T, (B.indicator (fun _ ↦ (1 : ℝ≥0∞))) q.1 *
            f ((r * q.1⁻¹) • q.2) ∂ρ) ∧
      (∀ (h : G → ℝ≥0∞), Measurable h → ∫⁻ r, h r ∂lam = 1 →
        ∀ (r : G) (f : T → ℝ≥0∞), Measurable f → (∫⁻ t, f t ∂(κ r)) =
          ∫⁻ q : G × T, h q.1 * f ((r * q.1⁻¹) • q.2) ∂ρ) ∧
      (∀ κ' : Kernel G T, IsSFiniteKernel κ' → κ'.IsEquivariant G →
        ρ = lam ⊗ₘ κ' → κ' = κ) := by
  obtain ⟨κ, hκs, hκj, hκe, hρ⟩ :=
    Kallenberg.Internal.Measure.exists_equivariant_compProd_eq lam ρ
  refine ⟨κ, hκs, hκj, hκe, hρ, ?_, ?_, ?_⟩
  · intro B hB hB1 r f hf
    rw [hρ]
    exact Kallenberg.Internal.Measure.lintegral_kernel_eq_of_isEquivariant lam κ hκe
      (measurable_const.indicator hB) (by rw [lintegral_indicator_const hB, one_mul, hB1]) r hf
  · intro h hh h1 r f hf
    rw [hρ]
    exact Kallenberg.Internal.Measure.lintegral_kernel_eq_of_isEquivariant lam κ hκe hh h1 r hf
  · intro κ' hκ's hκ'e hρ'
    have hA := measurableSet_modularRefSet lam 1
    have hA0 := modularRefSet_ne_zero lam 1
    have hAt := modularRefSet_ne_top lam 1
    have hh0 : Measurable ((modularRefSet lam 1).indicator
        (fun _ ↦ (lam (modularRefSet lam 1))⁻¹)) := measurable_const.indicator hA
    have h01 : ∫⁻ r, (modularRefSet lam 1).indicator
        (fun _ ↦ (lam (modularRefSet lam 1))⁻¹) r ∂lam = 1 := by
      rw [lintegral_indicator_const hA, ENNReal.inv_mul_cancel hA0 hAt]
    refine Kernel.ext fun r ↦ Measure.ext_of_lintegral _ fun f hf ↦ ?_
    rw [Kallenberg.Internal.Measure.lintegral_kernel_eq_of_isEquivariant lam κ' hκ'e hh0 h01 r hf,
      ← hρ', Kallenberg.Internal.Measure.lintegral_kernel_eq_of_isEquivariant lam κ hκe hh0 h01
        r hf, ← hρ]

variable {G S T : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [MeasurableSpace S] [MulAction G S] [MeasurableSMul₂ G S]
  [MeasurableSpace T] [MulAction G T] [MeasurableSMul₂ G T]

/-- [kallenberg2021], Corollary 3.15 (i): repeated invariant disintegration by Haar measure
and two s-finite invariant kernels. -/
theorem _root_.MeasureTheory.Measure.exists_isEquivariant_eq_compProd_compProd
    [StandardBorelSpace S] [StandardBorelSpace T]
    (lam : Measure G) [SigmaFinite lam] [lam.IsMulLeftInvariant] [NeZero lam]
    (ρ : Measure ((G × S) × T)) [SigmaFinite ρ] [SMulInvariantMeasure G ((G × S) × T) ρ] :
    ∃ (ν : Kernel G S) (μ : Kernel (G × S) T),
      IsSFiniteKernel ν ∧ IsJointlySigmaFinite ν ∧ ν.IsEquivariant G ∧
      IsSFiniteKernel μ ∧ IsJointlySigmaFinite μ ∧ μ.IsEquivariant G ∧
      ρ = (lam ⊗ₘ ν) ⊗ₘ μ := by
  obtain ⟨ν, μ, -, -, hνs, hμs, -, -, -, hνj, hμj, hνe, hμe, hρ, -, -⟩ :=
    Kallenberg.Internal.Measure.exists_repeated_invariant_disintegration lam ρ
  exact ⟨ν, μ, hνs, hνj, hνe, hμs, hμj, hμe, hρ⟩

/-- [kallenberg2021], Corollary 3.15 (ii): the two invariant kernels are generated by a
measure on `S` and a kernel from `S` to `T`. -/
theorem _root_.MeasureTheory.Measure.exists_eq_compProd_compProd_generated_by_measure_and_kernel
    [StandardBorelSpace S] [StandardBorelSpace T]
    (lam : Measure G) [SigmaFinite lam] [lam.IsMulLeftInvariant] [NeZero lam]
    (ρ : Measure ((G × S) × T)) [SigmaFinite ρ] [SMulInvariantMeasure G ((G × S) × T) ρ] :
    ∃ (ν : Kernel G S) (μ : Kernel (G × S) T) (ν₀ : Measure S) (μ₀ : Kernel S T),
      IsSFiniteKernel ν ∧ IsSFiniteKernel μ ∧ SigmaFinite ν₀ ∧ IsSFiniteKernel μ₀ ∧
      ν.IsEquivariant G ∧ μ.IsEquivariant G ∧ ρ = (lam ⊗ₘ ν) ⊗ₘ μ ∧
      (∀ r : G, ν r = ν₀.map (r • ·)) ∧
      (∀ (r : G) (s : S), μ (r, s) = (μ₀ (r⁻¹ • s)).map (r • ·)) := by
  obtain ⟨ν, μ, ν₀, μ₀, hνs, hμs, hν₀, hμ₀, -, -, -, hνe, hμe, hρ, hν, hμ⟩ :=
    Kallenberg.Internal.Measure.exists_repeated_invariant_disintegration lam ρ
  exact ⟨ν, μ, ν₀, μ₀, hνs, hμs, hν₀, hμ₀, hνe, hμe, hρ, hν, hμ⟩

/-- [kallenberg2021], Corollary 3.15 (iii): the generating product measure on `S × T` is
unique among the disintegrations by s-finite kernels that are generated by a σ-finite measure and
an s-finite kernel. -/
theorem _root_.MeasureTheory.Measure.compProd_eq_of_generated_disintegrations
    [StandardBorelSpace S] [StandardBorelSpace T]
    (lam : Measure G) [SigmaFinite lam] [lam.IsMulLeftInvariant] [NeZero lam]
    (ρ : Measure ((G × S) × T)) [SigmaFinite ρ] [SMulInvariantMeasure G ((G × S) × T) ρ]
    (ν₀ : Measure S) (μ₀ : Kernel S T) [SigmaFinite ν₀] [IsSFiniteKernel μ₀]
    (h : ∃ (ν : Kernel G S) (μ : Kernel (G × S) T),
      IsSFiniteKernel ν ∧ IsSFiniteKernel μ ∧ ρ = (lam ⊗ₘ ν) ⊗ₘ μ ∧
      (∀ r : G, ν r = ν₀.map (r • ·)) ∧
      (∀ (r : G) (s : S), μ (r, s) = (μ₀ (r⁻¹ • s)).map (r • ·))) :
    ∀ (ν₁ : Measure S) (μ₁ : Kernel S T), SigmaFinite ν₁ → IsSFiniteKernel μ₁ →
      (∃ (ν : Kernel G S) (μ : Kernel (G × S) T),
        IsSFiniteKernel ν ∧ IsSFiniteKernel μ ∧ ρ = (lam ⊗ₘ ν) ⊗ₘ μ ∧
        (∀ r : G, ν r = ν₁.map (r • ·)) ∧
        (∀ (r : G) (s : S), μ (r, s) = (μ₁ (r⁻¹ • s)).map (r • ·))) →
      ν₁ ⊗ₘ μ₁ = ν₀ ⊗ₘ μ₀ := by
  intro ν₁ μ₁ hν₁ hμ₁ h'
  obtain ⟨ν, μ, hνs, hμs, hρ, hν, hμ⟩ := h
  obtain ⟨ν', μ', hν's, hμ's, hρ', hν', hμ'⟩ := h'
  have hA := measurableSet_modularRefSet lam 1
  have hA0 := modularRefSet_ne_zero lam 1
  have hAt := modularRefSet_ne_top lam 1
  have hh0 : Measurable ((modularRefSet lam 1).indicator
      (fun _ ↦ (lam (modularRefSet lam 1))⁻¹)) := measurable_const.indicator hA
  have h01 : ∫⁻ r, (modularRefSet lam 1).indicator
      (fun _ ↦ (lam (modularRefSet lam 1))⁻¹) r ∂lam = 1 := by
    rw [lintegral_indicator_const hA, ENNReal.inv_mul_cancel hA0 hAt]
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [Kallenberg.Internal.Measure.lintegral_compProd_generated lam ν₁ μ₁ ν' μ' hν' hμ' hh0
      h01 hf, ← hρ',
    Kallenberg.Internal.Measure.lintegral_compProd_generated lam ν₀ μ₀ ν μ hν hμ hh0 h01 hf,
    ← hρ]

/-- [kallenberg2021], Corollary 3.15 (iv), modified statement: any jointly σ-finite invariant
competitor equivalent to the first marginal can be used for the repeated invariant disintegration.
-/
theorem _root_.ProbabilityTheory.Kernel.IsJointlySigmaFinite.exists_isEquivariant_eq_compProd_compProd_of_equivalent_fst
    [StandardBorelSpace S] [StandardBorelSpace T]
    (lam : Measure G) [SigmaFinite lam] [lam.IsMulLeftInvariant] [NeZero lam]
    (ρ : Measure ((G × S) × T)) [SigmaFinite ρ] [SMulInvariantMeasure G ((G × S) × T) ρ]
    (ν : Kernel G S) [IsSFiniteKernel ν] (hν : IsJointlySigmaFinite ν)
    (hinv : ν.IsEquivariant G)
    (hequiv : (lam ⊗ₘ ν) ≪ ρ.map (fun x : (G × S) × T ↦ (x.1.1, x.1.2)) ∧
      ρ.map (fun x : (G × S) × T ↦ (x.1.1, x.1.2)) ≪ (lam ⊗ₘ ν)) :
    ∃ μ : Kernel (G × S) T, IsSFiniteKernel μ ∧ IsJointlySigmaFinite μ ∧
      μ.IsEquivariant G ∧ ρ = (lam ⊗ₘ ν) ⊗ₘ μ := by
  exact Kallenberg.Internal.Measure.exists_repeated_disintegration_of_competitor lam ρ ν hν
    hinv hequiv.2

end KernelDisintegration

section PrintedRepeatedDisintegration

/- The measurability instances are binders of `RepeatedInvariantDisintegrationForArbitraryKernel`
itself, not section variables: a definition does not pick up section instances it does not use. -/
variable {G S T : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace S] [MulAction G S]
  [MeasurableSpace T] [MulAction G T]

/-- [kallenberg2021], Corollary 3.15 (iv), literal reading, as a proposition, with the corollary's
own hypotheses (a measurable group acting measurably on `S` and `T`, given as explicit binders since
a definition does not pick up unused section instances; a σ-finite, left-invariant, nonzero Haar
measure `lam`; a σ-finite, jointly invariant `ρ`; standard Borel `S` and `T`). The competitor `ν`
ranges over invariant kernels, including s-finite ones such as `∞ • dirac`, used in the
counterexample; `Measure.bind` expresses the products without the zero junk value of `compProd`. -/
def RepeatedInvariantDisintegrationForArbitraryKernel [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSMul₂ G S]
    [MeasurableSMul₂ G T] [StandardBorelSpace S] [StandardBorelSpace T] : Prop :=
  ∀ (lam : Measure G), SigmaFinite lam → lam.IsMulLeftInvariant → lam ≠ 0 →
  ∀ (ρ : Measure ((G × S) × T)), SigmaFinite ρ → SMulInvariantMeasure G ((G × S) × T) ρ →
  ∀ ν : Kernel G S, ν.IsEquivariant G →
    ((lam.bind (fun r ↦ (ν r).map (fun s ↦ (r, s)))) ≪ ρ.map (fun x : (G × S) × T ↦ (x.1.1, x.1.2)) ∧
      ρ.map (fun x : (G × S) × T ↦ (x.1.1, x.1.2)) ≪ (lam.bind (fun r ↦ (ν r).map (fun s ↦ (r, s))))) →
    ∃ μ : Kernel (G × S) T, μ.IsEquivariant G ∧ ρ = (lam.bind (fun r ↦ (ν r).map (fun s ↦ (r, s)))).bind
      (fun gs ↦ (μ gs).map (fun t ↦ (gs, t)))

/-- [kallenberg2021], Corollary 3.15 (iv), counterexample to the literal reading: on one-point
spaces, with `lam` and `ρ` Dirac measures, the invariant s-finite competitor `ν = ∞ • dirac` has the
same null sets as the marginal, but no kernel `μ` reproduces the unit mass of `ρ`. -/
theorem not_repeatedInvariantDisintegrationForArbitraryKernel :
    ¬ RepeatedInvariantDisintegrationForArbitraryKernel (G := PUnit) (S := PUnit) (T := PUnit) := by
  intro h
  have hl : (Measure.dirac (1 : PUnit)).IsMulLeftInvariant :=
    ⟨fun g ↦ by
      rw [show (fun x : PUnit ↦ g * x) = id from funext fun _ ↦ Subsingleton.elim _ _,
        Measure.map_id]⟩
  have hρ : SMulInvariantMeasure PUnit ((PUnit × PUnit) × PUnit)
      (Measure.dirac ((PUnit.unit, PUnit.unit), PUnit.unit)) := by
    refine ⟨fun c ↦ ?_⟩
    intro A _
    rw [show (fun x : (PUnit × PUnit) × PUnit ↦ c • x) ⁻¹' A = A from
      Set.ext fun x ↦ by rw [Set.mem_preimage, Subsingleton.elim (c • x) x]]
  let ν : Kernel PUnit PUnit := Kernel.const PUnit (∞ • Measure.dirac PUnit.unit)
  have hν : ν.IsEquivariant PUnit := by
    intro r s
    rw [show (fun x : PUnit ↦ r • x) = id from funext fun _ ↦ Subsingleton.elim _ _,
      Measure.map_id, Subsingleton.elim (r • s) s]
  let F : PUnit → Measure (PUnit × PUnit) := fun r ↦ (ν r).map (fun s ↦ (r, s))
  have hF : Measurable F := measurable_of_countable F
  have hMu : ((Measure.dirac (1 : PUnit)).bind F) univ = ∞ := by
    rw [Measure.bind_apply MeasurableSet.univ hF.aemeasurable]
    have hc : ∀ r : PUnit, F r univ = ∞ := fun r ↦ by
      simp only [F]
      rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, Set.preimage_univ]
      simp [ν]
    simp only [hc, MeasureTheory.lintegral_const, measure_univ, mul_one]
  have hg : Measurable (fun x : (PUnit × PUnit) × PUnit ↦ (x.1.1, x.1.2)) :=
    measurable_fst.fst.prodMk measurable_fst.snd
  have hρu : ((Measure.dirac ((PUnit.unit, PUnit.unit), PUnit.unit)).map
      (fun x : (PUnit × PUnit) × PUnit ↦ (x.1.1, x.1.2))) univ = 1 := by
    rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hac1 : (Measure.dirac (1 : PUnit)).bind F ≪
      (Measure.dirac ((PUnit.unit, PUnit.unit), PUnit.unit)).map
        (fun x : (PUnit × PUnit) × PUnit ↦ (x.1.1, x.1.2)) :=
    Kallenberg.Internal.Measure.absolutelyContinuous_of_subsingleton fun h0 ↦ by
      rw [hρu] at h0
      exact absurd h0 one_ne_zero
  have hac2 : (Measure.dirac ((PUnit.unit, PUnit.unit), PUnit.unit)).map
        (fun x : (PUnit × PUnit) × PUnit ↦ (x.1.1, x.1.2)) ≪
      (Measure.dirac (1 : PUnit)).bind F :=
    Kallenberg.Internal.Measure.absolutelyContinuous_of_subsingleton fun h0 ↦ by
      rw [hMu] at h0
      exact absurd h0 ENNReal.top_ne_zero
  have hne : Measure.dirac (1 : PUnit) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun m : Measure PUnit ↦ m univ) h0
    simp at this
  obtain ⟨μ, -, hρeq⟩ := h (Measure.dirac 1) inferInstance hl hne
    (Measure.dirac ((PUnit.unit, PUnit.unit), PUnit.unit)) inferInstance hρ ν hν ⟨hac1, hac2⟩
  let H : PUnit × PUnit → Measure ((PUnit × PUnit) × PUnit) :=
    fun gs ↦ (μ gs).map (fun t ↦ (gs, t))
  have hH : Measurable H := measurable_of_countable H
  have h1 := congrArg (fun m : Measure ((PUnit × PUnit) × PUnit) ↦ m univ) hρeq
  change (Measure.dirac ((PUnit.unit, PUnit.unit), PUnit.unit)) univ =
    (((Measure.dirac (1 : PUnit)).bind F).bind H) univ at h1
  rw [measure_univ, Measure.bind_apply MeasurableSet.univ hH.aemeasurable] at h1
  have hc : ∀ a : PUnit × PUnit, H a univ = μ (PUnit.unit, PUnit.unit) univ := fun a ↦ by
    simp only [H]
    rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, Set.preimage_univ,
      Subsingleton.elim a (PUnit.unit, PUnit.unit)]
  simp only [hc, MeasureTheory.lintegral_const, hMu] at h1
  by_cases h0 : μ (PUnit.unit, PUnit.unit) univ = 0
  · rw [h0, zero_mul] at h1
    exact one_ne_zero h1
  · rw [ENNReal.mul_top h0] at h1
    exact ENNReal.one_ne_top h1

end PrintedRepeatedDisintegration

section InvarianceSets

variable {G S T Y : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [MeasurableSpace S] [MulAction G S] [MeasurableSMul₂ G S]
  [MeasurableSpace T] [MulAction G T] [MeasurableSMul₂ G T]
  [MeasurableSpace Y]

set_option linter.unusedVariables false in
/-- [kallenberg2021], Lemma 3.16: the set of points where a kernel is equivariant and the
set defined by the stated `λ²`-almost-everywhere identity are strictly invariant. -/
theorem preimage_smul_equivarianceLocus_and_aeEqLocus_eq_self (lam : Measure G) [SigmaFinite lam]
    [lam.IsMulLeftInvariant] [NeZero lam]
    (κ : Kernel S T) (f : S × T → Y) (hf : Measurable f)
    (hfinv : ∀ (r : G) (x : S × T), f (r • x) = f x) :
    let A := {s : S | ∀ r : G, κ (r • s) = (κ s).map (r • ·)}
    let B := {x : S × T | ∀ᵐ q : G × G ∂(lam.prod lam),
      f (q.1 • x.1, x.2) = f (q.2 • x.1, x.2)}
    (∀ r : G, (r • ·) ⁻¹' A = A) ∧ (∀ r : G, (r • ·) ⁻¹' B = B) := by
  intro A B
  have hA : ∀ (s : S) (r : G), s ∈ A → r • s ∈ A := by
    intro s r hs
    have hs' : ∀ r' : G, κ (r' • s) = (κ s).map (r' • ·) := hs
    show ∀ r' : G, κ (r' • r • s) = (κ (r • s)).map (r' • ·)
    intro r'
    rw [smul_smul, hs' (r' * r), hs' r,
      Measure.map_map (measurable_const_smul r') (measurable_const_smul r)]
    congr 1
    funext t
    exact (smul_smul r' r t).symm
  have hB : ∀ (x : S × T) (r : G), x ∈ B → r • x ∈ B := by
    intro x r hx
    have hx' : ∀ᵐ q : G × G ∂(lam.prod lam), f (q.1 • x.1, x.2) = f (q.2 • x.1, x.2) := hx
    have h1 : QuasiMeasurePreserving (fun g : G ↦ r⁻¹ * g * r) lam lam :=
      (quasiMeasurePreserving_mul_right lam r).comp
        (measurePreserving_mul_left lam r⁻¹).quasiMeasurePreserving
    have hq : QuasiMeasurePreserving (fun q : G × G ↦ (r⁻¹ * q.1 * r, r⁻¹ * q.2 * r))
        (lam.prod lam) (lam.prod lam) := h1.prodMap h1
    have key : ∀ g : G, f (g • (r • x).1, (r • x).2) = f ((r⁻¹ * g * r) • x.1, x.2) := by
      intro g
      rw [← hfinv r ((r⁻¹ * g * r) • x.1, x.2)]
      congr 1
      simp [smul_smul, mul_assoc]
    show ∀ᵐ q : G × G ∂(lam.prod lam),
      f (q.1 • (r • x).1, (r • x).2) = f (q.2 • (r • x).1, (r • x).2)
    filter_upwards [hq.ae hx'] with q hq'
    rw [key, key]
    exact hq'
  refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
  · ext s
    refine ⟨fun hs ↦ ?_, fun hs ↦ hA s r hs⟩
    have := hA (r • s) r⁻¹ hs
    rwa [inv_smul_smul] at this
  · ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ hB x r hx⟩
    have := hB (r • x) r⁻¹ hx
    rwa [inv_smul_smul] at this

end InvarianceSets

end Kallenberg
