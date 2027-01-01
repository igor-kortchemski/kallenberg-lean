/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
import Kallenberg.ErgodicTheory.PathwiseShiftCoupling
import Kallenberg.JumpProcess.MeasurableDiagonal
import Kallenberg.JumpProcess.BackwardEquation
import Kallenberg.JumpProcess.SemigroupDifferentiability

/-! # Uses of the general differentiability and of the couplings by shifts -/

open Filter MeasureTheory ProbabilityTheory Kallenberg
open scoped ENNReal NNReal Topology

universe u v w

/-- If the diagonal is measurable, the measure is the rate kernel of the library, and the formula is the equation (6). -/
example {S : Type*} [MeasurableSpace S] [MeasurableEq S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} (hQ : IsPureJumpFamily μ Q) :
    ∃ α : Kernel S S, HasRateKernel μ α ∧ ∀ x, ∀ ν : Measure S, IsFiniteMeasure ν → (∃ N, MeasurableSet N ∧ x ∈ N ∧ ν N = 0) →
      (∀ f : S → ℝ, Measurable f → (∃ C, ∀ y, |f y| ≤ C) →
        (∀ t : ℝ≥0, HasDerivWithinAt (fun s : ℝ ↦ ∫ z, f z ∂μ s.toNNReal x)
          (∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂ν) (Set.Ici 0) t) ∧
        Continuous fun t : ℝ≥0 ↦ ∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂ν) → ν = α x := by
  obtain ⟨α, ⟨hα, hfin, hdiag⟩, -⟩ := Kallenberg.existsUnique_hasRateKernel_of_measurableEq hQ
  refine ⟨α, hα, fun x ν h1 h2 h3 ↦ (existsUnique_isFiniteMeasure_hasDerivWithinAt_semigroup hQ x).unique ⟨h1, h2, h3⟩
    ⟨⟨hfin x⟩, ⟨{x}, measurableSet_singleton x, rfl, hdiag x⟩, fun f hf hb ↦ ?_⟩⟩
  exact Kallenberg.hasDerivWithinAt_semigroup_of_hasOptionalRateKernel
    (Kallenberg.hasOptionalRateKernel_of_hasRateKernel_of_measurableEq hα) hf hb x

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type v} {m' : MeasurableSpace Ω'}
  {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- The case of the book: processes with paths in a set `U` of paths that is Borel and stable under the shifts. Product measurability is enough. -/
example {S : Type w} [MeasurableSpace S] {U : Set (ℝ≥0 → S)} [StandardBorelSpace U] (hU : ∀ t, ∀ x ∈ U, shiftPath t x ∈ U)
    {X : Ω → U} (hX : Measurable fun p : Ω × ℝ≥0 ↦ (X p.1).1 p.2) {Y : Ω' → U} (hY : Measurable fun p : Ω' × ℝ≥0 ↦ (Y p.1).1 p.2)
    {σ : Ω → ℝ≥0} (hσ : Measurable σ) {τ : Ω' → ℝ≥0} (hτ : Measurable τ)
    (h : IdentDistrib (fun ω ↦ (σ ω, shiftPath (σ ω) (X ω).1)) (fun ω ↦ (τ ω, shiftPath (τ ω) (Y ω).1)) P P') :
    ∃ (Ω₁ : Type u) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (π : Ω₁ → Ω) (Y' : Ω₁ → U) (ρ : Ω₁ → ℝ≥0),
      IsProbabilityMeasure P₁ ∧ MeasurePreserving π P₁ P ∧ Function.Surjective π ∧ Measurable Y' ∧ Measurable ρ ∧
        IdentDistrib Y' Y P₁ P' ∧ ∀ᵐ ω ∂P₁, shiftPath (ρ ω) (X (π ω)).1 = shiftPath (ρ ω) (Y' ω).1 := by
  let θ : ℝ≥0 → U → U := fun t x ↦ ⟨shiftPath t x.1, hU t x.1 x.2⟩
  have hXθ : Measurable fun p : Ω × ℝ≥0 ↦ θ p.2 (X p.1) :=
    (Measurable.of_eval fun s ↦ hX.comp (measurable_fst.prodMk (measurable_const.add measurable_snd))).subtype_mk
  have hYθ : Measurable fun p : Ω' × ℝ≥0 ↦ θ p.2 (Y p.1) :=
    (Measurable.of_eval fun s ↦ hY.comp (measurable_fst.prodMk (measurable_const.add measurable_snd))).subtype_mk
  have hev : ∀ s, Measurable fun x : U ↦ x.1 s := fun s ↦ (measurable_pi_apply s).comp measurable_subtype_coe
  have hθ : ∀ t, Measurable (θ t) := fun t ↦
    Measurable.subtype_mk (f := fun x : U ↦ shiftPath t x.1) (Measurable.of_eval fun s ↦ hev (s + t))
  have hadd : ∀ s t, θ (s + t) = θ s ∘ θ t := by
    intro s t
    funext x
    refine Subtype.ext (funext fun r ↦ ?_)
    simp [θ, shiftPath, add_assoc]
  have hYm : Measurable Y := (Measurable.of_eval fun s ↦ hY.comp (measurable_id.prodMk measurable_const)).subtype_mk
  have h' : IdentDistrib (fun ω ↦ (σ ω, θ (σ ω) (X ω))) (fun ω ↦ (τ ω, θ (τ ω) (Y ω))) P P' := by
    have h1 : Measurable fun ω ↦ (σ ω, θ (σ ω) (X ω)) := hσ.prodMk (hXθ.comp (measurable_id.prodMk hσ))
    have h2 : Measurable fun ω ↦ (τ ω, θ (τ ω) (Y ω)) := hτ.prodMk (hYθ.comp (measurable_id.prodMk hτ))
    refine ⟨h1.aemeasurable, h2.aemeasurable, ?_⟩
    ext A hA
    have hc : (inferInstance : MeasurableSpace (ℝ≥0 × U)) =
        MeasurableSpace.comap (fun q : ℝ≥0 × U ↦ (q.1, (q.2 : ℝ≥0 → S))) inferInstance := by
      refine Eq.trans ?_ (MeasurableSpace.comap_prodMk (fun q : ℝ≥0 × U ↦ q.1) (fun q : ℝ≥0 × U ↦ (q.2 : ℝ≥0 → S))).symm
      change MeasurableSpace.comap Prod.fst _ ⊔ MeasurableSpace.comap Prod.snd (MeasurableSpace.comap Subtype.val _) = _
      rw [MeasurableSpace.comap_comp]
      rfl
    have hA' : MeasurableSet[MeasurableSpace.comap (fun q : ℝ≥0 × U ↦ (q.1, (q.2 : ℝ≥0 → S))) inferInstance] A := hc ▸ hA
    obtain ⟨B, hB, rfl⟩ := hA'
    rw [Measure.map_apply h1 hA, Measure.map_apply h2 hA]
    exact h.measure_mem_eq hB
  obtain ⟨Ω₁, m₁, P₁, π, Y', δ, hP₁, hπ, hsurj, hY', hδ, hid, hae⟩ :=
    exists_extension_shift_eq_of_identDistrib_prodMk hθ hadd hXθ hYm hYθ hσ hτ h'
  refine ⟨Ω₁, m₁, P₁, π, Y', fun ω ↦ σ (π ω) + δ ω, hP₁, hπ, hsurj, hY', (hσ.comp hπ.measurable).add hδ, hid.comp measurable_snd, ?_⟩
  filter_upwards [hae] with ω hω
  exact congrArg Subtype.val hω
