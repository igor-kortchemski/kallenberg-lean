/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DissipativeTransforms
public import Kallenberg.Internal.ParticleSystems.CompatibleMetric
public import Kallenberg.Internal.ParticleSystems.ScaledParent
public import Kallenberg.Internal.ParticleSystems.ThinningLimits
public import Kallenberg.Internal.ParticleSystems.TransferDirector
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.VagueConvergence.VagueTopology

/-! # Auxiliary results: Cox laws characterized by thinning

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.CoxThinnings`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v

namespace Kallenberg.Internal.ParticleSystems

namespace ThinningCriterion

/-- From an extension realizing `ξ` as a Cox process, construct a law-preserving `p`-thinning
representation on a space in the universe of `S`. -/
private theorem one_to_three {Ω : Type u} {S : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure S} (hξ : Measurable ξ)
    (h1 : ∃ (Ω' : Type (max u v)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
        (η : Ω' → Measure S),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        IsCoxProcess (fun ω ↦ ξ (π ω)) η P')
    {p : I} (hp0 : 0 < p) :
    ∃ (Ω₀ : Type v) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ ξ₀ : Ω₀ → Measure S),
      IsProbabilityMeasure P₀ ∧ IsThinning ζ ξ₀ (fun _ ↦ p) P₀ ∧ IdentDistrib ξ ζ P P₀ := by
  obtain ⟨Ω', m', P', π, η, hP', hπ, _, hCox⟩ := h1
  obtain ⟨W, mW, Q, Z, Y, _, hQ, hthin, _, hZ_X, _⟩ :=
    Kallenberg.Internal.ParticleSystems.ScaledParent.parent (X := fun ω ↦ ξ (π ω)) hCox hp0
  refine ⟨W, mW, Q, Z, Y, hQ, hthin, ?_⟩
  have hπm : Measurable π := hπ.measurable
  have hXξ : IdentDistrib (fun ω ↦ ξ (π ω)) ξ P' P :=
    { aemeasurable_fst := (hξ.comp hπm).aemeasurable
      aemeasurable_snd := hξ.aemeasurable
      map_eq := by
        rw [show (fun ω ↦ ξ (π ω)) = ξ ∘ π from rfl, ← Measure.map_map hξ hπm, hπ.map_eq] }
  exact hXξ.symm.trans hZ_X.symm

/-- Instantiating the `p`-thinning representation at `p n = (1 / 2) ^ (n + 1)` gives a sequence of
retentions tending to zero. -/
private theorem three_to_four {Ω : Type u} {S : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace S] [Bornology S] {ξ : Ω → Measure S}
    (h3 : ∀ p : I, 0 < p → p < 1 →
      ∃ (Ω₀ : Type v) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ ξ₀ : Ω₀ → Measure S),
        IsProbabilityMeasure P₀ ∧ IsThinning ζ ξ₀ (fun _ ↦ p) P₀ ∧ IdentDistrib ξ ζ P P₀) :
    ∃ p : ℕ → I, Tendsto p atTop (𝓝 0) ∧
      ∀ n, ∃ (Ω₀ : Type v) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ ξ₀ : Ω₀ → Measure S),
        IsProbabilityMeasure P₀ ∧ IsThinning ζ ξ₀ (fun _ ↦ p n) P₀ ∧ IdentDistrib ξ ζ P P₀ := by
  let p : ℕ → I := fun n ↦ ⟨(1 / 2 : ℝ) ^ (n + 1), by
    constructor
    · positivity
    · exact (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n)).le⟩
  have hp0 : ∀ n, (0 : I) < p n := fun n ↦ by
    change (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1)
    positivity
  have hp1 : ∀ n, p n < 1 := fun n ↦ by
    change (1 / 2 : ℝ) ^ (n + 1) < 1
    exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n)
  have hpt : Tendsto p atTop (𝓝 0) := by
    rw [tendsto_subtype_rng]
    have hpow0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
      have hmul := hpow0.mul_const (1 / 2 : ℝ)
      simpa [pow_succ] using hmul
    change Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 (0 : ℝ))
    exact hpow
  refine ⟨p, hpt, ?_⟩
  intro n
  exact h3 (p n) (hp0 n) (hp1 n)

/-- From a Cox-process representation of `ξ` on another probability space, build a
measure-preserving surjective extension on which `ξ` itself is a Cox process. -/
private theorem two_to_one {Ω : Type u} {S : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure S} (hξ : Measurable ξ)
    (h2 : ∃ (Ω₀ : Type v) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ η : Ω₀ → Measure S),
      IsProbabilityMeasure P₀ ∧ IsCoxProcess ζ η P₀ ∧ IdentDistrib ξ ζ P P₀) :
    ∃ (Ω' : Type (max u v)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (η : Ω' → Measure S),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        IsCoxProcess (fun ω ↦ ξ (π ω)) η P' := by
  obtain ⟨Ω₀, m₀, P₀, ζ, η, hP₀, hCox, hid⟩ := h2
  obtain ⟨Ω', m', P', π, Z, hP', hπ, hsurj, hCoxξ, _⟩ :=
    Kallenberg.Internal.ParticleSystems.TransferDirector.extend (hx := hξ) hCox hid
  exact ⟨Ω', m', P', π, Z, hP', hπ, hsurj, hCoxξ⟩

/-- From a sequence of vanishing thinnings whose laws equal the law of `ξ`, construct a
Cox-process representation of `ξ` on a probability space in the universe of `S`. -/
private theorem four_to_two {Ω : Type u} {S : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S] [b : Bornology S]
    [LocalizedSpace S] {ξ : Ω → Measure S}
    (h4 : ∃ p : ℕ → I, Tendsto p atTop (𝓝 0) ∧
      ∀ n, ∃ (Ω₀ : Type v) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ ξ₀ : Ω₀ → Measure S),
        IsProbabilityMeasure P₀ ∧ IsThinning ζ ξ₀ (fun _ ↦ p n) P₀ ∧ IdentDistrib ξ ζ P P₀) :
    ∃ (Ω₀ : Type v) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ η : Ω₀ → Measure S),
      IsProbabilityMeasure P₀ ∧ IsCoxProcess ζ η P₀ ∧ IdentDistrib ξ ζ P P₀ := by
  classical
  obtain ⟨d, hbd, hcomp, hsecond, hborel⟩ :=
    Kallenberg.Internal.ParticleSystems.CompatibleMetric.realize S
  subst hbd
  let : MetricSpace S := d
  have : CompleteSpace S := hcomp
  have : SecondCountableTopology S := hsecond
  have : BorelSpace S := hborel
  obtain ⟨p, hp, hforall⟩ := h4
  choose W mW Q Z Y h using hforall
  have hprob : ∀ n, IsProbabilityMeasure (Q n) := fun n ↦ (h n).1
  have hthin : ∀ n, IsThinning (Z n) (Y n) (fun _ ↦ p n) (Q n) := fun n ↦ (h n).2.1
  have hid : ∀ n, IdentDistrib ξ (Z n) P (Q n) := fun n ↦ (h n).2.2
  have hpt : ∀ n, IsPointProcess (Z n) (Q n) := fun n ↦
    (Kallenberg.isPointProcess_and_ae_le_of_isThinning (hthin n)).1
  have hZ0_rm : IsRandomMeasure (Z 0) (Q 0) := (hpt 0).toIsRandomMeasure
  have hconv : TendstoInLawVague Z atTop (Z 0) Q (Q 0) := by
    have : BorelSpace (BoundedlyFiniteMeasure S) := Kallenberg.borelSpace_boundedlyFiniteMeasure
    intro F
    have hFmeas : Measurable (F : BoundedlyFiniteMeasure S → ℝ) := F.continuous.measurable
    have hbfmeas : Measurable (Measure.boundedlyFiniteVersion : Measure S → BoundedlyFiniteMeasure S) :=
      Kallenberg.measurable_boundedlyFiniteVersion_and_coe_eq.1
    have hu : Measurable (fun μ : Measure S ↦ F μ.boundedlyFiniteVersion) :=
      hFmeas.comp hbfmeas
    have hconst : ∀ n, ∫ ω, F ((Z n ω).boundedlyFiniteVersion) ∂Q n =
        ∫ ω, F ((Z 0 ω).boundedlyFiniteVersion) ∂Q 0 := by
      intro n
      have h1 : IdentDistrib (fun ω ↦ F ((Z n ω).boundedlyFiniteVersion))
          (fun ω ↦ F ((ξ ω).boundedlyFiniteVersion)) (Q n) P :=
        (hid n).symm.comp hu
      have h0 : IdentDistrib (fun ω ↦ F ((Z 0 ω).boundedlyFiniteVersion))
          (fun ω ↦ F ((ξ ω).boundedlyFiniteVersion)) (Q 0) P :=
        (hid 0).symm.comp hu
      exact (h1.trans h0.symm).integral_eq
    simp_rw [hconst]
    exact tendsto_const_nhds
  have hex :=
    Kallenberg.Internal.ParticleSystems.ThinningLimits.exists_isCoxProcess_of_tendstoInLawVague_of_isThinning
      (p := p) hp (ξ := Z) (η := Y) hthin hZ0_rm
  obtain ⟨Ω₀, m₀, P₀, ζ₀, θ₀, hP₀, hCox, hζ_, _, _⟩ := hex.1 hconv
  exact ⟨Ω₀, m₀, P₀, ζ₀, θ₀, hP₀, hCox, (hζ_.trans (hid 0).symm).symm⟩

end ThinningCriterion

section CoxCriterion

variable {Ω : Type u} {S : Type v} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
  [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]

/-- [kallenberg2021], Corollary 30.8 (Mecke). For a measurable random measure `ξ` on `S`, the
following conditions are equivalent. First, the pullback of `ξ` along a surjective
measure-preserving map from an extension of the probability space is a Cox process directed by some
random measure. Second, `ξ` has the law of a Cox process. Third, for every `p` in `(0, 1)`, `ξ` has
the law of a `p`-thinning of some point process. Fourth, `ξ` has the law of a `p_n`-thinning of some
point process for every term of a sequence `p_n → 0` in `[0, 1]`. Each condition implies that `ξ` is
a point process. The extension in the first condition can be necessary, see
`exists_forall_isThinning_and_not_isCoxProcess`. -/
theorem isCoxProcess_tfae_isThinning {ξ : Ω → Measure S} (hξ : Measurable ξ) :
    List.TFAE [
      ∃ (Ω' : Type (max u v)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (η : Ω' → Measure S),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsCoxProcess (fun ω ↦ ξ (π ω)) η P',
      ∃ (Ω₀ : Type v) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ η : Ω₀ → Measure S),
        IsProbabilityMeasure P₀ ∧ IsCoxProcess ζ η P₀ ∧ IdentDistrib ξ ζ P P₀,
      ∀ p : I, 0 < p → p < 1 →
        ∃ (Ω₀ : Type v) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ ξ₀ : Ω₀ → Measure S),
          IsProbabilityMeasure P₀ ∧ IsThinning ζ ξ₀ (fun _ ↦ p) P₀ ∧ IdentDistrib ξ ζ P P₀,
      ∃ p : ℕ → I, Tendsto p atTop (𝓝 0) ∧
        ∀ n, ∃ (Ω₀ : Type v) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ ξ₀ : Ω₀ → Measure S),
          IsProbabilityMeasure P₀ ∧ IsThinning ζ ξ₀ (fun _ ↦ p n) P₀ ∧ IdentDistrib ξ ζ P P₀] := by
  tfae_have 1 → 3 := fun h1 p hp0 _ ↦ ThinningCriterion.one_to_three hξ h1 hp0
  tfae_have 3 → 4 := ThinningCriterion.three_to_four
  tfae_have 4 → 2 := ThinningCriterion.four_to_two
  tfae_have 2 → 1 := ThinningCriterion.two_to_one hξ
  tfae_finish

end CoxCriterion

end Kallenberg.Internal.ParticleSystems
