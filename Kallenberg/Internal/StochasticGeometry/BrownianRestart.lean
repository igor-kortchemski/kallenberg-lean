/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.TraceClocks
public import Kallenberg.StochasticGeometry.MaximalDiffusions
public import Kallenberg.StochasticGeometry.BrownianGenerators
public import Kallenberg.Internal.StochasticGeometry.InverseProblem
public import Kallenberg.Internal.StochasticGeometry.RestartExtension
public import Kallenberg.Internal.StochasticGeometry.BrownianExistence
public import Kallenberg.Internal.StochasticGeometry.CompactRecovery
import Kallenberg.Internal.BrownianCalculus.InverseClock

/-! # Auxiliary results: Continuation from a finite endpoint

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.BrownianTimeChange`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

universe u

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-- A real number whose `NNReal` coercion is bounded by `r` whenever every `NNReal` strictly below
it is below `r`. -/
private lemma toNNReal_le_of_lt_iff {a : ℝ} {r : WithTop ℝ≥0}
    (himp : ∀ b : ℝ≥0, (b : ℝ) < a → (b : WithTop ℝ≥0) < r) :
    ((a.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ r := by
  by_contra h
  rw [not_le] at h
  obtain ⟨b, rfl⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h)
  have hba : (b : ℝ) < (a.toNNReal : ℝ) := by
    exact_mod_cast WithTop.coe_lt_coe.1 h
  have hpos : 0 < a := by
    by_contra ha
    have haz : a.toNNReal = 0 := Real.toNNReal_eq_zero.2 (le_of_not_gt ha)
    have hb0 : (b : ℝ) < 0 := by
      rw [haz] at hba
      exact hba
    exact not_lt_of_ge b.2 hb0
  have ha' : (a.toNNReal : ℝ) = a := Real.coe_toNNReal a (le_of_lt hpos)
  have hba' : (b : ℝ) < a := by rw [← ha']; exact hba
  let cR : ℝ := ((b : ℝ) + a) / 2
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := b.2
  have hcR0 : 0 ≤ cR := by dsimp [cR]; linarith [hb0, hba']
  have hbc : (b : ℝ) < cR := by dsimp [cR]; linarith
  have hca : cR < a := by dsimp [cR]; linarith
  let c : ℝ≥0 := cR.toNNReal
  have hc : (c : ℝ) = cR := Real.coe_toNNReal cR hcR0
  have hlt := himp c (by rw [hc]; exact hca)
  have : (c : ℝ) < (b : ℝ) := by exact_mod_cast WithTop.coe_lt_coe.1 hlt
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

/-- For the second formula of [kallenberg2021], Theorem 35.22 (iii), let `M` be an isotropic
martingale with rate process `T`. On a standard extension for the inverse-clock filtration there is
a Brownian motion `B` with explosion time `ζ`. Almost surely, for every `t`, the clock value is
below `ζ` and `M_t = B_{T_t}` on the extension. -/
theorem IsIsotropicMartingale_exists_isManifoldBrownianMotionBefore_timeChange {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {ρ : SmoothRiemannianMetric I S} {D : HessianConnection I S} {M : ℝ≥0 → Ω → S}
    (hM : IsIsotropicMartingale ρ D 𝓕 P M) {T : ℝ≥0 → Ω → ℝ} (hT : IsRateProcess ρ 𝓕 P M T) :
    ∃ (hτ : ∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate T s)) (Ω' : Type u) (m' : MeasurableSpace Ω') (P' : Measure Ω') (𝓖' : Filtration ℝ≥0 m') (π : Ω' → Ω)
      (ζ : Ω' → WithTop ℝ≥0) (B : ℝ≥0 → Ω' → S), IsProbabilityMeasure P' ∧ IsStandardExtensionBy (inverseRateFiltration 𝓕 T hτ) P 𝓖' P' π ∧
        IsManifoldBrownianMotionBefore ρ D 𝓖' P' ζ B ∧ IsManifoldExplosionTime P' ζ B ∧
          ∀ᵐ ω ∂P', ∀ t : ℝ≥0, ((T t (π ω)).toNNReal : WithTop ℝ≥0) < ζ ω ∧ M t (π ω) = B (T t (π ω)).toNNReal ω := by
  let : MeasurableSpace S := borel S
  have : BorelSpace S := ⟨rfl⟩
  let : MeasurableSpace (OnePoint S) := borel (OnePoint S)
  have : BorelSpace (OnePoint S) := ⟨rfl⟩
  obtain ⟨hclock, -⟩ := ClockEndpoint.clock h𝓕 hM hT
  obtain ⟨hτ, r, Y, hadapted, hr, hY⟩ := ClockEndpoint.endpoint h𝓕 hM hT
  let 𝓖 : Filtration ℝ≥0 m := inverseRateFiltration 𝓕 T hτ
  have : 𝓖.IsRightContinuous := Internal.BrownianCalculus.isRightContinuous_inverseRateFiltration hτ
  obtain ⟨k, hkm, hk⟩ := SmoothDiffusion.canonical D (0 : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (TraceTensor.tr ρ) (TraceTensor.smooth ρ) (TraceTensor.positive ρ)
  have : IsMarkovKernel k := hkm
  have hm : ∀ f : C^∞⟮I, S; ℝ⟯, HasCompactSupport f →
      Martingale (stoppedProcess (fun t ω ↦ CompactOperator.inc f (DenseJets.op D (0 : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (TraceTensor.tr ρ) f) t (Y ω)) r) 𝓖 P := by
    intro f hf
    exact InverseProblem.stopped h𝓕 hM hT hτ r Y hY f hf
  obtain ⟨Ω', m', P', 𝓖', π, Z, hP', hExt, hZ, hZeq⟩ :=
    RestartExtension.restart (𝓕 := 𝓖) D (0 : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
      (TraceTensor.tr ρ) (TraceTensor.smooth ρ) k hk r hr Y hadapted (hY.mono fun _ h ↦ h.1) hm
  have : IsProbabilityMeasure P' := hP'
  have hgood : ∀ᵐ ω ∂P, IsFellerPath (Y ω) ∧ (∀ t : ℝ≥0, Y ω (T t ω).toNNReal = ↑(M t ω)) ∧
      (∀ t : ℝ≥0, ((t : WithTop ℝ≥0) < r ω ↔ ∃ s, (t : ℝ) < T s ω)) ∧ T 0 ω = 0 := by
    filter_upwards [hY, hclock.zero] with ω h1 h2
    exact ⟨h1.1, h1.2.1, fun t => (h1.2.2 t).1, h2⟩
  have hgood' : ∀ᵐ ω ∂P', IsFellerPath (Y (π ω)) ∧ (∀ t : ℝ≥0, Y (π ω) (T t (π ω)).toNNReal = ↑(M t (π ω))) ∧
      (∀ t : ℝ≥0, ((t : WithTop ℝ≥0) < r (π ω) ↔ ∃ s, (t : ℝ) < T s (π ω))) ∧ T 0 (π ω) = 0 :=
    hExt.measurePreserving.quasiMeasurePreserving.ae hgood
  have h0' : ∀ᵐ ω ∂P', Z ω 0 ≠ OnePoint.infty := by
    filter_upwards [hgood', hZeq] with ω hg hz
    have hle : ((T 0 (π ω)).toNNReal : WithTop ℝ≥0) ≤ r (π ω) :=
      toNNReal_le_of_lt_iff fun b hb => (hg.2.2.1 b).2 ⟨0, hb⟩
    have h1 := hz (T 0 (π ω)).toNNReal hle
    have h2 := hg.2.1 0
    have h3 : (T 0 (π ω)).toNNReal = 0 := by rw [hg.2.2.2, Real.toNNReal_zero]
    rw [h3] at h1 h2
    have hZ0 : Z ω 0 = (M 0 (π ω) : OnePoint S) := h1.trans h2
    rw [hZ0]
    exact (OnePoint.infty_ne_coe _).symm
  have : 𝓖'.IsRightContinuous := hExt.isRightContinuous
  obtain ⟨ζ, X, hX, hZX⟩ := CompactRecovery.recover hExt.isCompleteFor D
    (0 : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (TraceTensor.tr ρ)
    (TraceTensor.smooth ρ) (TraceTensor.positive ρ) Z hZ h0'
  have hB : IsManifoldBrownianMotionBefore ρ D 𝓖' P' ζ X :=
    BrownianExistence.before hExt.isCompleteFor ρ D hX
  refine ⟨hτ, Ω', m', P', 𝓖', π, ζ, X, hP', hExt, hB, hX.isManifoldExplosionTime, ?_⟩
  filter_upwards [hgood', hZeq, hZX] with ω hg hz hzx
  have hchar : ∀ t : ℝ≥0, ((t : WithTop ℝ≥0) < r (π ω) ↔ ∃ s : ℝ≥0, (t : ℝ) < T s (π ω)) :=
    fun t => hg.2.2.1 t
  have hle_r : ∀ t : ℝ≥0, ((T t (π ω)).toNNReal : WithTop ℝ≥0) ≤ r (π ω) := fun t =>
    toNNReal_le_of_lt_iff fun b hb => (hchar b).2 ⟨t, hb⟩
  have hZM : ∀ t : ℝ≥0, Z ω (T t (π ω)).toNNReal = (M t (π ω) : OnePoint S) := fun t => by
    rw [hz (T t (π ω)).toNNReal (hle_r t)]
    exact hg.2.1 t
  intro t
  have hkilled : killedProcess ζ X (T t (π ω)).toNNReal ω = (M t (π ω) : OnePoint S) := by
    rw [← hZM t]
    exact (hzx (T t (π ω)).toNNReal).symm
  have hlt : ((T t (π ω)).toNNReal : WithTop ℝ≥0) < ζ ω := by
    by_contra h
    have hk := hkilled
    rw [killedProcess, ite_eq_right h] at hk
    exact OnePoint.infty_ne_coe _ hk
  refine ⟨hlt, ?_⟩
  have hk := hkilled
  rw [killedProcess, ite_eq_left hlt] at hk
  exact (OnePoint.coe_injective hk).symm

end Kallenberg.Internal.StochasticGeometry
