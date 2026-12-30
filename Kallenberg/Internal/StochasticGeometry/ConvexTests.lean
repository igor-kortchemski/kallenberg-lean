/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ProcessChecks
public import Kallenberg.Internal.StochasticGeometry.BrownianProbe
public import Kallenberg.Internal.StochasticGeometry.AffineTests
public import Kallenberg.Internal.StochasticGeometry.GeodesicFlow
public import Kallenberg.Internal.StochasticGeometry.SubmartDrift
public import Kallenberg.Internal.StochasticGeometry.BracketMonotone
public import Kallenberg.Internal.StochasticGeometry.FlatConvexity
public import Kallenberg.Internal.StochasticGeometry.IntervalChecks
public import Kallenberg.Internal.StochasticGeometry.FiniteBracket
import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
import Mathlib.Tactic.TFAE

/-! # Auxiliary results: Detecting convex functions

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.GeodesicsAndConvexity`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

universe w

namespace Kallenberg.Internal.StochasticGeometry

open Kallenberg.Internal.StochasticCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S]

/-- The zero bilinear form has the zero covariation process, obtained from the empty finite sum
representation. -/
private lemma zeroCovariation
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) :
    IsManifoldCovariation I 𝓕 P X (⇑(0 : SmoothBilinearForm I S)) (0 : ℝ≥0 → Ω → ℝ) := by
  have h := FiniteBracket.isManifoldCovariation_sum (κ := Fin 0) h𝓕 hX
    (b := ⇑(0 : SmoothBilinearForm I S)) (a := fun i => Fin.elim0 i)
    (f := fun i => Fin.elim0 i) (g := fun i => Fin.elim0 i)
    (C := fun i => Fin.elim0 i)
    (by intro x u v; simp)
    (by intro i; exact Fin.elim0 i)
  convert h using 1
  funext t ω
  simp

/-- [kallenberg2021], Theorem 35.13: for a smooth function `f` on `S`, these conditions are
equivalent: `f` is convex for the connection `D`; `f ∘ γ` is convex on every open interval where `γ`
is a geodesic; `f ∘ γ` is convex on every interval where `γ` is a geodesic, including endpoints; and
on every filtered probability space satisfying the usual conditions, `f ∘ M` is a local
submartingale for every martingale `M` for the connection `D`. -/
theorem HessianConnection_isConvex_tfae (D : HessianConnection I S) (f : C^∞⟮I, S; ℝ⟯) :
    List.TFAE [
      D.IsConvex f,
      ∀ (γ : ℝ → S) (J : Set ℝ), IsGeodesicOn D γ J → ConvexOn ℝ J fun t ↦ f (γ t),
      ∀ (γ : ℝ → S) (J : Set ℝ), IsGeodesicOnInterval D γ J → ConvexOn ℝ J fun t ↦ f (γ t),
      ∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous],
        𝓕.IsCompleteFor P → ∀ M : ℝ≥0 → Ω → S, IsConnectionMartingale D 𝓕 P M → IsLocalSubmartingale 𝓕 P fun t ω ↦ f (M t ω)] := by
  tfae_have 1 → 2 := by
    intro hD γ J hgeo
    have hopen : IsOpen J := hgeo.1
    have hJ : J.OrdConnected := hgeo.2.1
    obtain ⟨hγ, hsec⟩ := (GeodesicFlow.openAffine D hopen hJ).1 hgeo
    have hdiff : ContDiffOn ℝ ∞ (fun t => f (γ t)) J :=
      (f.contMDiff.comp_contMDiffOn hγ).contDiffOn
    rw [FlatConvexity.convexOn_iff_deriv2_nonneg hopen hJ.convex hdiff]
    intro t ht
    rw [hsec t ht f]
    exact hD (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
  tfae_have 2 → 1 := by
    intro h2 x u
    obtain ⟨ε, hε, γ, hgeo, -, -, -, -, hderiv2⟩ := GeodesicFlow.exists_velocity D x u
    have h0 : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε⟩
    have hconv : ConvexOn ℝ (Set.Ioo (-ε) ε) (fun t => f (γ t)) := h2 γ (Set.Ioo (-ε) ε) hgeo
    have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Set.Ioo (-ε) ε) :=
      (GeodesicFlow.openAffine D isOpen_Ioo Set.ordConnected_Ioo).1 hgeo |>.1
    have hdiff : ContDiffOn ℝ ∞ (fun t => f (γ t)) (Set.Ioo (-ε) ε) :=
      (f.contMDiff.comp_contMDiffOn hγ).contDiffOn
    have hnn : 0 ≤ deriv (deriv (fun s => f (γ s))) 0 :=
      (FlatConvexity.convexOn_iff_deriv2_nonneg isOpen_Ioo Set.ordConnected_Ioo.convex hdiff).1 hconv 0 h0
    rwa [hderiv2 f] at hnn
  tfae_have 2 → 3 := by
    intro h2 γ J hJ
    obtain ⟨hJord, K, η, hJK, hgeoK, hEq⟩ := hJ
    exact ((h2 η K hgeoK).subset hJK hJord.convex).congr (fun t ht => congrArg f (hEq ht).symm)
  tfae_have 3 → 2 := by
    intro h3 γ J hgeo
    exact h3 γ J ((isGeodesicOnInterval_iff_isGeodesicOn D γ hgeo.1).2 hgeo)
  tfae_have 1 → 4 := by
    intro hD Ω m P hP 𝓕 hrc h𝓕 M hM
    obtain ⟨V, hV, hMc⟩ := hM.exists_covariation f
    have hd := AffineTests.isContinuousSemimartingaleDecomposition hV f hMc
    have hmono : ∀ᵐ ω ∂P, Monotone fun t => V t ω / 2 := by
      filter_upwards [IsManifoldCovariation_ae_monotone h𝓕 hV hD] with ω hω
      exact hω.div_const (by norm_num : (0 : ℝ) ≤ 2)
    exact (SubmartDrift.iff_mono h𝓕 hd).2 hmono
  tfae_have 4 → 1 := by
    intro h4 x u
    obtain ⟨Ω, m, P, 𝓕, X, hP, hrc, h𝓕, hX, hprobe⟩ := BrownianProbe.probe D x u
    have hP' : IsProbabilityMeasure P := hP
    have hrc' : 𝓕.IsRightContinuous := hrc
    have hsub : IsLocalSubmartingale 𝓕 P fun t ω => f (X t ω) :=
      @h4 Ω m P hP' 𝓕 hrc' h𝓕 X hX
    obtain ⟨V, hV, hMc⟩ := hX.exists_covariation f
    have hd := AffineTests.isContinuousSemimartingaleDecomposition hV f hMc
    have hmonoV : ∀ᵐ ω ∂P, Monotone fun t => V t ω / 2 :=
      (SubmartDrift.iff_mono h𝓕 hd).1 hsub
    have hVnonneg : ∀ᵐ ω ∂P, ∀ t, 0 ≤ V t ω := by
      filter_upwards [hmonoV, hV.zero] with ω hω h0 t
      have h := hω (zero_le (a := t))
      change V 0 ω / 2 ≤ V t ω / 2 at h
      rw [h0] at h
      linarith
    have h0V : IsManifoldCovariation I 𝓕 P X (⇑(0 : SmoothBilinearForm I S)) (0 : ℝ≥0 → Ω → ℝ) :=
      zeroCovariation h𝓕 hX.isManifoldSemimartingale
    have hV' : IsManifoldCovariation I 𝓕 P X (⇑(D.hessian f)) V := hV
    have hle : ∀ᵐ ω ∂P, ∀ t, (0 : ℝ≥0 → Ω → ℝ) t ω ≤ V t ω := by
      filter_upwards [hVnonneg] with ω hω
      intro t
      exact hω t
    have hfin := hprobe (0 : SmoothBilinearForm I S) (D.hessian f) (0 : ℝ≥0 → Ω → ℝ) V h0V hV' hle
    simpa using hfin
  tfae_finish

end Kallenberg.Internal.StochasticGeometry
