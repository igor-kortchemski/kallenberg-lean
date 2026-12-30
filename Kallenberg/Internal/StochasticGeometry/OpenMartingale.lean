/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.BasicCovariationChecks
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.StieltjesMeasureChecks
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Kallenberg.StochasticGeometry.CoordinateMartingales
public import Kallenberg.Internal.StochasticGeometry.AdaptedTests
public import Kallenberg.Internal.StochasticGeometry.BracketAlgebra
public import Kallenberg.Internal.StochasticGeometry.BracketPullback
public import Kallenberg.Internal.StochasticGeometry.BracketVersions
-- opened for the private lemma `pathIntegral_of_eq_one`
import all Kallenberg.Internal.StochasticGeometry.BracketVersions
public import Kallenberg.Internal.StochasticGeometry.CompactStops
public import Kallenberg.Internal.StochasticGeometry.FormBundles
public import Kallenberg.Internal.StochasticGeometry.GermHessian
public import Kallenberg.Internal.StochasticGeometry.OpenTests
public import Kallenberg.Internal.StochasticGeometry.SmoothCutoff

/-! # Auxiliary results: Restriction of the martingale property

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ProcessChecks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- If the smooth functions `f` and `g` agree near a compact set `K`, then the covariation processes
`∇f[X]` and `∇g[X]` agree, outside one null set, at every time up to which `X` stays in `K`. -/
theorem OpenMartingale.covariation_eq_of_mem (h𝓕 : 𝓕.IsCompleteFor P) (D : HessianConnection I S) {X : ℝ≥0 → Ω → S}
    {f g : C^∞⟮I, S; ℝ⟯} {K : Set S} (hK : IsCompact K) (hfg : ∀ᶠ y in 𝓝ˢ K, f y = g y) {V W : ℝ≥0 → Ω → ℝ}
    (hV : IsManifoldCovariation I 𝓕 P X (fun x ↦ D.hessian f x) V) (hW : IsManifoldCovariation I 𝓕 P X (fun x ↦ D.hessian g x) W) :
    ∀ᵐ ω ∂P, ∀ t, (∀ s ≤ t, X s ω ∈ K) → V t ω = W t ω := by
  have hX := hV.isManifoldSemimartingale
  obtain ⟨O, hO, hKO, hOfg⟩ := mem_nhdsSet_iff_exists.1 hfg
  obtain ⟨k, -, hkO, -, hk1⟩ := SmoothCutoff.cutoff I hK hO hKO
  have hforms : (fun x ↦ k x • D.hessian f x) = fun x ↦ k x • D.hessian g x := by
    funext x
    by_cases hx : x ∈ O
    · rw [HessianConnection_hessian_congr D (Filter.mem_of_superset (hO.mem_nhds hx) hOfg)]
    · have h0 : k x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hkO h)
      rw [h0, zero_smul, zero_smul]
  obtain ⟨Z, hZ⟩ := (exists_isManifoldCovariation_and_unique h𝓕 hX (FormBundles.mulTwo k (D.hessian f))).1
  have hZf : IsManifoldCovariation I 𝓕 P X (fun x ↦ k x • D.hessian f x) Z := hZ
  have hZg : IsManifoldCovariation I 𝓕 P X (fun x ↦ k x • D.hessian g x) Z := hforms ▸ hZf
  have h1 := ((isManifoldCovariation_smul_iff h𝓕 hV k Z).1 hZf).2
  have h2 := ((isManifoldCovariation_smul_iff h𝓕 hW k Z).1 hZg).2
  filter_upwards [h1, h2, hV.continuous, hV.zero, hV.hasLocallyFiniteVariation, hW.continuous, hW.zero, hW.hasLocallyFiniteVariation]
    with ω e1 e2 cV zV vV cW zW vW t ht
  have hk : ∀ s ≤ t, k (X s ω) = 1 := fun s hs ↦ hk1.self_of_nhdsSet _ (ht s hs)
  exact (pathIntegral_of_eq_one vV cV zV hk).symm.trans
    ((e1 t).symm.trans ((e2 t).trans (pathIntegral_of_eq_one vW cW zW hk)))

/-- Check of `IsConnectionMartingale` on an open subset `U` of `S`, with the restriction of the
connection: a process in `U`, for all times, is a martingale in `U` iff it is one in `S`. -/
theorem isConnectionMartingale_opens_iff (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {U : TopologicalSpace.Opens S}
    {DU : HessianConnection I U} (hDU : IsAffineMap DU D ⟨((↑) : U → S), contMDiff_subtype_val⟩) {X : ℝ≥0 → Ω → U} :
    IsConnectionMartingale DU 𝓕 P X ↔ IsConnectionMartingale D 𝓕 P fun t ω ↦ (X t ω : S) := by
  classical
  let φ : C^∞⟮I, U; I, S⟯ := ⟨((↑) : U → S), contMDiff_subtype_val⟩
  have hpull : ∀ f : C^∞⟮I, S; ℝ⟯, (fun x : U ↦ DU.hessian (f.comp φ) x) = pullbackBilinearForm I I φ (fun y ↦ D.hessian f y) :=
    fun f ↦ funext fun x ↦ hDU f x
  constructor
  · intro hX
    refine ⟨(isManifoldSemimartingale_opens_iff h𝓕).1 hX.isManifoldSemimartingale, fun f ↦ ?_⟩
    obtain ⟨V, hV, hM⟩ := hX.exists_covariation (f.comp φ)
    rw [hpull f] at hV
    exact ⟨V, BracketPullback.isManifoldCovariation_comp_of_pullback hV, hM⟩
  · intro hX
    have hXU : IsManifoldSemimartingale I 𝓕 P X := (isManifoldSemimartingale_opens_iff h𝓕).2 hX.isManifoldSemimartingale
    refine ⟨hXU, fun g ↦ ?_⟩
    obtain ⟨V, hV⟩ := (exists_isManifoldCovariation_and_unique h𝓕 hXU (DU.hessian g)).1
    refine ⟨V, hV, ?_⟩
    have hlc : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional I
    let mU : MeasurableSpace U := borel U
    have hbU : BorelSpace U := ⟨rfl⟩
    obtain ⟨K, τ, -, hK, hτ, hKτ⟩ := CompactStops.exhaust (IsManifoldSemimartingale_adapted hXU) hXU.continuous isOpen_univ
      (ae_of_all P fun ω t ↦ Set.mem_univ (X t ω))
    have hc : ∀ᵐ ω ∂P, Continuous fun t ↦ g (X t ω) - V t ω / 2 := by
      filter_upwards [hXU.continuous, hV.continuous] with ω h1 h2
      exact (g.contMDiff.continuous.comp h1).sub (h2.div_const 2)
    refine ⟨(isLocalMartingale_iff_forall_stoppedProcess h𝓕 (hc.mono fun ω h ↦ h.isRightContinuous) hτ).2 fun n ↦ ?_, hc⟩
    -- a smooth function on `S` that agrees with `g` near the image of `K n`
    let G : S → ℝ := fun y ↦ if hy : y ∈ U then g ⟨y, hy⟩ else 0
    have hGval : ∀ x : U, G x = g x := fun x ↦ by simp [G, x.2]
    have hG : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ G U := by
      intro y hy
      have h1 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x : U ↦ G x) ⟨y, hy⟩ := by
        rw [funext hGval]
        exact g.contMDiff.contMDiffAt
      exact (contMDiffAt_subtype_iff.1 h1).contMDiffWithinAt
    obtain ⟨f, hf⟩ := SmoothCutoff.extend I ((hK n).1.image continuous_subtype_val) U.isOpen
      (by rintro _ ⟨y, -, rfl⟩; exact y.2) hG
    have hgf : ∀ᶠ y in 𝓝ˢ (K n), g y = (f.comp φ) y := by
      have h1 : Tendsto ((↑) : U → S) (𝓝ˢ (K n)) (𝓝ˢ ((↑) '' K n)) :=
        continuous_subtype_val.tendsto_nhdsSet (Set.mapsTo_image _ _)
      filter_upwards [h1.eventually hf] with y hy
      exact ((hGval y).symm.trans hy.symm)
    obtain ⟨W, hW, hM⟩ := hX.exists_covariation f
    have hWU : IsManifoldCovariation I 𝓕 P X (fun x ↦ DU.hessian (f.comp φ) x) W := by
      rw [hpull f]
      exact ((isManifoldCovariation_pullback_iff h𝓕 hXU φ).2 (D.hessian f) W).2 hW
    have hVW := OpenMartingale.covariation_eq_of_mem h𝓕 DU (hK n).1 hgf hV hWU
    have hξ : Measurable[𝓕 0] fun ω ↦ g (X 0 ω) - f (X 0 ω : S) :=
      (IsContinuousSemimartingale.adapted (hXU.isContinuousSemimartingale g) 0).sub
        (IsContinuousSemimartingale.adapted (hX.isManifoldSemimartingale.isContinuousSemimartingale f) 0)
    refine (IsContinuousLocalMartingale.congr h𝓕 (IsContinuousLocalMartingale.add h𝓕
      (isContinuousLocalMartingale_stoppedProcess h𝓕 hM (hτ.isStoppingTime n)) (isCovariation_const hξ).1) ?_).toIsLocalMartingale
    filter_upwards [hKτ, hVW, hV.zero, hW.zero] with ω hω hVWω hV0 hW0 t
    simp only [stoppedProcess]
    by_cases h0 : τ n ω = 0
    · have h1 : (min (t : WithTop ℝ≥0) (τ n ω)).untopA = 0 :=
        WithTop.coe_injective (by rw [coe_untopA_min, h0]; exact min_eq_right bot_le)
      rw [h1, hV0, hW0]
      ring
    · have hmem : ∀ s ≤ (min (t : WithTop ℝ≥0) (τ n ω)).untopA, X s ω ∈ K n := by
        intro s hs
        have hs' : (s : WithTop ℝ≥0) ≤ τ n ω :=
          (WithTop.coe_le_coe.2 hs).trans ((coe_untopA_min t (τ n ω)).le.trans (min_le_right _ _))
        have h1 := hω n h0 s
        rwa [stoppedProcess_eq_of_le hs'] at h1
      have hval : ∀ s ≤ (min (t : WithTop ℝ≥0) (τ n ω)).untopA, g (X s ω) = f (X s ω : S) :=
        fun s hs ↦ hgf.self_of_nhdsSet _ (hmem s hs)
      rw [hVWω _ hmem, hval _ le_rfl, hval 0 zero_le]
      ring

end Kallenberg.Internal.StochasticGeometry
