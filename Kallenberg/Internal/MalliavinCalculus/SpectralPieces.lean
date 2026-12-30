/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.GaussianEvolution
public import Kallenberg.Internal.MalliavinCalculus.AmbientProjection

/-! # Auxiliary results: Subspace projections, expectation and spectral sum

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GaussianDynamics`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

section SpectralPieces

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ}

/-- The projection `isonormalChaosProjection hζ n` on `L²(ζ)`, transported to `L²(P)`, agrees with
the ambient projection `chaosProjection hζ n`. -/
theorem SpectralPieces.coe (hζ : IsIsonormal ζ P) (n : ℕ) (ξ : IsonormalL2 ζ P) :
    (isonormalChaosProjection hζ n ξ : Lp ℝ 2 P) =
      chaosProjection hζ n (ξ : Lp ℝ 2 P) := by
  have : CompleteSpace (IsonormalL2 ζ P) := completeSpace_isonormalL2 ζ P
  have hproj : (isonormalHomogeneousChaos hζ n).toSubmodule.HasOrthogonalProjection :=
    hζ.hasOrthogonalProjection_homogeneousChaos n
  let C : Submodule ℝ (IsonormalL2 ζ P) := (isonormalHomogeneousChaos hζ n).toSubmodule
  let D : Submodule ℝ (Lp ℝ 2 P) := (homogeneousChaos hζ n).toSubmodule
  have hmemD : D.starProjection (ξ : Lp ℝ 2 P) ∈ homogeneousChaos hζ n :=
    D.starProjection_apply_mem (ξ : Lp ℝ 2 P)
  obtain ⟨f, hf⟩ := (AmbientProjection.range_iff hζ n (D.starProjection (ξ : Lp ℝ 2 P))).mp hmemD
  have hmemLp : D.starProjection (ξ : Lp ℝ 2 P) ∈
      lpMeas ℝ ℝ (processMeasurableSpace ζ) 2 P := by
    rw [hf]
    exact hζ.multipleWienerItoIntegral_mem_lpMeas n f
  let v : IsonormalL2 ζ P := ⟨D.starProjection (ξ : Lp ℝ 2 P), hmemLp⟩
  have hvC : v ∈ isonormalHomogeneousChaos hζ n := by
    change (v : Lp ℝ 2 P) ∈ homogeneousChaos hζ n
    exact hmemD
  have hv_eq : C.starProjection ξ = v := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hvC ?_
    intro w hw
    have hwD : (w : Lp ℝ 2 P) ∈ homogeneousChaos hζ n := hw
    rw [Submodule.coe_inner]
    change inner ℝ ((ξ : Lp ℝ 2 P) - D.starProjection (ξ : Lp ℝ 2 P))
      (w : Lp ℝ 2 P) = 0
    exact Submodule.starProjection_inner_eq_zero (K := D) (ξ : Lp ℝ 2 P) (w : Lp ℝ 2 P) hwD
  change (C.starProjection ξ : Lp ℝ 2 P) = D.starProjection (ξ : Lp ℝ 2 P)
  rw [hv_eq]

/-- `isonormalChaosProjection hζ n ξ` lies in the homogeneous chaos of order `n`, and the chaos
projections of `ξ` sum to `ξ` in `L²`. -/
theorem SpectralPieces.parts (hζ : IsIsonormal ζ P) (ξ : IsonormalL2 ζ P) :
    (∀ n, isonormalChaosProjection hζ n ξ ∈ isonormalHomogeneousChaos hζ n) ∧
      HasSum (fun n ↦ isonormalChaosProjection hζ n ξ) ξ := by
  have : CompleteSpace (IsonormalL2 ζ P) := completeSpace_isonormalL2 ζ P
  have := hζ.hasOrthogonalProjection_homogeneousChaos
  constructor
  · intro n
    exact Submodule.starProjection_apply_mem (isonormalHomogeneousChaos hζ n).toSubmodule ξ
  · have hseries := AmbientProjection.series hζ ξ
    have hcoe : ∀ n : ℕ, ((isonormalChaosProjection hζ n ξ : IsonormalL2 ζ P) : Lp ℝ 2 P) =
        chaosProjection hζ n (ξ : Lp ℝ 2 P) := fun n ↦ SpectralPieces.coe hζ n ξ
    let inc : IsonormalL2 ζ P →ₗᵢ[ℝ] Lp ℝ 2 P := (GaussianLp ζ ℝ 2 P).subtypeₗᵢ
    have hind : Topology.IsInducing inc := inc.isometry.isUniformInducing.isInducing
    have hseries' : HasSum (inc ∘ (fun n ↦ isonormalChaosProjection hζ n ξ)) (inc ξ) := by
      simpa [inc, Function.comp_def, hcoe] using hseries
    exact (hind.hasSum_iff _ _).mp hseries'

/-- On `L²(ζ)`, the zeroth chaos projection is the expectation. -/
theorem SpectralPieces.mean (hζ : IsIsonormal ζ P) (ξ : IsonormalL2 ζ P) :
    (isonormalChaosProjection hζ 0 ξ : Lp ℝ 2 P) =ᵐ[P] fun _ ↦ ∫ ω, (ξ : Lp ℝ 2 P) ω ∂P := by
  have : CompleteSpace (IsonormalL2 ζ P) := completeSpace_isonormalL2 ζ P
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have : (isonormalHomogeneousChaos hζ 0).toSubmodule.HasOrthogonalProjection :=
    hζ.hasOrthogonalProjection_homogeneousChaos 0
  let x : IsonormalL2 ζ P := isonormalChaosProjection hζ 0 ξ
  have hx_mem : x ∈ isonormalHomogeneousChaos hζ 0 := (SpectralPieces.parts hζ ξ).1 0
  obtain ⟨c, hc⟩ := (Kallenberg.mem_isonormalHomogeneousChaos_zero_iff hζ x).mp hx_mem
  have hone_mem_lp : (Lp.const 2 P (1 : ℝ) : Lp ℝ 2 P) ∈ GaussianLp ζ ℝ 2 P := by
    rw [mem_lpMeas_iff_aestronglyMeasurable]
    exact aestronglyMeasurable_const.congr (Lp.coeFn_const 2 P (1 : ℝ)).symm
  let one : IsonormalL2 ζ P := ⟨Lp.const 2 P (1 : ℝ), hone_mem_lp⟩
  have hone_mem : one ∈ isonormalHomogeneousChaos hζ 0 :=
    (Kallenberg.mem_isonormalHomogeneousChaos_zero_iff hζ one).mpr
      ⟨1, Lp.coeFn_const 2 P (1 : ℝ)⟩
  have hres : ξ - x ∈ ((isonormalHomogeneousChaos hζ 0).toSubmodule)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal
      (K := (isonormalHomogeneousChaos hζ 0).toSubmodule) ξ
  have horth : inner ℝ (ξ - x) one = 0 := by
    rw [real_inner_comm]
    exact ((Submodule.mem_orthogonal _ _).mp hres) one hone_mem
  have hinner_eq : inner ℝ (ξ : Lp ℝ 2 P) (one : Lp ℝ 2 P) =
      inner ℝ (x : Lp ℝ 2 P) (one : Lp ℝ 2 P) := by
    rw [Submodule.coe_inner (GaussianLp ζ ℝ 2 P) (ξ - x) one, Submodule.coe_sub (GaussianLp ζ ℝ 2 P),
      inner_sub_left, sub_eq_zero] at horth
    exact horth
  have hx_one : inner ℝ (x : Lp ℝ 2 P) (one : Lp ℝ 2 P) = c := by
    rw [L2.inner_def]
    have h1 : (fun ω ↦ inner ℝ ((x : Lp ℝ 2 P) ω) ((one : Lp ℝ 2 P) ω)) =ᵐ[P] fun _ ↦ c := by
      filter_upwards [hc, Lp.coeFn_const 2 P (1 : ℝ)] with ω hxω h1ω
      rw [hxω, h1ω, RCLike.inner_apply]
      simp
    rw [integral_congr_ae h1, integral_const]
    simp [Measure.real, IsProbabilityMeasure.measure_univ]
  have hξ_one : inner ℝ (ξ : Lp ℝ 2 P) (one : Lp ℝ 2 P) =
      ∫ ω, (ξ : Lp ℝ 2 P) ω ∂P := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 P (1 : ℝ)] with ω h1ω
    rw [h1ω, RCLike.inner_apply]
    simp
  have hc_eq : c = ∫ ω, (ξ : Lp ℝ 2 P) ω ∂P := by
    rw [← hx_one, ← hinner_eq, hξ_one]
  rw [hc_eq] at hc
  exact hc

/-- The defining spectral series of `ornsteinUhlenbeckSemigroup` converges in `L²` to `T_t ξ`. -/
theorem SpectralPieces.flow (hζ : IsIsonormal ζ P) (t : ℝ≥0) (ξ : IsonormalL2 ζ P) :
    HasSum (fun n : ℕ ↦ Real.exp (-(n * t : ℝ)) • isonormalChaosProjection hζ n ξ)
      (ornsteinUhlenbeckSemigroup hζ t ξ) := by
  have : CompleteSpace (IsonormalL2 ζ P) := completeSpace_isonormalL2 ζ P
  have := hζ.hasOrthogonalProjection_homogeneousChaos
  have hsumm : Summable (fun n : ℕ ↦ Real.exp (-(n * t : ℝ)) • isonormalChaosProjection hζ n ξ) :=
    hζ.orthogonalFamily_homogeneousChaos.summable_smul_starProjection
      (Real.abs_exp_neg_natCast_mul_le_one t) ξ
  have htsum : (∑' n : ℕ, Real.exp (-(n * t : ℝ)) • isonormalChaosProjection hζ n ξ) =
      ornsteinUhlenbeckSemigroup hζ t ξ := rfl
  rw [← htsum]
  exact hsumm.hasSum

/-- On the homogeneous chaos of order `n`, the semigroup `T_t` acts by multiplication by
`exp (-(n * t))`. -/
theorem SpectralPieces.mode (hζ : IsIsonormal ζ P) (t : ℝ≥0) (n : ℕ) (x : IsonormalL2 ζ P)
    (hx : x ∈ isonormalHomogeneousChaos hζ n) :
    ornsteinUhlenbeckSemigroup hζ t x = Real.exp (-(n * t : ℝ)) • x := by
  have : CompleteSpace (IsonormalL2 ζ P) := completeSpace_isonormalL2 ζ P
  have := hζ.hasOrthogonalProjection_homogeneousChaos
  have hproj : ∀ k : ℕ, isonormalChaosProjection hζ k x = if k = n then x else 0 := by
    intro k
    by_cases hkn : k = n
    · subst hkn
      rw [ite_eq_left rfl]
      exact (Submodule.starProjection_eq_self_iff
        (K := (isonormalHomogeneousChaos hζ k).toSubmodule)).mpr hx
    · rw [ite_eq_right hkn]
      have hxamb : (x : Lp ℝ 2 P) ∈ homogeneousChaos hζ n := hx
      obtain ⟨f, hf⟩ := (AmbientProjection.range_iff hζ n (x : Lp ℝ 2 P)).mp hxamb
      apply Subtype.ext
      rw [SpectralPieces.coe hζ k x, hf, AmbientProjection.action hζ k n f,
        ite_eq_right (Ne.symm hkn)]
      simp
  have htsum : (∑' k : ℕ, Real.exp (-(k * t : ℝ)) • isonormalChaosProjection hζ k x) =
      Real.exp (-(n * t : ℝ)) • x := by
    rw [tsum_eq_single n]
    · simp [hproj n]
    · intro k hkn
      simp [hproj k, hkn]
  change (∑' k : ℕ, Real.exp (-(k * t : ℝ)) • isonormalChaosProjection hζ k x) =
    Real.exp (-(n * t : ℝ)) • x
  exact htsum

end SpectralPieces

section Targets

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ}

/-- Check of `isonormalChaosProjection`: `J_n ξ` is in the homogeneous chaos of order `n`, and
`ξ = ∑ J_n ξ` in `L²`. -/
theorem isonormalChaosProjection_mem_and_hasSum (hζ : IsIsonormal ζ P) (ξ : IsonormalL2 ζ P) :
    (∀ n, isonormalChaosProjection hζ n ξ ∈ isonormalHomogeneousChaos hζ n) ∧
      HasSum (fun n ↦ isonormalChaosProjection hζ n ξ) ξ :=
  SpectralPieces.parts hζ ξ

/-- Check of `isonormalChaosProjection`: on `L²(ζ)` it agrees with the orthogonal projection of
all of `L²(P)` on the homogeneous chaos of order `n`. -/
theorem coe_isonormalChaosProjection (hζ : IsIsonormal ζ P) (n : ℕ) (ξ : IsonormalL2 ζ P) :
    (isonormalChaosProjection hζ n ξ : Lp ℝ 2 P) =
      chaosProjection hζ n (ξ : Lp ℝ 2 P) :=
  SpectralPieces.coe hζ n ξ

/-- Check of `isonormalChaosProjection`: the projection of order zero is the expectation. -/
theorem isonormalChaosProjection_zero (hζ : IsIsonormal ζ P) (ξ : IsonormalL2 ζ P) :
    (isonormalChaosProjection hζ 0 ξ : Lp ℝ 2 P) =ᵐ[P] fun _ ↦ ∫ ω, (ξ : Lp ℝ 2 P) ω ∂P :=
  SpectralPieces.mean hζ ξ

/-- Check of `ornsteinUhlenbeckSemigroup`: the defining series converges in `L²` to `T_t ξ`, for
every `t ≥ 0`. -/
theorem hasSum_ornsteinUhlenbeckSemigroup (hζ : IsIsonormal ζ P) (t : ℝ≥0) (ξ : IsonormalL2 ζ P) :
    HasSum (fun n : ℕ ↦ Real.exp (-(n * t : ℝ)) • isonormalChaosProjection hζ n ξ)
      (ornsteinUhlenbeckSemigroup hζ t ξ) :=
  SpectralPieces.flow hζ t ξ

end Targets

end Kallenberg.Internal.MalliavinCalculus
