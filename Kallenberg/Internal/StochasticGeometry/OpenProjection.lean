/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.Internal.StochasticGeometry.FullProjection
import Kallenberg.Internal.StochasticGeometry.RestrictConnection
import Kallenberg.StochasticCalculus.Ito
import Kallenberg.StochasticCalculus.DefinitionChecks
import Kallenberg.Internal.StochasticCalculus.CompactExhaustion

/-! # Auxiliary results: First exit from an open submanifold

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ProjectionChecks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

namespace Kallenberg.Internal.StochasticGeometry

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- The projection matrix on an open subset of a Euclidean space is the identity. -/
private lemma tangentProjectionMatrix_subtype_val {n : ℕ} {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (x : U) (i j : Fin n) :
    tangentProjectionMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun y : U ↦ (y : EuclideanSpace ℝ (Fin n))) x i j =
      if i = j then 1 else 0 := by
  have htop : embeddedTangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (fun y : U ↦ (y : EuclideanSpace ℝ (Fin n))) x = ⊤ := by
    rw [embeddedTangentSpace, LinearMap.range_eq_top]
    intro w
    have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ((↑) : U → EuclideanSpace ℝ (Fin n)) x) :=
      RestrictConnection.mfderiv_subtype_val_surjective U x
    obtain ⟨v, hv⟩ := hsurj w
    refine ⟨v, ?_⟩
    change (NormedSpace.fromTangentSpace ((fun y : U ↦ (y : EuclideanSpace ℝ (Fin n))) x))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        ((↑) : U → EuclideanSpace ℝ (Fin n)) x v) = w
    rw [hv]
    rfl
  simp only [tangentProjectionMatrix, Matrix.of_apply, htop, Submodule.starProjection_top]
  simp

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Replacing the integrand of a Stratonovich integral by a process that agrees with it almost
surely at every time preserves the integral. -/
private lemma isStratonovichIntegral_congr_integrand (h𝓕 : 𝓕.IsCompleteFor P) {Y X X' Z : ℝ≥0 → Ω → ℝ}
    (h : IsStratonovichIntegral 𝓕 P Y X Z) (hXX' : ∀ᵐ ω ∂P, ∀ s, X s ω = X' s ω) :
    IsStratonovichIntegral 𝓕 P Y X' Z := by
  obtain ⟨I, C, hI, hC, hZ⟩ := h
  exact ⟨I, C, StochasticCalculus.IsSemimartingaleIntegral.congr_integrand_ae_all hI hXX',
    Internal.StochasticCalculus.isSemimartingaleCovariation_congr h𝓕 hC hXX'
      (Indistinguishable.refl P Y) (Indistinguishable.refl P C), hZ⟩

/-- Check of `IsMaximalProjection` for an open subset `U` of `ℝ^n`: the projection of `X` onto `U`,
started at `ξ`, is `ξ + X - X_0` until it leaves `U`. So its lifetime can be finite; this is the
case for `U = (0, 1)` and a Brownian motion. -/
theorem isMaximalProjection_opens (h𝓕 : 𝓕.IsCompleteFor P) {n : ℕ} {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hX : ∀ i, IsContinuousSemimartingale 𝓕 P fun t ω ↦ X t ω i) {ξ : Ω → EuclideanSpace ℝ (Fin n)}
    (hξ : Measurable[𝓕 0] ξ) (hξU : ∀ ω, ξ ω ∈ U) {Y : ℝ≥0 → Ω → U} (hY0 : ∀ ω, (Y 0 ω : EuclideanSpace ℝ (Fin n)) = ξ ω)
    (hY : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < firstExitTime (fun t ω ↦ ξ ω + (X t ω - X 0 ω)) U ω →
      (Y t ω : EuclideanSpace ℝ (Fin n)) = ξ ω + (X t ω - X 0 ω)) :
    IsMaximalProjection 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun y : U ↦ (y : EuclideanSpace ℝ (Fin n))) 𝓕 P
      (firstExitTime (fun t ω ↦ ξ ω + (X t ω - X 0 ω)) U) X Y := by
  classical
  let Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦ ξ ω + (X t ω - X 0 ω)
  let ζ : Ω → WithTop ℝ≥0 := firstExitTime Z U
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let Xc : ℝ≥0 → Ω → Fin n → ℝ := fun t ω i ↦ Z t ω i
  let D : Set (Fin n → ℝ) := e ⁻¹' (U : Set (EuclideanSpace ℝ (Fin n)))
  have hDopen : IsOpen D := U.isOpen.preimage e.continuous
  have hXad : ∀ i, Adapted 𝓕 (fun t ω ↦ X t ω i) := fun i ↦
    StochasticCalculus.IsContinuousSemimartingale.adapted (hX i)
  have hXc_adapted : Adapted 𝓕 Xc := by
    intro t
    refine (@measurable_pi_iff Ω (Fin n) (fun _ : Fin n ↦ ℝ) (𝓕 t) _ (Xc t)).mpr ?_
    intro i
    have hξ_i : Measurable[𝓕 t] (fun ω ↦ ξ ω i) := by
      have hcont : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ z i :=
        PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i
      exact (hcont.measurable.comp hξ).mono (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t)) le_rfl
    have hXt_i : Measurable[𝓕 t] (fun ω ↦ X t ω i) := hXad i t
    have hX0_i : Measurable[𝓕 t] (fun ω ↦ X 0 ω i) :=
      (hXad i 0).mono (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t)) le_rfl
    have hsum : Measurable[𝓕 t] (fun ω ↦ ξ ω i + (X t ω i - X 0 ω i)) :=
      hξ_i.add (hXt_i.sub hX0_i)
    simpa [Xc, Z] using hsum
  have hcontX : ∀ᵐ ω ∂P, ∀ i : Fin n, Continuous fun t : ℝ≥0 ↦ X t ω i :=
    ae_all_iff.2 fun i ↦ StochasticCalculus.IsContinuousSemimartingale.continuous (hX i)
  have hcontZ : ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 ↦ Z t ω := by
    filter_upwards [hcontX] with ω hω
    have hXpath : Continuous fun t : ℝ≥0 ↦ X t ω := by
      have hcoord : Continuous fun t : ℝ≥0 ↦ (fun i : Fin n ↦ X t ω i) :=
        continuous_pi fun i ↦ hω i
      have hcomp := (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp hcoord
      convert hcomp using 1
      funext t
      exact WithLp.toLp_ofLp 2 (X t ω)
    change Continuous fun t : ℝ≥0 ↦ ξ ω + (X t ω - X 0 ω)
    exact continuous_const.add (hXpath.sub continuous_const)
  have hcontXc : ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 ↦ Xc t ω := by
    filter_upwards [hcontZ] with ω hω
    have hcomp := (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).comp hω
    convert hcomp using 1
    funext t
    rfl
  have hζD : firstExitTime Xc D = ζ := by
    funext ω
    have he : ∀ t : ℝ≥0, e (Xc t ω) = Z t ω := fun t ↦ WithLp.toLp_ofLp 2 (Z t ω)
    have hset : {t : ℝ≥0 | (t, ω) ∈ {p : ℝ≥0 × Ω | Xc p.1 p.2 ∉ D}} =
        {t : ℝ≥0 | (t, ω) ∈ {p : ℝ≥0 × Ω | Z p.1 p.2 ∉ (U : Set (EuclideanSpace ℝ (Fin n)))}} := by
      ext t
      simp only [Set.mem_ofPred_eq]
      simp only [D, Set.mem_preimage, he t]
    simp only [firstExitTime, debut, ζ]
    rw [hset]
  have hYeq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω →
      (Y t ω : EuclideanSpace ℝ (Fin n)) = Z t ω := by
    simpa [Z, ζ] using hY
  have hpos : ∀ᵐ ω ∂P, 0 < ζ ω := by
    filter_upwards [hcontXc] with ω hωXc
    by_contra hnot
    have hzero : ζ ω = 0 := le_antisymm (le_of_not_gt hnot) zero_le
    have hspec := (Kallenberg.Internal.StochasticCalculus.firstExitTime_spec Xc D ω).2 hDopen hωXc 0
    have hnotD : Xc 0 ω ∉ D := hspec (by rw [hζD]; exact hzero)
    have hmemD : Xc 0 ω ∈ D := by
      change e (Xc 0 ω) ∈ (U : Set (EuclideanSpace ℝ (Fin n)))
      rw [show e (Xc 0 ω) = Z 0 ω from WithLp.toLp_ofLp 2 (Z 0 ω)]
      have hZ0 : Z 0 ω = ξ ω := by simp [Z]
      rw [hZ0]
      exact hξU ω
    exact hnotD hmemD
  have hexpl : IsManifoldExplosionTime P ζ Y := by
    filter_upwards [hpos, hcontZ, hcontXc, hYeq] with ω hposω hcontZω hcontXcω hYω
    intro htop K hK
    by_contra hno
    have hno' : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → Y t ω ∈ K := by
      intro t ht
      by_contra hnot
      exact hno ⟨t, ht, hnot⟩
    let τ : ℝ≥0 := (ζ ω).untopA
    have hτcoe : (τ : WithTop ℝ≥0) = ζ ω := by
      change (((ζ ω).untopA : ℝ≥0) : WithTop ℝ≥0) = ζ ω
      rw [WithTop.untopA_eq_untop htop, WithTop.coe_untop _ htop]
    have hτpos : 0 < τ := by
      have : (0 : WithTop ℝ≥0) < (τ : WithTop ℝ≥0) := by rwa [hτcoe]
      exact WithTop.coe_lt_coe.mp this
    let K' : Set (EuclideanSpace ℝ (Fin n)) := ((↑) : U → EuclideanSpace ℝ (Fin n)) '' K
    have hK'closed : IsClosed K' := (hK.image continuous_subtype_val).isClosed
    have hK'U : K' ⊆ (U : Set (EuclideanSpace ℝ (Fin n))) := by
      rintro z ⟨y, hy, rfl⟩
      exact y.2
    have hZτnotK' : Z τ ω ∉ K' := by
      intro hmemK'
      have hZτU : Z τ ω ∈ (U : Set (EuclideanSpace ℝ (Fin n))) := hK'U hmemK'
      have hτexit : firstExitTime Xc D ω = (τ : WithTop ℝ≥0) := by rw [hζD]; exact hτcoe.symm
      have hnotD : Xc τ ω ∉ D :=
        (Kallenberg.Internal.StochasticCalculus.firstExitTime_spec Xc D ω).2 hDopen hcontXcω τ hτexit
      apply hnotD
      change e (Xc τ ω) ∈ (U : Set (EuclideanSpace ℝ (Fin n)))
      rw [show e (Xc τ ω) = Z τ ω from WithLp.toLp_ofLp 2 (Z τ ω)]
      exact hZτU
    have hZmemK' : ∀ t : ℝ≥0, t < τ → Z t ω ∈ K' := by
      intro t ht
      have htζ : (t : WithTop ℝ≥0) < ζ ω := by
        rw [← hτcoe]
        exact WithTop.coe_lt_coe.mpr ht
      exact ⟨Y t ω, hno' t htζ, hYω t htζ⟩
    have hne : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hτpos⟩
    have htend : Tendsto (fun t : ℝ≥0 ↦ Z t ω) (𝓝[<] τ) (𝓝 (Z τ ω)) :=
      hcontZω.continuousAt.continuousWithinAt
    have hZτK' : Z τ ω ∈ K' := by
      apply hK'closed.mem_of_tendsto htend
      filter_upwards [self_mem_nhdsWithin (s := Set.Iio τ) (a := τ)] with t ht
      exact hZmemK' t ht
    exact hZτnotK' hZτK'
  have hAnn : IsAnnouncedBy 𝓕 P ζ (approachTime Xc D) := by
    rw [← hζD]
    exact Kallenberg.Internal.StochasticCalculus.isAnnouncedBy_firstExitTime h𝓕 hXc_adapted hcontXc hDopen
  have hproj : IsStratonovichProjectionBefore 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (fun y : U ↦ (y : EuclideanSpace ℝ (Fin n))) 𝓕 P ζ X Y := by
    refine ⟨?_, ?_⟩
    · have hEq : (fun ω ↦ ((fun y : U ↦ (y : EuclideanSpace ℝ (Fin n))) (Y 0 ω))) = ξ := by
        funext ω
        exact hY0 ω
      rw [hEq]
      exact hξ
    · refine ⟨approachTime Xc D, hAnn, fun k ↦ ?_⟩
      let J : Fin n → Fin n → ℝ≥0 → Ω → ℝ :=
        fun i j t ω ↦ if i = j then stoppedProcess X (approachTime Xc D k) t ω j - X 0 ω j else 0
      refine ⟨J, ?_, ?_⟩
      · intro i j
        have hs : ∀ j, IsContinuousSemimartingale 𝓕 P fun t ω ↦
            stoppedProcess X (approachTime Xc D k) t ω j := fun l ↦ by
          obtain ⟨M, A, hdec⟩ := hX l
          exact ⟨_, _, StochasticCalculus.IsContinuousSemimartingaleDecomposition.stoppedProcess h𝓕 hdec
            (hAnn.isStoppingTime k)⟩
        have hdelta := FullProjection.delta (Y := stoppedProcess X (approachTime Xc D k)) h𝓕 hs i j
        have hdelta' : IsStratonovichIntegral 𝓕 P
            (fun t ω ↦ stoppedProcess X (approachTime Xc D k) t ω j)
            (fun _ _ ↦ if i = j then 1 else 0) (J i j) := by
          simpa [J, Internal.StochasticCalculus.stoppedProcess_zero_time] using hdelta
        refine isStratonovichIntegral_congr_integrand h𝓕 hdelta' ?_
        filter_upwards with ω t
        exact (tangentProjectionMatrix_subtype_val (stoppedProcess Y (approachTime Xc D k) t ω) i j).symm
      · intro i
        filter_upwards [hYeq, hpos, hAnn.lt] with ω hYω hposω hltω t
        have hσlt : approachTime Xc D k ω < ζ ω := hltω hposω k
        let mtime : ℝ≥0 := (min (t : WithTop ℝ≥0) (approachTime Xc D k ω)).untopA
        have hm_ne : min (t : WithTop ℝ≥0) (approachTime Xc D k ω) ≠ ⊤ :=
          ne_top_of_lt (lt_of_le_of_lt (min_le_right _ _) hσlt)
        have hmcoe : (mtime : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (approachTime Xc D k ω) := by
          change ((((min (t : WithTop ℝ≥0) (approachTime Xc D k ω)).untopA : ℝ≥0) : WithTop ℝ≥0)) =
            min (t : WithTop ℝ≥0) (approachTime Xc D k ω)
          rw [WithTop.untopA_eq_untop hm_ne, WithTop.coe_untop _ hm_ne]
        have hmlt : (mtime : WithTop ℝ≥0) < ζ ω := by
          rw [hmcoe]
          exact lt_of_le_of_lt (min_le_right _ _) hσlt
        have hYval := hYω mtime hmlt
        let ystop : U := stoppedProcess Y (approachTime Xc D k) t ω
        let xstop : EuclideanSpace ℝ (Fin n) := stoppedProcess X (approachTime Xc D k) t ω
        have hYstop : ystop = Y mtime ω := by
          simp [ystop, stoppedProcess, mtime]
        have hXstop : xstop = X mtime ω := by
          simp [xstop, stoppedProcess, mtime]
        have hstop : (ystop : EuclideanSpace ℝ (Fin n)) = ξ ω + (xstop - X 0 ω) := by
          rw [hYstop, hXstop]
          exact hYval
        have hsum : (∑ j : Fin n, J i j t ω) = xstop i - X 0 ω i := by
          simp [J, xstop]
        rw [hsum]
        change ((ystop : U) : EuclideanSpace ℝ (Fin n)) i =
          ((Y 0 ω : U) : EuclideanSpace ℝ (Fin n)) i + (xstop i - X 0 ω i)
        rw [hstop, show ((Y 0 ω : U) : EuclideanSpace ℝ (Fin n)) i = ξ ω i from
          congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) (hY0 ω)]
        simp
  exact ⟨hproj, hpos, hexpl⟩

end Kallenberg.Internal.StochasticGeometry
