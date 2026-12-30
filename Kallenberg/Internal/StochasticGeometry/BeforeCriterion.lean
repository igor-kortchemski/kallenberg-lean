/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
public import Kallenberg.Internal.StochasticCalculus.SemimartingalesBeforeStopping
-- opened for the private lemma `isSemimartingaleCovariation_unique`
import all Kallenberg.Internal.StochasticCalculus.SemimartingalesBeforeStopping
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.IntegralStopping
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Kallenberg.Internal.StochasticEquations.SolutionSemimartingaleIntegrals
public import Kallenberg.Internal.StochasticGeometry.BracketVersions
public import Kallenberg.Internal.StochasticGeometry.ChartCriterion
public import Kallenberg.Internal.StochasticGeometry.LifetimeTests
public import Kallenberg.StochasticGeometry.ManifoldIntegrals

/-! # Auxiliary results: Coordinates before a lifetime

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.CoordinateMartingales`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Stopping scalar processes -/

section Scalar

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Stopping the integrand and the integrator at the same time stops the integral. -/
theorem BeforeCriterion.integral_stop {A : ℝ≥0 → Ω → ℝ} (hA : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω) (hAv : HasLocallyFiniteVariation P A)
    (g : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) :
    Indistinguishable P (finiteVariationIntegral (stoppedProcess g τ) (stoppedProcess A τ))
      (stoppedProcess (finiteVariationIntegral g A) τ) := by
  filter_upwards [hA, hAv] with ω h1 h2 t
  rw [finiteVariationIntegral_stoppedProcess h2 h1.isRightContinuous]
  refine pathIntegral_congr _ fun s _ hs ↦ stoppedProcess_eq_of_le ?_
  exact (WithTop.coe_le_coe.2 hs).trans ((coe_untopA_min t (τ ω)).le.trans (min_le_right _ _))

/-- Stopping first at `σ` and then at the restriction of `τ` to `{τ < σ}` is the same as stopping
first at `τ` and then at `σ`. -/
theorem BeforeCriterion.stoppedProcess_restrictTime {S : Type*} (X : ℝ≥0 → Ω → S) (τ σ : Ω → WithTop ℝ≥0) :
    stoppedProcess (stoppedProcess X σ) (fun ω ↦ restrictTime τ {ω | τ ω < σ ω} ω) = stoppedProcess (stoppedProcess X τ) σ := by
  ext t ω
  rw [stoppedProcess_stoppedProcess, stoppedProcess_stoppedProcess]
  apply stoppedProcess_congr_time
  by_cases h : τ ω < σ ω
  · simp only [Pi.inf_apply, restrictTime, Set.mem_ofPred_eq, ite_eq_left h, inf_eq_left.2 h.le, inf_eq_right.2 h.le]
  · simp only [Pi.inf_apply, restrictTime, Set.mem_ofPred_eq, ite_eq_right h, top_inf_eq, inf_eq_left.2 (le_of_not_gt h)]

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- If two processes stopped at every time `σ n` of a sequence announcing `ζ` are continuous
semimartingales, there is one process `C` such that `C^{σ n}` is a version of the covariation of the
stopped processes, for every `n`. -/
theorem BeforeCriterion.exists_covariation (h𝓕 : 𝓕.IsCompleteFor P) {ζ : Ω → WithTop ℝ≥0} {σ : ℕ → Ω → WithTop ℝ≥0}
    (hσ : IsAnnouncedBy 𝓕 P ζ σ) {X Y : ℝ≥0 → Ω → ℝ} (hX : ∀ n, IsContinuousSemimartingale 𝓕 P (stoppedProcess X (σ n)))
    (hY : ∀ n, IsContinuousSemimartingale 𝓕 P (stoppedProcess Y (σ n))) :
    ∃ C, ∀ n, IsSemimartingaleCovariation 𝓕 P (stoppedProcess X (σ n)) (stoppedProcess Y (σ n)) (stoppedProcess C (σ n)) := by
  choose Q hQ using fun n ↦ (exists_isSemimartingaleCovariation_and_unique h𝓕 (hX n) (hY n)).1
  have hself : ∀ n, IsSemimartingaleCovariation 𝓕 P (stoppedProcess X (σ n)) (stoppedProcess Y (σ n)) (stoppedProcess (Q n) (σ n)) := by
    intro n
    have hle : ∀ᵐ ω ∂P, σ n ω ≤ σ n ω := .of_forall fun _ ↦ le_rfl
    exact isSemimartingaleCovariation_congr h𝓕 (IsSemimartingaleCovariation.stoppedProcess h𝓕 (hQ n) (hσ.isStoppingTime n))
      (stoppedProcess_stoppedProcess_of_ae_le hle) (stoppedProcess_stoppedProcess_of_ae_le hle) (Indistinguishable.refl P _)
  have hcons : ∀ n, Indistinguishable P (stoppedProcess (Q n) (σ n)) (stoppedProcess (Q (n + 1)) (σ n)) := by
    intro n
    have hle : ∀ᵐ ω ∂P, σ n ω ≤ σ (n + 1) ω := hσ.mono.mono fun ω hω ↦ hω (Nat.le_succ n)
    exact isSemimartingaleCovariation_unique h𝓕 (hself n)
      (isSemimartingaleCovariation_congr h𝓕 (IsSemimartingaleCovariation.stoppedProcess h𝓕 (hQ (n + 1)) (hσ.isStoppingTime n))
        (stoppedProcess_stoppedProcess_of_ae_le hle) (stoppedProcess_stoppedProcess_of_ae_le hle) (Indistinguishable.refl P _))
  obtain ⟨C, hC, -⟩ := exists_glue_before hσ.mono hcons
  exact ⟨C, fun n ↦ isSemimartingaleCovariation_congr h𝓕 (hself n) (Indistinguishable.refl P _) (Indistinguishable.refl P _) (hC n).symm⟩

/-- For an almost surely positive time `ζ`, a version of the covariation on `[0, ζ)` can be stopped
at the times of any announcing sequence. -/
theorem BeforeCriterion.covariation_changeStops (h𝓕 : 𝓕.IsCompleteFor P) {ζ : Ω → WithTop ℝ≥0} (hζ : ∀ᵐ ω ∂P, 0 < ζ ω)
    {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : IsAnnouncedBy 𝓕 P ζ σ) {X Y C : ℝ≥0 → Ω → ℝ} :
    IsSemimartingaleCovariationBefore 𝓕 P ζ X Y C ↔
      ∀ n, IsSemimartingaleCovariation 𝓕 P (stoppedProcess X (σ n)) (stoppedProcess Y (σ n)) (stoppedProcess C (σ n)) := by
  refine ⟨fun hC n ↦ ?_, fun h ↦ ⟨σ, hσ, h⟩⟩
  have hX : IsContinuousSemimartingaleBefore 𝓕 P ζ X := by
    obtain ⟨ρ, hρ, hρC⟩ := hC
    refine ⟨ρ, hρ, fun k ↦ ?_⟩
    obtain ⟨M, A, N, B, h1, h2, -⟩ := hρC k
    exact ⟨M, A, h1⟩
  have hY : IsContinuousSemimartingaleBefore 𝓕 P ζ Y := by
    obtain ⟨ρ, hρ, hρC⟩ := hC
    refine ⟨ρ, hρ, fun k ↦ ?_⟩
    obtain ⟨M, A, N, B, h1, h2, -⟩ := hρC k
    exact ⟨N, B, h2⟩
  obtain ⟨Q, hQ⟩ := BeforeCriterion.exists_covariation h𝓕 hσ ((isContinuousSemimartingaleBefore_iff h𝓕 hσ X).1 hX)
    ((isContinuousSemimartingaleBefore_iff h𝓕 hσ Y).1 hY)
  have hQC := (before_unique h𝓕 (V := X) (I := X) (I' := X)).1 ⟨σ, hσ, hQ⟩ hC
  refine isSemimartingaleCovariation_congr h𝓕 (hQ n) (Indistinguishable.refl P _) (Indistinguishable.refl P _) ?_
  filter_upwards [hQC, hζ, hσ.lt] with ω h1 h2 h3 t
  refine h1 _ ?_
  rw [coe_untopA_min]
  exact (min_le_right _ _).trans_lt (h3 h2 n)

end Scalar

/-! ### Stopping manifold processes -/

section Stopping

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- If `V` is a version of `b[X]`, then `V^τ` is a version of `b[X^τ]`, for every stopping time `τ`.
The form `b` need not be smooth. -/
theorem BeforeCriterion.stopBracket (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S}
    {b : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {V : ℝ≥0 → Ω → ℝ} (hV : IsManifoldCovariation I 𝓕 P X b V)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) : IsManifoldCovariation I 𝓕 P (stoppedProcess X τ) b (stoppedProcess V τ) := by
  have hX := hV.isManifoldSemimartingale
  refine ⟨LifetimeTests.stop h𝓕 hX hτ, ?_, ?_, ?_, ?_, fun N k a f g C hk hC ↦ ?_⟩
  · exact (stronglyAdapted_stoppedProcess_of_rc h𝓕 hV.adapted.stronglyAdapted
      (hV.continuous.mono fun ω h ↦ h.isRightContinuous) hτ).adapted
  · exact hV.continuous.mono fun ω h ↦ continuous_stoppedProcess h τ
  · exact hV.zero.mono fun ω h ↦ (stoppedProcess_zero_time V τ ω).trans h
  · exact hV.hasLocallyFiniteVariation.mono fun ω h ↦ locallyBoundedVariationOn_stoppedProcess h τ
  · choose G hG using fun i ↦ (exists_isSemimartingaleCovariation_and_unique h𝓕 (hX.isContinuousSemimartingale (f i))
      (hX.isContinuousSemimartingale (g i))).1
    have hGC : ∀ i, Indistinguishable P (stoppedProcess (G i) τ) (C i) := fun i ↦
      isSemimartingaleCovariation_unique h𝓕 (IsSemimartingaleCovariation.stoppedProcess h𝓕 (hG i) hτ) (hC i)
    have h1 := BeforeCriterion.integral_stop hV.continuous hV.hasLocallyFiniteVariation (fun t ω ↦ k (X t ω)) τ
    have h2 : ∀ i, _ := fun i ↦ BeforeCriterion.integral_stop (StochasticEquations.IsSemimartingaleCovariation.continuous (hG i))
      (StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation (hG i)) (fun t ω ↦ a i (X t ω)) τ
    have h3 : ∀ i, _ := fun i ↦ FiniteBracket.congr_integrator (fun t ω ↦ a i (stoppedProcess X τ t ω)) (hGC i)
    filter_upwards [h1, ae_all_iff.2 h2, ae_all_iff.2 h3, hV.integral_eq N k a f g G hk hG] with ω e1 e2 e3 e4 t
    refine (e1 t).trans ((e4 _).trans (Finset.sum_congr rfl fun i _ ↦ ?_))
    exact (e2 i t).symm.trans (e3 i t)

/-- A martingale for a connection, stopped at any stopping time, is a martingale for this
connection. -/
theorem BeforeCriterion.stopMart (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {X : ℝ≥0 → Ω → S}
    (hX : IsConnectionMartingale D 𝓕 P X) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsConnectionMartingale D 𝓕 P (stoppedProcess X τ) := by
  refine ⟨LifetimeTests.stop h𝓕 hX.isManifoldSemimartingale hτ, fun f ↦ ?_⟩
  obtain ⟨V, hV, hM⟩ := hX.exists_covariation f
  exact ⟨stoppedProcess V τ, BeforeCriterion.stopBracket h𝓕 hV hτ, isContinuousLocalMartingale_stoppedProcess h𝓕 hM hτ⟩

/-- A semimartingale in `S` is a martingale for a connection if it is one when stopped at every time
of a localizing sequence. -/
theorem BeforeCriterion.localMart (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {X : ℝ≥0 → Ω → S}
    (hX : IsManifoldSemimartingale I 𝓕 P X) {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : IsLocalizingSequence 𝓕 τ P)
    (h : ∀ n, IsConnectionMartingale D 𝓕 P (stoppedProcess X (τ n))) : IsConnectionMartingale D 𝓕 P X := by
  refine ⟨hX, fun f ↦ ?_⟩
  obtain ⟨V, hV⟩ := (exists_isManifoldCovariation_and_unique h𝓕 hX (D.hessian f)).1
  have hc : ∀ᵐ ω ∂P, Continuous fun t ↦ f (X t ω) - V t ω / 2 := by
    filter_upwards [FiniteBracket.continuous_comp hX f, hV.continuous] with ω h1 h2 using h1.sub (h2.div_const 2)
  refine ⟨V, hV, (isLocalMartingale_iff_forall_stoppedProcess h𝓕 (hc.mono fun ω hω ↦ hω.isRightContinuous) hτ).2 fun n ↦ ?_, hc⟩
  obtain ⟨W, hW, hM⟩ := (h n).exists_covariation f
  have hVW := (((exists_isManifoldCovariation_and_unique h𝓕 (h n).isManifoldSemimartingale (D.hessian f)).2 _ _ hW).1
    (BeforeCriterion.stopBracket h𝓕 hV (hτ.isStoppingTime n))).2
  refine IsLocalMartingale.congr_indistinguishable h𝓕 hM.toIsLocalMartingale ?_
  filter_upwards [hVW] with ω hω t
  exact congrArg (fun r ↦ f (stoppedProcess X (τ n) t ω) - r / 2) (hω t).symm

/-- The martingale property for a connection before a random time does not depend on the announcing
sequence. -/
theorem BeforeCriterion.changeStops (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {ζ : Ω → WithTop ℝ≥0}
    {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : IsAnnouncedBy 𝓕 P ζ σ) {X : ℝ≥0 → Ω → S} :
    IsConnectionMartingaleBefore D 𝓕 P ζ X ↔ ∀ n, IsConnectionMartingale D 𝓕 P (stoppedProcess X (σ n)) := by
  refine ⟨?_, fun h ↦ ⟨σ, hσ, h⟩⟩
  rintro ⟨ρ, hρ, hXρ⟩ n
  have hX : IsManifoldSemimartingaleBefore I 𝓕 P ζ X := ⟨ρ, hρ, fun k ↦ (hXρ k).isManifoldSemimartingale⟩
  refine BeforeCriterion.localMart h𝓕 ((LifetimeTests.changeStops h𝓕 hσ).1 hX n) (localizing_of_isAnnouncedBy hσ hρ n) fun k ↦ ?_
  rw [BeforeCriterion.stoppedProcess_restrictTime]
  exact BeforeCriterion.stopMart h𝓕 (hXρ k) (hσ.isStoppingTime n)

/-! ### The criterion in local coordinates before a lifetime -/

/-- [kallenberg2021], Theorem 35.7, for a semimartingale that may leave the domain of the local
coordinates: the three conditions are equivalent on `[0, ζ)`, for a lifetime `ζ > 0` before which
`X` stays in the domain. The times `σ N` are any optional times that announce `ζ`, and conditions
(ii) and (iii) are on the processes stopped at these times. -/
theorem isConnectionMartingaleBefore_tfae_of_mem_source (h𝓕 : 𝓕.IsCompleteFor P) (D : HessianConnection I S) {n : ℕ} {z : LocalCoordinates I S n}
    {Γ : Fin n → Fin n → Fin n → S → ℝ} (hΓ : z.IsChristoffelSymbol D.hessian Γ)
    {β : Fin n → ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} (hβ : ∀ k, D.IsHessianOn (fun x ↦ z x k) z.source (β k))
    {ζ : Ω → WithTop ℝ≥0} (hζ : ∀ᵐ ω ∂P, 0 < ζ ω) {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : IsAnnouncedBy 𝓕 P ζ σ) {X : ℝ≥0 → Ω → S}
    (hX : IsManifoldSemimartingaleBefore I 𝓕 P ζ X) (hXz : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t < ζ ω → X t ω ∈ z.source) :
    (∀ i j, ∃ C, IsSemimartingaleCovariationBefore 𝓕 P ζ (fun t ω ↦ z (X t ω) i) (fun t ω ↦ z (X t ω) j) C) ∧
      ∀ C : Fin n → Fin n → ℝ≥0 → Ω → ℝ,
        (∀ i j, IsSemimartingaleCovariationBefore 𝓕 P ζ (fun t ω ↦ z (X t ω) i) (fun t ω ↦ z (X t ω) j) (C i j)) → List.TFAE [
          IsConnectionMartingaleBefore D 𝓕 P ζ X,
          ∀ k N, ∃ V, IsManifoldCovariation I 𝓕 P (stoppedProcess X (σ N)) (β k) V ∧
            IsContinuousLocalMartingale 𝓕 P fun t ω ↦ z (stoppedProcess X (σ N) t ω) k - V t ω / 2,
          ∀ k N, IsContinuousLocalMartingale 𝓕 P fun t ω ↦ z (stoppedProcess X (σ N) t ω) k +
            1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ Γ k i j (stoppedProcess X (σ N) s ω)) (stoppedProcess (C i j) (σ N)) t ω] := by
  have hXσ := (LifetimeTests.changeStops h𝓕 hσ).1 hX
  have hXzσ : ∀ N, ∀ᵐ ω ∂P, ∀ t, stoppedProcess X (σ N) t ω ∈ z.source := by
    intro N
    filter_upwards [hXz, hζ, hσ.lt] with ω h1 h2 h3 t
    refine h1 _ ?_
    rw [coe_untopA_min]
    exact (min_le_right _ _).trans_lt (h3 h2 N)
  have hsem : ∀ i N, IsContinuousSemimartingale 𝓕 P (stoppedProcess (fun t ω ↦ z (X t ω) i) (σ N)) := fun i N ↦
    (ChartBracket.local_iff h𝓕 z (hXσ N) (hXzσ N)).1 i
  refine ⟨fun i j ↦ ?_, fun C hC ↦ ?_⟩
  · obtain ⟨C, hC⟩ := BeforeCriterion.exists_covariation h𝓕 hσ (hsem i) (hsem j)
    exact ⟨C, σ, hσ, hC⟩
  have key := fun N ↦ (isConnectionMartingale_tfae_of_mem_source h𝓕 D hΓ hβ (hXσ N) (hXzσ N)).2
    (fun i j ↦ stoppedProcess (C i j) (σ N)) fun i j ↦ (BeforeCriterion.covariation_changeStops h𝓕 hζ hσ).1 (hC i j) N
  have h12 := (BeforeCriterion.changeStops h𝓕 (D := D) hσ (X := X)).trans (forall_congr' fun N ↦ (key N).out 1 2)
  have h13 := (BeforeCriterion.changeStops h𝓕 (D := D) hσ (X := X)).trans (forall_congr' fun N ↦ (key N).out 1 3)
  tfae_have 1 ↔ 2 := h12.trans forall_comm
  tfae_have 1 ↔ 3 := h13.trans forall_comm
  tfae_finish

end Stopping

end Kallenberg.Internal.StochasticGeometry
