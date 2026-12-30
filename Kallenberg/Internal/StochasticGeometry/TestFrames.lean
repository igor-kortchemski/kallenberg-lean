/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.StochasticGeometry.ConnectionCalculus
public import Kallenberg.StochasticGeometry.ManifoldFoundations
public import Kallenberg.StochasticGeometry.ManifoldIntegrals
public import Kallenberg.Internal.StochasticGeometry.AtlasSeries
public import Kallenberg.Internal.StochasticGeometry.PrimitiveTests
public import Kallenberg.Internal.StochasticGeometry.DriftVersions
public import Kallenberg.Internal.StochasticEquations.SolutionTimeIntegrals
public import Kallenberg.Internal.StochasticCalculus.Paths
public import Kallenberg.Internal.StochasticCalculus.Stopped

/-! # Auxiliary results: Countable tests and the zero drift criterion

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.LocalCharacteristics`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold
open Kallenberg.Internal.StochasticEquations
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

namespace LocalRates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- A family of tests spanning the cotangent spaces determines a tangent vector almost everywhere:
if `A` and `B` are two processes of tangent vectors along `X` whose values against every smooth
function agree `dt ⊗ P`-almost everywhere on the event `R`, then `A = B` there. -/
theorem vector {X : ℝ≥0 → Ω → S} (R : ℝ≥0 → Ω → Prop)
    (A B : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω))
    (h : ∀ f : C^∞⟮I, S; ℝ⟯, ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, R t ω →
      mvfderiv I f (X t ω) (A t ω) = mvfderiv I f (X t ω) (B t ω)) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, R t ω → A t ω = B t ω := by
  classical
  have : Nonempty S := ⟨X 0 (MeasureTheory.nonempty_of_isProbabilityMeasure P).some⟩
  obtain ⟨p, z, F, -, hsupp, hF, hpu⟩ := AtlasSeries.atlas (I := I) (S := S)
  have hω_all : ∀ᵐ ω ∂P, ∀ q : ℕ × Fin (Module.finrank ℝ E),
      ∀ᵐ t ∂lebesgueNNReal, R t ω →
        mvfderiv I (F q.1 q.2) (X t ω) (A t ω) =
          mvfderiv I (F q.1 q.2) (X t ω) (B t ω) := by
    rw [ae_all_iff]
    rintro ⟨r, i⟩
    exact h (F r i)
  refine hω_all.mono fun ω hω => ?_
  refine (ae_all_iff.2 fun q => hω q).mono fun t ht hR => ?_
  let x := X t ω
  have hcomp : IsCompact ({x} : Set S) := isCompact_singleton
  obtain ⟨N, hN⟩ := hpu {x} hcomp
  have hsum : ∑ r ∈ Finset.range N, p r x = 1 := hN N le_rfl x (Set.mem_singleton x)
  have hex : ∃ r, p r x ≠ 0 := by
    by_contra h0
    push Not at h0
    have hzero : ∑ r ∈ Finset.range N, p r x = 0 := Finset.sum_eq_zero fun r _ => h0 r
    rw [hzero] at hsum
    norm_num at hsum
  obtain ⟨r, hr⟩ := hex
  have hxts : x ∈ tsupport (p r) := subset_closure (Function.mem_support.mpr hr)
  have hd : ∀ i : Fin (Module.finrank ℝ E),
      mvfderiv I (F r i) x (A t ω) = mvfderiv I (F r i) x (B t ω) := fun i => ht (r, i) hR
  have hAB : p r x • A t ω = p r x • B t ω := by
    rw [AtlasSeries.expand (z r) (F r) (p r) (hsupp r).2 (hF r) x (A t ω),
      AtlasSeries.expand (z r) (F r) (p r) (hsupp r).2 (hF r) x (B t ω)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hd i]
  have hsub : p r x • (A t ω - B t ω) = 0 := by
    rw [smul_sub, hAB, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hr)

/-- A family of smooth bilinear forms spanning the bilinear forms at every point determines a tensor
almost everywhere: if `C` and `D` are two processes of tensors along `X` whose values against every
smooth bilinear form agree `dt ⊗ P`-almost everywhere on the event `R`, then `C = D` there. -/
theorem tensor {X : ℝ≥0 → Ω → S} (R : ℝ≥0 → Ω → Prop)
    (C D : ∀ (t : ℝ≥0) (ω : Ω),
      (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ)
    (h : ∀ b : SmoothBilinearForm I S, ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, R t ω →
      C t ω (b (X t ω)) = D t ω (b (X t ω))) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, R t ω → C t ω = D t ω := by
  classical
  have : Nonempty S := ⟨X 0 (MeasureTheory.nonempty_of_isProbabilityMeasure P).some⟩
  obtain ⟨p, z, F, -, hsupp, hF, hpu⟩ := AtlasSeries.atlas (I := I) (S := S)
  let n := Module.finrank ℝ E
  choose α hα using fun (r : ℕ) (i : Fin n) =>
    Kallenberg.Internal.StochasticGeometry.exists_smoothOneForm_eq_mvfderiv (I := I) (S := S) (F r i)
  choose T hT using fun (r : ℕ) (i j : Fin n) =>
    Kallenberg.Internal.StochasticGeometry.exists_smoothBilinearForm_eq_tensorForm (I := I) (S := S) (α r i) (α r j)
  have hω_all : ∀ᵐ ω ∂P, ∀ q : ℕ × Fin n × Fin n,
      ∀ᵐ t ∂lebesgueNNReal, R t ω →
        C t ω (T q.1 q.2.1 q.2.2 (X t ω)) = D t ω (T q.1 q.2.1 q.2.2 (X t ω)) := by
    rw [ae_all_iff]
    rintro ⟨r, i, j⟩
    exact h (T r i j)
  refine hω_all.mono fun ω hω => ?_
  refine (ae_all_iff.2 fun q : ℕ × Fin n × Fin n => hω q).mono fun t ht hR => ?_
  let x := X t ω
  have hcomp : IsCompact ({x} : Set S) := isCompact_singleton
  obtain ⟨N, hN⟩ := hpu {x} hcomp
  have hsum : ∑ r ∈ Finset.range N, p r x = 1 := hN N le_rfl x (Set.mem_singleton x)
  have hex : ∃ r, p r x ≠ 0 := by
    by_contra h0
    push Not at h0
    have hzero : ∑ r ∈ Finset.range N, p r x = 0 := Finset.sum_eq_zero fun r _ => h0 r
    rw [hzero] at hsum
    norm_num at hsum
  obtain ⟨r, hr⟩ := hex
  have hxts : x ∈ tsupport (p r) := subset_closure (Function.mem_support.mpr hr)
  have hxsrc : x ∈ (z r).source := (hsupp r).2 hxts
  have hmvf : ∀ i : Fin n, mvfderiv I (F r i) x = mvfderiv I (fun y => z r y i) x := by
    intro i
    have hloc : (F r i : S → ℝ) =ᶠ[𝓝 x] fun y => z r y i :=
      (hF r i).filter_mono (nhds_le_nhdsSet hxts)
    rw [mvfderiv, mvfderiv, hloc.mfderiv_eq]
    ext v
    rfl
  have htij : ∀ i j : Fin n, C t ω (T r i j x) = D t ω (T r i j x) := fun i j => ht (r, i, j) hR
  refine ContinuousLinearMap.ext fun b => ?_
  have hb_eq : b = ∑ i : Fin n, ∑ j : Fin n,
      b ((z r).coordVector i x) ((z r).coordVector j x) • T r i j x := by
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    rw [eq_sum_apply_coordVector (z r) hxsrc b u v]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [(hT r i j x).2 u v, hα r i x, hα r j x, hmvf i, hmvf j]
  have hC_b : C t ω b = ∑ i : Fin n, ∑ j : Fin n,
      b ((z r).coordVector i x) ((z r).coordVector j x) * C t ω (T r i j x) := by
    conv_lhs => rw [hb_eq]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hD_b : D t ω b = ∑ i : Fin n, ∑ j : Fin n,
      b ((z r).coordVector i x) ((z r).coordVector j x) * D t ω (T r i j x) := by
    conv_lhs => rw [hb_eq]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [hC_b, hD_b]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [htij i j]

variable {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
  [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A local drift is in particular a connection drift process: its tested primitive is a drift
process for the connection. -/
private lemma isConnectionDriftProcess_primitive {D : HessianConnection I S} {X : ℝ≥0 → Ω → S}
    {A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω)} (hA : IsLocalDrift D 𝓕 P X A)
    (f : C^∞⟮I, S; ℝ⟯) :
    IsConnectionDriftProcess D 𝓕 P X f fun t ω =>
      ∫ s in Set.Ioc 0 t, mvfderiv I f (X s ω) (A s ω) ∂lebesgueNNReal := by
  have hProg : IsStronglyProgressive 𝓕 fun t ω => mvfderiv I f (X t ω) (A t ω) :=
    hA.isStronglyProgressive f
  have hint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntegrableOn (fun s : ℝ≥0 => mvfderiv I f (X s ω) (A s ω)) (Set.Ioc 0 t) lebesgueNNReal := by
    filter_upwards [hA.lintegral_lt_top f] with ω hω t
    exact integrableOn_of_lintegral_lt_top
      (measurable_section_of_isStronglyProgressive hProg ω) (hω t)
  refine ⟨hA.isManifoldSemimartingale, ?_, ?_, ?_, ?_, hA.exists_covariation f⟩
  · intro t
    exact (stronglyMeasurable_integral_Ioc_of_isStronglyProgressive hProg t).measurable
  · filter_upwards [hint] with ω hω
    exact continuous_integral_Ioc hω
  · filter_upwards with ω
    simp
  · filter_upwards [hint] with ω hω
    exact locallyBoundedVariationOn_integral_Ioc hω

/-- Two global local drifts of the same semimartingale are equal `dt ⊗ P`-almost everywhere. -/
theorem drift_unique (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {X : ℝ≥0 → Ω → S}
    {A A' : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω)}
    (hA : IsLocalDrift D 𝓕 P X A) (hA' : IsLocalDrift D 𝓕 P X A') :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, A' t ω = A t ω := by
  have htest : ∀ f : C^∞⟮I, S; ℝ⟯,
      ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, True →
        mvfderiv I f (X t ω) (A' t ω) = mvfderiv I f (X t ω) (A t ω) := by
    intro f
    let G' : ℝ≥0 → Ω → ℝ := fun t ω =>
      ∫ s in Set.Ioc 0 t, mvfderiv I f (X s ω) (A' s ω) ∂lebesgueNNReal
    let G : ℝ≥0 → Ω → ℝ := fun t ω =>
      ∫ s in Set.Ioc 0 t, mvfderiv I f (X s ω) (A s ω) ∂lebesgueNNReal
    have hG : IsConnectionDriftProcess D 𝓕 P X f G := isConnectionDriftProcess_primitive hA f
    have hG' : IsConnectionDriftProcess D 𝓕 P X f G' := isConnectionDriftProcess_primitive hA' f
    have hind : Indistinguishable P G' G :=
      (exists_isConnectionDriftProcess_and_unique h𝓕 D hA.isManifoldSemimartingale).1 f |>.2 G' G hG' hG
    filter_upwards [hind, hA.lintegral_lt_top f, hA'.lintegral_lt_top f] with ω hω hfin hfin'
    have hint : ∀ t : ℝ≥0, IntegrableOn (fun s : ℝ≥0 => mvfderiv I f (X s ω) (A s ω))
        (Set.Ioc 0 t) lebesgueNNReal := fun t =>
      integrableOn_of_lintegral_lt_top
        (measurable_section_of_isStronglyProgressive (hA.isStronglyProgressive f) ω) (hfin t)
    have hint' : ∀ t : ℝ≥0, IntegrableOn (fun s : ℝ≥0 => mvfderiv I f (X s ω) (A' s ω))
        (Set.Ioc 0 t) lebesgueNNReal := fun t =>
      integrableOn_of_lintegral_lt_top
        (measurable_section_of_isStronglyProgressive (hA'.isStronglyProgressive f) ω) (hfin' t)
    have heq := PrimitiveTests.unique hint' hint fun t => hω t
    filter_upwards [heq] with t ht _
    exact ht
  have hvec := vector (R := fun _ _ => True) A' A htest
  filter_upwards [hvec] with ω hω
  filter_upwards [hω] with t ht
  exact ht trivial

/-- Two global local diffusion rates of the same semimartingale are equal `dt ⊗ P`-almost
everywhere. -/
theorem rate_unique (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S}
    {C C' : ∀ (t : ℝ≥0) (ω : Ω),
      (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hC : IsLocalDiffusionRate I 𝓕 P X C) (hC' : IsLocalDiffusionRate I 𝓕 P X C') :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, C' t ω = C t ω := by
  have htest : ∀ b : SmoothBilinearForm I S,
      ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, True →
        C' t ω (b (X t ω)) = C t ω (b (X t ω)) := by
    intro b
    let V' : ℝ≥0 → Ω → ℝ := fun t ω =>
      ∫ s in Set.Ioc 0 t, C' s ω (b (X s ω)) ∂lebesgueNNReal
    let V : ℝ≥0 → Ω → ℝ := fun t ω =>
      ∫ s in Set.Ioc 0 t, C s ω (b (X s ω)) ∂lebesgueNNReal
    have hV : IsManifoldCovariation I 𝓕 P X (fun x => b x) V := hC.isManifoldCovariation b
    have hV' : IsManifoldCovariation I 𝓕 P X (fun x => b x) V' := hC'.isManifoldCovariation b
    have hind : Indistinguishable P V' V := by
      have hu := (Kallenberg.exists_isManifoldCovariation_and_unique h𝓕
        hC.isManifoldSemimartingale b).2 V V' hV
      exact (hu.1 hV').2
    filter_upwards [hind, hC.lintegral_lt_top b, hC'.lintegral_lt_top b] with ω hω hfin hfin'
    have hint : ∀ t : ℝ≥0, IntegrableOn (fun s : ℝ≥0 => C s ω (b (X s ω)))
        (Set.Ioc 0 t) lebesgueNNReal := fun t =>
      integrableOn_of_lintegral_lt_top
        (measurable_section_of_isStronglyProgressive (hC.isStronglyProgressive b) ω) (hfin t)
    have hint' : ∀ t : ℝ≥0, IntegrableOn (fun s : ℝ≥0 => C' s ω (b (X s ω)))
        (Set.Ioc 0 t) lebesgueNNReal := fun t =>
      integrableOn_of_lintegral_lt_top
        (measurable_section_of_isStronglyProgressive (hC'.isStronglyProgressive b) ω) (hfin' t)
    have heq := PrimitiveTests.unique hint' hint fun t => hω t
    filter_upwards [heq] with t ht _
    exact ht
  have htensor := tensor (R := fun _ _ => True) C' C htest
  filter_upwards [htensor] with ω hω
  filter_upwards [hω] with t ht
  exact ht trivial

end LocalRates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], after Theorem 35.15: a semimartingale with a local drift is a martingale iff
its drift is `0` for almost every `ω` and almost every time. -/
theorem IsLocalDrift_isConnectionMartingale_iff (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {X : ℝ≥0 → Ω → S}
    {A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω)} (hA : IsLocalDrift D 𝓕 P X A) :
    IsConnectionMartingale D 𝓕 P X ↔ ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, A t ω = 0 := by
  constructor
  · intro hM
    have htest : ∀ f : C^∞⟮I, S; ℝ⟯,
        ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, True →
          mvfderiv I f (X t ω) (A t ω) = mvfderiv I f (X t ω) 0 := by
      intro f
      let G : ℝ≥0 → Ω → ℝ := fun t ω =>
        ∫ s in Set.Ioc 0 t, mvfderiv I f (X s ω) (A s ω) ∂lebesgueNNReal
      have hG : IsConnectionDriftProcess D 𝓕 P X f G := LocalRates.isConnectionDriftProcess_primitive hA f
      have h0 : IsConnectionDriftProcess D 𝓕 P X f (fun _ _ => (0 : ℝ)) := by
        obtain ⟨V, hV, hVm⟩ := hM.exists_covariation f
        refine ⟨hM.isManifoldSemimartingale, adapted_const 𝓕 (0 : ℝ), ?_, ?_,
          hasLocallyFiniteVariation_zero, ?_⟩
        · exact .of_forall fun _ => continuous_const
        · exact .of_forall fun _ => rfl
        · refine ⟨V, hV, IsContinuousLocalMartingale.congr h𝓕 hVm ?_⟩
          filter_upwards with ω t
          simp
      have hind : Indistinguishable P G (fun _ _ => (0 : ℝ)) :=
        (exists_isConnectionDriftProcess_and_unique h𝓕 D hA.isManifoldSemimartingale).1 f |>.2
          G (fun _ _ => 0) hG h0
      filter_upwards [hind, hA.lintegral_lt_top f] with ω hω hfin
      have hint : ∀ t : ℝ≥0, IntegrableOn (fun s : ℝ≥0 => mvfderiv I f (X s ω) (A s ω))
          (Set.Ioc 0 t) lebesgueNNReal := fun t =>
        integrableOn_of_lintegral_lt_top
          (measurable_section_of_isStronglyProgressive (hA.isStronglyProgressive f) ω) (hfin t)
      have heq := PrimitiveTests.unique hint (fun _ => integrableOn_zero) fun t => by
        have h := hω t
        simpa [G] using h
      filter_upwards [heq] with t ht _
      simpa using ht
    have hvec := LocalRates.vector (R := fun _ _ => True) A (fun _ _ => 0) htest
    filter_upwards [hvec] with ω hω
    filter_upwards [hω] with t ht
    exact ht trivial
  · intro h0
    refine ⟨hA.isManifoldSemimartingale, fun f => ?_⟩
    obtain ⟨V, hV, hM⟩ := hA.exists_covariation f
    refine ⟨V, hV, IsContinuousLocalMartingale.congr h𝓕 hM ?_⟩
    filter_upwards [h0] with ω hω t
    have hzero : (∫ s in Set.Ioc 0 t, mvfderiv I f (X s ω) (A s ω) ∂lebesgueNNReal) = 0 := by
      have hae : (fun s : ℝ≥0 => mvfderiv I f (X s ω) (A s ω)) =ᵐ[lebesgueNNReal] fun _ => 0 := by
        filter_upwards [hω] with s hs
        simp [hs]
      rw [setIntegral_congr_ae measurableSet_Ioc (by
        filter_upwards [hae] with s hs _
        exact hs)]
      simp
    simp [hzero]

end Kallenberg.Internal.StochasticGeometry
