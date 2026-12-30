/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.CampbellMeasureIntegrals
public import Kallenberg.Invariance.Disintegration

/-! # Auxiliary results: Invariant Palm kernels of stationary pairs

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.StationaryDisintegration`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

variable {Ω S T G : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  [MeasurableSpace S] [Bornology S] [LocalizedSpace S] [MeasurableSpace T]
  {ξ : Ω → Measure S} {η : Ω → T}

/-- For a stationary pair, the Campbell measure is invariant under the diagonal group action. -/
theorem smulInvariantMeasure_campbellMeasure [Group G] [MeasurableSpace G] [MulAction G S] [MeasurableSMul₂ G S]
    [MulAction G T] [MeasurableSMul₂ G T] (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (hst : IsSMulStationaryPair G ξ η P) :
    SMulInvariantMeasure G (S × T) (campbellMeasure ξ η P) := by
  refine ⟨fun r A hA ↦ ?_⟩
  have hξr : IsRandomMeasure (fun ω ↦ (ξ ω).map (r • ·)) P := by
    refine ⟨(Measure.measurable_map _ (measurable_const_smul r)).comp hξ.measurable, ?_⟩
    have hmeas : MeasurableSet {z : Measure S × T | z.1.IsBoundedlyFinite} :=
      BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite.preimage measurable_fst
    filter_upwards [(hst r).symm.ae_snd hmeas hξ.ae_isBoundedlyFinite] with ω hω
    exact hω
  have hηr : Measurable (fun ω ↦ r • η ω) := (measurable_const_smul r).comp hη
  have hmap : (campbellMeasure ξ η P).map (r • ·) =
      campbellMeasure (fun ω ↦ (ξ ω).map (r • ·)) (fun ω ↦ r • η ω) P := by
    refine (Measure.ext_iff_lintegral _).2 fun f hf ↦ ?_
    rw [lintegral_map hf (measurable_const_smul r)]
    rw [lintegral_campbellMeasure hξ hη (f := fun z ↦ f (r • z))
      (hf.comp (measurable_const_smul r)),
      lintegral_campbellMeasure hξr hηr hf]
    refine lintegral_congr fun ω ↦ ?_
    rw [lintegral_map (f := fun s : S ↦ f (s, r • η ω))
      (hf.comp (measurable_id.prodMk measurable_const)) (measurable_const_smul r)]
    rfl
  have hlaw : P.map (fun ω ↦ ((ξ ω).map (r • ·), r • η ω)) =
      P.map (fun ω ↦ (ξ ω, η ω)) := by
    simpa only [Measure.smulPair] using (hst r).map_eq
  rw [← Measure.map_apply (measurable_const_smul r) hA, hmap,
    campbellMeasure_congr_of_map_pair_eq hξr hηr hξ hη hlaw]

section InvariantPalm

variable [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [MulAction G T] [MeasurableSMul₂ G T] [StandardBorelSpace T]
  (lam : Measure G) [SigmaFinite lam] [lam.IsMulLeftInvariant] [NeZero lam]

/-- [kallenberg2021], Theorem 31.2 (i): a stationary pair under a proper action has an invariant
supporting measure and an equivariant Palm kernel. -/
theorem exists_smulInvariantMeasure_and_isEquivariant_isPalmKernel [StandardBorelSpace S]
    [MulAction G S] [MeasurableSMul₂ G S] (hproper : lam.HasNormalizing S)
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η) (hst : IsSMulStationaryPair G ξ η P)
    [SigmaFinite (campbellMeasure ξ η P)] :
    ∃ (ν : Measure S) (κ : Kernel S T), IsSupportingMeasure ν ξ P ∧ SMulInvariantMeasure G S ν ∧
      κ.IsEquivariant G ∧ IsPalmKernel κ ν ξ η P := by
  let campbellSMulInvariant : SMulInvariantMeasure G (S × T) (campbellMeasure ξ η P) :=
    smulInvariantMeasure_campbellMeasure hξ hη hst
  obtain ⟨ν, κ, hνσ, hνinv, hνac, hκs, hκj, hκe, hC⟩ :=
    Measure.HasNormalizing.exists_isEquivariant_eq_compProd lam hproper (campbellMeasure ξ η P)
  rw [fst_campbellMeasure hξ hη] at hνac
  exact ⟨ν, κ, ⟨hνσ, hνac.1, hνac.2⟩, hνinv, hκe, ⟨hνσ, hκs, hκj, hC⟩⟩

/-- [kallenberg2021], Theorem 31.2 (ii): a stationary pair on the group has an equivariant Palm
kernel for Haar measure, with the normalized Campbell-integral formula; Haar measure is supporting
when the random measure is not almost surely zero. -/
theorem exists_isEquivariant_isPalmKernel_haar_and_lintegral_eq [Bornology G] [LocalizedSpace G]
    {ζ : Ω → Measure G} (hζ : IsRandomMeasure ζ P) (hη : Measurable η)
    (hst : IsSMulStationaryPair G ζ η P) [SigmaFinite (campbellMeasure ζ η P)] :
    (∃ κ : Kernel G T, κ.IsEquivariant G ∧ IsPalmKernel κ lam ζ η P) ∧
      (∀ κ : Kernel G T, κ.IsEquivariant G → IsPalmKernel κ lam ζ η P → ∀ B, MeasurableSet B →
        lam B ≠ 0 → lam B ≠ ∞ → ∀ f : T → ℝ≥0∞, Measurable f → ∀ r,
          ∫⁻ t, f t ∂(κ r) = (lam B)⁻¹ * ∫⁻ ω, ∫⁻ p in B, f ((r * p⁻¹) • η ω) ∂(ζ ω) ∂P) ∧
      (¬ (∀ᵐ ω ∂P, ζ ω = 0) → IsSupportingMeasure lam ζ P) := by
  have hexists : ∃ κ : Kernel G T, κ.IsEquivariant G ∧ IsPalmKernel κ lam ζ η P := by
    let campbellSMulInvariant : SMulInvariantMeasure G (G × T) (campbellMeasure ζ η P) :=
      smulInvariantMeasure_campbellMeasure hζ hη hst
    obtain ⟨κ, hκs, hκj, hκe, hC, -⟩ :=
      Measure.exists_isEquivariant_eq_compProd_and_unique lam (campbellMeasure ζ η P)
    exact ⟨κ, hκe, ⟨inferInstance, hκs, hκj, hC⟩⟩
  refine ⟨hexists, ?_, ?_⟩
  · intro κ hκe hκp B hB hB0 hBtop f hf r
    let κSFinite : IsSFiniteKernel κ := hκp.isSFiniteKernel
    let h : G → ℝ≥0∞ := B.indicator fun _ ↦ (lam B)⁻¹
    have hh : Measurable h := measurable_const.indicator hB
    have h1 : ∫⁻ p, h p ∂lam = 1 := by
      rw [show (∫⁻ p, h p ∂lam) = (lam B)⁻¹ * lam B by
        exact lintegral_indicator_const hB _, ENNReal.inv_mul_cancel hB0 hBtop]
    have hFm : Measurable (fun q : G × T ↦ h q.1 * f ((r * q.1⁻¹) • q.2)) :=
      (hh.comp measurable_fst).mul
        (hf.comp ((measurable_const.mul measurable_fst.inv).smul measurable_snd))
    calc
      ∫⁻ t, f t ∂(κ r) = ∫⁻ q : G × T, h q.1 * f ((r * q.1⁻¹) • q.2) ∂(lam ⊗ₘ κ) :=
        Kallenberg.Internal.Measure.lintegral_kernel_eq_of_isEquivariant lam κ hκe hh h1 r hf
      _ = ∫⁻ q : G × T, h q.1 * f ((r * q.1⁻¹) • q.2) ∂(campbellMeasure ζ η P) := by
        rw [hκp.campbellMeasure_eq]
      _ = ∫⁻ ω, ∫⁻ p, h p * f ((r * p⁻¹) • η ω) ∂(ζ ω) ∂P :=
        lintegral_campbellMeasure hζ hη hFm
      _ = ∫⁻ ω, ∫⁻ p in B, (lam B)⁻¹ * f ((r * p⁻¹) • η ω) ∂(ζ ω) ∂P := by
        refine lintegral_congr fun ω ↦ ?_
        rw [← lintegral_indicator hB]
        refine lintegral_congr fun p ↦ ?_
        by_cases hp : p ∈ B <;> simp [h, Set.indicator, hp]
      _ = ∫⁻ ω, (lam B)⁻¹ * ∫⁻ p in B, f ((r * p⁻¹) • η ω) ∂(ζ ω) ∂P := by
        refine lintegral_congr fun ω ↦ ?_
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hB0)]
      _ = (lam B)⁻¹ * ∫⁻ ω, ∫⁻ p in B, f ((r * p⁻¹) • η ω) ∂(ζ ω) ∂P := by
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hB0)]
  · intro hne
    obtain ⟨κ, hκe, hκp⟩ := hexists
    let κSFinite : IsSFiniteKernel κ := hκp.isSFiniteKernel
    have hmass (r : G) : κ r Set.univ = κ 1 Set.univ := by
      calc
        κ r Set.univ = ((κ 1).map (r • ·)) Set.univ := by
          congr 1
          simpa only [smul_eq_mul, mul_one] using hκe r 1
        _ = κ 1 Set.univ := by
          rw [Measure.map_apply (measurable_const_smul r) MeasurableSet.univ]
          simp
    have hfst : (lam ⊗ₘ κ).fst = lam.withDensity (fun r ↦ κ r Set.univ) := by
      ext A hA
      rw [Measure.fst_apply hA, ← Set.prod_univ, Measure.compProd_apply_prod hA MeasurableSet.univ,
        withDensity_apply _ hA]
    have hfun : (fun r ↦ κ r Set.univ) = (fun _ : G ↦ κ 1 Set.univ) := funext hmass
    have hintensity : P.bind ζ = (κ 1 Set.univ) • lam := by
      calc
        P.bind ζ = (campbellMeasure ζ η P).fst := (fst_campbellMeasure hζ hη).symm
        _ = (lam ⊗ₘ κ).fst := congrArg Measure.fst hκp.campbellMeasure_eq
        _ = lam.withDensity (fun r ↦ κ r Set.univ) := hfst
        _ = (κ 1 Set.univ) • lam := by rw [hfun, withDensity_const]
    have hc : κ 1 Set.univ ≠ 0 := by
      intro hc
      apply hne
      have hbindzero : P.bind ζ = 0 := by rw [hintensity, hc, zero_smul]
      have huniv : ∫⁻ ω, ζ ω Set.univ ∂P = 0 := by
        rw [← Measure.bind_apply MeasurableSet.univ hζ.measurable.aemeasurable, hbindzero]
        simp
      have hae : (fun ω ↦ ζ ω Set.univ) =ᵐ[P] 0 :=
        (lintegral_eq_zero_iff ((Measure.measurable_coe MeasurableSet.univ).comp hζ.measurable)).1 huniv
      filter_upwards [hae] with ω hω
      exact Measure.measure_univ_eq_zero.mp (by simpa using hω)
    exact ⟨inferInstance, by rw [hintensity]; exact Measure.absolutelyContinuous_smul hc,
      by rw [hintensity]; exact Measure.smul_absolutelyContinuous⟩

end InvariantPalm

end Kallenberg.Internal.PalmMeasures
