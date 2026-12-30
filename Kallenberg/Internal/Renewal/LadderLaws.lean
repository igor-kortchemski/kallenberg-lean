/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.RandomWalk.WienerHopfDefinitions
public import Kallenberg.RandomWalk.LadderTimes

/-! # Auxiliary results: the definitions for ladder laws

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.WienerHopf`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Renewal

/-! ### Signed measures and their convolution -/

/-- The variation of a signed measure has finite total mass. -/
local instance ladderLawIsFiniteVariation {M : Type*} [MeasurableSpace M] (μ : SignedMeasure M) :
    IsFiniteMeasure μ.variation := by
  rw [← SignedMeasure.totalVariation_eq_variation]
  infer_instance

/-- Check of `SignedMeasure.conv`: the product in the definition exists, so its value is not a
default value. -/
theorem hasProd_signedMeasure {M : Type*} [MeasurableSpace M] (μ ν : SignedMeasure M) :
    VectorMeasure.HasProd μ ν (ContinuousLinearMap.mul ℝ ℝ) := by
  infer_instance

/-- Multiplication on `ℝ` agrees with scalar multiplication, as bilinear continuous maps. -/
private lemma mul_eq_lsmul : ContinuousLinearMap.mul ℝ ℝ = ContinuousLinearMap.lsmul ℝ ℝ := by
  apply ContinuousLinearMap.ext
  intro x
  apply ContinuousLinearMap.ext
  intro y
  simp [ContinuousLinearMap.mul_apply', ContinuousLinearMap.lsmul_apply, smul_eq_mul]

/-- The product of signed measures is subtractive in the first argument. -/
private lemma prod_sub_left {M : Type*} [MeasurableSpace M] (μ ν ρ : SignedMeasure M) :
    (μ - ν).prod ρ (ContinuousLinearMap.mul ℝ ℝ) =
      μ.prod ρ (ContinuousLinearMap.mul ℝ ℝ) - ν.prod ρ (ContinuousLinearMap.mul ℝ ℝ) := by
  refine VectorMeasure.prod_eq_of_forall_apply_prod (ρ := _) ?_
  intro s t hs ht
  rw [sub_apply, VectorMeasure.prod_apply, VectorMeasure.prod_apply, sub_apply]
  simp [ContinuousLinearMap.mul_apply']

/-- The product of signed measures is subtractive in the second argument. -/
private lemma prod_sub_right {M : Type*} [MeasurableSpace M] (μ ν ρ : SignedMeasure M) :
    μ.prod (ν - ρ) (ContinuousLinearMap.mul ℝ ℝ) =
      μ.prod ν (ContinuousLinearMap.mul ℝ ℝ) - μ.prod ρ (ContinuousLinearMap.mul ℝ ℝ) := by
  refine VectorMeasure.prod_eq_of_forall_apply_prod (ρ := _) ?_
  intro s t hs ht
  rw [sub_apply, VectorMeasure.prod_apply, VectorMeasure.prod_apply, sub_apply]
  simp [ContinuousLinearMap.mul_apply']
  ring

/-- Pushing a difference of vector measures forward is the difference of the pushforwards. -/
private lemma map_sub_vm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (v w : VectorMeasure α ℝ) (f : α → β) : (v - w).map f = v.map f - w.map f := by
  have h := map_sub (VectorMeasure.mapGm (M := ℝ) f) v w
  simpa [VectorMeasure.mapGm] using h

/-- Check of `SignedMeasure.conv`: for finite measures it is the usual convolution. -/
theorem toSignedMeasure_conv {M : Type*} [AddMonoid M] [MeasurableSpace M] [MeasurableAdd₂ M] (μ ν : Measure M)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    SignedMeasure.conv μ.toSignedMeasure ν.toSignedMeasure = (μ ∗ ν).toSignedMeasure := by
  ext s hs
  unfold SignedMeasure.conv
  rw [VectorMeasure.map_apply _ measurable_add hs]
  rw [VectorMeasure.prod_apply_eq_integral (B := ContinuousLinearMap.mul ℝ ℝ) (measurable_add hs)]
  rw [mul_eq_lsmul]
  rw [VectorMeasure.integral_toSignedMeasure]
  have hmeas : Measurable fun x : M => ν (Prod.mk x ⁻¹' ((fun p : M × M => p.1 + p.2) ⁻¹' s)) :=
    measurable_measure_prodMk_left (measurable_add hs)
  have hfin : ∀ᵐ x ∂μ, ν (Prod.mk x ⁻¹' ((fun p : M × M => p.1 + p.2) ⁻¹' s)) < ∞ :=
    ae_of_all _ fun x => measure_lt_top ν _
  have hcoe : (fun x : M => ν.toSignedMeasure (Prod.mk x ⁻¹' ((fun p : M × M => p.1 + p.2) ⁻¹' s))) =
      fun x : M => (ν (Prod.mk x ⁻¹' ((fun p : M × M => p.1 + p.2) ⁻¹' s))).toReal := by
    funext x
    rw [Measure.toSignedMeasure_apply_measurable (measurable_prodMk_left (measurable_add hs))]
    rfl
  rw [hcoe, integral_toReal hmeas.aemeasurable hfin]
  rw [← Measure.prod_apply (measurable_add hs), Measure.toSignedMeasure_apply_measurable hs]
  congr 1
  change (μ.prod ν) ((fun p : M × M => p.1 + p.2) ⁻¹' s) =
    (Measure.map (fun p : M × M => p.1 + p.2) (μ.prod ν)) s
  rw [Measure.map_apply measurable_add hs]

/-- Check of `SignedMeasure.conv`: it is compatible with differences on both sides. -/
theorem signedMeasure_sub_conv_and_conv_sub {M : Type*} [AddMonoid M] [MeasurableSpace M] [MeasurableAdd₂ M]
    (μ ν ρ : SignedMeasure M) :
    SignedMeasure.conv (μ - ν) ρ = SignedMeasure.conv μ ρ - SignedMeasure.conv ν ρ ∧
      SignedMeasure.conv ρ (μ - ν) = SignedMeasure.conv ρ μ - SignedMeasure.conv ρ ν := by
  constructor
  · unfold SignedMeasure.conv
    rw [prod_sub_left, map_sub_vm]
  · unfold SignedMeasure.conv
    rw [prod_sub_right, map_sub_vm]

/-- Check of the exponential used in 12.18: for `x` in `[0, ∞]`, `EReal.exp (-x)` is `e^{-x}`, with
the value `0` at `x = ∞`. -/
theorem ereal_exp_neg_coe (x : ℝ≥0∞) :
    EReal.exp (-(x : EReal)) = if x = ∞ then 0 else ENNReal.ofReal (Real.exp (-x.toReal)) := by
  by_cases hx : x = ∞
  · subst hx
    norm_num
  · simp only [hx, ↓reduceIte]
    have htop : (x : EReal) ≠ ⊤ := by simpa using hx
    have hbot : (x : EReal) ≠ ⊥ := by simp
    have hxE : (x : EReal) = ((x.toReal : ℝ) : EReal) := by
      calc (x : EReal) = (((x : EReal).toReal : ℝ) : EReal) := (EReal.coe_toReal htop hbot).symm
        _ = ((x.toReal : ℝ) : EReal) := by rw [EReal.toReal_coe_ennreal]
    rw [hxE, ← EReal.coe_neg, EReal.exp_coe]

/-! ### Ladder laws -/

section Checks

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace S]

/-- Check of `ladderLaw`: the mass of `B` is the probability that the first ladder time `T` is
finite and that the pair `(T, X_T)` is in `B`. -/
theorem ladderLaw_apply {r : S → S → Prop} (hr : MeasurableSet {p : S × S | r p.1 p.2}) {X : ℕ → Ω → S}
    (hX : ∀ n, AEMeasurable (X n) P) {B : Set (ℕ × S)} (hB : MeasurableSet B) :
    ladderLaw r X P B = P {ω | ladderTime r (fun k ↦ X k ω) 1 < ⊤ ∧
      ((ladderTime r (fun k ↦ X k ω) 1).toNat, X (ladderTime r (fun k ↦ X k ω) 1).toNat ω) ∈ B} := by
  classical
  set E : Set Ω := {ω | ladderTime r (fun k ↦ X k ω) 1 < ⊤} with hE
  set f : Ω → ℕ × S := fun ω => ((ladderTime r (fun k ↦ X k ω) 1).toNat,
    X (ladderTime r (fun k ↦ X k ω) 1).toNat ω) with hf
  let Y : ℕ → Ω → S := fun n => (hX n).mk (X n)
  have hYmeas : ∀ n, Measurable (Y n) := fun n => (hX n).measurable_mk
  have hYeq : ∀ n, X n =ᵐ[P] Y n := fun n => (hX n).ae_eq_mk
  have hYeq_all : ∀ᵐ ω ∂P, ∀ n, X n ω = Y n ω := ae_all_iff.mpr hYeq
  set g : Ω → ℕ × S := fun ω => ((ladderTime r (fun k ↦ Y k ω) 1).toNat,
    Y (ladderTime r (fun k ↦ Y k ω) 1).toNat ω) with hg
  have hgmeas : Measurable g := measurable_ladderTime_one_prodMk_apply hr hYmeas
  have hfg : ∀ᵐ ω ∂P, f ω = g ω := by
    filter_upwards [hYeq_all] with ω hω
    have hT : ladderTime r (fun k ↦ X k ω) 1 = ladderTime r (fun k ↦ Y k ω) 1 := by
      congr 1
      funext k
      exact hω k
    simp only [hf, hg, hT]
    rw [hω (ladderTime r (fun k ↦ Y k ω) 1).toNat]
  have hfg_restrict : f =ᵐ[P.restrict E] g := ae_mono Measure.restrict_le_self hfg
  have hf_ae : AEMeasurable f (P.restrict E) := (aemeasurable_congr hfg_restrict).2 hgmeas.aemeasurable
  unfold ladderLaw
  change ((P.restrict E).map f) B = P {ω | ω ∈ E ∧ f ω ∈ B}
  rw [Measure.map_apply_of_aemeasurable hf_ae hB]
  rw [Measure.restrict_apply₀ (hf_ae.nullMeasurableSet_preimage hB)]
  congr 1
  ext ω
  simp [Set.mem_inter_iff, and_comm]

/-- [kallenberg2021], before Theorem 12.16: the measures `χ_n^±` and `ψ_n^±`. The part of the law at
time `n` gives to `B` the probability that the first ladder time is `n` and that `X n ∈ B`. -/
theorem ladderLaw_singleton_prod {r : S → S → Prop} (hr : MeasurableSet {p : S × S | r p.1 p.2}) {X : ℕ → Ω → S}
    (hX : ∀ n, AEMeasurable (X n) P) (n : ℕ) {B : Set S} (hB : MeasurableSet B) :
    ladderLaw r X P ({n} ×ˢ B) = P {ω | ladderTime r (fun k ↦ X k ω) 1 = n ∧ X n ω ∈ B} := by
  rw [ladderLaw_apply hr hX ((measurableSet_singleton n).prod hB)]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hT, hto, hmem⟩
    have hTeq : ladderTime r (fun k ↦ X k ω) 1 = (n : ℕ∞) := by
      have h := ENat.natCast_toNat (ne_of_lt hT)
      rw [hto] at h
      exact h.symm
    exact ⟨hTeq, hto ▸ hmem⟩
  · rintro ⟨hTeq, hmem⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hTeq]
      exact ENat.natCast_lt_top n
    · rw [hTeq, ENat.toNat_natCast]
    · rw [hTeq, ENat.toNat_natCast]
      exact hmem

/-- Check of `ladderLaw`: its total mass is the probability that the first ladder time is finite. -/
theorem ladderLaw_univ {r : S → S → Prop} (hr : MeasurableSet {p : S × S | r p.1 p.2}) {X : ℕ → Ω → S}
    (hX : ∀ n, AEMeasurable (X n) P) :
    ladderLaw r X P Set.univ = P {ω | ladderTime r (fun k ↦ X k ω) 1 < ⊤} := by
  rw [ladderLaw_apply hr hX MeasurableSet.univ]
  simp

/-- Check of `firstZeroAfterPosLaw`: its mass at `n`. -/
theorem firstZeroAfterPosLaw_singleton (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ) :
    firstZeroAfterPosLaw X P {n} = P {ω | 0 < n ∧ (∀ k, 0 < k → k < n → 0 < X k ω) ∧ X n ω = 0} := by
  unfold firstZeroAfterPosLaw
  rw [Measure.sum_apply _ (measurableSet_singleton n)]
  rw [tsum_eq_single n]
  · simp
  · intro m hm
    simp [hm]

end Checks

end Kallenberg.Internal.Renewal
