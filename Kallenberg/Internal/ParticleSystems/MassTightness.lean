/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.ArrayLaws
public import Kallenberg.ParticleSystems.TransformLaws
public import Kallenberg.ParticleSystems.PoissonSuperpositions
public import Kallenberg.Internal.ParticleSystems.MassComparison
public import Mathlib.Data.List.TFAE
import Kallenberg.Measure.Localized
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Auxiliary results: Tight masses and finiteness of the director

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.DissipativeTransforms`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.ParticleSystems

namespace MassTightness

/-- The directing random measure `η ν` of a sub-Markov transform is a random measure. -/
theorem director {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Measure S} {Y : Ω → Measure T} {ν : Kernel T S}
    (h : IsSubMarkovTransform X Y ν P) :
    IsRandomMeasure (fun ω ↦ (Y ω).bind ν) P := by
  constructor
  · exact (Measure.measurable_bind' ν.measurable).comp h.source.measurable
  · have hmeas : Measurable fun ω ↦ (Y ω).bind ν :=
      (Measure.measurable_bind' ν.measurable).comp h.source.measurable
    have hseq : ∀ᵐ ω ∂P, ∀ m : ℕ, ((Y ω).bind ν) (LocalizedSpace.seq S m) < ∞ := by
      rw [ae_all_iff]
      intro m
      let A : Set S := LocalizedSpace.seq S m
      have hA : MeasurableSet A := LocalizedSpace.measurableSet_seq m
      have hAb : Bornology.IsBounded A := LocalizedSpace.isBounded_seq m
      let t : ℕ → ℝ≥0∞ := fun k ↦ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
      have ht_one : ∀ k, t k ≤ 1 := fun k ↦
        ENNReal.inv_le_one.2 (by exact_mod_cast Nat.le_add_left 1 k)
      have ht_inv_ne_zero : ∀ k, t k ≠ 0 := fun k ↦
        ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
      have htend : Tendsto t atTop (𝓝 0) :=
        ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      -- The truncations of `X` tend to zero.
      have hXtrunc : Tendsto (fun k ↦ MassComparison.trunc P X A (t k)) atTop (𝓝 0) := by
        have hF_meas : ∀ k, Measurable fun ω ↦ min (t k * X ω A) 1 := fun k ↦
          ((measurable_const.mul ((Measure.measurable_coe hA).comp h.target.measurable)).min measurable_const)
        have h_bound : ∀ k, (fun ω ↦ min (t k * X ω A) 1) ≤ᵐ[P] fun _ ↦ (1 : ℝ≥0∞) :=
          fun _ ↦ Eventually.of_forall fun ω ↦ min_le_right _ _
        have h_fin : (∫⁻ _, (1 : ℝ≥0∞) ∂P) ≠ ∞ := by simp
        have h_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ min (t k * X ω A) 1) atTop (𝓝 0) := by
          filter_upwards [h.target.ae_isBoundedlyFinite] with ω hω
          have hωA : X ω A < ∞ := hω.measure_lt_top_of_isBounded hAb
          have hmul : Tendsto (fun k ↦ t k * X ω A) atTop (𝓝 (0 * X ω A)) :=
            ENNReal.Tendsto.mul_const htend (Or.inr hωA.ne)
          have hmul' : Tendsto (fun k ↦ t k * X ω A) atTop (𝓝 0) := by
            simpa using hmul
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul'
            (fun _ ↦ zero_le) fun k ↦ min_le_left _ _
        have hmain := tendsto_lintegral_of_dominated_convergence (F := fun k ω ↦ min (t k * X ω A) 1)
          (f := fun _ ↦ 0) (bound := fun _ ↦ 1) hF_meas h_bound h_fin h_lim
        simpa [MassComparison.trunc] using hmain
      -- By `scatter`, the truncations of the direct image are squeezed to zero.
      have hDtrunc : Tendsto (fun k ↦ MassComparison.trunc P (fun ω ↦ (Y ω).bind ν) A (t k)) atTop (𝓝 0) := by
        have h4 : Tendsto (fun k ↦ 4 * MassComparison.trunc P X A (t k)) atTop (𝓝 0) := by
          have := ENNReal.Tendsto.const_mul hXtrunc (Or.inr (by simp : (4 : ℝ≥0∞) ≠ ∞))
          simpa using this
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4
          (fun _ ↦ zero_le) ?_
        intro k
        exact (MassComparison.scatter h hA (ht_one k)).2
      -- The probability of infinite mass is bounded by every truncation.
      have hS : MeasurableSet {ω : Ω | ((Y ω).bind ν) A = ∞} := by
        exact ((Measure.measurable_coe hA).comp hmeas) (measurableSet_singleton ∞)
      have hbound : ∀ k, P {ω : Ω | ((Y ω).bind ν) A = ∞} ≤
          MassComparison.trunc P (fun ω ↦ (Y ω).bind ν) A (t k) := by
        intro k
        rw [← lintegral_indicator_one hS]
        refine lintegral_mono fun ω ↦ ?_
        by_cases hω : ((Y ω).bind ν) A = ∞
        · have hmem : ω ∈ {ω : Ω | ((Y ω).bind ν) A = ∞} := hω
          rw [Set.indicator_of_mem hmem]
          have hpos : t k ≠ 0 := ht_inv_ne_zero k
          have hmul : t k * ((Y ω).bind ν) A = ∞ := by
            rw [hω, ENNReal.mul_top hpos]
          rw [hmul, min_eq_right le_top]
          simp
        · have hmem : ω ∉ {ω : Ω | ((Y ω).bind ν) A = ∞} := hω
          rw [Set.indicator_of_notMem hmem]
          exact zero_le
      have hprob0 : P {ω : Ω | ((Y ω).bind ν) A = ∞} = 0 :=
        le_antisymm (ge_of_tendsto' hDtrunc hbound) zero_le
      have hfin : ∀ᵐ ω ∂P, ((Y ω).bind ν) A < ∞ := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hprob0] with ω hω
        exact lt_top_iff_ne_top.2 hω
      exact hfin
    exact hseq.mono fun ω hω ↦ Measure.isBoundedlyFinite_iff_seq.2 hω

end MassTightness

section Truncation

variable {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]

private lemma inv_succ_le_one (k : ℕ) : (((k + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ 1 :=
  ENNReal.inv_le_one.2 (by exact_mod_cast Nat.le_add_left 1 k)

private lemma tendsto_iSup_trunc_of_tendsto_iSup_measure_lt
    {S : Type*} [MeasurableSpace S] {X : ∀ i, Ω i → Measure S} (hX : ∀ i, Measurable (X i))
    {A : Set S} (hA : MeasurableSet A)
    (h : Tendsto (fun r : ℝ≥0 ↦ ⨆ i, P i {ω | (r : ℝ≥0∞) < X i ω A}) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ ⨆ i, MassComparison.trunc (P i) (X i) A (((k + 1 : ℕ) : ℝ≥0∞)⁻¹))
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨R, hR⟩ := ENNReal.tendsto_atTop_zero.1 h (ε / 2) (ENNReal.half_pos hε.ne')
  have hCR : (⨆ i, P i {ω | (R : ℝ≥0∞) < X i ω A}) ≤ ε / 2 := hR R le_rfl
  have htendR : Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ≥0∞)⁻¹) * (R : ℝ≥0∞)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ≥0∞)⁻¹)) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr (by simp : (R : ℝ≥0∞) ≠ ∞))
    simpa using h2
  obtain ⟨K, hK⟩ := ENNReal.tendsto_atTop_zero.1 htendR (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨K, fun k hk ↦ ?_⟩
  let t : ℝ≥0∞ := ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hmeasSet : ∀ i, MeasurableSet {ω : Ω i | (R : ℝ≥0∞) < X i ω A} := fun i ↦
    ((Measure.measurable_coe hA).comp (hX i)) measurableSet_Ioi
  have hpoint : ∀ i (ω : Ω i),
      min (t * X i ω A) 1 ≤ t * (R : ℝ≥0∞) +
        ({ω : Ω i | (R : ℝ≥0∞) < X i ω A}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) := by
    intro i ω
    by_cases hx : (R : ℝ≥0∞) < X i ω A
    · have hmem : ω ∈ {ω : Ω i | (R : ℝ≥0∞) < X i ω A} := hx
      rw [Set.indicator_of_mem hmem]
      calc min (t * X i ω A) 1 ≤ 1 := min_le_right _ _
        _ ≤ t * (R : ℝ≥0∞) + 1 := le_add_self
    · have hmem : ω ∉ {ω : Ω i | (R : ℝ≥0∞) < X i ω A} := hx
      rw [Set.indicator_of_notMem hmem, add_zero]
      have hxR : X i ω A ≤ (R : ℝ≥0∞) := le_of_not_gt hx
      calc min (t * X i ω A) 1 ≤ t * X i ω A := min_le_left _ _
        _ ≤ t * R := by gcongr
  have htrunc : ∀ i, MassComparison.trunc (P i) (X i) A t ≤
      t * (R : ℝ≥0∞) + P i {ω : Ω i | (R : ℝ≥0∞) < X i ω A} := by
    intro i
    calc MassComparison.trunc (P i) (X i) A t
        = ∫⁻ ω, min (t * X i ω A) 1 ∂P i := rfl
      _ ≤ ∫⁻ ω, (t * (R : ℝ≥0∞) +
            {ω : Ω i | (R : ℝ≥0∞) < X i ω A}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) ∂P i :=
            lintegral_mono (hpoint i)
      _ = t * (R : ℝ≥0∞) + P i {ω : Ω i | (R : ℝ≥0∞) < X i ω A} := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_indicator_const (hmeasSet i) 1, one_mul]
  calc (⨆ i, MassComparison.trunc (P i) (X i) A t)
      ≤ t * (R : ℝ≥0∞) + (⨆ i, P i {ω : Ω i | (R : ℝ≥0∞) < X i ω A}) := by
        refine iSup_le fun i ↦ ?_
        exact (htrunc i).trans
          (add_le_add_right (le_iSup (fun j ↦ P j {ω : Ω j | (R : ℝ≥0∞) < X j ω A}) i) _)
    _ ≤ ε / 2 + ε / 2 := add_le_add (hK k hk) hCR
    _ = ε := ENNReal.add_halves ε

omit [∀ (i : ι), IsProbabilityMeasure (P i)] in
private lemma tendsto_iSup_measure_lt_of_tendsto_iSup_trunc
    {S : Type*} [MeasurableSpace S] {X : ∀ i, Ω i → Measure S} (hX : ∀ i, Measurable (X i))
    {A : Set S} (hA : MeasurableSet A)
    (h : Tendsto (fun k : ℕ ↦ ⨆ i, MassComparison.trunc (P i) (X i) A (((k + 1 : ℕ) : ℝ≥0∞)⁻¹))
      atTop (𝓝 0)) :
    Tendsto (fun r : ℝ≥0 ↦ ⨆ i, P i {ω | (r : ℝ≥0∞) < X i ω A}) atTop (𝓝 0) := by
  have hanti : Antitone (fun r : ℝ≥0 ↦ ⨆ i, P i {ω | (r : ℝ≥0∞) < X i ω A}) := by
    intro r s hrs
    refine iSup_mono fun i ↦ ?_
    refine measure_mono fun ω hω ↦ ?_
    exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 hrs) hω
  rw [ENNReal.tendsto_atTop_zero_iff_le_of_antitone hanti]
  intro ε hε
  obtain ⟨k, hk⟩ := ENNReal.tendsto_atTop_zero.1 h ε hε
  refine ⟨(k + 1 : ℝ≥0), ?_⟩
  let r : ℝ≥0 := (k + 1 : ℝ≥0)
  let t : ℝ≥0∞ := ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hr_cast : (r : ℝ≥0∞) = ((k + 1 : ℕ) : ℝ≥0∞) := by
    dsimp [r]
    norm_num
  have hmeasSet : ∀ i, MeasurableSet {ω : Ω i | (r : ℝ≥0∞) < X i ω A} := fun i ↦
    ((Measure.measurable_coe hA).comp (hX i)) measurableSet_Ioi
  have hpoint : ∀ i (ω : Ω i),
      {ω : Ω i | (r : ℝ≥0∞) < X i ω A}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ≤
        min (t * X i ω A) 1 := by
    intro i ω
    by_cases hω : (r : ℝ≥0∞) < X i ω A
    · have hmem : ω ∈ {ω : Ω i | (r : ℝ≥0∞) < X i ω A} := hω
      rw [Set.indicator_of_mem hmem]
      have hlt : ((k + 1 : ℕ) : ℝ≥0∞) < X i ω A := by
        rwa [← hr_cast]
      have hpos : ((k + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have htop : ((k + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
      have h1 : (1 : ℝ≥0∞) ≤ t * X i ω A := by
        calc (1 : ℝ≥0∞) = t * ((k + 1 : ℕ) : ℝ≥0∞) := (ENNReal.inv_mul_cancel hpos htop).symm
          _ ≤ t * X i ω A := by gcongr
      exact (min_eq_right h1).ge
    · have hmem : ω ∉ {ω : Ω i | (r : ℝ≥0∞) < X i ω A} := hω
      rw [Set.indicator_of_notMem hmem]
      exact zero_le
  have hle : ∀ i, P i {ω : Ω i | (r : ℝ≥0∞) < X i ω A} ≤ MassComparison.trunc (P i) (X i) A t := by
    intro i
    calc P i {ω : Ω i | (r : ℝ≥0∞) < X i ω A}
        = ∫⁻ ω, {ω : Ω i | (r : ℝ≥0∞) < X i ω A}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P i :=
            (by rw [lintegral_indicator_const (hmeasSet i) 1, one_mul])
      _ ≤ ∫⁻ ω, min (t * X i ω A) 1 ∂P i := lintegral_mono (hpoint i)
  calc (⨆ i, P i {ω : Ω i | (r : ℝ≥0∞) < X i ω A})
      ≤ ⨆ i, MassComparison.trunc (P i) (X i) A t := iSup_mono hle
    _ ≤ ε := hk k le_rfl

private lemma hasTightBoundedMasses_iff_tendsto_iSup_trunc
    {S : Type*} [MeasurableSpace S] [Bornology S] {X : ∀ i, Ω i → Measure S}
    (hX : ∀ i, Measurable (X i)) :
    HasTightBoundedMasses X P ↔
      ∀ A, MeasurableSet A → Bornology.IsBounded A →
        Tendsto (fun k : ℕ ↦ ⨆ i, MassComparison.trunc (P i) (X i) A (((k + 1 : ℕ) : ℝ≥0∞)⁻¹))
          atTop (𝓝 0) := by
  constructor
  · intro h A hA hAb
    exact tendsto_iSup_trunc_of_tendsto_iSup_measure_lt hX hA (h A hA hAb)
  · intro h A hA hAb
    exact tendsto_iSup_measure_lt_of_tendsto_iSup_trunc hX hA (h A hA hAb)

private lemma tendsto_iSup_trunc_iff_of_le_le {f g : ℕ → ℝ≥0∞}
    (hle1 : ∀ k, f k ≤ g k) (hle2 : ∀ k, g k ≤ 4 * f k) :
    Tendsto f atTop (𝓝 0) ↔ Tendsto g atTop (𝓝 0) := by
  constructor
  · intro hf
    have h4 : Tendsto (fun k ↦ 4 * f k) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul hf (Or.inr (by simp : (4 : ℝ≥0∞) ≠ ∞))
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ ↦ zero_le) hle2
  · intro hg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ ↦ zero_le) hle1

end Truncation

private lemma trunc_eq_of_identDistrib {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {S : Type*} [MeasurableSpace S] {P : Measure Ω} {P' : Measure Ω'}
    {f : Ω' → Measure S} {g : Ω → Measure S} (h : IdentDistrib f g P' P)
    (hf : Measurable f) (hg : Measurable g) {A : Set S} (hA : MeasurableSet A) (t : ℝ≥0∞) :
    MassComparison.trunc P' f A t = MassComparison.trunc P g A t := by
  unfold MassComparison.trunc
  have hφ : Measurable fun μ : Measure S ↦ min (t * μ A) 1 :=
    (measurable_const.mul (Measure.measurable_coe hA)).min measurable_const
  calc ∫⁻ ω', min (t * f ω' A) 1 ∂P'
      = ∫⁻ ω', (fun μ : Measure S ↦ min (t * μ A) 1) (f ω') ∂P' := rfl
    _ = ∫⁻ μ, min (t * μ A) 1 ∂(P'.map f) := (lintegral_map hφ hf).symm
    _ = ∫⁻ μ, min (t * μ A) 1 ∂(P.map g) := by rw [h.map_eq]
    _ = ∫⁻ ω, (fun μ : Measure S ↦ min (t * μ A) 1) (g ω) ∂P := lintegral_map hφ hg
    _ = ∫⁻ ω, min (t * g ω A) 1 ∂P := rfl

/-- [kallenberg2021], Lemma 30.6 (i), for the masses of bounded sets: let `ξ_i` be a `ν_i`-transform
of the point process `η_i`, and `ζ_i` a Cox process directed by a random measure `θ_i` with the law
of `η_i ν_i`. Then the masses of `(ξ_i)`, of `(ζ_i)` and of `(η_i ν_i)` are simultaneously tight on
the bounded measurable sets. The kernels need not be dissipative, and the index set is arbitrary.
The processes `ζ_i` may live on other probability spaces than the `ξ_i`. -/
theorem hasTightBoundedMasses_tfae_of_isSubMarkovTransform
    {T : Type*} [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]
    {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {Ω' : ι → Type*} {m' : ∀ i, MeasurableSpace (Ω' i)}
    {P' : ∀ i, Measure (Ω' i)} [∀ i, IsProbabilityMeasure (P' i)]
    {ν : ι → Kernel T S} {ξ : ∀ i, Ω i → Measure S} {η : ∀ i, Ω i → Measure T}
    (hξ : ∀ i, IsSubMarkovTransform (ξ i) (η i) (ν i) (P i))
    {ζ θ : ∀ i, Ω' i → Measure S}
    (hζ : ∀ i, IsCoxProcess (ζ i) (θ i) (P' i))
    (hθ : ∀ i, IdentDistrib (θ i) (fun ω ↦ (η i ω).bind (ν i)) (P' i) (P i)) :
    List.TFAE [
      HasTightBoundedMasses ξ P,
      HasTightBoundedMasses ζ P',
      HasTightBoundedMasses (fun i ω ↦ (η i ω).bind (ν i)) P] := by
  let D : ∀ i, Ω i → Measure S := fun i ω ↦ (η i ω).bind (ν i)
  have hξ_meas : ∀ i, Measurable (ξ i) := fun i ↦ (hξ i).target.measurable
  have hD_meas : ∀ i, Measurable (D i) := fun i ↦ (MassTightness.director (hξ i)).measurable
  have hζ_meas : ∀ i, Measurable (ζ i) := fun i ↦ (hζ i).measurable
  have hθ_meas : ∀ i, Measurable (θ i) := fun i ↦ (hζ i).directing.measurable
  have hξD : HasTightBoundedMasses ξ P ↔ HasTightBoundedMasses D P := by
    rw [hasTightBoundedMasses_iff_tendsto_iSup_trunc (X := ξ) hξ_meas,
      hasTightBoundedMasses_iff_tendsto_iSup_trunc (X := D) hD_meas]
    constructor
    · intro h A hA hAb
      refine (tendsto_iSup_trunc_iff_of_le_le ?_ ?_).1 (h A hA hAb)
      · intro k
        refine iSup_le fun i ↦ ?_
        have hsc := MassComparison.scatter (hξ i) hA (inv_succ_le_one k)
        exact hsc.1.trans
          (le_iSup (fun j ↦ MassComparison.trunc (P j) (D j) A (((k + 1 : ℕ) : ℝ≥0∞)⁻¹)) i)
      · intro k
        refine iSup_le fun i ↦ ?_
        have hsc := MassComparison.scatter (hξ i) hA (inv_succ_le_one k)
        exact hsc.2.trans (mul_le_mul_right
          (le_iSup (fun j ↦ MassComparison.trunc (P j) (ξ j) A (((k + 1 : ℕ) : ℝ≥0∞)⁻¹)) i) 4)
    · intro h A hA hAb
      refine (tendsto_iSup_trunc_iff_of_le_le ?_ ?_).2 (h A hA hAb)
      · intro k
        refine iSup_le fun i ↦ ?_
        have hsc := MassComparison.scatter (hξ i) hA (inv_succ_le_one k)
        exact hsc.1.trans
          (le_iSup (fun j ↦ MassComparison.trunc (P j) (D j) A (((k + 1 : ℕ) : ℝ≥0∞)⁻¹)) i)
      · intro k
        refine iSup_le fun i ↦ ?_
        have hsc := MassComparison.scatter (hξ i) hA (inv_succ_le_one k)
        exact hsc.2.trans (mul_le_mul_right
          (le_iSup (fun j ↦ MassComparison.trunc (P j) (ξ j) A (((k + 1 : ℕ) : ℝ≥0∞)⁻¹)) i) 4)
  have hDζ : HasTightBoundedMasses D P ↔ HasTightBoundedMasses ζ P' := by
    rw [hasTightBoundedMasses_iff_tendsto_iSup_trunc (X := D) hD_meas,
      hasTightBoundedMasses_iff_tendsto_iSup_trunc (X := ζ) hζ_meas]
    constructor
    · intro h A hA hAb
      refine (tendsto_iSup_trunc_iff_of_le_le
        (f := fun k ↦ ⨆ i, MassComparison.trunc (P' i) (ζ i) A (((k + 1 : ℕ) : ℝ≥0∞)⁻¹))
        (g := fun k ↦ ⨆ i, MassComparison.trunc (P i) (D i) A (((k + 1 : ℕ) : ℝ≥0∞)⁻¹)) ?_ ?_).2
        (h A hA hAb)
      · intro k
        refine iSup_le fun i ↦ ?_
        have h1 := (MassComparison.cox (hζ i) hA (inv_succ_le_one k)).1
        have h2 := trunc_eq_of_identDistrib (hθ i) (hθ_meas i) (hD_meas i) hA (((k + 1 : ℕ) : ℝ≥0∞)⁻¹)
        exact h1.trans (h2.le.trans
          (le_iSup (fun j ↦ MassComparison.trunc (P j) (D j) A (((k + 1 : ℕ) : ℝ≥0∞)⁻¹)) i))
      · intro k
        refine iSup_le fun i ↦ ?_
        have h1 := (MassComparison.cox (hζ i) hA (inv_succ_le_one k)).2
        have h2 := trunc_eq_of_identDistrib (hθ i) (hθ_meas i) (hD_meas i) hA (((k + 1 : ℕ) : ℝ≥0∞)⁻¹)
        exact h2.ge.trans (h1.trans (mul_le_mul_right
          (le_iSup (fun j ↦ MassComparison.trunc (P' j) (ζ j) A (((k + 1 : ℕ) : ℝ≥0∞)⁻¹)) i) 4))
    · intro h A hA hAb
      refine (tendsto_iSup_trunc_iff_of_le_le
        (f := fun k ↦ ⨆ i, MassComparison.trunc (P' i) (ζ i) A (((k + 1 : ℕ) : ℝ≥0∞)⁻¹))
        (g := fun k ↦ ⨆ i, MassComparison.trunc (P i) (D i) A (((k + 1 : ℕ) : ℝ≥0∞)⁻¹)) ?_ ?_).1
        (h A hA hAb)
      · intro k
        refine iSup_le fun i ↦ ?_
        have h1 := (MassComparison.cox (hζ i) hA (inv_succ_le_one k)).1
        have h2 := trunc_eq_of_identDistrib (hθ i) (hθ_meas i) (hD_meas i) hA (((k + 1 : ℕ) : ℝ≥0∞)⁻¹)
        exact h1.trans (h2.le.trans
          (le_iSup (fun j ↦ MassComparison.trunc (P j) (D j) A (((k + 1 : ℕ) : ℝ≥0∞)⁻¹)) i))
      · intro k
        refine iSup_le fun i ↦ ?_
        have h1 := (MassComparison.cox (hζ i) hA (inv_succ_le_one k)).2
        have h2 := trunc_eq_of_identDistrib (hθ i) (hθ_meas i) (hD_meas i) hA (((k + 1 : ℕ) : ℝ≥0∞)⁻¹)
        exact h2.ge.trans (h1.trans (mul_le_mul_right
          (le_iSup (fun j ↦ MassComparison.trunc (P' j) (ζ j) A (((k + 1 : ℕ) : ℝ≥0∞)⁻¹)) i) 4))
  have hξζ : HasTightBoundedMasses ξ P ↔ HasTightBoundedMasses ζ P' := hξD.trans hDζ
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact Iff.rfl
  · exact hξζ
  · exact hξD
  · exact hξζ.symm
  · exact Iff.rfl
  · exact hDζ.symm
  · exact hξD.symm
  · exact hDζ
  · exact Iff.rfl

namespace MassTightness

/-- [kallenberg2021], Lemma 30.6 (i), for the masses of bounded sets: let `ξ_i` be a `ν_i`-transform
of the point process `η_i`, and `ζ_i` a Cox process directed by a random measure `θ_i` with the law
of `η_i ν_i`. Then the masses of `(ξ_i)`, of `(ζ_i)` and of `(η_i ν_i)` are simultaneously tight on
the bounded measurable sets. The kernels need not be dissipative, and the index set is arbitrary.
The processes `ζ_i` may live on other probability spaces than the `ξ_i`. -/
theorem hasTightBoundedMasses_tfae_of_isSubMarkovTransform
    {T : Type*} [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]
    {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {Ω' : ι → Type*} {m' : ∀ i, MeasurableSpace (Ω' i)}
    {P' : ∀ i, Measure (Ω' i)} [∀ i, IsProbabilityMeasure (P' i)]
    {ν : ι → Kernel T S} {ξ : ∀ i, Ω i → Measure S} {η : ∀ i, Ω i → Measure T}
    (hξ : ∀ i, IsSubMarkovTransform (ξ i) (η i) (ν i) (P i))
    {ζ θ : ∀ i, Ω' i → Measure S}
    (hζ : ∀ i, IsCoxProcess (ζ i) (θ i) (P' i))
    (hθ : ∀ i, IdentDistrib (θ i) (fun ω ↦ (η i ω).bind (ν i)) (P' i) (P i)) :
    List.TFAE [
      HasTightBoundedMasses ξ P,
      HasTightBoundedMasses ζ P',
      HasTightBoundedMasses (fun i ω ↦ (η i ω).bind (ν i)) P] :=
  Kallenberg.Internal.ParticleSystems.hasTightBoundedMasses_tfae_of_isSubMarkovTransform hξ hζ hθ

end MassTightness

end Kallenberg.Internal.ParticleSystems
