/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.CompoundCampbellSigmaFiniteness

/-! # Finiteness of the Gibbs kernel

Proof of Lemma 31.14 of [kallenberg2021], stated in `Kallenberg.PalmMeasures.GibbsKernels`. The
Gibbs kernel is bounded by the compound Campbell measure, so each almost sure property follows from
a property of the removed and remaining points. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
  {ξ : Ω → Measure S} {G : Kernel (BoundedlyFiniteMeasure S) (BoundedlyFiniteMeasure S)}

omit [StandardBorelSpace S] in
/-- The integral inequality defining a Gibbs kernel, in the form of an upper bound by the
compound Campbell measure. -/
private theorem lintegral_gibbsKernel_le_compoundCampbell
    (hξ : IsPointProcess ξ P) (hG : IsGibbsKernel G ξ P)
    {F : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, ∫⁻ μ, F ((ξ ω).boundedlyFiniteVersion, μ) ∂(G (ξ ω).boundedlyFiniteVersion) ∂P ≤
      ∫⁻ z, F (z.2, z.1) ∂(compoundCampbellMeasure ξ P) := by
  let v : Ω → BoundedlyFiniteMeasure S := fun ω ↦ (ξ ω).boundedlyFiniteVersion
  have hv : Measurable v :=
    Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable
  have : SFinite (P.map v) := hG.sFinite
  have : IsSFiniteKernel G := hG.isSFiniteKernel
  have hint : Measurable fun ν₀ : BoundedlyFiniteMeasure S ↦
      ∫⁻ μ, F (ν₀, μ) ∂(G ν₀) := hF.lintegral_kernel_prod_right' (κ := G)
  calc
    ∫⁻ ω, ∫⁻ μ, F (v ω, μ) ∂(G (v ω)) ∂P
        = ∫⁻ ν₀, ∫⁻ μ, F (ν₀, μ) ∂(G ν₀) ∂(P.map v) := by
          rw [lintegral_map hint hv]
    _ = ∫⁻ z, F z ∂((P.map v) ⊗ₘ G) := (Measure.lintegral_compProd hF).symm
    _ ≤ ∫⁻ z, F z ∂((compoundCampbellMeasure ξ P).map Prod.swap) :=
          lintegral_mono' hG.compProd_le le_rfl
    _ = ∫⁻ z, F (z.2, z.1) ∂(compoundCampbellMeasure ξ P) := by
          rw [lintegral_map hF measurable_swap]
          rfl

/-- The measurable set of boundedly finite measures with infinite total mass. -/
private def infiniteTotalMass (S : Type*) [MeasurableSpace S] [Bornology S] :
    Set (BoundedlyFiniteMeasure S) :=
  {μ | (μ : Measure S) Set.univ = ∞}

omit [StandardBorelSpace S] in
/-- The set of boundedly finite measures with infinite total mass is measurable. -/
private theorem measurableSet_infiniteTotalMass :
    MeasurableSet (infiniteTotalMass S) :=
  ((Measure.measurable_coe MeasurableSet.univ).comp
    BoundedlyFiniteMeasure.measurableEmbedding_val.measurable) (measurableSet_singleton ∞)

/-- The measurable set of boundedly finite measures whose restriction to `K` has mass `n` and
whose mass outside `K` is zero. -/
private def massOnSeqAndZeroCompl (K : Set S) (n : ℕ) :
    Set (BoundedlyFiniteMeasure S) :=
  {μ | (μ : Measure S) K = n ∧ (μ : Measure S) Kᶜ = 0}

omit [StandardBorelSpace S] in
/-- `massOnSeqAndZeroCompl K n` is measurable when `K` is measurable. -/
private theorem measurableSet_massOnSeqAndZeroCompl {K : Set S} (hK : MeasurableSet K) (n : ℕ) :
    MeasurableSet (massOnSeqAndZeroCompl (S := S) K n) := by
  have hval : Measurable fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S) :=
    BoundedlyFiniteMeasure.measurableEmbedding_val.measurable
  exact (((Measure.measurable_coe hK).comp hval) (measurableSet_singleton (n : ℝ≥0∞))).inter
    (((Measure.measurable_coe hK.compl).comp hval) (measurableSet_singleton 0))

/-- Almost surely, a Gibbs kernel gives no mass to the measures with infinite total mass. -/
private theorem ae_gibbsKernel_infiniteTotalMass_eq_zero
    (hξ : IsPointProcess ξ P) (hG : IsGibbsKernel G ξ P) :
    ∀ᵐ ω ∂P, G (ξ ω).boundedlyFiniteVersion (infiniteTotalMass S) = 0 := by
  let A : Set (BoundedlyFiniteMeasure S) := infiniteTotalMass S
  have hA : MeasurableSet A := measurableSet_infiniteTotalMass
  let F : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S → ℝ≥0∞ :=
    {z | (z.2 : Measure S) Set.univ = ∞}.indicator 1
  have hFset : MeasurableSet {z : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S |
      (z.2 : Measure S) Set.univ = ∞} :=
    ((Measure.measurable_coe MeasurableSet.univ).comp
      (BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.comp measurable_snd))
      (measurableSet_singleton ∞)
  have hF : Measurable F := measurable_const.indicator hFset
  have hle := lintegral_gibbsKernel_le_compoundCampbell hξ hG hF
  have hL : ∫⁻ ω, ∫⁻ μ, F ((ξ ω).boundedlyFiniteVersion, μ)
      ∂(G (ξ ω).boundedlyFiniteVersion) ∂P =
      ∫⁻ ω, G (ξ ω).boundedlyFiniteVersion A ∂P := by
    refine lintegral_congr fun ω ↦ ?_
    change ∫⁻ μ, A.indicator 1 μ ∂(G (ξ ω).boundedlyFiniteVersion) =
      G (ξ ω).boundedlyFiniteVersion A
    rw [lintegral_indicator_one hA]
  have hRset : MeasurableSet {z : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S |
      (z.1 : Measure S) Set.univ = ∞} :=
    ((Measure.measurable_coe MeasurableSet.univ).comp
      (BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.comp measurable_fst))
      (measurableSet_singleton ∞)
  have hR : ∫⁻ z, F (z.2, z.1) ∂(compoundCampbellMeasure ξ P) = 0 := by
    have hzero : compoundCampbellMeasure ξ P
        {z : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S |
          (z.1 : Measure S) Set.univ = ∞} = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [ae_compoundCampbellMeasure_isPointMeasure hξ] with z hz
      exact hz.2.2.ne
    have hfun : (fun z : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S ↦ F (z.2, z.1)) =
        {z : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S |
          (z.1 : Measure S) Set.univ = ∞}.indicator 1 := by
      funext z
      rfl
    rw [hfun, lintegral_indicator_one hRset]
    exact hzero
  have hzero : ∫⁻ ω, G (ξ ω).boundedlyFiniteVersion A ∂P = 0 := by
    refine le_antisymm ?_ zero_le
    rw [← hL, ← hR]
    exact hle
  have hmeas : Measurable fun ω ↦ G (ξ ω).boundedlyFiniteVersion A :=
    (Kernel.measurable_coe G hA).comp
      (Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable)
  exact (lintegral_eq_zero_iff hmeas).1 hzero

omit [Bornology S] [LocalizedSpace S] in
/-- Removing a finite set of labels from a simple point measure leaves the remaining points
disjoint from the removed atoms. -/
private theorem finsetSum_dirac_apply_atoms_compl_eq_zero {ι : Type*} [Countable ι]
    (σ : ι → S) (hσinj : Function.Injective σ) (J : Finset ι) :
    (∑ i ∈ J, Measure.dirac (σ i))
      (Measure.atoms (Measure.sum fun k : {k // k ∉ J} ↦ Measure.dirac (σ k))) = 0 := by
  have hrem : ∀ i ∈ J,
      (Measure.sum fun k : {k // k ∉ J} ↦ Measure.dirac (σ k)) {σ i} = 0 := by
    intro i hi
    rw [Measure.sum_apply_of_countable]
    refine ENNReal.tsum_eq_zero.2 ?_
    rintro ⟨k, hk⟩
    rw [Measure.dirac_apply]
    have hne : σ k ≠ σ i := fun h ↦ hk (hσinj h ▸ hi)
    simp [hne]
  rw [Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Measure.dirac_apply]
  have hnot : σ i ∉ Measure.atoms (Measure.sum fun k : {k // k ∉ J} ↦ Measure.dirac (σ k)) := by
    simp only [Measure.atoms, Set.mem_ofPred_eq, not_lt]
    exact le_of_eq (hrem i hi)
  simp [Set.indicator, hnot]

/-- A bounded deletion cell has finite compound Campbell mass. -/
private theorem compoundCampbellMeasure_deletionCell_lt_top
    [IsFiniteMeasure P] (hξ : IsPointProcess ξ P) {K : Set S} (hK : MeasurableSet K)
    (hKb : Bornology.IsBounded K) (n m : ℕ) :
    compoundCampbellMeasure ξ P {z | (z.1 : Measure S) Kᶜ = 0 ∧
      (z.1 : Measure S) K = n ∧ (z.2 : Measure S) K = m} < ∞ := by
  rw [compoundCampbellMeasure_apply hξ hK hKb n m]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (measure_lt_top P _)

/-- Almost surely, on the event `ξ K = m`, the Gibbs kernel gives finite mass to measures with
prescribed mass `n` on `K` and zero mass outside `K`. -/
private theorem ae_gibbsKernel_massOnSeq_lt_top
    (hξ : IsPointProcess ξ P) [IsProbabilityMeasure P] (hG : IsGibbsKernel G ξ P)
    (k n m : ℕ) :
    ∀ᵐ ω ∂P, ξ ω (LocalizedSpace.seq S k) = m →
      G (ξ ω).boundedlyFiniteVersion (massOnSeqAndZeroCompl (LocalizedSpace.seq S k) n) < ∞ := by
  let K : Set S := LocalizedSpace.seq S k
  have hK : MeasurableSet K := LocalizedSpace.measurableSet_seq k
  have hKb : Bornology.IsBounded K := LocalizedSpace.isBounded_seq k
  let B : Set (BoundedlyFiniteMeasure S) := massOnSeqAndZeroCompl K n
  have hB : MeasurableSet B := measurableSet_massOnSeqAndZeroCompl hK n
  let F : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S → ℝ≥0∞ :=
    {z | (z.1 : Measure S) K = m ∧ (z.2 : Measure S) K = n ∧
      (z.2 : Measure S) Kᶜ = 0}.indicator 1
  have hFset : MeasurableSet {z : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S |
      (z.1 : Measure S) K = m ∧ (z.2 : Measure S) K = n ∧
        (z.2 : Measure S) Kᶜ = 0} := by
    have hfst : Measurable fun z : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S ↦
        (z.1 : Measure S) :=
      BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.comp measurable_fst
    have hsnd : Measurable fun z : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S ↦
        (z.2 : Measure S) :=
      BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.comp measurable_snd
    exact ((((Measure.measurable_coe hK).comp hfst) (measurableSet_singleton (m : ℝ≥0∞))).inter
      ((((Measure.measurable_coe hK).comp hsnd) (measurableSet_singleton (n : ℝ≥0∞))).inter
        (((Measure.measurable_coe hK.compl).comp hsnd) (measurableSet_singleton 0))))
  have hF : Measurable F := measurable_const.indicator hFset
  have hle := lintegral_gibbsKernel_le_compoundCampbell hξ hG hF
  have hRset : MeasurableSet {z : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S |
      (z.2 : Measure S) K = m ∧ (z.1 : Measure S) K = n ∧
        (z.1 : Measure S) Kᶜ = 0} := by
    have hfst : Measurable fun z : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S ↦
        (z.1 : Measure S) :=
      BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.comp measurable_fst
    have hsnd : Measurable fun z : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S ↦
        (z.2 : Measure S) :=
      BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.comp measurable_snd
    exact ((((Measure.measurable_coe hK).comp hsnd) (measurableSet_singleton (m : ℝ≥0∞))).inter
      ((((Measure.measurable_coe hK).comp hfst) (measurableSet_singleton (n : ℝ≥0∞))).inter
        (((Measure.measurable_coe hK.compl).comp hfst) (measurableSet_singleton 0))))
  have hR_eq : ∫⁻ z, F (z.2, z.1) ∂(compoundCampbellMeasure ξ P) =
      compoundCampbellMeasure ξ P {z | (z.1 : Measure S) Kᶜ = 0 ∧
        (z.1 : Measure S) K = n ∧ (z.2 : Measure S) K = m} := by
    have hfun : (fun z : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S ↦ F (z.2, z.1)) =
        {z : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S |
          (z.2 : Measure S) K = m ∧ (z.1 : Measure S) K = n ∧
            (z.1 : Measure S) Kᶜ = 0}.indicator 1 := by
      funext z
      rfl
    rw [hfun, lintegral_indicator_one hRset]
    have hcell : {z : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S |
        (z.2 : Measure S) K = m ∧ (z.1 : Measure S) K = n ∧
          (z.1 : Measure S) Kᶜ = 0} =
        {z : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S |
          (z.1 : Measure S) Kᶜ = 0 ∧ (z.1 : Measure S) K = n ∧
            (z.2 : Measure S) K = m} := by
      ext z
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h3, h2, h1⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h3, h2, h1⟩
    rw [hcell]
  have hR_lt : ∫⁻ z, F (z.2, z.1) ∂(compoundCampbellMeasure ξ P) < ∞ := by
    rw [hR_eq]
    exact compoundCampbellMeasure_deletionCell_lt_top hξ hK hKb n m
  have : IsSFiniteKernel G := hG.isSFiniteKernel
  let g : Ω → ℝ≥0∞ := fun ω ↦
    ∫⁻ μ, F ((ξ ω).boundedlyFiniteVersion, μ) ∂(G (ξ ω).boundedlyFiniteVersion)
  have hg : Measurable g :=
    (hF.lintegral_kernel_prod_right' (κ := G)).comp
      (Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable)
  have hsum_lt : ∫⁻ ω, g ω ∂P < ∞ := hle.trans_lt hR_lt
  have hg_ae : ∀ᵐ ω ∂P, g ω < ∞ :=
    ae_lt_top hg hsum_lt.ne
  filter_upwards [hg_ae, hξ.ae_isBoundedlyFinite] with ω hgfin hbf hω
  have hv : ((ξ ω).boundedlyFiniteVersion : Measure S) = ξ ω :=
    Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hbf
  have hvK : ((ξ ω).boundedlyFiniteVersion : Measure S) K = m := by
    rw [hv]
    exact hω
  have hg_eq : g ω = G (ξ ω).boundedlyFiniteVersion B := by
    change (∫⁻ μ, F ((ξ ω).boundedlyFiniteVersion, μ)
      ∂(G (ξ ω).boundedlyFiniteVersion)) = _
    have hF_eq : (fun μ : BoundedlyFiniteMeasure S ↦
        F ((ξ ω).boundedlyFiniteVersion, μ)) = B.indicator 1 := by
      funext μ
      simp only [F, B, massOnSeqAndZeroCompl, Set.indicator, Set.mem_ofPred_eq]
      simp [hvK]
    rw [hF_eq, lintegral_indicator_one hB]
  rwa [hg_eq] at hgfin

/-- Almost surely, the Gibbs kernel is finite on all sets of bounded measures with prescribed
finite total mass `n` and prescribed mass `n` on a bounded set. -/
private theorem ae_gibbsKernel_finite_on_bounded_mass
    (hξ : IsPointProcess ξ P) [IsProbabilityMeasure P] (hG : IsGibbsKernel G ξ P) :
    ∀ᵐ ω ∂P, ∀ B, Bornology.IsBounded B → ∀ n : ℕ,
      G (ξ ω).boundedlyFiniteVersion
        {μ | (μ : Measure S) B = n ∧ (μ : Measure S) Set.univ = n} < ∞ := by
  have hbound : ∀ᵐ ω ∂P, ∀ k n m : ℕ,
      ξ ω (LocalizedSpace.seq S k) = m →
        G (ξ ω).boundedlyFiniteVersion (massOnSeqAndZeroCompl (LocalizedSpace.seq S k) n) < ∞ := by
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro m
    exact ae_gibbsKernel_massOnSeq_lt_top hξ hG k n m
  filter_upwards [hbound, hξ.ae_isBoundedlyFinite, hξ.ae_isPointMeasure] with ω hb hbf hpt
  intro B hB n
  obtain ⟨k, hBk⟩ := LocalizedSpace.exists_subset_seq hB
  obtain ⟨m, hm⟩ := hpt (LocalizedSpace.seq S k)
    (LocalizedSpace.measurableSet_seq k) (LocalizedSpace.isBounded_seq k)
  have hfin := hb k n m hm
  refine (measure_mono ?_).trans_lt hfin
  intro μ hμ
  have hμB : (μ : Measure S) B = (n : ℝ≥0∞) := hμ.1
  have hμU : (μ : Measure S) Set.univ = (n : ℝ≥0∞) := hμ.2
  have hK : LocalizedSpace.seq S k = LocalizedSpace.seq S k := rfl
  have hμK : (μ : Measure S) (LocalizedSpace.seq S k) = (n : ℝ≥0∞) := by
    apply le_antisymm
    · rw [← hμU]
      exact measure_mono (Set.subset_univ _)
    · rw [← hμB]
      exact measure_mono hBk
  have hsum : (μ : Measure S) (LocalizedSpace.seq S k) +
      (μ : Measure S) (LocalizedSpace.seq S k)ᶜ = (μ : Measure S) Set.univ := by
    rw [← measure_union disjoint_compl_right (LocalizedSpace.measurableSet_seq k).compl,
      Set.union_compl_self]
  have hμKc : (μ : Measure S) (LocalizedSpace.seq S k)ᶜ = 0 := by
    have h' : (n : ℝ≥0∞) + (μ : Measure S) (LocalizedSpace.seq S k)ᶜ =
        (n : ℝ≥0∞) + 0 := by
      calc
        (n : ℝ≥0∞) + (μ : Measure S) (LocalizedSpace.seq S k)ᶜ
            = (μ : Measure S) (LocalizedSpace.seq S k) +
                (μ : Measure S) (LocalizedSpace.seq S k)ᶜ := by rw [hμK]
        _ = (μ : Measure S) Set.univ := hsum
        _ = (n : ℝ≥0∞) := hμU
        _ = (n : ℝ≥0∞) + 0 := by rw [add_zero]
    exact (ENNReal.add_right_inj (a := (n : ℝ≥0∞))
      (ENNReal.natCast_ne_top n)).1 h'
  exact ⟨hμK, hμKc⟩

/-- [kallenberg2021], Lemma 31.14 (i) and (ii): almost surely, the Gibbs kernel `Γ` of a point
process gives no mass to the infinite measures, and `Γ{μ B = μ S = n} < ∞` for all bounded sets
`B` and all `n` together. -/
theorem ae_gibbsKernel_eq_zero_and_lt_top
    (hξ : IsPointProcess ξ P) [IsProbabilityMeasure P] (hG : IsGibbsKernel G ξ P) :
    ∀ᵐ ω ∂P, G (ξ ω).boundedlyFiniteVersion {μ | (μ : Measure S) Set.univ = ∞} = 0 ∧
      ∀ B, Bornology.IsBounded B → ∀ n : ℕ,
        G (ξ ω).boundedlyFiniteVersion
          {μ | (μ : Measure S) B = n ∧ (μ : Measure S) Set.univ = n} < ∞ := by
  filter_upwards [ae_gibbsKernel_infiniteTotalMass_eq_zero hξ hG,
    ae_gibbsKernel_finite_on_bounded_mass hξ hG] with ω h0 h1
  exact ⟨h0, h1⟩

/-- The atoms of a boundedly finite measure on a standard Borel space form a measurable set. -/
private theorem measurableSet_atoms_boundedlyFinite (μ : BoundedlyFiniteMeasure S) :
    MeasurableSet (Measure.atoms (μ : Measure S)) := by
  have : SigmaFinite (μ : Measure S) := Measure.sigmaFinite_of_isBoundedlyFinite (μ : Measure S)
  have hcount : (Measure.atoms (μ : Measure S)).Countable := by
    simpa [Measure.atoms] using
      Measure.countable_meas_pos_of_disjoint_iUnion (μ := (μ : Measure S))
        (As := fun s : S ↦ {s}) (fun s ↦ measurableSet_singleton s)
        (fun s t hst ↦ Set.disjoint_singleton.mpr hst)
  exact hcount.measurableSet

/-- For a pair of boundedly finite measures `(ν, μ)`, the mass that `μ` gives to the atoms of
`ν`. -/
private noncomputable def atomsApplyIntegrand
    (z : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S) : ℝ≥0∞ :=
  ∫⁻ s, (Measure.atoms (z.1 : Measure S)).indicator (fun _ ↦ (1 : ℝ≥0∞)) s
    ∂(z.2 : Measure S)

/-- The integrand `atomsApplyIntegrand` is jointly measurable. -/
private theorem measurable_atomsApplyIntegrand :
    Measurable (atomsApplyIntegrand (S := S)) := by
  have : IsSFiniteKernel (BoundedlyFiniteMeasure.evalKernel (S := S)) :=
    BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel
  have h_apply : Measurable fun q :
      (BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S) × S ↦
      (q.1.1 : Measure S) {q.2} := by
    have hcomp : Measurable fun q :
        (BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S) × S ↦ (q.1.1, q.2) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    exact Kallenberg.Internal.Measure.measurable_apply_singleton.comp hcomp
  have hset' : MeasurableSet {q :
      (BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S) × S |
      q.2 ∈ Measure.atoms (q.1.1 : Measure S)} := by
    change MeasurableSet ((fun q :
      (BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S) × S ↦
      (q.1.1 : Measure S) {q.2}) ⁻¹' Set.Ioi 0)
    exact h_apply measurableSet_Ioi
  have hg : Measurable fun q :
      (BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S) × S ↦
      {q | q.2 ∈ Measure.atoms (q.1.1 : Measure S)}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) q :=
    measurable_const.indicator hset'
  have h := Measurable.lintegral_kernel_prod_right'
    (κ := (BoundedlyFiniteMeasure.evalKernel (S := S)).comap Prod.snd measurable_snd)
    (f := fun q : (BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S) × S ↦
      {q | q.2 ∈ Measure.atoms (q.1.1 : Measure S)}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) q) hg
  convert h using 1
  funext z
  rfl

/-- `atomsApplyIntegrand (ν, μ)` is the `μ`-mass of the atoms of `ν`. -/
private theorem atomsApplyIntegrand_eq_measure_atoms
    (z : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S) :
    atomsApplyIntegrand (S := S) z = (z.2 : Measure S) (Measure.atoms (z.1 : Measure S)) := by
  rw [atomsApplyIntegrand]
  exact lintegral_indicator_one (measurableSet_atoms_boundedlyFinite (S := S) z.1)

/-- The measurable set of deletions whose removed points meet the atoms of the remaining
points. -/
private def badDeletionAtoms : Set (BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S) :=
  {z | 0 < (z.1 : Measure S) (Measure.atoms (z.2 : Measure S))}

/-- `badDeletionAtoms` is measurable. -/
private theorem measurableSet_badDeletionAtoms :
    MeasurableSet (badDeletionAtoms (S := S)) := by
  have h : Measurable fun z : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S ↦
      atomsApplyIntegrand (S := S) (z.2, z.1) :=
    measurable_atomsApplyIntegrand (S := S) |>.comp measurable_swap
  have h' : MeasurableSet {z : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S |
      0 < atomsApplyIntegrand (S := S) (z.2, z.1)} := by
    change MeasurableSet ((fun z : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S ↦
      atomsApplyIntegrand (S := S) (z.2, z.1)) ⁻¹' Set.Ioi 0)
    exact h measurableSet_Ioi
  simpa [badDeletionAtoms, atomsApplyIntegrand_eq_measure_atoms] using h'

/-- For a simple point measure written as a sum of Dirac masses, deleting finitely many labelled
points creates no common atom between the removed and remaining points. -/
private theorem finiteDeletions_sum_dirac_badDeletionAtoms {ι : Type*} [Countable ι]
    (σ : ι → S) (hσbf : (Measure.sum fun i ↦ Measure.dirac (σ i)).IsBoundedlyFinite)
    (hσinj : Function.Injective σ) :
    (Measure.sum fun i ↦ Measure.dirac (σ i)).finiteDeletions
      (badDeletionAtoms (S := S)) = 0 := by
  rw [finiteDeletions_sum_dirac σ hσbf, Measure.deletionsOfAtoms,
    Measure.sum_apply _ (measurableSet_badDeletionAtoms (S := S))]
  refine ENNReal.tsum_eq_zero.2 fun J ↦ ?_
  rw [Measure.dirac_apply' _ (measurableSet_badDeletionAtoms (S := S))]
  refine Set.indicator_of_notMem ?_ 1
  intro hmem
  unfold badDeletionAtoms at hmem
  simp only [Set.mem_ofPred_eq] at hmem
  rw [coe_boundedlyFiniteVersion_finsetSum_dirac, coe_boundedlyFiniteVersion_sum_dirac_notMem hσbf] at hmem
  exact (ne_of_gt hmem) (finsetSum_dirac_apply_atoms_compl_eq_zero σ hσinj J)

/-- For a simple point process, almost surely the Gibbs kernel gives zero integral against the
atoms of the process. -/
theorem ae_lintegral_apply_atoms_gibbsKernel_eq_zero
    (hξ : IsPointProcess ξ P) [IsProbabilityMeasure P]
    (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hG : IsGibbsKernel G ξ P) :
    ∀ᵐ ω ∂P, ∫⁻ μ, (μ : Measure S) (ξ ω).atoms ∂(G (ξ ω).boundedlyFiniteVersion) = 0 := by
  let F : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S → ℝ≥0∞ :=
    atomsApplyIntegrand (S := S)
  have hF : Measurable F := measurable_atomsApplyIntegrand (S := S)
  have hbad : compoundCampbellMeasure ξ P (badDeletionAtoms (S := S)) = 0 := by
    rw [compoundCampbellMeasure,
      Measure.bind_apply (measurableSet_badDeletionAtoms (S := S)) (aemeasurable_finiteDeletions hξ)]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hξ.ae_isBoundedlyFinite, hξ.ae_isPointMeasure, hsimple] with ω hbf hpt hsimp
    obtain ⟨ι, hcount, σ, hσ⟩ := Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hbf hpt
    rw [← hσ] at hbf hsimp ⊢
    have hσinj : Function.Injective σ :=
      injective_of_isSimplePointMeasure_sum_dirac (σ := σ) hsimp
    exact finiteDeletions_sum_dirac_badDeletionAtoms σ hbf hσinj
  have hae : ∀ᵐ z ∂(compoundCampbellMeasure ξ P),
      atomsApplyIntegrand (S := S) (z.2, z.1) = 0 := by
    rw [ae_iff]
    have hset : {z : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S |
        ¬ atomsApplyIntegrand (S := S) (z.2, z.1) = 0} =
        badDeletionAtoms (S := S) := by
      ext z
      rw [Set.mem_ofPred_eq, badDeletionAtoms, Set.mem_ofPred_eq,
        atomsApplyIntegrand_eq_measure_atoms]
      simp [pos_iff_ne_zero, eq_comm]
    rw [hset]
    exact hbad
  have hR : ∫⁻ z, atomsApplyIntegrand (S := S) (z.2, z.1)
      ∂(compoundCampbellMeasure ξ P) = 0 :=
    lintegral_eq_zero_of_ae_eq_zero hae
  have hle := lintegral_gibbsKernel_le_compoundCampbell hξ hG hF
  have : IsSFiniteKernel G := hG.isSFiniteKernel
  have hin : Measurable fun ω ↦
      ∫⁻ μ, atomsApplyIntegrand (S := S) ((ξ ω).boundedlyFiniteVersion, μ)
        ∂(G (ξ ω).boundedlyFiniteVersion) :=
    (hF.lintegral_kernel_prod_right' (κ := G)).comp
      (Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable)
  have houter : ∫⁻ ω, ∫⁻ μ,
      atomsApplyIntegrand (S := S) ((ξ ω).boundedlyFiniteVersion, μ)
        ∂(G (ξ ω).boundedlyFiniteVersion) ∂P = 0 := by
    refine le_antisymm ?_ zero_le
    exact hle.trans (le_of_eq hR)
  have h0 := (lintegral_eq_zero_iff hin).1 houter
  have hinner_eq : ∀ᵐ ω ∂P,
      ∫⁻ μ, atomsApplyIntegrand (S := S) ((ξ ω).boundedlyFiniteVersion, μ)
        ∂(G (ξ ω).boundedlyFiniteVersion) =
      ∫⁻ μ, (μ : Measure S) (ξ ω).atoms ∂(G (ξ ω).boundedlyFiniteVersion) := by
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hbf
    have hv : ((ξ ω).boundedlyFiniteVersion : Measure S) = ξ ω :=
      Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hbf
    refine lintegral_congr fun μ ↦ ?_
    rw [atomsApplyIntegrand_eq_measure_atoms]
    simp only [hv]
  filter_upwards [h0, hinner_eq] with ω hzero heq
  rw [← heq]
  exact hzero

end Kallenberg.Internal.PalmMeasures
