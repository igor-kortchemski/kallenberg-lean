/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PointProcesses.DissectingSemiring
public import Kallenberg.Internal.PointProcesses.Laws
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.PointProcesses.RandomMeasureDefinitions
public import Kallenberg.Internal.PointProcesses.LocalizedPoissonProcesses
public import Kallenberg.Internal.PointProcesses.PoissonKernelExistence
public import Kallenberg.Internal.PointProcesses.LaplaceFunctionalUniqueness
public import Kallenberg.Internal.PointProcesses.PoissonIntegralMoments
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Basic properties of Cox processes and formulas for conditional counts on disjoint bounded sets.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.PointProcesses

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S]

/-! ### Cox processes with a deterministic directing measure -/

/-- Transfer of `IsPoissonProcess` along equality of laws. -/
private lemma isPoissonProcess_of_hasLaw {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} {ξ' : Ω' → Measure S}
    {μ : Measure S} [μ.IsBoundedlyFinite] (hξ : Measurable ξ) (hξ' : IsPoissonProcess ξ' μ P')
    (hlaw : HasLaw ξ (P'.map ξ') P) : IsPoissonProcess ξ μ P := by
  rw [isPoissonProcess_iff_isBounded]
  have hξ'B := isPoissonProcess_iff_isBounded.mp hξ'
  refine ⟨hξ, ?_, ?_⟩
  · intro B hB hBb
    have h1 := hξ'B.2.1 B hB hBb
    have hξB : Measurable (fun ω : Ω ↦ ξ ω B) := (Measure.measurable_coe hB).comp hξ
    refine ⟨hξB.aemeasurable, ?_⟩
    calc
        P.map (fun ω ↦ ξ ω B) = (P.map ξ).map (fun ν : Measure S ↦ ν B) := by
          symm
          exact Measure.map_map (Measure.measurable_coe hB) hξ
        _ = (P'.map ξ').map (fun ν : Measure S ↦ ν B) := by rw [hlaw.map_eq]
        _ = P'.map (fun ω' ↦ ξ' ω' B) := by
          exact Measure.map_map (Measure.measurable_coe hB) hξ'.measurable
        _ = _ := h1.map_eq
  · intro n B hB hBb hdisj
    have h1 : iIndepFun (fun i ω' ↦ ξ' ω' (B i)) P' :=
      hξ'B.2.2 n B hB hBb hdisj
    have hmarg : ∀ i, Measurable (fun ω ↦ ξ ω (B i)) := fun i =>
      (Measure.measurable_coe (hB i)).comp hξ
    have hmarg' : ∀ i, Measurable (fun ω' ↦ ξ' ω' (B i)) := fun i =>
      (Measure.measurable_coe (hB i)).comp hξ'.measurable
    have hlawmap : ∀ i, HasLaw (fun ω ↦ ξ ω (B i)) (P.map (fun ω ↦ ξ ω (B i))) P :=
      fun i => hasLaw_map (hmarg i).aemeasurable
    rw [iIndepFun_iff_hasLaw_pi_pi hlawmap]
    have hpi := (iIndepFun_iff_hasLaw_pi_pi (fun i => hasLaw_map (hmarg' i).aemeasurable)).mp h1
    have hpi_eq : P'.map (fun ω' i ↦ ξ' ω' (B i)) =
        Measure.pi (fun i => P.map (fun ω ↦ ξ ω (B i))) := by
      rw [hpi.map_eq]
      congr 1
      funext i
      calc
        P'.map (fun ω' ↦ ξ' ω' (B i)) = (P'.map ξ').map (fun ν : Measure S ↦ ν (B i)) := by
          symm
          exact Measure.map_map (Measure.measurable_coe (hB i)) hξ'.measurable
        _ = (P.map ξ).map (fun ν : Measure S ↦ ν (B i)) := by rw [hlaw.map_eq]
        _ = P.map (fun ω ↦ ξ ω (B i)) := by
          exact Measure.map_map (Measure.measurable_coe (hB i)) hξ
    refine ⟨(measurable_pi_iff.mpr hmarg).aemeasurable, ?_⟩
    have hpi_meas : Measurable (fun ν : Measure S ↦ fun i : Fin n => ν (B i)) :=
      measurable_pi_iff.mpr fun i => Measure.measurable_coe (hB i)
    calc
      P.map (fun ω i ↦ ξ ω (B i)) = (P.map ξ).map (fun ν : Measure S ↦ fun i => ν (B i)) := by
        symm
        exact Measure.map_map hpi_meas hξ
      _ = (P'.map ξ').map (fun ν : Measure S ↦ fun i => ν (B i)) := by rw [hlaw.map_eq]
      _ = P'.map (fun ω' i ↦ ξ' ω' (B i)) := by
        exact Measure.map_map hpi_meas hξ'.measurable
      _ = Measure.pi (fun i => P.map (fun ω ↦ ξ ω (B i))) := hpi_eq

/-- Check of `IsCoxProcess`: the Cox processes directed by a fixed measure `μ` are the Poisson
processes with intensity `μ`. -/
theorem isCoxProcess_const_iff [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} {μ : Measure S}
    [μ.IsBoundedlyFinite] :
    IsCoxProcess ξ (fun _ ↦ μ) P ↔ IsPoissonProcess ξ μ P := by
  have hPK := isPoissonKernel_poissonKernel (S := S)
  have : IsMarkovKernel (poissonKernel S) := hPK.1.isMarkovKernel
  have hμ : μ.IsBoundedlyFinite := inferInstance
  have : IsProbabilityMeasure (poissonKernel S μ) := hPK.1.isMarkovKernel.isProbabilityMeasure μ
  constructor
  · intro h
    have hlaw : HasLaw ξ (poissonKernel S μ) P :=
      (hasCondDistrib_const_iff.mp h.hasCondDistrib)
    have hlaw' : HasLaw ξ ((poissonKernel S μ).map (fun ν : Measure S ↦ ν)) P := by
      simpa using hlaw
    exact isPoissonProcess_of_hasLaw h.measurable (hPK.1.isPoissonProcess μ hμ) hlaw'
  · intro h
    have hPKproc : IsPoissonProcess (fun ν : Measure S ↦ ν) μ (poissonKernel S μ) :=
      hPK.1.isPoissonProcess μ hμ
    have hid := identDistrib_of_isPoissonProcess h hPKproc
    have hlaw : HasLaw ξ (poissonKernel S μ) P := by
      refine ⟨h.measurable.aemeasurable, ?_⟩
      simpa using hid.map_eq
    refine ⟨⟨measurable_const, ?_⟩, h.measurable, hasCondDistrib_const_iff.mpr hlaw⟩
    exact Eventually.of_forall fun _ => hμ

/-! ### Laplace functional of the Poisson kernel and the conditional mean of a Cox process -/

/-- The integral of `x ↦ x B` against the Poisson kernel with intensity `m` equals `m B`. -/
private lemma lintegral_measure_apply_poissonKernel [Bornology S] [LocalizedSpace S]
    {m : Measure S} (hm : m.IsBoundedlyFinite) {B : Set S} (hB : MeasurableSet B) :
    ∫⁻ x : Measure S, x B ∂(poissonKernel S m) = m B := by
  have hPK := (isPoissonKernel_poissonKernel (S := S)).1
  have : IsMarkovKernel (poissonKernel S) := hPK.isMarkovKernel
  have hprob : IsProbabilityMeasure (poissonKernel S m) := hPK.isMarkovKernel.isProbabilityMeasure m
  have hproc : IsPoissonProcess (fun x : Measure S ↦ x) m (poissonKernel S m) :=
    hPK.isPoissonProcess m hm
  have hbound : ∀ C : Set S, MeasurableSet C → Bornology.IsBounded C →
      ∫⁻ x : Measure S, x C ∂(poissonKernel S m) = m C := by
    intro C hC hCb
    have hmC : m C ≠ ⊤ := ne_of_lt (hm.measure_lt_top_of_isBounded hCb)
    have hlaw := hproc.hasLaw_apply C hC hmC
    have h1 : ∫⁻ x : Measure S, x C ∂(poissonKernel S m) =
        ∫⁻ z : ℝ≥0∞, z ∂((poissonMeasure (m C).toNNReal).map (fun n : ℕ ↦ (n : ℝ≥0∞))) :=
      hlaw.lintegral_comp (f := fun z : ℝ≥0∞ => z) (by fun_prop)
    rw [h1, lintegral_map_poissonMeasure]
    exact ENNReal.coe_toNNReal hmC
  let Bk : ℕ → Set S := fun k => B ∩ LocalizedSpace.seq S k
  have hBk_meas : ∀ k, MeasurableSet (Bk k) := fun k =>
    hB.inter (LocalizedSpace.measurableSet_seq k)
  have hBk_bdd : ∀ k, Bornology.IsBounded (Bk k) := fun k =>
    (LocalizedSpace.isBounded_seq k).subset Set.inter_subset_right
  have hmono : Monotone Bk := fun j k hjk =>
    Set.inter_subset_inter_right B (LocalizedSpace.monotone_seq hjk)
  have hUnion : (⋃ k, Bk k) = B := by
    dsimp [Bk]
    rw [← Set.inter_iUnion, LocalizedSpace.iUnion_seq, Set.inter_univ]
  have hpoint : ∀ x : Measure S, x B = ⨆ k, x (Bk k) := by
    intro x
    rw [← hUnion, hmono.measure_iUnion]
  calc
    ∫⁻ x : Measure S, x B ∂(poissonKernel S m)
      = ∫⁻ x : Measure S, ⨆ k, x (Bk k) ∂(poissonKernel S m) := by simp_rw [hpoint]
    _ = ⨆ k, ∫⁻ x : Measure S, x (Bk k) ∂(poissonKernel S m) := by
      exact lintegral_iSup (fun k => Measure.measurable_coe (hBk_meas k))
        (fun j k hjk x => measure_mono (hmono hjk))
    _ = ⨆ k, m (Bk k) := by simp_rw [hbound _ (hBk_meas _) (hBk_bdd _)]
    _ = m B := by rw [← hmono.measure_iUnion, hUnion]

/-- [kallenberg2021], before Lemma 15.2: a Cox process directed by `η` satisfies `E(ξ | η) = η`
almost surely. -/
theorem condLExp_apply_of_isCoxProcess [Bornology S] [LocalizedSpace S] {ξ η : Ω → Measure S}
    (hξ : IsCoxProcess ξ η P) {B : Set S} (hB : MeasurableSet B) :
    P⁻[fun ω ↦ ξ ω B | MeasurableSpace.comap η inferInstance] =ᵐ[P] fun ω ↦ η ω B := by
  classical
  have hMarkov : IsMarkovKernel (poissonKernel S) :=
    (isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel
  have hηmeas : Measurable η := hξ.directing.measurable
  have hm : MeasurableSpace.comap η (inferInstance : MeasurableSpace (Measure S)) ≤
      (inferInstance : MeasurableSpace Ω) := hηmeas.comap_le
  have hY : Measurable[MeasurableSpace.comap η inferInstance] (fun ω : Ω ↦ η ω B) :=
    (Measure.measurable_coe hB).comp (comap_measurable η)
  have hXY : ∀ s : Set Ω, MeasurableSet[MeasurableSpace.comap η inferInstance] s →
      ∫⁻ ω in s, (fun ω ↦ η ω B) ω ∂P = ∫⁻ ω in s, (fun ω ↦ ξ ω B) ω ∂P := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := (MeasurableSpace.measurableSet_comap).mp hs
    have hL : ∫⁻ ω in η ⁻¹' t, η ω B ∂P = ∫⁻ μ in t, μ B ∂(P.map η) := by
      exact (setLIntegral_map ht (Measure.measurable_coe hB) hηmeas).symm
    rw [hL]
    have hlaw := hξ.hasCondDistrib
    let F : Measure S × Measure S → ℝ≥0∞ := fun z => if z.1 ∈ t then z.2 B else 0
    have hFmeas : Measurable F := by
      refine Measurable.ite (measurable_fst ht) ?_ measurable_const
      exact (Measure.measurable_coe hB).comp measurable_snd
    have hR1 : ∫⁻ ω in η ⁻¹' t, ξ ω B ∂P = ∫⁻ z, F z ∂((P.map η) ⊗ₘ poissonKernel S) := by
      have hcomp := hlaw.lintegral_comp (f := F) hFmeas.aemeasurable
      have hind : ∫⁻ ω in η ⁻¹' t, ξ ω B ∂P = ∫⁻ ω, F (η ω, ξ ω) ∂P := by
        rw [← lintegral_indicator (measurableSet_preimage hηmeas ht)]
        apply lintegral_congr
        intro ω
        simp only [F, Set.indicator, Set.mem_preimage]
      rw [hind, hcomp]
    rw [hR1, Measure.lintegral_compProd hFmeas]
    have hinner : ∀ μ : Measure S, ∫⁻ x : Measure S, F (μ, x) ∂(poissonKernel S μ) =
        if μ ∈ t then ∫⁻ x : Measure S, x B ∂(poissonKernel S μ) else 0 := by
      intro μ
      by_cases h : μ ∈ t <;> simp [F, h]
    simp_rw [hinner]
    have hR2 : ∫⁻ μ, (if μ ∈ t then ∫⁻ x : Measure S, x B ∂(poissonKernel S μ) else 0) ∂(P.map η)
        = ∫⁻ μ in t, ∫⁻ x : Measure S, x B ∂(poissonKernel S μ) ∂(P.map η) := by
      simpa only [Set.indicator] using
        (lintegral_indicator (μ := P.map η) ht
          (fun μ : Measure S ↦ ∫⁻ x : Measure S, x B ∂(poissonKernel S μ)))
    rw [hR2]
    have hae := ae_isBoundedlyFinite_map hξ.directing
    refine setLIntegral_congr_fun_ae ht ?_
    filter_upwards [hae] with μ hμB hμt
    have hpt := lintegral_measure_apply_poissonKernel hμB hB
    simp [hpt]
  have hcond := ae_eq_condLExp (mΩ := MeasurableSpace.comap η inferInstance) (Y := fun ω : Ω ↦ η ω B) hm P
    (fun ω ↦ ξ ω B) hY hXY
  exact hcond.symm

/-! ### A Cox process is a point process -/

/-- [kallenberg2021], before Lemma 15.2: on a localized Borel space, a Cox process is a point
process. -/
theorem isPointProcess_of_isCoxProcess [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {ξ η : Ω → Measure S} (hξ : IsCoxProcess ξ η P) : IsPointProcess ξ P := by
  classical
  have hMarkov : IsMarkovKernel (poissonKernel S) :=
    (isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel
  have hset : MeasurableSet {m : Measure S | m.IsPointMeasure} := measurableSet_isPointMeasure
  have hcond : ∀ᵐ μ ∂(P.map η), ∀ᵐ x ∂(poissonKernel S μ), x.IsPointMeasure := by
    filter_upwards [ae_isBoundedlyFinite_map hξ.directing] with μ hμ
    have hPK := (isPoissonKernel_poissonKernel (S := S)).1
    have hprob : IsProbabilityMeasure (poissonKernel S μ) := hPK.isMarkovKernel.isProbabilityMeasure μ
    have hproc : IsPoissonProcess (fun x : Measure S ↦ x) μ (poissonKernel S μ) :=
      hPK.isPoissonProcess μ hμ
    have hpt : IsPointProcess (fun x : Measure S ↦ x) (poissonKernel S μ) :=
      isPointProcess_of_isPoissonProcess hproc
    exact hpt.ae_isPointMeasure
  have hpmeas : MeasurableSet {z : Measure S × Measure S | z.2.IsPointMeasure} :=
    hset.preimage measurable_snd
  have hae : ∀ᵐ z ∂((P.map η) ⊗ₘ poissonKernel S), z.2.IsPointMeasure := by
    rw [Measure.ae_compProd_iff hpmeas]
    exact hcond
  have hp : Measurable (fun z : Measure S × Measure S ↦ z.2.IsPointMeasure) :=
    measurableSet_setOfPred.mp hpmeas
  have hξ_ae : ∀ᵐ ω ∂P, (ξ ω).IsPointMeasure := by
    have := (hξ.hasCondDistrib.ae_iff hp).mpr hae
    simpa using this
  exact isPointProcess_iff.mpr ⟨hξ.measurable, hξ_ae⟩

/-! ### Conditional distributions via `HasCondDistrib` -/

/-- The conditional expectation of a bounded measurable function of `Y` given `X` is the integral
of that function against the conditional kernel. -/
lemma condExp_comp_ae_eq_of_hasCondDistrib {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {X : Ω → α} {Y : Ω → β} {κ : Kernel α β} [IsMarkovKernel κ]
    (hX : Measurable X) (hCD : HasCondDistrib Y X κ P)
    {F : β → ℝ} (hF : Measurable F) (C : ℝ) (hFb : ∀ y, |F y| ≤ C)
    {H : α → ℝ} (hH : Measurable H) (hHX_int : Integrable (H ∘ X) P)
    (hInt : ∀ᵐ a ∂(P.map X), ∫ y, F y ∂(κ a) = H a) :
    P[F ∘ Y | MeasurableSpace.comap X inferInstance] =ᵐ[P] H ∘ X := by
  classical
  have hm : MeasurableSpace.comap X (inferInstance : MeasurableSpace α) ≤
      (inferInstance : MeasurableSpace Ω) := hX.comap_le
  have hFY_int : Integrable (F ∘ Y) P := by
    refine Integrable.of_bound ?_ C ?_
    · exact (hF.aemeasurable.comp_aemeasurable hCD.aemeasurable_snd).aestronglyMeasurable
    · filter_upwards with ω
      rw [Real.norm_eq_abs]
      exact hFb (Y ω)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hFY_int ?_ ?_ ?_).symm
  · intro s _ _
    exact hHX_int.integrableOn
  · intro s hs _
    obtain ⟨A, hA, rfl⟩ := (MeasurableSpace.measurableSet_comap).mp hs
    have hL : ∫ ω in X ⁻¹' A, (H ∘ X) ω ∂P = ∫ a in A, H a ∂(P.map X) := by
      exact (setIntegral_map (μ := P) (g := X) (f := H) hA hH.aestronglyMeasurable hX.aemeasurable).symm
    have hF_int_comp : Integrable (fun z : α × β => F z.2) ((P.map X) ⊗ₘ κ) := by
      refine Integrable.of_bound (hF.comp measurable_snd).aestronglyMeasurable C ?_
      filter_upwards with z
      rw [Real.norm_eq_abs]
      exact hFb z.2
    have hR : ∫ ω in X ⁻¹' A, (F ∘ Y) ω ∂P =
        ∫ a in A, ∫ y, F y ∂(κ a) ∂(P.map X) := by
      let G : α × β → ℝ := (A ×ˢ Set.univ).indicator fun z => F z.2
      have hG_meas : Measurable G :=
        (hF.comp measurable_snd).indicator (hA.prod MeasurableSet.univ)
      have hG_aes : AEStronglyMeasurable G ((P.map X) ⊗ₘ κ) := hG_meas.aestronglyMeasurable
      have hstep1 : ∫ ω in X ⁻¹' A, (F ∘ Y) ω ∂P = ∫ z, G z ∂((P.map X) ⊗ₘ κ) := by
        have hcomp := hCD.integral_comp (f := G) hG_aes
        have hind : ∫ ω in X ⁻¹' A, (F ∘ Y) ω ∂P = ∫ ω, G (X ω, Y ω) ∂P := by
          rw [← integral_indicator (measurableSet_preimage hX hA)]
          apply integral_congr_ae
          filter_upwards with ω
          simp [G, Set.indicator, Set.mem_preimage, Function.comp_apply]
        rw [hind]
        simpa [Function.comp_def] using hcomp
      have hstep2 : ∫ z, G z ∂((P.map X) ⊗ₘ κ) =
          ∫ z in A ×ˢ Set.univ, (fun z : α × β => F z.2) z ∂((P.map X) ⊗ₘ κ) := by
        change ∫ z, (A ×ˢ Set.univ).indicator (fun z : α × β => F z.2) z ∂((P.map X) ⊗ₘ κ) = _
        rw [integral_indicator (hA.prod MeasurableSet.univ)]
      have hstep3 : ∫ z in A ×ˢ Set.univ, (fun z : α × β => F z.2) z ∂((P.map X) ⊗ₘ κ) =
          ∫ a in A, ∫ y, F y ∂(κ a) ∂(P.map X) := by
        rw [Measure.setIntegral_compProd hA MeasurableSet.univ hF_int_comp.integrableOn]
        simp
      rw [hstep1, hstep2, hstep3]
    rw [hL, hR]
    exact (setIntegral_congr_ae hA (hInt.mono fun a ha _ => ha)).symm
  · exact (hH.comp (comap_measurable X)).aestronglyMeasurable

/-- For a boundedly finite intensity, the count vector of the Poisson kernel on disjoint bounded
sets has independent Poisson coordinates. -/
private lemma poissonKernel_real_counts [Bornology S] [LocalizedSpace S]
    {μ : Measure S} (hμ : μ.IsBoundedlyFinite) {ι : Type*} [Fintype ι] {B : ι → Set S}
    (hB : ∀ i, MeasurableSet (B i)) (hBb : ∀ i, Bornology.IsBounded (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) (k : ι → ℕ) :
    (poissonKernel S μ).real {x | ∀ i, x (B i) = (k i : ℝ≥0∞)} =
      ∏ i, (poissonMeasure (μ (B i)).toNNReal).real {k i} := by
  classical
  have hPK := (isPoissonKernel_poissonKernel (S := S)).1
  have : IsMarkovKernel (poissonKernel S) := hPK.isMarkovKernel
  have hprob : IsProbabilityMeasure (poissonKernel S μ) := hPK.isMarkovKernel.isProbabilityMeasure μ
  have hproc : IsPoissonProcess (fun x : Measure S ↦ x) μ (poissonKernel S μ) :=
    hPK.isPoissonProcess μ hμ
  have hlaw : ∀ i, HasLaw (fun x : Measure S ↦ x (B i))
      ((poissonMeasure (μ (B i)).toNNReal).map (fun m : ℕ ↦ (m : ℝ≥0∞))) (poissonKernel S μ) := by
    intro i
    exact hproc.hasLaw_apply (B i) (hB i) (ne_of_lt (hμ.measure_lt_top_of_isBounded (hBb i)))
  have hind : iIndepFun (fun i x ↦ x (B i)) (poissonKernel S μ) := by
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let B' : Fin (Fintype.card ι) → Set S := fun j => B (e.symm j)
    have hB' : ∀ j, MeasurableSet (B' j) := fun j => hB _
    have hBb' : ∀ j, Bornology.IsBounded (B' j) := fun j => hBb _
    have hdisj' : Pairwise (Function.onFun Disjoint B') := by
      intro j j' hjj'
      exact hdisj (fun h => hjj' (e.symm.injective h))
    have hind' := hproc.iIndepFun_apply (Fintype.card ι) B' hB' (fun j => ne_of_lt
      (hμ.measure_lt_top_of_isBounded (hBb' j))) hdisj'
    exact iIndepFun.of_precomp e.symm.surjective (by simpa [B'] using hind')
  have hvec : HasLaw (fun x i ↦ x (B i))
      (Measure.pi fun i => (poissonMeasure (μ (B i)).toNNReal).map (fun m : ℕ ↦ (m : ℝ≥0∞)))
      (poissonKernel S μ) := hind.hasLaw_pi hlaw
  let t : Set (ι → ℝ≥0∞) := {y | ∀ i, y i = (k i : ℝ≥0∞)}
  have ht : MeasurableSet t := by
    have : t = ⋂ i, (fun y : ι → ℝ≥0∞ => y i) ⁻¹' {((k i : ℝ≥0∞))} := by
      ext y; simp [t]
    rw [this]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_singleton _).preimage (measurable_pi_apply i)
  have hpre : {x : Measure S | ∀ i, x (B i) = (k i : ℝ≥0∞)} =
      (fun x : Measure S ↦ fun i => x (B i)) ⁻¹' t := by
    ext x; simp [t]
  have hmeasvec : Measurable (fun x : Measure S ↦ fun i => x (B i)) :=
    measurable_pi_iff.mpr fun i => Measure.measurable_coe (hB i)
  have h1 : (poissonKernel S μ) {x | ∀ i, x (B i) = (k i : ℝ≥0∞)} =
      Measure.pi (fun i => (poissonMeasure (μ (B i)).toNNReal).map (fun m : ℕ ↦ (m : ℝ≥0∞))) t := by
    rw [hpre, ← Measure.map_apply hmeasvec ht, ← hvec.map_eq]
  rw [Measure.real, h1]
  have ht_eq : t = Set.univ.pi (fun i => ({((k i : ℝ≥0∞))} : Set ℝ≥0∞)) := by
    ext y; simp [t]
  rw [ht_eq, Measure.pi_pi]
  have hsing : ∀ i, ((poissonMeasure (μ (B i)).toNNReal).map (fun m : ℕ ↦ (m : ℝ≥0∞))) {((k i : ℝ≥0∞))} =
      (poissonMeasure (μ (B i)).toNNReal) {k i} := by
    intro i
    rw [Measure.map_apply measurable_from_nat (measurableSet_singleton _)]
    congr 1
    ext m
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact Nat.cast_injective.eq_iff
  simp_rw [hsing]
  rw [ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Measure.real]

/-- Measurability of a Poisson probability of a singleton as a function of the extended rate. -/
private lemma measurable_poissonMeasure_real_singleton (k : ℕ) :
    Measurable (fun a : ℝ≥0∞ ↦ (poissonMeasure a.toNNReal).real {k}) := by
  have hcont : Continuous (fun r : ℝ≥0 ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (Nat.factorial k : ℝ)) := by
    fun_prop
  have hEq : (fun a : ℝ≥0∞ ↦ (poissonMeasure a.toNNReal).real {k}) =
      fun a : ℝ≥0∞ ↦ Real.exp (-((a.toNNReal : NNReal) : ℝ)) *
        ((a.toNNReal : NNReal) : ℝ) ^ k / (Nat.factorial k : ℝ) := by
    funext a
    rw [poissonMeasure_real_singleton]
  rw [hEq]
  exact hcont.measurable.comp ENNReal.measurable_toNNReal

/-- A singleton probability of a Poisson measure lies in `[0, 1]`. -/
private lemma abs_poissonMeasure_real_le_one (r : ℝ≥0) (k : ℕ) :
    |(poissonMeasure r).real {k}| ≤ 1 := by
  have h0 : 0 ≤ (poissonMeasure r).real {k} := measureReal_nonneg
  rw [abs_of_nonneg h0]
  calc (poissonMeasure r).real {k} ≤ (poissonMeasure r).real Set.univ :=
        measureReal_mono (Set.subset_univ _)
    _ = 1 := by rw [Measure.real_def, measure_univ, ENNReal.toReal_one]

/-- Forward direction of the count characterization of Cox processes. -/
lemma condExp_counts_of_isCoxProcess [Bornology S] [LocalizedSpace S] {ξ η : Ω → Measure S}
    (hξ : IsCoxProcess ξ η P) (n : ℕ) (B : Fin n → Set S) (hB : ∀ i, MeasurableSet (B i))
    (hBb : ∀ i, Bornology.IsBounded (B i)) (hdisj : Pairwise (Function.onFun Disjoint B))
    (k : Fin n → ℕ) :
    P⟦{ω | ∀ i, ξ ω (B i) = (k i : ℝ≥0∞)} | MeasurableSpace.comap η inferInstance⟧ =ᵐ[P]
      fun ω ↦ ∏ i, (poissonMeasure (η ω (B i)).toNNReal).real {k i} := by
  classical
  have hMarkov : IsMarkovKernel (poissonKernel S) :=
    (isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel
  have hηmeas : Measurable η := hξ.directing.measurable
  let s : Set (Measure S) := {x | ∀ i, x (B i) = (k i : ℝ≥0∞)}
  have hs : MeasurableSet s := by
    have : s = ⋂ i, (fun x : Measure S => x (B i)) ⁻¹' {((k i : ℝ≥0∞))} := by
      ext x; simp [s]
    rw [this]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_singleton _).preimage (Measure.measurable_coe (hB i))
  let H : Measure S → ℝ := fun μ => ∏ i, (poissonMeasure (μ (B i)).toNNReal).real {k i}
  have hH : Measurable H := by
    exact Finset.measurable_prod Finset.univ fun i _ =>
      (measurable_poissonMeasure_real_singleton (k i)).comp (Measure.measurable_coe (hB i))
  have hH_bound : ∀ μ : Measure S, |H μ| ≤ 1 := by
    intro μ
    simp only [H]
    rw [Finset.abs_prod]
    calc ∏ i ∈ Finset.univ, |(poissonMeasure (μ (B i)).toNNReal).real {k i}|
        ≤ ∏ _i ∈ (Finset.univ : Finset (Fin n)), (1 : ℝ) := by
          refine Finset.prod_le_prod₀ ?_ ?_
          · intro i _
            exact abs_nonneg _
          · intro i _
            exact abs_poissonMeasure_real_le_one _ _
      _ = 1 := by simp
  have hHX_int : Integrable (H ∘ η) P := by
    refine Integrable.of_bound ?_ 1 ?_
    · exact (hH.aemeasurable.comp_aemeasurable hηmeas.aemeasurable).aestronglyMeasurable
    · filter_upwards with ω
      rw [Real.norm_eq_abs]
      exact hH_bound (η ω)
  have hInt : ∀ᵐ μ ∂(P.map η), ∫ y, s.indicator (fun _ => (1 : ℝ)) y ∂(poissonKernel S μ) = H μ := by
    filter_upwards [ae_isBoundedlyFinite_map hξ.directing] with μ hμ
    rw [integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one]
    exact poissonKernel_real_counts hμ hB hBb hdisj k
  have hF : Measurable (s.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hs
  have hFb : ∀ y : Measure S, |(s.indicator fun _ => (1 : ℝ)) y| ≤ 1 := by
    intro y
    by_cases hy : y ∈ s <;> simp [Set.indicator, hy]
  have hcond := condExp_comp_ae_eq_of_hasCondDistrib hηmeas hξ.hasCondDistrib
    (F := s.indicator fun _ => (1 : ℝ)) hF 1 hFb hH hHX_int hInt
  have hfun : (s.indicator fun _ => (1 : ℝ)) ∘ ξ =ᵐ[P]
      {ω | ∀ i, ξ ω (B i) = (k i : ℝ≥0∞)}.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards with ω
    simp [s, Set.indicator, Function.comp_apply]
  have h1 : P[{ω | ∀ i, ξ ω (B i) = (k i : ℝ≥0∞)}.indicator (fun _ => (1 : ℝ)) |
      MeasurableSpace.comap η inferInstance] =ᵐ[P] H ∘ η :=
    (condExp_congr_ae hfun).symm.trans hcond
  refine h1.trans ?_
  filter_upwards with ω
  simp [H, Function.comp_apply]

/-- Real-valued Fubini for the composition product of a measure and a Markov kernel. -/
lemma real_compProd_apply_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [SFinite μ] {κ : Kernel α β} [IsMarkovKernel κ]
    {A : Set α} {s : Set β} (hA : MeasurableSet A) (hs : MeasurableSet s) :
    (μ ⊗ₘ κ).real (A ×ˢ s) = ∫ a in A, (κ a).real s ∂μ := by
  rw [Measure.real_def, Measure.compProd_apply_prod hA hs]
  have hmeas : Measurable (fun a => κ a s) := Kernel.measurable_coe κ hs
  have hint : ∀ᵐ a ∂(μ.restrict A), κ a s < ∞ := by
    filter_upwards with a
    exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (by rw [measure_univ]; exact ENNReal.one_lt_top)
  rw [← integral_toReal hmeas.aemeasurable hint]
  simp_rw [Measure.real_def]

omit [IsProbabilityMeasure P] in
/-- Reindexing of the count characterization to an arbitrary finite index type. -/
private lemma condExp_counts_fintype [Bornology S] {ξ η : Ω → Measure S}
    (hcond : ∀ (n : ℕ) (B : Fin n → Set S), (∀ i, MeasurableSet (B i)) →
      (∀ i, Bornology.IsBounded (B i)) → Pairwise (Function.onFun Disjoint B) → ∀ k : Fin n → ℕ,
        P⟦{ω | ∀ i, ξ ω (B i) = (k i : ℝ≥0∞)} | MeasurableSpace.comap η inferInstance⟧ =ᵐ[P]
          fun ω ↦ ∏ i, (poissonMeasure (η ω (B i)).toNNReal).real {k i})
    {ι : Type*} [Fintype ι] (D : ι → Set S) (hD : ∀ i, MeasurableSet (D i))
    (hDb : ∀ i, Bornology.IsBounded (D i)) (hdisj : Pairwise (Function.onFun Disjoint D))
    (q : ι → ℕ) :
    P⟦{ω | ∀ i, ξ ω (D i) = (q i : ℝ≥0∞)} | MeasurableSpace.comap η inferInstance⟧ =ᵐ[P]
      fun ω ↦ ∏ i, (poissonMeasure (η ω (D i)).toNNReal).real {q i} := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let B : Fin (Fintype.card ι) → Set S := fun j => D (e.symm j)
  let k : Fin (Fintype.card ι) → ℕ := fun j => q (e.symm j)
  have hB : ∀ j, MeasurableSet (B j) := fun j => hD _
  have hBb : ∀ j, Bornology.IsBounded (B j) := fun j => hDb _
  have hdisjB : Pairwise (Function.onFun Disjoint B) := by
    intro j j' hjj'
    have hne : e.symm j ≠ e.symm j' := fun h => hjj' (e.symm.injective h)
    exact hdisj hne
  have hc := hcond (Fintype.card ι) B hB hBb hdisjB k
  have hset : {ω : Ω | ∀ j : Fin (Fintype.card ι), ξ ω (B j) = (k j : ℝ≥0∞)} =
      {ω : Ω | ∀ i : ι, ξ ω (D i) = (q i : ℝ≥0∞)} := by
    ext ω
    constructor
    · intro h i
      have := h (e i)
      simpa [B, k] using this
    · intro h j
      have := h (e.symm j)
      simpa [B, k] using this
  rw [hset] at hc
  refine hc.trans ?_
  filter_upwards with ω
  let f : ι → ℝ := fun i => (poissonMeasure (η ω (D i)).toNNReal).real {q i}
  have hprod : (∏ j : Fin (Fintype.card ι), (poissonMeasure (η ω (B j)).toNNReal).real {k j}) =
      ∏ i : ι, f i := by
    simpa [B, k, f] using (Equiv.prod_comp e.symm f)
  rw [hprod]

/-- Equality of the real joint measure of the counts on disjoint bounded sets. -/
lemma counts_real_eq_of_disjoint [Bornology S] [LocalizedSpace S] {ξ η : Ω → Measure S}
    (hξ : Measurable ξ) (hη : IsRandomMeasure η P)
    (hcond : ∀ (n : ℕ) (B : Fin n → Set S), (∀ i, MeasurableSet (B i)) →
      (∀ i, Bornology.IsBounded (B i)) → Pairwise (Function.onFun Disjoint B) → ∀ k : Fin n → ℕ,
        P⟦{ω | ∀ i, ξ ω (B i) = (k i : ℝ≥0∞)} | MeasurableSpace.comap η inferInstance⟧ =ᵐ[P]
          fun ω ↦ ∏ i, (poissonMeasure (η ω (B i)).toNNReal).real {k i})
    {ι : Type*} [Fintype ι] (D : ι → Set S) (hD : ∀ i, MeasurableSet (D i))
    (hDb : ∀ i, Bornology.IsBounded (D i)) (hdisj : Pairwise (Function.onFun Disjoint D))
    (q : ι → ℕ) {A : Set (Measure S)} (hA : MeasurableSet A) :
    P.real (η ⁻¹' A ∩ ξ ⁻¹' {x | ∀ i, x (D i) = (q i : ℝ≥0∞)}) =
      ((P.map η) ⊗ₘ poissonKernel S).real (A ×ˢ {x | ∀ i, x (D i) = (q i : ℝ≥0∞)}) := by
  classical
  have hMarkov : IsMarkovKernel (poissonKernel S) :=
    (isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel
  let s : Set (Measure S) := {x | ∀ i, x (D i) = (q i : ℝ≥0∞)}
  have hs : MeasurableSet s := by
    have : s = ⋂ i, (fun x : Measure S => x (D i)) ⁻¹' {((q i : ℝ≥0∞))} := by
      ext x; simp [s]
    rw [this]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_singleton _).preimage (Measure.measurable_coe (hD i))
  let H : Measure S → ℝ := fun μ => ∏ i, (poissonMeasure (μ (D i)).toNNReal).real {q i}
  have hH : Measurable H := by
    exact Finset.measurable_prod Finset.univ fun i _ =>
      (measurable_poissonMeasure_real_singleton (q i)).comp (Measure.measurable_coe (hD i))
  have hc := condExp_counts_fintype hcond D hD hDb hdisj q
  have hηmeas : Measurable η := hη.measurable
  have hm : MeasurableSpace.comap η (inferInstance : MeasurableSpace (Measure S)) ≤
      (inferInstance : MeasurableSpace Ω) := hηmeas.comap_le
  let Q : Ω → ℝ := MeasureTheory.condExp (MeasurableSpace.comap η inferInstance) P
    ((ξ ⁻¹' s).indicator (fun _ => (1 : ℝ)))
  have hind1 : P.real (η ⁻¹' A ∩ ξ ⁻¹' s) =
      ∫ ω in η ⁻¹' A, (ξ ⁻¹' s).indicator (fun _ => (1 : ℝ)) ω ∂P := by
    have hE : MeasurableSet (η ⁻¹' A ∩ ξ ⁻¹' s) :=
      (hA.preimage hηmeas).inter (hs.preimage hξ)
    have h1 : ∫ ω, (η ⁻¹' A ∩ ξ ⁻¹' s).indicator (fun _ => (1 : ℝ)) ω ∂P =
        P.real (η ⁻¹' A ∩ ξ ⁻¹' s) := by
      rw [integral_indicator_const (1 : ℝ) hE, smul_eq_mul, mul_one]
    rw [← h1, ← integral_indicator (hA.preimage hηmeas)]
    apply integral_congr_ae
    filter_upwards with ω
    by_cases h : ω ∈ η ⁻¹' A <;> simp [Set.indicator, h, Set.mem_inter_iff]
  have hind2 : ∫ ω in η ⁻¹' A, (ξ ⁻¹' s).indicator (fun _ => (1 : ℝ)) ω ∂P =
      ∫ ω in η ⁻¹' A, Q ω ∂P := by
    have hint : Integrable ((ξ ⁻¹' s).indicator (fun _ => (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator (hs.preimage hξ)
    exact (setIntegral_condExp hm hint (hA.preimage (comap_measurable η))).symm
  have hind3 : ∫ ω in η ⁻¹' A, Q ω ∂P = ∫ m in A, H m ∂(P.map η) := by
    have hEq : Q =ᵐ[P] H ∘ η := by
      simpa [Q, s, H, Function.comp_def] using hc
    calc
      ∫ ω in η ⁻¹' A, Q ω ∂P = ∫ ω in η ⁻¹' A, H (η ω) ∂P := by
            apply setIntegral_congr_ae (hA.preimage hηmeas)
            filter_upwards [hEq] with ω hω _
            exact hω
      _ = ∫ m in A, H m ∂(P.map η) := by
            exact (setIntegral_map (μ := P) (g := η) (f := H) hA hH.aestronglyMeasurable hηmeas.aemeasurable).symm
  have hind4 : ∫ m in A, H m ∂(P.map η) =
      ∫ m in A, (poissonKernel S m).real s ∂(P.map η) := by
    apply setIntegral_congr_ae hA
    filter_upwards [ae_isBoundedlyFinite_map hη] with m hμm _
    have hcount := poissonKernel_real_counts hμm hD hDb hdisj q
    exact hcount.symm
  have hR : ((P.map η) ⊗ₘ poissonKernel S).real (A ×ˢ s) =
      ∫ m in A, (poissonKernel S m).real s ∂(P.map η) :=
    real_compProd_apply_prod hA hs
  have hL : P.real (η ⁻¹' A ∩ ξ ⁻¹' s) = ∫ m in A, H m ∂(P.map η) :=
    hind1.trans (hind2.trans hind3)
  rw [hL, hR]
  exact hind4

end Kallenberg.Internal.PointProcesses
