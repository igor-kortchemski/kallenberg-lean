/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.BinomialLaw
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.SymmetricUnder
public import Kallenberg.Internal.PointProcesses.BinomialProcesses
public import Kallenberg.Internal.PointProcesses.ConditionalLaplaceTransforms
public import Mathlib.MeasureTheory.Integral.Indicator

/-! # MixedProcessSymmetry

Symmetry of mixed Poisson and mixed binomial processes, including the equivalence between symmetry
and the mixed Poisson or mixed binomial representation for simple point processes. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval Asymptotics

namespace Kallenberg.Internal.PointProcesses

attribute [local instance] isMarkovKernel_binomialProcessLaw

private local instance isMarkovKernel_poissonKernel {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] : IsMarkovKernel (poissonKernel S) :=
  (isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel

private lemma nnreal_smul_measure_isBoundedlyFinite {S : Type*} [MeasurableSpace S] [Bornology S]
    {μ : Measure S} [μ.IsBoundedlyFinite] (a : ℝ≥0) :
    ((a : ℝ≥0∞) • μ).IsBoundedlyFinite := by
  refine ⟨fun B hB => ?_⟩
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top (by simp)
    (‹μ.IsBoundedlyFinite›.measure_lt_top_of_isBounded hB)

private lemma map_eval_eq_bind_of_hasCondDistrib {Ω S T : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [SFinite P] [MeasurableSpace S] [MeasurableSpace T]
    {ξ : Ω → Measure S} {X : Ω → T} {κ : Kernel T (Measure S)} [IsSFiniteKernel κ]
    (h : HasCondDistrib ξ X κ P) {B : Set S} (hB : MeasurableSet B) :
    P.map (fun ω => ξ ω B) =
      P.bind (fun ω => (κ (X ω)).map (fun ν : Measure S => ν B)) := by
  let F : Measure S → ℝ≥0∞ := fun ν => ν B
  have hF : Measurable F := Measure.measurable_coe hB
  have h1 : P.map (fun ω => ξ ω B) =
      (P.map (fun ω => (X ω, ξ ω))).map (F ∘ Prod.snd) := by
    rw [AEMeasurable.map_map_of_aemeasurable (g := F ∘ Prod.snd)
      (f := fun ω => (X ω, ξ ω)) (hF.comp measurable_snd).aemeasurable h.aemeasurable]
    rfl
  have h2 : ((P.map X) ⊗ₘ κ).map (F ∘ Prod.snd) =
      ((P.map X).bind κ).map F := by
    rw [← Measure.map_map hF measurable_snd]
    change ((P.map X) ⊗ₘ κ).snd.map F = ((P.map X).bind κ).map F
    rw [Measure.snd_compProd]
  have h3 : ((P.map X).bind κ).map F =
      P.bind (fun ω => (κ (X ω)).map F) := by
    rw [Measure.map_bind κ.aemeasurable hF.aemeasurable]
    change ((fun μ : Measure (Measure S) => μ.map F) ∘ κ) ∘ₘ (P.map X) =
      ((fun μ : Measure (Measure S) => μ.map F) ∘ κ ∘ X) ∘ₘ P
    rw [Measure.bind_map h.aemeasurable_fst
      ((Measure.measurable_map F hF).comp κ.measurable).aemeasurable]
    rfl
  calc
    P.map (fun ω => ξ ω B) = (P.map (fun ω => (X ω, ξ ω))).map (F ∘ Prod.snd) := h1
    _ = ((P.map X) ⊗ₘ κ).map (F ∘ Prod.snd) := by rw [h.map_eq]
    _ = ((P.map X).bind κ).map F := h2
    _ = P.bind (fun ω => (κ (X ω)).map F) := h3

private lemma poissonKernel_eval_eq_top_of_eq_top {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {m : Measure S} (hm : m.IsBoundedlyFinite) {B : Set S} (hB : MeasurableSet B)
    (hBtop : m B = ∞) :
    poissonKernel S m {ν | ν B = ∞} = 1 := by
  let κ := poissonKernel S m
  have hPK : IsPoissonProcess (fun ν : Measure S => ν) m κ :=
    (isPoissonKernel_poissonKernel (S := S)).1.isPoissonProcess m hm
  let f : S → ℝ≥0∞ := B.indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hB
  have hlin := lintegral_oneSubExpNeg_poisson hPK hf
  have hfint : ∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂m = ENNReal.oneSubExpNeg 1 * m B := by
    rw [← lintegral_indicator_const hB (ENNReal.oneSubExpNeg 1)]
    congr with s
    by_cases hs : s ∈ B
    · simp [f, hs]
    · simp [f, hs, oneSubExpNeg_zero]
  have hpos : ENNReal.oneSubExpNeg 1 ≠ 0 := by
    have h1 : (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) := by norm_num
    rw [h1, (oneSubExpNeg_spec).1]
    have hreal : 0 < 1 - Real.exp (-((1 : ℝ≥0) : ℝ)) := by
      have := Real.exp_lt_one_iff.mpr (show -((1 : ℝ≥0) : ℝ) < 0 by norm_num)
      linarith
    exact (ENNReal.ofReal_pos.mpr hreal).ne'
  have hRHS : ENNReal.oneSubExpNeg (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂m) = 1 := by
    rw [hfint, hBtop, ENNReal.mul_top hpos, (oneSubExpNeg_spec).2]
  have hfeq : ∀ ν : Measure S, ∫⁻ s, f s ∂ν = ν B := by
    intro ν
    have h := lintegral_indicator_const (μ := ν) hB (1 : ℝ≥0∞)
    simpa [f] using h
  have hLHS : ∫⁻ ν, ENNReal.oneSubExpNeg (ν B) ∂κ = 1 := by
    simpa [hfeq] using hlin.trans hRHS
  have hmeasF : Measurable (fun ν : Measure S => ENNReal.oneSubExpNeg (ν B)) :=
    measurable_oneSubExpNeg.comp (Measure.measurable_coe hB)
  have hLe : ∀ ν : Measure S, ENNReal.oneSubExpNeg (ν B) ≤ 1 :=
    fun ν => oneSubExpNeg_le_one _
  have hprob : κ Set.univ = 1 :=
    ((isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel.isProbabilityMeasure m).measure_univ
  have hsub : ∫⁻ ν, (1 - ENNReal.oneSubExpNeg (ν B)) ∂κ = 0 := by
    rw [lintegral_sub hmeasF (by rw [hLHS]; exact ENNReal.one_ne_top)
      (Filter.Eventually.of_forall hLe), lintegral_const]
    simp [hLHS, hprob]
  have hae : (fun ν : Measure S => 1 - ENNReal.oneSubExpNeg (ν B)) =ᵐ[κ] 0 :=
    (lintegral_eq_zero_iff (measurable_const.sub hmeasF)).mp hsub
  have hae1 : ∀ᵐ ν ∂κ, ENNReal.oneSubExpNeg (ν B) = 1 := by
    filter_upwards [hae] with ν hν
    have h0 : 1 - ENNReal.oneSubExpNeg (ν B) = 0 := hν
    exact le_antisymm (hLe ν) (tsub_eq_zero_iff_le.mp h0)
  have haetop : ∀ᵐ ν ∂κ, ν B = ∞ := by
    filter_upwards [hae1] with ν hν
    exact (oneSubExpNeg_eq_one_iff _).mp hν
  have hcompl : κ {ν : Measure S | ¬ ν B = ∞} = 0 := (ae_iff).mp haetop
  have hmeas_set : MeasurableSet {ν : Measure S | ν B = ∞} :=
    measurableSet_eq_fun (Measure.measurable_coe hB) measurable_const
  have hset : {ν : Measure S | ¬ ν B = ∞} = {ν : Measure S | ν B = ∞}ᶜ := by
    ext ν; simp
  rw [hset] at hcompl
  have hzero : κ Set.univ - κ {ν : Measure S | ν B = ∞} = 0 := by
    rw [← measure_compl hmeas_set (measure_ne_top κ _), hcompl]
  have hle : κ Set.univ ≤ κ {ν : Measure S | ν B = ∞} := tsub_eq_zero_iff_le.mp hzero
  exact (le_antisymm (measure_mono (Set.subset_univ _)) hle).trans hprob

private lemma poissonKernel_eval_eq_of_eval_eq {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {m m' : Measure S} (hm : m.IsBoundedlyFinite)
    (hm' : m'.IsBoundedlyFinite) {B B' : Set S} (hB : MeasurableSet B) (hB' : MeasurableSet B')
    (h : m B = m' B') :
    (poissonKernel S m).map (fun ν => ν B) =
      (poissonKernel S m').map (fun ν => ν B') := by
  by_cases htop : m B = ∞
  · have htop' : m' B' = ∞ := h ▸ htop
    have hprob_m : poissonKernel S m Set.univ = 1 := measure_univ
    have hprob_m' : poissonKernel S m' Set.univ = 1 := measure_univ
    have hae1 : (fun ν : Measure S => ν B) =ᵐ[poissonKernel S m] (fun _ => ∞) := by
      have h1 := poissonKernel_eval_eq_top_of_eq_top hm hB htop
      have hE : ∀ᵐ ν ∂poissonKernel S m, ν B = ∞ := by
        rw [ae_iff]
        have hset : {ν : Measure S | ¬ ν B = ∞} = {ν : Measure S | ν B = ∞}ᶜ := by
          ext ν; simp
        rw [hset]
        have hmeas_set : MeasurableSet {ν : Measure S | ν B = ∞} :=
          measurableSet_eq_fun (Measure.measurable_coe hB) measurable_const
        rw [measure_compl hmeas_set (measure_ne_top _ _), measure_univ, h1, tsub_self]
      simpa [Filter.EventuallyEq] using hE
    have hae2 : (fun ν : Measure S => ν B') =ᵐ[poissonKernel S m'] (fun _ => ∞) := by
      have h1 := poissonKernel_eval_eq_top_of_eq_top hm' hB' htop'
      have hE : ∀ᵐ ν ∂poissonKernel S m', ν B' = ∞ := by
        rw [ae_iff]
        have hset : {ν : Measure S | ¬ ν B' = ∞} = {ν : Measure S | ν B' = ∞}ᶜ := by
          ext ν; simp
        rw [hset]
        have hmeas_set : MeasurableSet {ν : Measure S | ν B' = ∞} :=
          measurableSet_eq_fun (Measure.measurable_coe hB') measurable_const
        rw [measure_compl hmeas_set (measure_ne_top _ _), measure_univ, h1, tsub_self]
      simpa [Filter.EventuallyEq] using hE
    rw [Measure.map_congr hae1, Measure.map_congr hae2, Measure.map_const, Measure.map_const,
      hprob_m, hprob_m']
  · have htop' : m' B' ≠ ∞ := by rw [← h]; exact htop
    have hPK : IsPoissonProcess (fun ν : Measure S => ν) m (poissonKernel S m) :=
      (isPoissonKernel_poissonKernel (S := S)).1.isPoissonProcess m hm
    have hPK' : IsPoissonProcess (fun ν : Measure S => ν) m' (poissonKernel S m') :=
      (isPoissonKernel_poissonKernel (S := S)).1.isPoissonProcess m' hm'
    calc
      (poissonKernel S m).map (fun ν => ν B)
          = (poissonMeasure (m B).toNNReal).map (fun n : ℕ => (n : ℝ≥0∞)) :=
            (hPK.hasLaw_apply B hB htop).map_eq
      _ = (poissonMeasure (m' B').toNNReal).map (fun n : ℕ => (n : ℝ≥0∞)) := by rw [h]
      _ = (poissonKernel S m').map (fun ν => ν B') :=
            (hPK'.hasLaw_apply B' hB' htop').map_eq.symm

private lemma binomialProcessLaw_eval_eq_of_eval_eq {S : Type*} [MeasurableSpace S]
    {m m' : Measure S} [IsProbabilityMeasure m] [IsProbabilityMeasure m']
    {B B' : Set S} (hB : MeasurableSet B) (hB' : MeasurableSet B') (h : m B = m' B') (n : ℕ) :
    (binomialProcessLaw m n).map (fun ν => ν B) =
      (binomialProcessLaw m' n).map (fun ν => ν B') := by
  have hmB_le : m B ≤ (1 : ℝ≥0∞) := by
    simpa [measure_univ] using (measure_mono (Set.subset_univ B) : m B ≤ m Set.univ)
  have hmB_ne : m B ≠ ∞ := ne_of_lt (lt_of_le_of_lt hmB_le ENNReal.one_lt_top)
  let p : I := ⟨(m B).toReal, ENNReal.toReal_nonneg, by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top hmB_le⟩
  have hmB_eq : m B = ENNReal.ofReal p.val := by
    change m B = ENNReal.ofReal (m B).toReal
    exact (ENNReal.ofReal_toReal hmB_ne).symm
  have hm'B'_eq : m' B' = ENNReal.ofReal p.val := by
    rw [← h]
    exact hmB_eq
  have := isProbabilityMeasure_binomialProcessLaw m n
  have := isProbabilityMeasure_binomialProcessLaw m' n
  have hId : IsBinomialProcess (id : Measure S → Measure S) m n (binomialProcessLaw m n) :=
    ⟨measurable_id, inferInstance, HasLaw.id⟩
  have hId' : IsBinomialProcess (id : Measure S → Measure S) m' n (binomialProcessLaw m' n) :=
    ⟨measurable_id, inferInstance, HasLaw.id⟩
  have h1 := (hasLaw_apply_of_isBinomialProcess hId hB hmB_eq).map_eq
  have h2 := (hasLaw_apply_of_isBinomialProcess hId' hB' hm'B'_eq).map_eq
  calc
    (binomialProcessLaw m n).map (fun ν => ν B)
        = (binomial n p).map (fun k : ℕ => (k : ℝ≥0∞)) := h1
    _ = (binomialProcessLaw m' n).map (fun ν => ν B') := h2.symm

private lemma symm_of_mixed {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite]
    (hξ : IsPointProcess ξ P)
    (h : (∃ α : Ω → ℝ≥0, IsMixedPoissonProcess ξ μ α P) ∨
      ∃ κ : Ω → ℕ, IsMixedBinomialProcess ξ ((μ Set.univ)⁻¹ • μ) κ P) :
    ∀ B B', MeasurableSet B → MeasurableSet B' → μ B = μ B' →
      IdentDistrib (fun ω ↦ ξ ω B) (fun ω ↦ ξ ω B') P P := by
  intro B B' hB hB' hμBB'
  have hmeasB : Measurable fun ω : Ω => ξ ω B :=
    (Measure.measurable_coe hB).comp hξ.measurable
  have hmeasB' : Measurable fun ω : Ω => ξ ω B' :=
    (Measure.measurable_coe hB').comp hξ.measurable
  refine ⟨hmeasB.aemeasurable, hmeasB'.aemeasurable, ?_⟩
  rcases h with ⟨α, hα⟩ | ⟨κvar, hκ⟩
  · have hcond : HasCondDistrib ξ (fun ω => (α ω : ℝ≥0∞) • μ) (poissonKernel S) P :=
      hα.isCoxProcess.hasCondDistrib
    have hmap1 := map_eval_eq_bind_of_hasCondDistrib hcond hB
    have hmap2 := map_eval_eq_bind_of_hasCondDistrib hcond hB'
    have hpoint : ∀ ω : Ω,
        (poissonKernel S ((α ω : ℝ≥0∞) • μ)).map (fun ν : Measure S => ν B) =
          (poissonKernel S ((α ω : ℝ≥0∞) • μ)).map (fun ν : Measure S => ν B') := by
      intro ω
      apply poissonKernel_eval_eq_of_eval_eq (nnreal_smul_measure_isBoundedlyFinite (α ω))
        (nnreal_smul_measure_isBoundedlyFinite (α ω)) hB hB'
      rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, hμBB']
    rw [hmap1, hmap2]
    congr 1
    funext ω
    exact hpoint ω
  · let ν : Measure S := (μ Set.univ)⁻¹ • μ
    have : IsProbabilityMeasure ν := hκ.isProbabilityMeasure
    have hcond : HasCondDistrib ξ κvar (Kernel.ofFunOfCountable (binomialProcessLaw ν)) P :=
      hκ.hasCondDistrib
    have hmap1 := map_eval_eq_bind_of_hasCondDistrib hcond hB
    have hmap2 := map_eval_eq_bind_of_hasCondDistrib hcond hB'
    have hνBB' : ν B = ν B' := by
      dsimp [ν]
      rw [hμBB']
    have hpoint : ∀ ω : Ω,
        (Kernel.ofFunOfCountable (binomialProcessLaw ν) (κvar ω)).map (fun m : Measure S => m B) =
          (Kernel.ofFunOfCountable (binomialProcessLaw ν) (κvar ω)).map (fun m : Measure S => m B') := by
      intro ω
      exact binomialProcessLaw_eval_eq_of_eval_eq hB hB' hνBB' (κvar ω)
    rw [hmap1, hmap2]
    congr 1
    funext ω
    exact hpoint ω

private lemma symm_of_mixed_or {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S] [Bornology S]
    [LocalizedSpace S] {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite]
    [NullSingletonClass μ] (hξ : IsPointProcess ξ P)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (h : (∃ α : Ω → ℝ≥0, IsMixedPoissonProcess ξ μ α P) ∨
      ∃ κ : Ω → ℕ, IsMixedBinomialProcess ξ ((μ Set.univ)⁻¹ • μ) κ P) :
    IsSymmetricUnder ξ μ P := by
  have h3 := symm_of_mixed hξ h
  exact isSymmetricUnder_of_identDistrib_of_isBounded hξ.toIsRandomMeasure (.inl hs) fun B B' hB hBb hB' hB'b hμBB' =>
    h3 B B' hB hB' hμBB'

/-- A simple point process is symmetric under a diffuse boundedly finite measure if and only if it
is mixed Poisson when the total mass is infinite, or mixed binomial based on the normalized measure
when the total mass is finite. -/
lemma isSymmetricUnder_iff_of_simple_of_imp {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite]
    [NullSingletonClass μ] (hξ : IsPointProcess ξ P)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hTop : μ Set.univ = ∞ →
      (IsSymmetricUnder ξ μ P → ∃ α : Ω → ℝ≥0, IsMixedPoissonProcess ξ μ α P))
    (hfin : μ Set.univ < ∞ →
      (IsSymmetricUnder ξ μ P → ∃ κ : Ω → ℕ, IsMixedBinomialProcess ξ ((μ Set.univ)⁻¹ • μ) κ P)) :
    (μ Set.univ = ∞ → (IsSymmetricUnder ξ μ P ↔ ∃ α : Ω → ℝ≥0, IsMixedPoissonProcess ξ μ α P)) ∧
      (μ Set.univ < ∞ →
        (IsSymmetricUnder ξ μ P ↔ ∃ κ : Ω → ℕ, IsMixedBinomialProcess ξ ((μ Set.univ)⁻¹ • μ) κ P)) := by
  constructor
  · intro htop
    constructor
    · intro hsym
      exact hTop htop hsym
    · rintro ⟨α, hα⟩
      exact symm_of_mixed_or hξ hs (Or.inl ⟨α, hα⟩)
  · intro hfinlt
    constructor
    · intro hsym
      exact hfin hfinlt hsym
    · rintro ⟨κ, hκ⟩
      exact symm_of_mixed_or hξ hs (Or.inr ⟨κ, hκ⟩)

/-- For a simple point process, symmetry under a diffuse boundedly finite measure is equivalent to
the mixed Poisson or mixed binomial representation and to invariance of the one-dimensional laws
under equal-mass sets. -/
lemma isSymmetricUnder_tfae_of_simple_of_imp {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite]
    [NullSingletonClass μ] (hξ : IsPointProcess ξ P)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hTop : μ Set.univ = ∞ →
      (IsSymmetricUnder ξ μ P → ∃ α : Ω → ℝ≥0, IsMixedPoissonProcess ξ μ α P))
    (hfin : μ Set.univ < ∞ →
      (IsSymmetricUnder ξ μ P → ∃ κ : Ω → ℕ, IsMixedBinomialProcess ξ ((μ Set.univ)⁻¹ • μ) κ P)) :
    [IsSymmetricUnder ξ μ P,
      (∃ α : Ω → ℝ≥0, IsMixedPoissonProcess ξ μ α P) ∨
        ∃ κ : Ω → ℕ, IsMixedBinomialProcess ξ ((μ Set.univ)⁻¹ • μ) κ P,
      ∀ B B', MeasurableSet B → MeasurableSet B' → μ B = μ B' →
        IdentDistrib (fun ω ↦ ξ ω B) (fun ω ↦ ξ ω B') P P,
      ∀ B B', MeasurableSet B → Bornology.IsBounded B → MeasurableSet B' → Bornology.IsBounded B' → μ B = μ B' →
        IdentDistrib (fun ω ↦ ξ ω B) (fun ω ↦ ξ ω B') P P].TFAE := by
  tfae_have 1 → 2 := by
    intro hsym
    by_cases htop : μ Set.univ = ∞
    · exact Or.inl (hTop htop hsym)
    · exact Or.inr (hfin (lt_top_iff_ne_top.mpr htop) hsym)
  tfae_have 2 → 3 := fun h => symm_of_mixed hξ h
  tfae_have 3 → 4 := fun h B B' hB hBb hB' hB'b hμBB' => h B B' hB hB' hμBB'
  tfae_have 4 → 1 := isSymmetricUnder_of_identDistrib_of_isBounded hξ.toIsRandomMeasure (.inl hs)
  tfae_finish

end Kallenberg.Internal.PointProcesses
