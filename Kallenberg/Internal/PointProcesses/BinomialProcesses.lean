/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.Internal.PointProcesses.BinomialLaw
public import Kallenberg.Internal.PointProcesses.Laws
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-! # Auxiliary results: the definition of binomial processes

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.DefinitionChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.PointProcesses

universe u v

/-! ### Auxiliary lemmas on Bernoulli sums and binomial laws -/

private lemma coe_toNNReal_unitInterval (p : I) :
    (unitInterval.toNNReal p : ℝ≥0∞) = ENNReal.ofReal (p : ℝ) := by
  rw [ENNReal.ofReal_eq_coe_nnreal p.2.1]
  rfl

private lemma coe_toNNReal_symm_unitInterval (p : I) :
    (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) = ENNReal.ofReal (1 - (p : ℝ)) := by
  have hreal : (unitInterval.toNNReal (unitInterval.symm p) : ℝ) = 1 - (p : ℝ) := by
    simp
  have hnn : unitInterval.toNNReal (unitInterval.symm p) =
      NNReal.mk (1 - (p : ℝ)) (by linarith [p.2.2]) := by
    ext
    exact hreal
  rw [hnn, ← ENNReal.ofReal_eq_coe_nnreal (by linarith [p.2.2])]

private lemma map_mem_bernoulli {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsProbabilityMeasure μ] {B : Set S} (hB : MeasurableSet B) {p : I}
    (hp : μ B = ENNReal.ofReal p) :
    μ.map (fun s => s ∈ B) = Ber(True, False, p) := by
  classical
  have hmeas : Measurable (fun s : S => s ∈ B) := measurable_mem.mpr hB
  ext C hC
  rw [Measure.map_apply hmeas hC, bernoulliMeasure_apply p hC]
  by_cases ht : True ∈ C <;> by_cases hf : False ∈ C
  · have hpre : (fun s : S => s ∈ B) ⁻¹' C = Set.univ := by
      ext s
      by_cases hs : s ∈ B <;> simp [hs, ht, hf]
    rw [hpre, measure_univ]
    simp [ht, hf]
  · have hpre : (fun s : S => s ∈ B) ⁻¹' C = B := by
      ext s
      by_cases hs : s ∈ B <;> simp [hs, ht, hf]
    rw [hpre, hp]
    simp [ht, hf, coe_toNNReal_unitInterval]
  · have hpre : (fun s : S => s ∈ B) ⁻¹' C = Bᶜ := by
      ext s
      by_cases hs : s ∈ B <;> simp [hs, ht, hf]
    rw [hpre, measure_compl hB (measure_ne_top μ B), measure_univ, hp]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 p.2.1]
    simp [ht, hf, coe_toNNReal_symm_unitInterval]
  · have hpre : (fun s : S => s ∈ B) ⁻¹' C = ∅ := by
      ext s
      by_cases hs : s ∈ B <;> simp [hs, ht, hf]
    rw [hpre, measure_empty]
    simp [ht, hf]

private lemma map_mem_setBernoulli {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsProbabilityMeasure μ] {B : Set S} (hB : MeasurableSet B) {p : I}
    (hp : μ B = ENNReal.ofReal p) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => μ)).map (fun y : Fin n → S => {i | y i ∈ B}) =
      setBer((Set.univ : Set (Fin n)), p) := by
  classical
  have hmeas : Measurable (fun s : S => s ∈ B) := measurable_mem.mpr hB
  let f : (Fin n → S) → (Fin n → Prop) := fun y i => y i ∈ B
  let g : (Fin n → Prop) → Set (Fin n) := fun q => {i | q i}
  have hf : Measurable f := measurable_pi_iff.2 (fun i => hmeas.comp (measurable_pi_apply i))
  have hg : Measurable g := MeasurableEquiv.setOfPred.symm.measurable
  rw [setBernoulli_eq_map, Measure.infinitePi_eq_pi]
  have hpi : (Measure.pi fun _ : Fin n => μ).map f =
      Measure.pi fun _ : Fin n => μ.map (fun s : S => s ∈ B) := by
    simpa [f] using
      (Measure.pi_map_pi (μ := fun _ : Fin n => μ)
        (f := fun _ : Fin n => fun s : S => s ∈ B) (fun _ => hmeas.aemeasurable))
  change (Measure.pi fun _ : Fin n => μ).map (g ∘ f) = _
  rw [← Measure.map_map hg hf, hpi]
  simp [g, map_mem_bernoulli hB hp]

private lemma map_ncard_setBer_fin_univ (n : ℕ) (p : I) :
    (setBer((Set.univ : Set (Fin n)), p)).map Set.ncard = binomial n p := by
  apply Measure.ext_of_singleton
  intro k
  rw [map_ncard_setBernoulli_singleton Set.finite_univ p k, binomial_singleton]
  simp

attribute [local instance] isProbabilityMeasure_binomialProcessLaw isMarkovKernel_binomialProcessLaw

/-! ### Estimates and measurability of binomial-process laws -/

private lemma binomialProcessLaw_univ_eq {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsProbabilityMeasure μ] (n : ℕ) :
    binomialProcessLaw μ n {m : Measure S | m Set.univ = (n : ℝ≥0∞)} = 1 := by
  rw [binomialProcessLaw]
  set F : (Fin n → S) → Measure S := fun y => ∑ i, Measure.dirac (y i)
  have hF : Measurable F := Kallenberg.Internal.Measure.measurable_sum_dirac n
  have hset : MeasurableSet {m : Measure S | m Set.univ = (n : ℝ≥0∞)} :=
    measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ) measurable_const
  rw [Measure.map_apply hF hset]
  have hpre : F ⁻¹' {m : Measure S | m Set.univ = (n : ℝ≥0∞)} = Set.univ := by
    ext y
    simp [F, Kallenberg.Internal.Measure.sum_dirac_univ]
  rw [hpre, measure_univ]

private lemma eval_sum_dirac_isPointMeasure {S : Type*} [MeasurableSpace S] [Bornology S]
    {n : ℕ} (y : Fin n → S) :
    (∑ i, Measure.dirac (y i)).IsPointMeasure := by
  intro B hB _
  refine ⟨Set.ncard {i | y i ∈ B}, ?_⟩
  exact finset_sum_dirac_apply_eq_ncard y hB

private lemma eval_sum_dirac_isBoundedlyFinite {S : Type*} [MeasurableSpace S] [Bornology S]
    {n : ℕ} (y : Fin n → S) :
    (∑ i, Measure.dirac (y i)).IsBoundedlyFinite := by
  have hfin : IsFiniteMeasure (∑ i, Measure.dirac (y i)) :=
    ⟨by rw [Kallenberg.Internal.Measure.sum_dirac_univ]; exact ENNReal.natCast_lt_top n⟩
  infer_instance

private lemma binomialProcessLaw_point {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] {μ : Measure S} [IsProbabilityMeasure μ] (n : ℕ) :
    binomialProcessLaw μ n {m : Measure S | m.IsBoundedlyFinite ∧ m.IsPointMeasure} = 1 := by
  rw [binomialProcessLaw]
  set F : (Fin n → S) → Measure S := fun y => ∑ i, Measure.dirac (y i)
  have hF : Measurable F := Kallenberg.Internal.Measure.measurable_sum_dirac n
  have hset : MeasurableSet {m : Measure S | m.IsBoundedlyFinite ∧ m.IsPointMeasure} :=
    measurableSet_isBoundedlyFinite_and_isPointMeasure
  rw [Measure.map_apply hF hset]
  have hpre : F ⁻¹' {m : Measure S | m.IsBoundedlyFinite ∧ m.IsPointMeasure} = Set.univ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨eval_sum_dirac_isBoundedlyFinite y, eval_sum_dirac_isPointMeasure y⟩
  rw [hpre, measure_univ]

/-! ### Checks of the definitions -/

/-- Check of `IsBinomialProcess`: for independent `x_1, …, x_n` with law `μ`, the sum `∑ δ_{x_i}` is
a binomial process. -/
theorem isBinomialProcess_sum_dirac {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {n : ℕ} {x : Fin n → Ω → S}
    (hx : ∀ i, Measurable (x i)) (hlaw : ∀ i, HasLaw (x i) μ P) (hind : iIndepFun x P) :
    IsBinomialProcess (fun ω ↦ ∑ i, Measure.dirac (x i ω)) μ n P := by
  have hF : Measurable (fun y : Fin n → S => ∑ i, Measure.dirac (y i)) :=
    Kallenberg.Internal.Measure.measurable_sum_dirac n
  have hcomp : Measurable (fun ω => (fun i => x i ω)) :=
    measurable_pi_iff.2 hx
  refine ⟨?_, inferInstance, ?_⟩
  · exact hF.comp hcomp
  · have hpi : HasLaw (fun ω i => x i ω) (Measure.pi fun _ : Fin n => μ) P :=
      hind.hasLaw_pi hlaw
    have hF_law : HasLaw (fun y : Fin n → S => ∑ i, Measure.dirac (y i))
        (binomialProcessLaw μ n) (Measure.pi fun _ : Fin n => μ) :=
      ⟨hF.aemeasurable, rfl⟩
    exact hF_law.comp hpi

/-- [kallenberg2021], before Lemma 15.2: the values of a binomial process are binomially
distributed. -/
theorem hasLaw_apply_of_isBinomialProcess {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] {ξ : Ω → Measure S} {μ : Measure S} {n : ℕ}
    (hξ : IsBinomialProcess ξ μ n P) {B : Set S} (hB : MeasurableSet B) {p : I}
    (hp : μ B = ENNReal.ofReal p) :
    HasLaw (fun ω ↦ ξ ω B) ((binomial n p).map fun k : ℕ ↦ (k : ℝ≥0∞)) P := by
  classical
  have hP : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
  let F : (Fin n → S) → Measure S := fun y => ∑ i, Measure.dirac (y i)
  have hF : Measurable F := Kallenberg.Internal.Measure.measurable_sum_dirac n
  let G : Measure S → ℝ≥0∞ := fun ν => ν B
  have hG : Measurable G := Measure.measurable_coe hB
  have hsetmeas : Measurable (fun y : Fin n → S => {i | y i ∈ B}) := by
    have hmeas : Measurable (fun s : S => s ∈ B) := measurable_mem.mpr hB
    exact (MeasurableEquiv.setOfPred.symm.measurable).comp
      (measurable_pi_iff.2 (fun i => hmeas.comp (measurable_pi_apply i)))
  have hmap_ncard : (Measure.pi (fun _ : Fin n => μ)).map
      (fun y : Fin n → S => Set.ncard {i | y i ∈ B}) = binomial n p := by
    calc
      (Measure.pi fun _ : Fin n => μ).map (fun y : Fin n → S => Set.ncard {i | y i ∈ B})
        = ((Measure.pi fun _ : Fin n => μ).map (fun y : Fin n → S => {i | y i ∈ B})).map
            Set.ncard := by
          rw [Measure.map_map measurable_ncard hsetmeas]
          rfl
      _ = (setBer((Set.univ : Set (Fin n)), p)).map Set.ncard := by
          rw [map_mem_setBernoulli hB hp n]
      _ = binomial n p := map_ncard_setBer_fin_univ n p
  have hmap : (binomialProcessLaw μ n).map G =
      (binomial n p).map (fun k : ℕ => (k : ℝ≥0∞)) := by
    rw [binomialProcessLaw, Measure.map_map hG hF]
    have hGF : G ∘ F =
        (fun k : ℕ => (k : ℝ≥0∞)) ∘ (fun y : Fin n → S => Set.ncard {i | y i ∈ B}) := by
      funext y
      exact finset_sum_dirac_apply_eq_ncard y hB
    rw [hGF]
    have h1 : Measure.map (Set.ncard ∘ (fun y : Fin n → S => {i | y i ∈ B}))
        (Measure.pi fun _ : Fin n => μ) = binomial n p := by
      simpa [Function.comp_def] using hmap_ncard
    have h2 : Measure.map ((fun k : ℕ => (k : ℝ≥0∞)) ∘ (Set.ncard ∘
        (fun y : Fin n → S => {i | y i ∈ B}))) (Measure.pi fun _ : Fin n => μ) =
        (binomial n p).map (fun k : ℕ => (k : ℝ≥0∞)) := by
      rw [← Measure.map_map (show Measurable (fun k : ℕ => (k : ℝ≥0∞)) by measurability)
        (measurable_ncard.comp hsetmeas), h1]
    simpa [Function.comp_def] using h2
  have hGlaw : HasLaw G ((binomialProcessLaw μ n).map G) (binomialProcessLaw μ n) :=
    hasLaw_map hG.aemeasurable
  have hcomp := hGlaw.comp hξ.hasLaw
  rw [hmap] at hcomp
  exact hcomp

/-- Check of `IsMixedBinomialProcess`: for a constant `κ = n` it is a binomial process. -/
theorem isMixedBinomialProcess_const_iff {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] {ξ : Ω → Measure S} {μ : Measure S} {n : ℕ} :
    IsMixedBinomialProcess ξ μ (fun _ ↦ n) P ↔ IsBinomialProcess ξ μ n P := by
  constructor
  · rintro ⟨hmeas, _, hμ, hcond⟩
    refine ⟨hmeas, hμ, ?_⟩
    simpa [Kernel.ofFunOfCountable] using
      (hasCondDistrib_const_iff (Y' := ξ) (x := n)
        (κ := Kernel.ofFunOfCountable (binomialProcessLaw μ))).1 hcond
  · rintro ⟨hmeas, hμ, hlaw⟩
    refine ⟨hmeas, measurable_const, hμ, ?_⟩
    apply (hasCondDistrib_const_iff (Y' := ξ) (x := n)
      (κ := Kernel.ofFunOfCountable (binomialProcessLaw μ))).2
    simpa [Kernel.ofFunOfCountable] using hlaw

/-- Check of `IsMixedBinomialProcess`: `κ` is the total mass, and on a Borel space the process is a
point process for every localization. -/
theorem ae_apply_univ_of_isMixedBinomialProcess {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] {ξ : Ω → Measure S} {μ : Measure S} {κ : Ω → ℕ}
    (hξ : IsMixedBinomialProcess ξ μ κ P) :
    (∀ᵐ ω ∂P, ξ ω Set.univ = κ ω) ∧
      ∀ [StandardBorelSpace S] [Bornology S] [LocalizedSpace S], IsPointProcess ξ P := by
  have hμ : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
  let K := Kernel.ofFunOfCountable (binomialProcessLaw μ)
  have hcond : HasCondDistrib ξ κ K P := hξ.hasCondDistrib
  constructor
  · let E : Set (ℕ × Measure S) := {q | q.2 Set.univ = (q.1 : ℝ≥0∞)}
    have hE : MeasurableSet E := by
      have h2 : Measurable fun q : ℕ × Measure S => q.2 Set.univ :=
        (Measure.measurable_coe MeasurableSet.univ).comp measurable_snd
      have h1 : Measurable fun q : ℕ × Measure S => (q.1 : ℝ≥0∞) :=
        Measurable.of_discrete.comp measurable_fst
      exact measurableSet_eq_fun h2 h1
    have hprob : P {ω | ξ ω Set.univ = (κ ω : ℝ≥0∞)} = 1 := by
      rw [hcond.measure_eq hE, Measure.compProd_apply hE]
      have hfun : (fun n : ℕ => K n (Prod.mk n ⁻¹' E)) = fun _ => (1 : ℝ≥0∞) := by
        funext n
        change binomialProcessLaw μ n {m : Measure S | m Set.univ = (n : ℝ≥0∞)} = 1
        exact binomialProcessLaw_univ_eq n
      rw [hfun, lintegral_const]
      simp
    have hmevent : MeasurableSet {ω : Ω | ξ ω Set.univ = (κ ω : ℝ≥0∞)} :=
      measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hξ.measurable)
        (Measurable.of_discrete.comp hξ.measurable_mixing)
    exact (mem_ae_iff_prob_eq_one hmevent).2 hprob
  · intro instSB instBor instLoc
    have hset : MeasurableSet {m : Measure S | m.IsBoundedlyFinite ∧ m.IsPointMeasure} :=
      measurableSet_isBoundedlyFinite_and_isPointMeasure
    let Ept : Set (ℕ × Measure S) := {q | q.2.IsBoundedlyFinite ∧ q.2.IsPointMeasure}
    have hEpt : MeasurableSet Ept := hset.preimage measurable_snd
    have hprob : P {ω | (ξ ω).IsBoundedlyFinite ∧ (ξ ω).IsPointMeasure} = 1 := by
      rw [hcond.measure_eq hEpt, Measure.compProd_apply hEpt]
      have hfun : (fun n : ℕ => K n (Prod.mk n ⁻¹' Ept)) = fun _ => (1 : ℝ≥0∞) := by
        funext n
        change binomialProcessLaw μ n
          {m : Measure S | m.IsBoundedlyFinite ∧ m.IsPointMeasure} = 1
        exact binomialProcessLaw_point n
      rw [hfun, lintegral_const]
      simp
    have hmevent : MeasurableSet {ω : Ω | (ξ ω).IsBoundedlyFinite ∧ (ξ ω).IsPointMeasure} :=
      hξ.measurable hset
    have hae : ∀ᵐ ω ∂P, (ξ ω).IsBoundedlyFinite ∧ (ξ ω).IsPointMeasure :=
      (mem_ae_iff_prob_eq_one hmevent).2 hprob
    refine ⟨⟨hξ.measurable, ?_⟩, ?_⟩
    · exact hae.mono fun ω h => h.1
    · exact hae.mono fun ω h => h.2

/-! ### Construction and disintegration of binomial processes -/

private noncomputable def genFamily (S : Type*) [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S] :
    Set (Set S) :=
  Set.range (fun s : Finset ℕ => ⋂ i ∈ s, MeasurableSpace.natGeneratingSequence S i)

private lemma genFamily_countable (S : Type*) [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S] :
    (genFamily S).Countable := by
  dsimp [genFamily]
  exact Set.countable_range _

private lemma genFamily_isPiSystem (S : Type*) [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S] :
    IsPiSystem (genFamily S) := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
  refine ⟨s ∪ t, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union]
  constructor
  · intro hx
    exact ⟨fun i hi => hx i (Or.inl hi), fun i hi => hx i (Or.inr hi)⟩
  · rintro ⟨hs, ht⟩ i (hi | hi)
    · exact hs i hi
    · exact ht i hi

private lemma genFamily_generate (S : Type*) [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S] :
    MeasurableSpace.generateFrom (genFamily S) = ‹MeasurableSpace S› := by
  have hnat := MeasurableSpace.generateFrom_natGeneratingSequence S
  have hle1 : MeasurableSpace.generateFrom (genFamily S) ≤
      MeasurableSpace.generateFrom (Set.range (MeasurableSpace.natGeneratingSequence S)) := by
    apply MeasurableSpace.generateFrom_le
    rintro c ⟨s, rfl⟩
    exact s.measurableSet_biInter (fun i hi =>
      MeasurableSpace.measurableSet_generateFrom (Set.mem_range_self i))
  have hle2 : MeasurableSpace.generateFrom (Set.range (MeasurableSpace.natGeneratingSequence S)) ≤
      MeasurableSpace.generateFrom (genFamily S) := by
    apply MeasurableSpace.generateFrom_mono
    intro a ha
    rcases ha with ⟨i, rfl⟩
    refine ⟨{i}, ?_⟩
    ext x
    simp
  have heq := le_antisymm hle1 hle2
  rw [hnat] at heq
  exact heq

private lemma eq_of_forall_genFamily_eq {S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] {μ ν : Measure S} [IsFiniteMeasure μ]
    (h : ∀ c ∈ genFamily S, μ c = ν c) : μ = ν := by
  apply ext_of_generate_finite (genFamily S) (genFamily_generate S).symm
    (genFamily_isPiSystem S) h
  exact h Set.univ ⟨∅, by simp⟩

private noncomputable def seqQ (S : Type*) [MeasurableSpace S] (μ : Measure S) : Measure (ℕ → S) :=
  Measure.infinitePi (fun _ : ℕ => μ)

private local instance isProbabilityMeasure_seqQ {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (seqQ S μ) := by
  dsimp [seqQ]
  infer_instance

private noncomputable def codeMap (S : Type*) [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] : ℝ → S :=
  (measurableEmbedding_embeddingReal S).invFun

private lemma codeMap_measurable (S : Type*) [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] :
    Measurable (codeMap S) :=
  (measurableEmbedding_embeddingReal S).measurable_invFun

private lemma codeMap_comp_embeddingReal (S : Type*) [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] :
    codeMap S ∘ embeddingReal S = id := by
  funext s
  exact (measurableEmbedding_embeddingReal S).leftInverse_invFun s

private lemma map_codeMap_codeLaw {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    (μ : Measure S) :
    (μ.map (embeddingReal S)).map (codeMap S) = μ := by
  rw [Measure.map_map (codeMap_measurable S) (measurable_embeddingReal S)]
  simp [codeMap_comp_embeddingReal S]

private lemma seqQ_map_pathG {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    {μ : Measure S} [IsProbabilityMeasure μ] :
    (seqQ ℝ (μ.map (embeddingReal S))).map (fun z : ℕ → ℝ => fun i => codeMap S (z i)) =
      seqQ S μ := by
  have hmap := Measure.infinitePi_map_pi (μ := fun _ : ℕ => μ.map (embeddingReal S))
    (f := fun _ : ℕ => codeMap S) (fun _ => codeMap_measurable S)
  simpa [seqQ, map_codeMap_codeLaw μ] using hmap

private lemma codedF_law {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    {μ : Measure S} [IsProbabilityMeasure μ] (n : ℕ) :
    (seqQ ℝ (μ.map (embeddingReal S))).map
      (fun z : ℕ → ℝ => initialEmpiricalMeasure n (fun i => codeMap S (z i))) = binomialProcessLaw μ n := by
  let Q := seqQ ℝ (μ.map (embeddingReal S))
  let pathG : (ℕ → ℝ) → (ℕ → S) := fun z i => codeMap S (z i)
  have hpath : Q.map pathG = seqQ S μ := seqQ_map_pathG
  have hcomp : (fun z : ℕ → ℝ => initialEmpiricalMeasure n (pathG z)) = initialEmpiricalMeasure n ∘ pathG := rfl
  rw [hcomp, ← Measure.map_map (measurable_initialEmpiricalMeasure n) (by
    exact measurable_pi_iff.2 (fun i => (codeMap_measurable S).comp (measurable_pi_apply i))), hpath]
  exact map_infinitePi_initialEmpiricalMeasure n

private noncomputable def codedF {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    (n : ℕ) (z : ℕ → ℝ) : Measure S :=
  initialEmpiricalMeasure n (fun i => codeMap S (z i))

private lemma codedF_measurable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    (n : ℕ) : Measurable (codedF (S := S) n) := by
  exact (measurable_initialEmpiricalMeasure (S := S) n).comp
    (measurable_pi_iff.2 (fun i => (codeMap_measurable S).comp (measurable_pi_apply i)))

private noncomputable def codedCond {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    {μ : Measure S} [IsProbabilityMeasure μ] (n : ℕ) : Kernel (Measure S) (ℕ → ℝ) :=
  condDistrib (id : (ℕ → ℝ) → (ℕ → ℝ)) (codedF (S := S) n)
    (seqQ ℝ (μ.map (embeddingReal S)))

private lemma measurable_uncurry_countable {ι α β : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    [MeasurableSpace α] [MeasurableSpace β] {f : ι → α → β} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun q : ι × α => f q.1 q.2) := by
  intro s hs
  have hset : (fun q : ι × α => f q.1 q.2) ⁻¹' s =
      ⋃ i : ι, ({i} : Set ι) ×ˢ (f i ⁻¹' s) := by
    ext q
    simp
  rw [hset]
  exact MeasurableSet.iUnion fun i => (measurableSet_singleton i).prod (hf i hs)

private local instance isMarkovKernel_codedCond {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Nonempty S] {μ : Measure S} [IsProbabilityMeasure μ] (n : ℕ) :
    IsMarkovKernel (codedCond (S := S) (μ := μ) n) := by
  change IsMarkovKernel (condDistrib (id : (ℕ → ℝ) → (ℕ → ℝ)) (codedF (S := S) n)
    (seqQ ℝ (μ.map (embeddingReal S))))
  infer_instance

private noncomputable def codedCondKernel {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Nonempty S] {μ : Measure S} [IsProbabilityMeasure μ] :
    Kernel (ℕ × Measure S) (ℕ → ℝ) where
  toFun q := codedCond (S := S) (μ := μ) q.1 q.2
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    exact measurable_uncurry_countable (fun n =>
      (codedCond (S := S) (μ := μ) n).measurable_coe hA)

private local instance isMarkovKernel_codedCondKernel {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Nonempty S] {μ : Measure S} [IsProbabilityMeasure μ] :
    IsMarkovKernel (codedCondKernel (S := S) (μ := μ)) := by
  refine ⟨fun q => ?_⟩
  change IsProbabilityMeasure (codedCond (S := S) (μ := μ) q.1 q.2)
  infer_instance

private lemma codedCond_joint {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    {μ : Measure S} [IsProbabilityMeasure μ] (n : ℕ) :
    binomialProcessLaw μ n ⊗ₘ codedCond (S := S) (μ := μ) n =
      (seqQ ℝ (μ.map (embeddingReal S))).map
        (fun z => (codedF (S := S) n z, z)) := by
  rw [← codedF_law (S := S) (μ := μ) n]
  exact compProd_map_condDistrib (codedF_measurable n).aemeasurable aemeasurable_id

private lemma codedCond_path_marginal {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Nonempty S] {μ : Measure S} [IsProbabilityMeasure μ] (n : ℕ) :
    (binomialProcessLaw μ n ⊗ₘ codedCond (S := S) (μ := μ) n).map
      (fun q => fun i => codeMap S (q.2 i)) = seqQ S μ := by
  let pathG : (ℕ → ℝ) → (ℕ → S) := fun z i => codeMap S (z i)
  have hpath_meas : Measurable pathG :=
    measurable_pi_iff.2 (fun i => (codeMap_measurable S).comp (measurable_pi_apply i))
  have hpair_meas : Measurable (fun z : ℕ → ℝ => (codedF (S := S) n z, z)) :=
    (codedF_measurable n).prodMk measurable_id
  rw [codedCond_joint (S := S) (μ := μ) n]
  rw [show (fun q : Measure S × (ℕ → ℝ) => fun i => codeMap S (q.2 i)) =
      pathG ∘ Prod.snd by rfl]
  rw [Measure.map_map (hpath_meas.comp measurable_snd) hpair_meas]
  simpa [Function.comp_def, pathG] using seqQ_map_pathG (S := S) (μ := μ)

private lemma codedF_univ {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] (n : ℕ)
    (z : ℕ → ℝ) : codedF (S := S) n z Set.univ = (n : ℝ≥0∞) := by
  dsimp [codedF, initialEmpiricalMeasure, codeMap]
  rw [Measure.finsetSum_apply]
  have hcard : (Finset.range n).card = n := Finset.card_range n
  simp [hcard]

private lemma compProd_comap_map {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (P : Measure α) [SFinite P] (f : α → β) (hf : Measurable f)
    (κ : Kernel β γ) [IsSFiniteKernel κ] :
    (P ⊗ₘ (κ.comap f hf)).map (fun p : α × γ => (f p.1, p.2)) = (P.map f) ⊗ₘ κ := by
  ext s hs
  have hmapmeas : Measurable (fun p : α × γ => (f p.1, p.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply hmapmeas hs]
  have hpre_meas : MeasurableSet ((fun p : α × γ => (f p.1, p.2)) ⁻¹' s) := hmapmeas hs
  rw [Measure.compProd_apply hpre_meas, Measure.compProd_apply hs]
  have hmeas : Measurable fun b : β => (κ b) (Prod.mk b ⁻¹' s) :=
    Kernel.measurable_kernel_prodMk_left hs
  rw [lintegral_map hmeas hf]
  rfl

private noncomputable def codePath (S : Type*) [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] :
    (ℕ → ℝ) → (ℕ → S) := fun z i => codeMap S (z i)

private lemma codePath_measurable (S : Type*) [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] :
    Measurable (codePath S) :=
  measurable_pi_iff.2 (fun i => (codeMap_measurable S).comp (measurable_pi_apply i))

private lemma map_compProd_codedCond_path {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Nonempty S] {μ : Measure S} [IsProbabilityMeasure μ] (A : Measure ℕ) [SFinite A] :
    (((A ⊗ₘ Kernel.ofFunOfCountable (binomialProcessLaw μ)) ⊗ₘ
      codedCondKernel (S := S) (μ := μ)).map
        (fun u : (ℕ × Measure S) × (ℕ → ℝ) => (u.1.1, codePath S u.2))) =
      A.prod (seqQ S μ) := by
  classical
  let K := Kernel.ofFunOfCountable (binomialProcessLaw μ)
  let η := codedCondKernel (S := S) (μ := μ)
  let R := seqQ S μ
  let φ : (ℕ × Measure S) × (ℕ → ℝ) → ℕ × (ℕ → S) :=
    fun u => (u.1.1, codePath S u.2)
  have hφ : Measurable φ :=
    (measurable_fst.comp measurable_fst).prodMk
      ((codePath_measurable S).comp measurable_snd)
  ext s hs
  let T : ℕ → Set (ℕ → S) := fun n => Prod.mk n ⁻¹' s
  have hT : ∀ n, MeasurableSet (T n) := fun n => measurable_prodMk_left hs
  have hpre : φ ⁻¹' s = {u : (ℕ × Measure S) × (ℕ → ℝ) |
      (u.1.1, codePath S u.2) ∈ s} := rfl
  have hpre_meas : MeasurableSet (φ ⁻¹' s) := hφ hs
  rw [Measure.map_apply hφ hs]
  rw [Measure.compProd_apply hpre_meas]
  have hf_meas : Measurable fun a : ℕ × Measure S =>
      η a (Prod.mk a ⁻¹' (φ ⁻¹' s)) :=
    Kernel.measurable_kernel_prodMk_left (t := φ ⁻¹' s) hpre_meas
  rw [Measure.lintegral_compProd hf_meas]
  -- simplify inner integral
  have hinner : ∀ n : ℕ, ∫⁻ y : Measure S, η (n, y) (Prod.mk (n, y) ⁻¹' (φ ⁻¹' s)) ∂K n =
      R (T n) := by
    intro n
    let Bn : Set (ℕ → S) := T n
    have hBn : MeasurableSet Bn := hT n
    let Tset : Set (Measure S × (ℕ → ℝ)) :=
      Set.univ ×ˢ (codePath S ⁻¹' Bn)
    have hTset : MeasurableSet Tset :=
      MeasurableSet.univ.prod ((codePath_measurable S) hBn)
    have hcomp := Measure.compProd_apply (μ := K n) (κ := codedCond (S := S) (μ := μ) n) hTset
    -- K n is binomialProcessLaw n definitionally
    have hK : K n = binomialProcessLaw μ n := rfl
    rw [hK] at hcomp
    have heq_inner : (fun y : Measure S => η (n, y) (Prod.mk (n, y) ⁻¹' (φ ⁻¹' s))) =
        (fun y : Measure S => codedCond (S := S) (μ := μ) n y
          (Prod.mk y ⁻¹' Tset)) := by
      funext y
      congr 1
      ext z
      simp only [φ, Tset, Bn, T, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and]
    rw [heq_inner, hK]
    rw [← hcomp]
    have hmap_apply := Measure.map_apply (μ := binomialProcessLaw μ n ⊗ₘ
      codedCond (S := S) (μ := μ) n)
      (f := fun q : Measure S × (ℕ → ℝ) => codePath S q.2)
      ((codePath_measurable S).comp measurable_snd) hBn
    have hpre_B : (fun q : Measure S × (ℕ → ℝ) => codePath S q.2) ⁻¹' Bn = Tset := by
      ext q
      simp only [Set.mem_preimage, Bn, T, Tset, Set.mem_prod, Set.mem_univ, true_and]
    rw [hpre_B] at hmap_apply
    rw [← hmap_apply]
    change (Measure.map (fun q : Measure S × (ℕ → ℝ) => fun i => codeMap S (q.2 i))
      (binomialProcessLaw μ n ⊗ₘ codedCond (S := S) (μ := μ) n)) Bn = R (T n)
    rw [codedCond_path_marginal (S := S) (μ := μ) n]
  change ∫⁻ (a : ℕ), ∫⁻ (b : Measure S),
      η (a, b) (Prod.mk (a, b) ⁻¹' (φ ⁻¹' s)) ∂K a ∂A = (A.prod R) s
  simp_rw [hinner]
  rw [← Measure.compProd_const (μ := A) (ν := R), Measure.compProd_apply hs]
  rfl

private lemma map_kappa_path_eq_prod_of_hasCondDistrib {Ω S : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → Measure S} (hξ : Measurable ξ) {κ : Ω → ℕ}
    (hκ : Measurable κ) {μ : Measure S} [IsProbabilityMeasure μ]
    (hcond : HasCondDistrib ξ κ (Kernel.ofFunOfCountable (binomialProcessLaw μ)) P) :
    let η := codedCondKernel (S := S) (μ := μ)
    let ρΩ := η.comap (fun ω => (κ ω, ξ ω)) (hκ.prodMk hξ)
    let P' := P ⊗ₘ ρΩ
    P'.map (fun ω' : Ω × (ℕ → ℝ) => (κ ω'.1, codePath S ω'.2)) =
      (P.map κ).prod (seqQ S μ) := by
  classical
  let K := Kernel.ofFunOfCountable (binomialProcessLaw μ)
  let η := codedCondKernel (S := S) (μ := μ)
  let pair : Ω → ℕ × Measure S := fun ω => (κ ω, ξ ω)
  have hpair : Measurable pair := hκ.prodMk hξ
  let ρΩ := η.comap pair hpair
  let P' := P ⊗ₘ ρΩ
  let φ : (ℕ × Measure S) × (ℕ → ℝ) → ℕ × (ℕ → S) :=
    fun u => (u.1.1, codePath S u.2)
  have h1 : P'.map (fun ω' : Ω × (ℕ → ℝ) => (pair ω'.1, ω'.2)) =
      (P.map pair) ⊗ₘ η :=
    compProd_comap_map P pair hpair η
  have h2 : P.map pair = (P.map κ) ⊗ₘ K := hcond.map_eq
  have h3 : (((P.map κ) ⊗ₘ K) ⊗ₘ η).map φ = (P.map κ).prod (seqQ S μ) :=
    map_compProd_codedCond_path (S := S) (μ := μ) (P.map κ)
  have hφ : Measurable φ :=
    (measurable_fst.comp measurable_fst).prodMk
      ((codePath_measurable S).comp measurable_snd)
  have hpairmap : Measurable (fun ω' : Ω × (ℕ → ℝ) => (pair ω'.1, ω'.2)) :=
    (hpair.comp measurable_fst).prodMk measurable_snd
  calc
    P'.map (fun ω' : Ω × (ℕ → ℝ) => (κ ω'.1, codePath S ω'.2))
      = P'.map (φ ∘ (fun ω' : Ω × (ℕ → ℝ) => (pair ω'.1, ω'.2))) := by
          rfl
      _ = (P'.map (fun ω' : Ω × (ℕ → ℝ) => (pair ω'.1, ω'.2))).map φ :=
          (Measure.map_map hφ hpairmap).symm
      _ = ((P.map pair) ⊗ₘ η).map φ := by rw [h1]
      _ = (((P.map κ) ⊗ₘ K) ⊗ₘ η).map φ := by rw [h2]
      _ = (P.map κ).prod (seqQ S μ) := h3

private lemma codedCond_eval_ne_zero {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    {μ : Measure S} [IsProbabilityMeasure μ] (n : ℕ) {c : Set S} (hc : c ∈ genFamily S) :
    (binomialProcessLaw μ n ⊗ₘ codedCond (S := S) (μ := μ) n)
      {q : Measure S × (ℕ → ℝ) | q.1 c ≠ codedF (S := S) n q.2 c} = 0 := by
  have hc_meas : MeasurableSet c := by
    rw [← genFamily_generate S]
    exact MeasurableSpace.measurableSet_generateFrom hc
  have hmeas : MeasurableSet {q : Measure S × (ℕ → ℝ) |
      q.1 c ≠ codedF (S := S) n q.2 c} := by
    have h1 : Measurable fun q : Measure S × (ℕ → ℝ) => q.1 c :=
      (Measure.measurable_coe hc_meas).comp measurable_fst
    have h2 : Measurable fun q : Measure S × (ℕ → ℝ) => codedF (S := S) n q.2 c :=
      (Measure.measurable_coe hc_meas).comp ((codedF_measurable n).comp measurable_snd)
    exact (measurableSet_eq_fun h1 h2).compl
  have hpair_meas : Measurable (fun z : ℕ → ℝ => (codedF (S := S) n z, z)) :=
    (codedF_measurable n).prodMk measurable_id
  rw [codedCond_joint (S := S) (μ := μ) n, Measure.map_apply hpair_meas hmeas]
  have hpre : (fun z : ℕ → ℝ => (codedF (S := S) n z, z)) ⁻¹'
      {q : Measure S × (ℕ → ℝ) | q.1 c ≠ codedF (S := S) n q.2 c} = ∅ := by
    ext z
    simp
  rw [hpre, measure_empty]

private lemma codedF_apply_measurable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    {B : Set S} (hB : MeasurableSet B) :
    Measurable fun p : ℕ × (ℕ → ℝ) => codedF (S := S) p.1 p.2 B := by
  exact (Measure.measurable_coe hB).comp
    (measurable_from_prod_countable_right (f := fun p : ℕ × (ℕ → ℝ) => codedF (S := S) p.1 p.2)
      codedF_measurable)

private lemma map_pair_graph_ae {Ω S : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → Measure S} (hξ : Measurable ξ) {κ : Ω → ℕ}
    (hκ : Measurable κ) {μ : Measure S} [IsProbabilityMeasure μ]
    (hcond : HasCondDistrib ξ κ (Kernel.ofFunOfCountable (binomialProcessLaw μ)) P) :
    let η := codedCondKernel (S := S) (μ := μ)
    let ρΩ := η.comap (fun ω => (κ ω, ξ ω)) (hκ.prodMk hξ)
    let P' := P ⊗ₘ ρΩ
    ∀ᵐ ω' ∂P', ξ ω'.1 = codedF (S := S) (κ ω'.1) ω'.2 := by
  classical
  let K := Kernel.ofFunOfCountable (binomialProcessLaw μ)
  let η := codedCondKernel (S := S) (μ := μ)
  let pair : Ω → ℕ × Measure S := fun ω => (κ ω, ξ ω)
  have hpair : Measurable pair := hκ.prodMk hξ
  let ρΩ := η.comap pair hpair
  let P' := P ⊗ₘ ρΩ
  let A := P.map κ
  let M : Measure ((ℕ × Measure S) × (ℕ → ℝ)) := ((A ⊗ₘ K) ⊗ₘ η)
  let ψ : Ω × (ℕ → ℝ) → (ℕ × Measure S) × (ℕ → ℝ) :=
    fun ω' => (pair ω'.1, ω'.2)
  have hψ : Measurable ψ := (hpair.comp measurable_fst).prodMk measurable_snd
  have hlaw : P'.map ψ = M := by
    have h1 : P'.map (fun ω' : Ω × (ℕ → ℝ) => (pair ω'.1, ω'.2)) =
        (P.map pair) ⊗ₘ η := compProd_comap_map P pair hpair η
    have h2 : P.map pair = A ⊗ₘ K := hcond.map_eq
    exact h1.trans (by rw [h2])
  rw [MeasureTheory.ae_iff]
  have hnull_each : ∀ c ∈ genFamily S, P' {ω' : Ω × (ℕ → ℝ) |
      ξ ω'.1 c ≠ codedF (S := S) (κ ω'.1) ω'.2 c} = 0 := by
    intro c hc
    have hc_meas : MeasurableSet c := by
      rw [← genFamily_generate S]
      exact MeasurableSpace.measurableSet_generateFrom hc
    let Ev : Set ((ℕ × Measure S) × (ℕ → ℝ)) :=
      {u | u.1.2 c ≠ codedF (S := S) u.1.1 u.2 c}
    have hEv : MeasurableSet Ev := by
      have h1 : Measurable fun u : (ℕ × Measure S) × (ℕ → ℝ) => u.1.2 c :=
        (Measure.measurable_coe hc_meas).comp (measurable_snd.comp measurable_fst)
      have hgfun : Measurable (fun p : ℕ × (ℕ → ℝ) => codedF (S := S) p.1 p.2 c) :=
        codedF_apply_measurable (S := S) (B := c) hc_meas
      have h2 : Measurable ((fun p : ℕ × (ℕ → ℝ) => codedF (S := S) p.1 p.2 c) ∘
          fun u : (ℕ × Measure S) × (ℕ → ℝ) => (u.1.1, u.2)) :=
        hgfun.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      exact (measurableSet_eq_fun h1 h2).compl
    have hpre : ψ ⁻¹' Ev = {ω' : Ω × (ℕ → ℝ) |
        ξ ω'.1 c ≠ codedF (S := S) (κ ω'.1) ω'.2 c} := rfl
    have hMzero : M Ev = 0 := by
      rw [Measure.compProd_apply hEv]
      have hf_meas : Measurable fun a : ℕ × Measure S =>
          η a (Prod.mk a ⁻¹' Ev) :=
        Kernel.measurable_kernel_prodMk_left (t := Ev) hEv
      rw [Measure.lintegral_compProd hf_meas]
      have hinner : ∀ n : ℕ,
          ∫⁻ y : Measure S, η (n, y) (Prod.mk (n, y) ⁻¹' Ev) ∂K n = 0 := by
        intro n
        let Bc : Set (Measure S × (ℕ → ℝ)) :=
          {q | q.1 c ≠ codedF (S := S) n q.2 c}
        have hBc_meas : MeasurableSet Bc := by
          have h1 : Measurable fun q : Measure S × (ℕ → ℝ) => q.1 c :=
            (Measure.measurable_coe hc_meas).comp measurable_fst
          have h2 : Measurable fun q : Measure S × (ℕ → ℝ) =>
              codedF (S := S) n q.2 c :=
            (Measure.measurable_coe hc_meas).comp
              ((codedF_measurable n).comp measurable_snd)
          exact (measurableSet_eq_fun h1 h2).compl
        have hcomp := Measure.compProd_apply (μ := binomialProcessLaw μ n)
          (κ := codedCond (S := S) (μ := μ) n) hBc_meas
        have hK : K n = binomialProcessLaw μ n := rfl
        have heq_inner : (fun y : Measure S => η (n, y) (Prod.mk (n, y) ⁻¹' Ev)) =
            (fun y : Measure S => codedCond (S := S) (μ := μ) n y
              (Prod.mk y ⁻¹' Bc)) := by
          funext y
          dsimp [η]
          congr 1
        rw [heq_inner, hK, ← hcomp]
        exact codedCond_eval_ne_zero (S := S) (μ := μ) n hc
      simp_rw [hinner]
      simp
    have hmap : (P'.map ψ) Ev = P' (ψ ⁻¹' Ev) := Measure.map_apply hψ hEv
    rw [← hpre, ← hmap, hlaw]
    exact hMzero
  have hsubset : {ω' : Ω × (ℕ → ℝ) | ¬ ξ ω'.1 = codedF (S := S) (κ ω'.1) ω'.2} ⊆
      ⋃ c ∈ genFamily S, {ω' : Ω × (ℕ → ℝ) |
        ξ ω'.1 c ≠ codedF (S := S) (κ ω'.1) ω'.2 c} := by
    intro ω' hω'
    by_contra hnot
    have hall : ∀ c ∈ genFamily S, ξ ω'.1 c = codedF (S := S) (κ ω'.1) ω'.2 c := by
      intro c hc
      by_contra hneq
      exact hnot (Set.mem_biUnion hc hneq)
    have hfin : IsFiniteMeasure (ξ ω'.1) := by
      constructor
      rw [hall Set.univ ⟨∅, by simp⟩, codedF_univ (κ ω'.1) ω'.2]
      exact ENNReal.natCast_lt_top (κ ω'.1)
    exact hω' (eq_of_forall_genFamily_eq hall)
  have hnull : P' (⋃ c ∈ genFamily S, {ω' : Ω × (ℕ → ℝ) |
      ξ ω'.1 c ≠ codedF (S := S) (κ ω'.1) ω'.2 c}) = 0 :=
    (measure_biUnion_null_iff (genFamily_countable S)).2 hnull_each
  exact measure_mono_null hsubset hnull

private lemma exists_extension_of_hasCondDistrib {Ω : Type u} {S : Type v} {m : MeasurableSpace Ω}
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → Measure S} (hξ : Measurable ξ) {κ : Ω → ℕ}
    (hκ : Measurable κ) {μ : Measure S} [IsProbabilityMeasure μ]
    (hcond : HasCondDistrib ξ κ (Kernel.ofFunOfCountable (binomialProcessLaw μ)) P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
      (x : ℕ → Ω' → S),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        (∀ i, Measurable (x i)) ∧ (∀ i, HasLaw (x i) μ P') ∧ iIndepFun x P' ∧
        IndepFun (fun ω ↦ κ (π ω)) (fun ω i ↦ x i ω) P' ∧
        ∀ᵐ ω ∂P', ξ (π ω) = ∑ i ∈ Finset.range (κ (π ω)), Measure.dirac (x i ω) := by
  classical
  let η := codedCondKernel (S := S) (μ := μ)
  let pair : Ω → ℕ × Measure S := fun ω => (κ ω, ξ ω)
  have hpair : Measurable pair := hκ.prodMk hξ
  let ρΩ := η.comap pair hpair
  let P' : Measure (Ω × (ℕ → ℝ)) := P ⊗ₘ ρΩ
  let π : Ω × (ℕ → ℝ) → Ω := Prod.fst
  let x : ℕ → Ω × (ℕ → ℝ) → S := fun i ω' => codePath S ω'.2 i
  have hP' : IsProbabilityMeasure P' := by
    dsimp [P']
    infer_instance
  have hπ : MeasurePreserving π P' P := by
    refine ⟨measurable_fst, ?_⟩
    change P'.fst = P
    dsimp [P', ρΩ]
    exact Measure.fst_compProd P ρΩ
  have hπsurj : Function.Surjective π := by
    intro ω
    exact ⟨(ω, fun _ => 0), rfl⟩
  have hx_meas : ∀ i, Measurable (x i) := by
    intro i
    dsimp [x, codePath]
    have heval : Measurable fun z : ℕ → ℝ => z i := measurable_pi_apply i
    exact (codeMap_measurable S).comp (heval.comp measurable_snd)
  have hjoint := map_kappa_path_eq_prod_of_hasCondDistrib hξ hκ hcond
  -- specialize hjoint to our definitions
  change P'.map (fun ω' : Ω × (ℕ → ℝ) => (κ ω'.1, codePath S ω'.2)) =
      (P.map κ).prod (seqQ S μ) at hjoint
  have hpairP_meas : Measurable (fun ω' : Ω × (ℕ → ℝ) => (κ ω'.1, codePath S ω'.2)) :=
    (hκ.comp measurable_fst).prodMk ((codePath_measurable S).comp measurable_snd)
  have hpath : P'.map (codePath S ∘ Prod.snd) = seqQ S μ := by
    have h1 : (codePath S ∘ Prod.snd) =
        Prod.snd ∘ (fun ω' : Ω × (ℕ → ℝ) => (κ ω'.1, codePath S ω'.2)) := rfl
    rw [h1, ← Measure.map_map measurable_snd hpairP_meas, hjoint]
    exact Measure.snd_prod
  have hx_law : ∀ i, HasLaw (x i) μ P' := by
    intro i
    refine ⟨(hx_meas i).aemeasurable, ?_⟩
    change Measure.map (fun ω' : Ω × (ℕ → ℝ) => x i ω') P' = μ
    have h1 : (fun ω' : Ω × (ℕ → ℝ) => x i ω') =
        (fun y : ℕ → S => y i) ∘ (fun ω' : Ω × (ℕ → ℝ) => codePath S ω'.2) := rfl
    rw [h1]
    change Measure.map ((fun y : ℕ → S => y i) ∘ (codePath S ∘ Prod.snd)) P' = μ
    rw [← Measure.map_map (measurable_pi_apply i) ((codePath_measurable S).comp measurable_snd),
      hpath]
    exact Measure.infinitePi_map_eval (fun _ : ℕ => μ) i
  have hx_indep : iIndepFun x P' := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => hx_meas i)]
    have h1 : (fun ω' i => x i ω') = (codePath S ∘ Prod.snd) := rfl
    rw [h1, hpath]
    simp_rw [(hx_law _).map_eq]
    rfl
  have hkap_indep : IndepFun (fun ω' : Ω × (ℕ → ℝ) => κ (π ω')) (fun ω' i => x i ω') P' := by
    rw [indepFun_iff_map_prod_eq_prod_map_map]
    · have h1 : (fun ω' : Ω × (ℕ → ℝ) => (κ (π ω'), fun i => x i ω')) =
          (fun ω' : Ω × (ℕ → ℝ) => (κ ω'.1, codePath S ω'.2)) := rfl
      rw [h1, hjoint]
      have hκ_law : P'.map (fun ω' : Ω × (ℕ → ℝ) => κ (π ω')) = P.map κ := by
        rw [show (fun ω' : Ω × (ℕ → ℝ) => κ (π ω')) = κ ∘ π by rfl]
        rw [← Measure.map_map hκ measurable_fst, show P'.map Prod.fst = P from hπ.map_eq]
      have hx_path : P'.map (fun ω' : Ω × (ℕ → ℝ) => fun i => x i ω') = seqQ S μ := by
        change P'.map (codePath S ∘ Prod.snd) = seqQ S μ
        exact hpath
      rw [hκ_law, hx_path]
    · exact (hκ.comp measurable_fst).aemeasurable
    · exact (measurable_pi_iff.2 hx_meas).aemeasurable
  have hgraph := map_pair_graph_ae hξ hκ hcond
  change ∀ᵐ ω' ∂P', ξ ω'.1 = codedF (S := S) (κ ω'.1) ω'.2 at hgraph
  have hae : ∀ᵐ ω' ∂P', ξ (π ω') = ∑ i ∈ Finset.range (κ (π ω')), Measure.dirac (x i ω') := by
    filter_upwards [hgraph] with ω' hω'
    simpa [π, x, codedF, initialEmpiricalMeasure, codePath, codeMap] using hω'
  exact ⟨Ω × (ℕ → ℝ), inferInstance, P', π, x, hP', hπ, hπsurj, hx_meas, hx_law, hx_indep,
    hkap_indep, hae⟩

private lemma hasCondDistrib_of_exists_extension {Ω : Type u} {S : Type v} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
    {ξ : Ω → Measure S} (hξ : Measurable ξ) {κ : Ω → ℕ} (hκ : Measurable κ)
    {μ : Measure S} [IsProbabilityMeasure μ]
    (h : ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
        (x : ℕ → Ω' → S),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        (∀ i, Measurable (x i)) ∧ (∀ i, HasLaw (x i) μ P') ∧ iIndepFun x P' ∧
        IndepFun (fun ω ↦ κ (π ω)) (fun ω i ↦ x i ω) P' ∧
        ∀ᵐ ω ∂P', ξ (π ω) = ∑ i ∈ Finset.range (κ (π ω)), Measure.dirac (x i ω)) :
    HasCondDistrib ξ κ (Kernel.ofFunOfCountable (binomialProcessLaw μ)) P := by
  classical
  rcases h with ⟨Ω', m', P', π, x, hP', hπ, hsurj, hx_meas, hx_law, hx_indep, hkx_indep, hae⟩
  let K := Kernel.ofFunOfCountable (binomialProcessLaw μ)
  let pair : Ω → ℕ × Measure S := fun ω => (κ ω, ξ ω)
  have hpair : Measurable pair := hκ.prodMk hξ
  let xseq : Ω' → (ℕ → S) := fun ω' i => x i ω'
  have hxseq_meas : Measurable xseq := measurable_pi_iff.2 hx_meas
  let κπ : Ω' → ℕ := fun ω' => κ (π ω')
  have hκπ_meas : Measurable κπ := hκ.comp hπ.measurable
  have hxseq_law : P'.map xseq = seqQ S μ := by
    have h1 := hx_indep.map_fun_eq_infinitePi_map hx_meas
    rw [h1]
    simp_rw [(hx_law _).map_eq]
    rfl
  have hκπ_law : P'.map κπ = P.map κ := by
    change P'.map (κ ∘ π) = P.map κ
    rw [← Measure.map_map hκ hπ.measurable, hπ.map_eq]
  have hjoint : P'.map (fun ω' => (κπ ω', xseq ω')) =
      (P.map κ).prod (seqQ S μ) := by
    have h1 := (indepFun_iff_map_prod_eq_prod_map_map hκπ_meas.aemeasurable
      hxseq_meas.aemeasurable).1 hkx_indep
    rw [hκπ_law, hxseq_law] at h1
    exact h1
  have hae_pair : (fun ω' => (κπ ω', ξ (π ω'))) =ᵐ[P']
      (fun ω' => (κπ ω', initialEmpiricalMeasure (κπ ω') (xseq ω'))) := by
    filter_upwards [hae] with ω' hω'
    simp only [Prod.mk.injEq, true_and]
    simpa [initialEmpiricalMeasure, xseq, κπ] using hω'
  have hmap_pair : P'.map (fun ω' => (κπ ω', ξ (π ω'))) = (P.map κ) ⊗ₘ K := by
    rw [Measure.map_congr hae_pair]
    let Φ : ℕ × (ℕ → S) → ℕ × Measure S := fun q => (q.1, initialEmpiricalMeasure q.1 q.2)
    have hΦ : Measurable Φ := measurable_fst.prodMk measurable_initialEmpiricalMeasure_joint
    have hpairx : Measurable (fun ω' => (κπ ω', xseq ω')) := hκπ_meas.prodMk hxseq_meas
    have hcomp : (fun ω' => (κπ ω', initialEmpiricalMeasure (κπ ω') (xseq ω'))) =
        Φ ∘ (fun ω' => (κπ ω', xseq ω')) := rfl
    rw [hcomp, ← Measure.map_map hΦ hpairx, hjoint]
    exact prod_map_initialEmpiricalMeasure_eq_compProd (A := P.map κ)
  change HasLaw (fun ω => (κ ω, ξ ω)) ((P.map κ) ⊗ₘ K) P
  refine ⟨hpair.aemeasurable, ?_⟩
  calc
    P.map pair = P'.map (fun ω' => pair (π ω')) := by
      rw [← hπ.map_eq, Measure.map_map hpair hπ.measurable]
      rfl
    _ = (P.map κ) ⊗ₘ K := by
      simpa [pair, κπ] using hmap_pair

/-- Check of `IsMixedBinomialProcess`: it is the definition of the book, `ξ = ∑_{i ≤ κ} δ_{x_i}`
with i.i.d. points `x_i` with law `μ`, independent of `κ`, up to an extension of the probability
space. -/
theorem isMixedBinomialProcess_iff_exists_extension {Ω : Type u} {S : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S] {ξ : Ω → Measure S}
    (hξ : Measurable ξ) {κ : Ω → ℕ} (hκ : Measurable κ) {μ : Measure S}
    [IsProbabilityMeasure μ] :
    IsMixedBinomialProcess ξ μ κ P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
        (x : ℕ → Ω' → S),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
          (∀ i, Measurable (x i)) ∧ (∀ i, HasLaw (x i) μ P') ∧ iIndepFun x P' ∧
          IndepFun (fun ω ↦ κ (π ω)) (fun ω i ↦ x i ω) P' ∧
          ∀ᵐ ω ∂P', ξ (π ω) = ∑ i ∈ Finset.range (κ (π ω)), Measure.dirac (x i ω) := by
  constructor
  · intro hξmb
    have nonemptyS : Nonempty S := MeasureTheory.nonempty_of_isProbabilityMeasure μ
    exact exists_extension_of_hasCondDistrib hξ hκ hξmb.hasCondDistrib
  · intro hext
    refine ⟨hξ, hκ, inferInstance, ?_⟩
    exact hasCondDistrib_of_exists_extension hξ hκ hext

end Kallenberg.Internal.PointProcesses
