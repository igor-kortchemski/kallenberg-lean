/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.Definitions
public import Mathlib.Probability.ConditionalProbability

/-! # Laws, extensions of probability spaces and conditioning

General lemmas on laws: composition with a measure-preserving map (extension of the probability
space), monotone limits, mixtures of probability measures and conditioning on an event. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

/-! ### Composition with a measure-preserving map -/

/-- An integral does not change when the probability space is extended. -/
lemma integral_comp_measurePreserving {Ω Ω' E : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {P : Measure Ω} {P' : Measure Ω'} {π : Ω' → Ω}
    (hπ : MeasurePreserving π P' P) {g : Ω → E} (hg : Measurable g) :
    ∫ ω, g (π ω) ∂P' = ∫ ω, g ω ∂P := by
  rw [← hπ.map_eq]
  exact (integral_map hπ.measurable.aemeasurable hg.aestronglyMeasurable).symm

/-- Equality in law does not change when the probability spaces are extended. -/
lemma identDistrib_comp_measurePreserving {Ω Ω' Ω₁ Ω₂ E : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    {P : Measure Ω} {P' : Measure Ω'} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [MeasurableSpace E] {ξ : Ω → E} {η : Ω' → E}
    {π : Ω₁ → Ω} {π' : Ω₂ → Ω'}
    (hπ : MeasurePreserving π P₁ P) (hπ' : MeasurePreserving π' P₂ P')
    (hξ : Measurable ξ) (hη : Measurable η) :
    IdentDistrib (fun ω ↦ ξ (π ω)) (fun ω ↦ η (π' ω)) P₁ P₂ ↔ IdentDistrib ξ η P P' := by
  have hcompξ : P₁.map (fun ω ↦ ξ (π ω)) = P.map ξ := by
    rw [← hπ.map_eq]
    exact (Measure.map_map hξ hπ.measurable).symm
  have hcompη : P₂.map (fun ω ↦ η (π' ω)) = P'.map η := by
    rw [← hπ'.map_eq]
    exact (Measure.map_map hη hπ'.measurable).symm
  constructor
  · intro h
    exact ⟨hξ.aemeasurable, hη.aemeasurable, by rw [← hcompξ, ← hcompη, h.map_eq]⟩
  · intro h
    refine ⟨(hξ.comp hπ.measurable).aemeasurable, (hη.comp hπ'.measurable).aemeasurable, ?_⟩
    rw [hcompξ, hcompη, h.map_eq]

/-! ### Limits in law -/

/-- If `X n` and `Y n` have the same law for every `n` and are nondecreasing in `n`, their suprema
have the same law. -/
lemma identDistrib_iSup_of_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ≥0∞}
    (hXm : ∀ n, Measurable (X n)) (hYm : ∀ n, Measurable (Y n))
    (hXmono : ∀ ω, Monotone fun n ↦ X n ω) (hYmono : ∀ ω, Monotone fun n ↦ Y n ω)
    (h : ∀ n, IdentDistrib (X n) (Y n) P P) :
    IdentDistrib (fun ω ↦ ⨆ n, X n ω) (fun ω ↦ ⨆ n, Y n ω) P P := by
  have key : ∀ {Z : ℕ → Ω → ℝ≥0∞}, (∀ n, Measurable (Z n)) → (∀ ω, Monotone fun n ↦ Z n ω) →
      ∀ a, P.map (fun ω ↦ ⨆ n, Z n ω) (Set.Iic a) = ⨅ n, P (Z n ⁻¹' Set.Iic a) := by
    intro Z hZ hmono a
    have hpre : (fun ω ↦ ⨆ n, Z n ω) ⁻¹' Set.Iic a = ⋂ n, Z n ⁻¹' Set.Iic a := by
      ext ω
      simp [iSup_le_iff]
    have hanti : Antitone fun n ↦ Z n ⁻¹' Set.Iic a := fun n m hnm ω hω ↦ (hmono ω hnm).trans hω
    rw [Measure.map_apply (Measurable.iSup hZ) measurableSet_Iic, hpre]
    exact hanti.measure_iInter (fun n ↦ (hZ n measurableSet_Iic).nullMeasurableSet) ⟨0, measure_ne_top P _⟩
  refine ⟨(Measurable.iSup hXm).aemeasurable, (Measurable.iSup hYm).aemeasurable, Measure.ext_of_Iic _ _ fun a ↦ ?_⟩
  rw [key hXm hXmono, key hYm hYmono]
  exact iInf_congr fun n ↦ (h n).measure_mem_eq measurableSet_Iic

/-- Two random variables in `[0, ∞]` with the same law, one almost surely at most the other, are
almost surely equal. -/
lemma ae_eq_of_identDistrib_of_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ≥0∞} (h : IdentDistrib X Y P P)
    (hle : ∀ᵐ ω ∂P, X ω ≤ Y ω) : ∀ᵐ ω ∂P, X ω = Y ω := by
  let φ : ℝ≥0∞ → ℝ≥0∞ := fun x ↦ (1 + x)⁻¹
  have hφ : Measurable φ := by fun_prop
  have hfin : ∫⁻ ω, φ (Y ω) ∂P ≠ ∞ := by
    refine ((lintegral_mono fun ω ↦ ENNReal.inv_le_one.2 le_self_add).trans_lt ?_).ne
    simp
  have hae := ae_eq_of_ae_le_of_lintegral_le (f := fun ω ↦ φ (Y ω)) (g := fun ω ↦ φ (X ω))
    (hle.mono fun ω hω ↦ ENNReal.inv_le_inv.2 (by gcongr)) hfin
    (hφ.comp_aemeasurable h.aemeasurable_fst) (h.comp hφ).lintegral_eq.le
  filter_upwards [hae] with ω hω
  exact ((ENNReal.add_right_inj ENNReal.one_ne_top).1 (inv_injective hω)).symm

/-! ### Mixtures and conditional laws -/

/-- The integral of a measurable function with values in `[0, 1]` with respect to a mixture of
probability measures. -/
lemma integral_bind_of_mem_Icc {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {κ : Kernel α β} [IsMarkovKernel κ] {F : β → ℝ}
    (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x, F x ≤ 1) :
    ∫ x, F x ∂(μ.bind κ) = ∫ a, ∫ x, F x ∂(κ a) ∂μ := by
  have hF_enn : Measurable fun x ↦ ENNReal.ofReal (F x) := ENNReal.measurable_ofReal.comp hF
  have hG_le (a : α) : ∫⁻ x, ENNReal.ofReal (F x) ∂(κ a) ≤ 1 := by
    calc
      _ ≤ ∫⁻ _ : β, (1 : ℝ≥0∞) ∂(κ a) := lintegral_mono fun x ↦ ENNReal.ofReal_le_one.2 (hF1 x)
      _ = 1 := by simp
  have hint (ρ : Measure β) : ∫ x, F x ∂ρ = (∫⁻ x, ENNReal.ofReal (F x) ∂ρ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (.of_forall hF0) hF.aestronglyMeasurable
  simp_rw [hint]
  rw [Measure.lintegral_bind κ.aemeasurable hF_enn.aemeasurable,
    integral_toReal hF_enn.lintegral_kernel.aemeasurable
      (.of_forall fun a ↦ (hG_le a).trans_lt ENNReal.one_lt_top)]

/-- The integral with respect to the conditional probability given the event `s`. -/
lemma integral_cond_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {s : Set Ω} (g : Ω → ℝ) :
    ∫ ω, g ω ∂(ProbabilityTheory.cond P s) = (P s).toReal⁻¹ * ∫ ω in s, g ω ∂P := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]

/-- An almost sure property remains almost sure when we condition on an event. -/
lemma ae_cond_of_ae {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {p : Ω → Prop} {s : Set Ω}
    (h : ∀ᵐ ω ∂P, p ω) : ∀ᵐ ω ∂(ProbabilityTheory.cond P s), p ω :=
  cond_absolutelyContinuous.ae_le h

/-- The law on `S' × T'` obtained from a kernel `κ` pulled back by `f` is the one obtained from `κ`
and the image measure `P.map f`. -/
lemma map_compProd_comap {Ω' S' T' : Type*} [MeasurableSpace Ω'] [MeasurableSpace S']
    [MeasurableSpace T'] {P : Measure Ω'} [SFinite P] {κ : Kernel S' T'} [IsSFiniteKernel κ]
    {f : Ω' → S'} (hf : Measurable f) :
    (P ⊗ₘ (κ.comap f hf)).map (Prod.map f id) = (P.map f) ⊗ₘ κ := by
  ext s hs
  rw [Measure.map_apply (hf.prodMap measurable_id) hs, Measure.compProd_apply hs,
    Measure.compProd_apply (hs.preimage (hf.prodMap measurable_id)),
    lintegral_map (κ.measurable_kernel_prodMk_left hs) hf]
  rfl

/-- A random element with law `κ x` has the conditional law `κ` given the constant `x`. -/
lemma hasCondDistrib_const_of_hasLaw {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y' : Ω → Y} {x : X} {κ : Kernel X Y} [IsSFiniteKernel κ]
    (h : HasLaw Y' (κ x) P) : HasCondDistrib Y' (fun _ : Ω ↦ x) κ P := by
  have hpair : Measurable fun y : Y ↦ (x, y) := measurable_const.prodMk measurable_id
  have hcomp : Measure.dirac x ⊗ₘ κ = (κ x).map fun y : Y ↦ (x, y) := by
    ext A hA
    rw [Measure.compProd_apply hA, lintegral_dirac' x (Kernel.measurable_kernel_prodMk_left hA),
      Measure.map_apply hpair hA]
  refine ⟨hpair.comp_aemeasurable h.aemeasurable, ?_⟩
  rw [Measure.map_const, measure_univ, one_smul, hcomp, ← h.map_eq]
  exact (AEMeasurable.map_map_of_aemeasurable hpair.aemeasurable h.aemeasurable).symm

/-- To have the conditional law `κ` given the constant `x` means to have the law `κ x`. -/
lemma hasCondDistrib_const_iff {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y' : Ω → Y} {x : X} {κ : Kernel X Y} [IsSFiniteKernel κ] :
    HasCondDistrib Y' (fun _ : Ω ↦ x) κ P ↔ HasLaw Y' (κ x) P := by
  refine ⟨fun h ↦ ⟨h.aemeasurable_snd, ?_⟩, hasCondDistrib_const_of_hasLaw⟩
  have h1 : (P.map fun ω ↦ (x, Y' ω)).snd = P.map Y' :=
    Measure.snd_map_prodMk₀ measurable_const.aemeasurable h.aemeasurable_snd
  rw [← h1, h.map_eq, Measure.snd_compProd, Measure.map_const, measure_univ, one_smul,
    Measure.dirac_bind κ.measurable]

/-- A random measure is almost surely finite on bounded sets under its own law. -/
lemma ae_isBoundedlyFinite_map {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {η : Ω → Measure S}
    (hη : IsRandomMeasure η P) : ∀ᵐ a ∂(P.map η), a.IsBoundedlyFinite := by
  rw [ae_map_iff hη.measurable.aemeasurable
    (BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite (S := S))]
  exact hη.ae_isBoundedlyFinite

end Kallenberg.Internal.PointProcesses
