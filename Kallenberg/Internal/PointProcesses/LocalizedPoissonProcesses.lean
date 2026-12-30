/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-! # Auxiliary results: Poisson processes on localized spaces

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.DefinitionChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology symmDiff

universe u v w

namespace Kallenberg.Internal.PointProcesses

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The Poisson measure of an initial segment of `ℕ`, written as a finite explicit sum. -/
private lemma poissonMeasure_Iic_eq_sum (r : ℝ≥0) (N : ℕ) :
    poissonMeasure r (Set.Iic N) =
      ∑ n ∈ Finset.range (N + 1),
        ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ)) := by
  have hset : (Set.Iic N : Set ℕ) = (Finset.range (N + 1) : Set ℕ) := by
    ext n
    simp
  rw [hset, poissonMeasure, Measure.sum_apply _ (Finset.measurableSet _)]
  rw [tsum_eq_sum (s := Finset.range (N + 1)) (fun n hn => by
    have hnot : n ∉ (Finset.range (N + 1) : Set ℕ) := by simpa using hn
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_of_notMem hnot,
      mul_zero])]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hmem : n ∈ (Finset.range (N + 1) : Set ℕ) := by simpa using hn
  rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_of_mem hmem]
  simp

/-- The set of natural numbers whose image in `[0, ∞]` is at most a finite `a` is an initial
segment. -/
private lemma preimage_Iic_natCast_eq_Iic (a : ℝ≥0∞) (ha : a ≠ ⊤) :
    ∃ N : ℕ, {n : ℕ | (n : ℝ≥0∞) ≤ a} = Set.Iic N := by
  refine ⟨⌊a.toReal⌋₊, ?_⟩
  ext n
  rw [Set.mem_ofPred_eq, Set.mem_Iic]
  have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
  have hiff : (n : ℝ≥0∞) ≤ a ↔ (n : ℝ) ≤ a.toReal := by
    constructor
    · intro h
      simpa using ENNReal.toReal_mono ha h
    · intro h
      have h' : ENNReal.ofReal (n : ℝ) ≤ ENNReal.ofReal a.toReal := ENNReal.ofReal_le_ofReal h
      rwa [ENNReal.ofReal_natCast, ENNReal.ofReal_toReal ha] at h'
  rw [hiff]
  exact (Nat.le_floor_iff ha0).symm

/-- Continuity of the Poisson law of a natural number at `[0, a]` as the rate converges. -/
private lemma tendsto_poissonMeasure_map_Iic (r : ℕ → ℝ≥0) (r₀ : ℝ≥0)
    (hr : Tendsto r atTop (𝓝 r₀)) (a : ℝ≥0∞) :
    Tendsto (fun k =>
        (Measure.map (fun n : ℕ => (n : ℝ≥0∞)) (poissonMeasure (r k))) (Set.Iic a))
      atTop
      (𝓝 ((Measure.map (fun n : ℕ => (n : ℝ≥0∞)) (poissonMeasure r₀)) (Set.Iic a))) := by
  by_cases ha : a = ⊤
  · subst ha
    simp only [Set.Iic_top, Measure.map_apply measurable_from_nat MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
    exact tendsto_const_nhds
  · obtain ⟨N, hN⟩ := preimage_Iic_natCast_eq_Iic a ha
    have hmeas : MeasurableSet (Set.Iic a) := measurableSet_Iic
    have heq (r' : ℝ≥0) :
        (Measure.map (fun n : ℕ => (n : ℝ≥0∞)) (poissonMeasure r')) (Set.Iic a) =
          ∑ n ∈ Finset.range (N + 1),
            ENNReal.ofReal (Real.exp (-(r' : ℝ)) * (r' : ℝ) ^ n / (Nat.factorial n : ℝ)) := by
      rw [Measure.map_apply measurable_from_nat hmeas]
      change (poissonMeasure r') {n : ℕ | (n : ℝ≥0∞) ≤ a} = _
      rw [hN, poissonMeasure_Iic_eq_sum]
    simp_rw [heq]
    let f : ℝ≥0 → ℝ := fun r' => ∑ n ∈ Finset.range (N + 1),
      Real.exp (-(r' : ℝ)) * (r' : ℝ) ^ n / (Nat.factorial n : ℝ)
    have hf_cont : Continuous f := by
      refine continuous_finsetSum _ fun n _ => ?_
      fun_prop
    have hsum_eq (r' : ℝ≥0) :
        (∑ n ∈ Finset.range (N + 1),
            ENNReal.ofReal (Real.exp (-(r' : ℝ)) * (r' : ℝ) ^ n / (Nat.factorial n : ℝ))) =
          ENNReal.ofReal (f r') := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => by positivity)]
    simp_rw [hsum_eq]
    have hreal : Tendsto (fun k => f (r k)) atTop (𝓝 (f r₀)) :=
      hf_cont.continuousAt.tendsto.comp hr
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal

/-- If `X_k` increases pointwise to `X` and `X_k` have Poisson laws with rates converging to `r₀`,
then `X` has the Poisson law with rate `r₀`. -/
private lemma hasLaw_of_iSup_poisson
    {X : Ω → ℝ≥0∞} {Xk : ℕ → Ω → ℝ≥0∞} {r : ℕ → ℝ≥0} {r₀ : ℝ≥0}
    (hX : Measurable X) (hXk : ∀ k, Measurable (Xk k))
    (hmono : ∀ ω, Monotone fun k => Xk k ω)
    (hsup : ∀ ω, X ω = ⨆ k, Xk k ω)
    (hr : Tendsto r atTop (𝓝 r₀))
    (hlaw : ∀ k, HasLaw (Xk k) ((poissonMeasure (r k)).map fun n : ℕ => (n : ℝ≥0∞)) P) :
    HasLaw X ((poissonMeasure r₀).map fun n : ℕ => (n : ℝ≥0∞)) P := by
  refine ⟨hX.aemeasurable, ?_⟩
  have hext : P.map X = (poissonMeasure r₀).map (fun n : ℕ => (n : ℝ≥0∞)) := by
    refine Measure.ext_of_generateFrom_of_cover_subset (S := Set.range Set.Iic) (T := {Set.univ})
      (borel_eq_generateFrom_Iic ℝ≥0∞) isPiSystem_Iic ?_ (Set.countable_singleton _) ?_ ?_ ?_
    · rintro _ rfl
      exact ⟨⊤, by simp⟩
    · simp
    · simp
    · rintro _ ⟨a, rfl⟩
      have hIic : MeasurableSet (Set.Iic a) := measurableSet_Iic
      rw [Measure.map_apply hX hIic]
      change P {ω | X ω ≤ a} = _
      have hset : {ω | X ω ≤ a} = ⋂ k, {ω | Xk k ω ≤ a} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        rw [hsup ω, iSup_le_iff]
      have hanti : Antitone fun k => {ω | Xk k ω ≤ a} := by
        intro j k hjk ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        exact le_trans (hmono ω hjk) hω
      have htend : Tendsto (fun k => P {ω | Xk k ω ≤ a}) atTop
          (𝓝 (P {ω | X ω ≤ a})) := by
        rw [hset]
        exact tendsto_measure_iInter_atTop (μ := P) (s := fun k => {ω | Xk k ω ≤ a})
          (fun k => (hXk k measurableSet_Iic).nullMeasurableSet) hanti
          ⟨0, measure_ne_top P _⟩
      have hEq : (fun k => P {ω | Xk k ω ≤ a}) =
          fun k => (Measure.map (fun n : ℕ => (n : ℝ≥0∞)) (poissonMeasure (r k))) (Set.Iic a) := by
        funext k
        exact (hlaw k).measure_eq (p := fun x : ℝ≥0∞ => x ≤ a) measurableSet_Iic
      rw [hEq] at htend
      exact tendsto_nhds_unique htend (tendsto_poissonMeasure_map_Iic r r₀ hr a)
  exact hext

/-- A finite product of convergent families in `[0, ∞]` converges when the limits are finite. -/
private lemma tendsto_finset_prod_ennreal {α ι : Type*} {l : Filter α} {S : Finset ι}
    {f : ι → α → ℝ≥0∞} {a : ι → ℝ≥0∞}
    (hf : ∀ i, Tendsto (f i) l (𝓝 (a i))) (ha : ∀ i, a i ≠ ∞) :
    Tendsto (fun x => ∏ i ∈ S, f i x) l (𝓝 (∏ i ∈ S, a i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i S hiS ih =>
      have hprod_ne_top : ∏ j ∈ S, a j ≠ ∞ := WithTop.prod_ne_top fun j _ => ha j
      have hmul := ENNReal.Tendsto.mul (hf i) (Or.inr hprod_ne_top) ih (Or.inr (ha i))
      simpa [Finset.prod_insert hiS] using hmul

/-- Independence passes to pointwise suprema of increasing families of nonnegative variables. -/
private lemma iIndepFun_of_iSup
    {ι : Type*} {X : ι → Ω → ℝ≥0∞} {Xk : ι → ℕ → Ω → ℝ≥0∞}
    (hX : ∀ i, Measurable (X i)) (hXk : ∀ i k, Measurable (Xk i k))
    (hmono : ∀ i ω, Monotone fun k => Xk i k ω)
    (hsup : ∀ i ω, X i ω = ⨆ k, Xk i k ω)
    (hind : ∀ k, iIndepFun (fun i ω => Xk i k ω) P) :
    iIndepFun X P := by
  classical
  let m : ι → MeasurableSpace Ω := fun i =>
    (inferInstance : MeasurableSpace ℝ≥0∞).comap (X i)
  let π : ι → Set (Set Ω) := fun i =>
    (fun s : Set ℝ≥0∞ => (X i) ⁻¹' s) '' Set.range Set.Iic
  rw [iIndepFun_iff_iIndep (fun _ => (inferInstance : MeasurableSpace ℝ≥0∞)) X P]
  change iIndep m P
  refine iIndepSets.iIndep (m := m) (μ := P) (fun i => (hX i).comap_le) π ?_ ?_ ?_
  · intro i
    rintro _ ⟨s, ⟨a, rfl⟩, rfl⟩ _ ⟨t, ⟨b, rfl⟩, rfl⟩ _
    refine ⟨Set.Iic (a ⊓ b), ⟨a ⊓ b, rfl⟩, ?_⟩
    rw [← Set.preimage_inter, Set.Iic_inter_Iic]
  · intro i
    change (borel ℝ≥0∞).comap (X i) =
      MeasurableSpace.generateFrom ((fun s : Set ℝ≥0∞ => (X i) ⁻¹' s) '' Set.range Set.Iic)
    rw [borel_eq_generateFrom_Iic ℝ≥0∞, MeasurableSpace.comap_generateFrom]
  · rw [iIndepSets_iff]
    intro S f hf
    have hex : ∀ i : S, ∃ a : ℝ≥0∞, f i = (X i) ⁻¹' Set.Iic a := by
      intro i
      obtain ⟨u, ⟨a, rfl⟩, hu⟩ := hf i i.2
      exact ⟨a, hu.symm⟩
    let a : ι → ℝ≥0∞ := fun i => if h : i ∈ S then (hex ⟨i, h⟩).choose else ⊤
    let g : ι → Set Ω := fun i => (X i) ⁻¹' Set.Iic (a i)
    have hfg : ∀ i ∈ S, f i = g i := by
      intro i hi
      simp only [g, a, dite_eq_left hi]
      exact (hex ⟨i, hi⟩).choose_spec
    have hInterEq : (⋂ i ∈ S, f i) = ⋂ i ∈ S, g i := by
      ext ω
      simp only [Set.mem_iInter]
      constructor
      · intro h i hi
        rw [← hfg i hi]
        exact h i hi
      · intro h i hi
        rw [hfg i hi]
        exact h i hi
    have hProdEq : ∏ i ∈ S, P (f i) = ∏ i ∈ S, P (g i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [hfg i hi]
    rw [hInterEq, hProdEq]
    let Ek : ι → ℕ → Set Ω := fun i k => (Xk i k) ⁻¹' Set.Iic (a i)
    have hg_inter : ∀ i, g i = ⋂ k, Ek i k := by
      intro i
      ext ω
      simp only [g, Ek, Set.mem_preimage, Set.mem_Iic, Set.mem_iInter]
      rw [hsup i ω, iSup_le_iff]
    have hAntiEk : ∀ i, Antitone fun k => Ek i k := by
      intro i k l hkl ω hω
      simp only [Ek, Set.mem_preimage, Set.mem_Iic] at hω ⊢
      exact le_trans (hmono i ω hkl) hω
    have hAntiF : Antitone fun k => ⋂ i ∈ S, Ek i k := by
      intro k l hkl ω hω
      simp only [Set.mem_iInter] at hω ⊢
      intro i hi
      exact le_trans (hmono i ω hkl) (hω i hi)
    have hInter : (⋂ i ∈ S, g i) = ⋂ k, ⋂ i ∈ S, Ek i k := by
      ext ω
      simp only [Set.mem_iInter]
      constructor
      · intro h k i hi
        have h' := h i hi
        rw [hg_inter i] at h'
        exact Set.mem_iInter.mp h' k
      · intro h i hi
        rw [hg_inter i]
        exact Set.mem_iInter.mpr fun k => h k i hi
    have hTendF : Tendsto (fun k => P (⋂ i ∈ S, Ek i k)) atTop (𝓝 (P (⋂ i ∈ S, g i))) := by
      rw [hInter]
      exact tendsto_measure_iInter_atTop (μ := P) (s := fun k => ⋂ i ∈ S, Ek i k)
        (fun k => (Finset.measurableSet_biInter S fun i _ => hXk i k measurableSet_Iic).nullMeasurableSet)
        hAntiF ⟨0, measure_ne_top P _⟩
    have hTendE : ∀ i, Tendsto (fun k => P (Ek i k)) atTop (𝓝 (P (g i))) := by
      intro i
      rw [hg_inter i]
      exact tendsto_measure_iInter_atTop (μ := P) (s := fun k => Ek i k)
        (fun k => (hXk i k measurableSet_Iic).nullMeasurableSet)
        (hAntiEk i) ⟨0, measure_ne_top P _⟩
    have hTendProd : Tendsto (fun k => ∏ i ∈ S, P (Ek i k)) atTop (𝓝 (∏ i ∈ S, P (g i))) :=
      tendsto_finset_prod_ennreal (fun i => hTendE i) (fun i => measure_ne_top P _)
    have hProdEq' : ∀ k, P (⋂ i ∈ S, Ek i k) = ∏ i ∈ S, P (Ek i k) := by
      intro k
      exact (hind k).measure_inter_preimage_eq_mul S (sets := fun i => Set.Iic (a i))
        (fun _ _ => measurableSet_Iic)
    have hseq : (fun k => P (⋂ i ∈ S, Ek i k)) = fun k => ∏ i ∈ S, P (Ek i k) :=
      funext hProdEq'
    rw [hseq] at hTendF
    exact tendsto_nhds_unique hTendF hTendProd

/-- If a finite measure is integer-valued on a generating ring and every measurable set is
approximated by sets of that ring, then it is integer-valued on every measurable set. -/
private lemma exists_natCast_eq_of_isSetRing_approximation {S : Type*} [MeasurableSpace S]
    {ν : Measure S} [IsFiniteMeasure ν] {C : Set (Set S)} (hC : IsSetRing C)
    (h'C : ∃ D : Set (Set S), D.Countable ∧ D ⊆ C ∧ ν (⋃₀ D)ᶜ = 0)
    (hgen : ‹MeasurableSpace S› = MeasurableSpace.generateFrom C)
    (hint : ∀ R ∈ C, ∃ n : ℕ, ν R = (n : ℝ≥0∞)) :
    ∀ B, MeasurableSet B → ∃ n : ℕ, ν B = (n : ℝ≥0∞) := by
  intro B hB
  have happrox : ∀ m : ℕ, ∃ R ∈ C, ν (R ∆ B) < ENNReal.ofReal ((1 : ℝ) / (m + 3)) := by
    intro m
    refine exists_measure_symmDiff_lt_of_generateFrom_isSetRing hC h'C hgen hB ?_
    rw [ENNReal.ofReal_pos]
    positivity
  choose R hRC hRdiff using happrox
  have hRn : ∀ m : ℕ, ∃ n : ℕ, ν (R m) = (n : ℝ≥0∞) := fun m => hint (R m) (hRC m)
  choose n hn using hRn
  have hdist_le : ∀ m : ℕ, |(n m : ℝ) - (ν B).toReal| ≤ (ν (R m ∆ B)).toReal := by
    intro m
    have hle1 : ν (R m) ≤ ν B + ν (R m ∆ B) := by
      have hsub : R m ⊆ B ∪ (R m ∆ B) := by
        intro x hx
        by_cases hxB : x ∈ B
        · exact Or.inl hxB
        · exact Or.inr (Or.inl ⟨hx, hxB⟩)
      calc ν (R m) ≤ ν (B ∪ (R m ∆ B)) := measure_mono hsub
        _ ≤ ν B + ν (R m ∆ B) := measure_union_le _ _
    have hle2 : ν B ≤ ν (R m) + ν (R m ∆ B) := by
      have hsub : B ⊆ R m ∪ (R m ∆ B) := by
        intro x hx
        by_cases hxR : x ∈ R m
        · exact Or.inl hxR
        · exact Or.inr (Or.inr ⟨hx, hxR⟩)
      calc ν B ≤ ν (R m ∪ (R m ∆ B)) := measure_mono hsub
        _ ≤ ν (R m) + ν (R m ∆ B) := measure_union_le _ _
    have h1r : (ν (R m)).toReal ≤ (ν B).toReal + (ν (R m ∆ B)).toReal := by
      have hfin : ν B + ν (R m ∆ B) ≠ ∞ :=
        ENNReal.add_ne_top.mpr ⟨measure_ne_top ν B, measure_ne_top ν (R m ∆ B)⟩
      have := ENNReal.toReal_mono hfin hle1
      rwa [ENNReal.toReal_add (measure_ne_top ν B) (measure_ne_top ν (R m ∆ B))] at this
    have h2r : (ν B).toReal ≤ (ν (R m)).toReal + (ν (R m ∆ B)).toReal := by
      have hfin : ν (R m) + ν (R m ∆ B) ≠ ∞ :=
        ENNReal.add_ne_top.mpr ⟨measure_ne_top ν (R m), measure_ne_top ν (R m ∆ B)⟩
      have := ENNReal.toReal_mono hfin hle2
      rwa [ENNReal.toReal_add (measure_ne_top ν (R m)) (measure_ne_top ν (R m ∆ B))] at this
    have hnm : (ν (R m)).toReal = (n m : ℝ) := by
      rw [hn m, ENNReal.toReal_natCast]
    rw [← hnm]
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hdist : ∀ m : ℕ, |(n m : ℝ) - (ν B).toReal| < (1 : ℝ) / (m + 3) := by
    intro m
    have hlt : (ν (R m ∆ B)).toReal < (1 : ℝ) / (m + 3) :=
      ENNReal.toReal_lt_of_lt_ofReal (hRdiff m)
    exact lt_of_le_of_lt (hdist_le m) hlt
  have hsmall : ∀ m : ℕ, |(n m : ℝ) - (ν B).toReal| < (1 : ℝ) / 3 := by
    intro m
    have hle : (1 : ℝ) / (m + 3) ≤ 1 / 3 := by
      apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3)
      exact_mod_cast Nat.le_add_left 3 m
    exact lt_of_lt_of_le (hdist m) hle
  have hn_eq : ∀ m : ℕ, n m = n 0 := by
    intro m
    have h0 := hsmall 0
    have hm := hsmall m
    have hdiff : |(n m : ℝ) - (n 0 : ℝ)| < 1 := by
      calc |(n m : ℝ) - (n 0 : ℝ)|
          = |((n m : ℝ) - (ν B).toReal) - ((n 0 : ℝ) - (ν B).toReal)| := by ring_nf
        _ ≤ |(n m : ℝ) - (ν B).toReal| + |(n 0 : ℝ) - (ν B).toReal| := abs_sub _ _
        _ < 1 / 3 + 1 / 3 := by linarith
        _ < 1 := by norm_num
    rw [abs_lt] at hdiff
    have h1 : n m < n 0 + 1 := by
      exact_mod_cast (by linarith : (n m : ℝ) < (n 0 : ℝ) + 1)
    have h2 : n 0 < n m + 1 := by
      exact_mod_cast (by linarith : (n 0 : ℝ) < (n m : ℝ) + 1)
    omega
  have hbound0 : ∀ m : ℕ, |(n 0 : ℝ) - (ν B).toReal| ≤ (1 : ℝ) / (m + 3) := by
    intro m
    have := le_of_lt (hdist m)
    rwa [hn_eq m] at this
  have hlim : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 3)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 3)
    simpa [Function.comp_def, Nat.cast_add] using h
  have hle0 : |(n 0 : ℝ) - (ν B).toReal| ≤ 0 :=
    ge_of_tendsto hlim (Eventually.of_forall hbound0)
  have hzero : |(n 0 : ℝ) - (ν B).toReal| = 0 := le_antisymm hle0 (abs_nonneg _)
  have hreal : (n 0 : ℝ) = (ν B).toReal := sub_eq_zero.mp (abs_eq_zero.mp hzero)
  refine ⟨n 0, ?_⟩
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν B), ← hreal]
  simp

end

section Main

variable {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [MeasurableSpace T]

/-- [kallenberg2021], after Lemma 15.1: for an intensity that is finite on bounded sets,
`IsPoissonProcess` is the definition of the book: Poisson values on the bounded sets, independent on
disjoint bounded sets. -/
theorem isPoissonProcess_iff_isBounded [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} {μ : Measure S}
    [μ.IsBoundedlyFinite] :
    IsPoissonProcess ξ μ P ↔ Measurable ξ ∧
      (∀ B, MeasurableSet B → Bornology.IsBounded B →
        HasLaw (fun ω ↦ ξ ω B) ((poissonMeasure (μ B).toNNReal).map fun n : ℕ ↦ (n : ℝ≥0∞)) P) ∧
      ∀ (n : ℕ) (B : Fin n → Set S), (∀ i, MeasurableSet (B i)) → (∀ i, Bornology.IsBounded (B i)) →
        Pairwise (Function.onFun Disjoint B) → iIndepFun (fun i ω ↦ ξ ω (B i)) P := by
  constructor
  · intro h
    refine ⟨h.measurable, ?_, ?_⟩
    · intro B hB hBb
      exact h.hasLaw_apply B hB (ne_of_lt ((‹μ.IsBoundedlyFinite›).measure_lt_top_of_isBounded hBb))
    · intro n B hB hBb hdisj
      exact h.iIndepFun_apply n B hB
        (fun i => ne_of_lt ((‹μ.IsBoundedlyFinite›).measure_lt_top_of_isBounded (hBb i))) hdisj
  · rintro ⟨hmeas, hlaw, hind⟩
    refine ⟨hmeas, Measure.sigmaFinite_of_isBoundedlyFinite μ, ?_, ?_⟩
    · intro B hB hμB
      let Bk : ℕ → Set S := fun k => B ∩ LocalizedSpace.seq S k
      have hBk_meas : ∀ k, MeasurableSet (Bk k) := fun k =>
        hB.inter (LocalizedSpace.measurableSet_seq k)
      have hBk_bdd : ∀ k, Bornology.IsBounded (Bk k) := fun k =>
        (LocalizedSpace.isBounded_seq k).subset Set.inter_subset_right
      have hmonoSet : Monotone Bk := fun j k hjk =>
        Set.inter_subset_inter_right B (LocalizedSpace.monotone_seq hjk)
      have hUnion : (⋃ k, Bk k) = B := by
        dsimp [Bk]
        rw [← Set.inter_iUnion, LocalizedSpace.iUnion_seq, Set.inter_univ]
      have hX : Measurable (fun ω => ξ ω B) := (Measure.measurable_coe hB).comp hmeas
      have hXk : ∀ k, Measurable (fun ω => ξ ω (Bk k)) := fun k =>
        (Measure.measurable_coe (hBk_meas k)).comp hmeas
      have hmono : ∀ ω, Monotone fun k => ξ ω (Bk k) := fun ω j k hjk =>
        measure_mono (hmonoSet hjk)
      have hsup : ∀ ω, ξ ω B = ⨆ k, ξ ω (Bk k) := by
        intro ω
        rw [← hUnion]
        exact hmonoSet.measure_iUnion
      have htendμ : Tendsto (fun k => μ (Bk k)) atTop (𝓝 (μ B)) := by
        have hsupμ : μ B = ⨆ k, μ (Bk k) := by
          rw [← hUnion]
          exact hmonoSet.measure_iUnion
        rw [hsupμ]
        exact tendsto_atTop_iSup fun j k hjk => measure_mono (hmonoSet hjk)
      have hr : Tendsto (fun k => (μ (Bk k)).toNNReal) atTop (𝓝 ((μ B).toNNReal)) :=
        (ENNReal.tendsto_toNNReal hμB).comp htendμ
      exact hasLaw_of_iSup_poisson hX hXk hmono hsup hr fun k =>
        hlaw (Bk k) (hBk_meas k) (hBk_bdd k)
    · intro n B hB hBb hdisj
      let Bk : Fin n → ℕ → Set S := fun i k => B i ∩ LocalizedSpace.seq S k
      have hBk_meas : ∀ i k, MeasurableSet (Bk i k) := fun i k =>
        (hB i).inter (LocalizedSpace.measurableSet_seq k)
      have hBk_bdd : ∀ i k, Bornology.IsBounded (Bk i k) := fun i k =>
        (LocalizedSpace.isBounded_seq k).subset Set.inter_subset_right
      have hBk_disj : ∀ k, Pairwise (Function.onFun Disjoint (fun i => Bk i k)) := by
        intro k i j hij
        exact (hdisj hij).mono (Set.inter_subset_left) (Set.inter_subset_left)
      have hmonoSet : ∀ i, Monotone (fun k => Bk i k) := fun i j k hjk =>
        Set.inter_subset_inter_right (B i) (LocalizedSpace.monotone_seq hjk)
      have hX : ∀ i, Measurable (fun ω => ξ ω (B i)) := fun i =>
        (Measure.measurable_coe (hB i)).comp hmeas
      have hXk : ∀ i k, Measurable (fun ω => ξ ω (Bk i k)) := fun i k =>
        (Measure.measurable_coe (hBk_meas i k)).comp hmeas
      have hmono : ∀ i ω, Monotone fun k => ξ ω (Bk i k) := fun i ω j k hjk =>
        measure_mono (hmonoSet i hjk)
      have hsup : ∀ i ω, ξ ω (B i) = ⨆ k, ξ ω (Bk i k) := by
        intro i ω
        have hUnion : (⋃ k, Bk i k) = B i := by
          dsimp [Bk]
          rw [← Set.inter_iUnion, LocalizedSpace.iUnion_seq, Set.inter_univ]
        rw [← hUnion]
        exact (hmonoSet i).measure_iUnion
      exact iIndepFun_of_iSup hX hXk hmono hsup fun k =>
        hind n (fun i => Bk i k) (fun i => hBk_meas i k) (fun i => hBk_bdd i k) (hBk_disj k)

/-- [kallenberg2021], after Lemma 15.1: on a localized Borel space, the values of a Poisson process
are almost surely point measures. -/
theorem isPointProcess_of_isPoissonProcess [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite] (hξ : IsPoissonProcess ξ μ P) :
    IsPointProcess ξ P := by
  have hPQ := isPoissonProcess_iff_isBounded.mp hξ
  have hmeas := hPQ.1
  have hlaw := hPQ.2.1
  let 𝒜 : Set (Set S) := MeasurableSpace.countableGeneratingSet S ∪ Set.range (LocalizedSpace.seq S)
  let R : Set (Set S) := generateSetAlgebra 𝒜
  have hR_count : R.Countable :=
    countable_generateSetAlgebra
      (MeasurableSpace.countable_countableGeneratingSet.union (Set.countable_range _))
  have hR_alg : IsSetAlgebra R := isSetAlgebra_generateSetAlgebra
  have hR_ring : IsSetRing R := hR_alg.isSetRing
  have hseq_mem_R : ∀ k, LocalizedSpace.seq S k ∈ R := fun k =>
    self_subset_generateSetAlgebra (Set.mem_union_right _ ⟨k, rfl⟩)
  have hgenR : MeasurableSpace.generateFrom R = ‹MeasurableSpace S› := by
    change MeasurableSpace.generateFrom (generateSetAlgebra 𝒜) = ‹MeasurableSpace S›
    rw [generateFrom_generateSetAlgebra_eq]
    apply le_antisymm
    · refine MeasurableSpace.generateFrom_le ?_
      rintro B (hB | ⟨k, rfl⟩)
      · exact MeasurableSpace.measurableSet_countableGeneratingSet hB
      · exact LocalizedSpace.measurableSet_seq k
    · rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := S)]
      exact MeasurableSpace.generateFrom_mono Set.subset_union_left
  have hR_meas : ∀ B ∈ R, MeasurableSet B := by
    intro B hB
    rw [← hgenR]
    exact MeasurableSpace.measurableSet_generateFrom hB
  have hR_cover : ⋃₀ (R : Set (Set S)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃ k, LocalizedSpace.seq S k := by
      rw [LocalizedSpace.iUnion_seq]
      trivial
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_sUnion.mpr ⟨LocalizedSpace.seq S k, hseq_mem_R k, hk⟩
  have hR_int : ∀ᵐ ω ∂P, ∀ (B : {B : Set S // B ∈ R}) (k : ℕ),
      ∃ n : ℕ, ξ ω (B.1 ∩ LocalizedSpace.seq S k) = (n : ℝ≥0∞) := by
    have : Countable {B : Set S // B ∈ R} := hR_count.to_subtype
    rw [ae_all_iff]
    intro B
    rw [ae_all_iff]
    intro k
    have hB_meas : MeasurableSet (B.1 ∩ LocalizedSpace.seq S k) :=
      (hR_meas B.1 B.2).inter (LocalizedSpace.measurableSet_seq k)
    have hB_bdd : Bornology.IsBounded (B.1 ∩ LocalizedSpace.seq S k) :=
      (LocalizedSpace.isBounded_seq k).subset Set.inter_subset_right
    exact Kallenberg.Internal.JumpProcess.ae_exists_eq_natCast (hlaw _ hB_meas hB_bdd)
  have hae_bdd : ∀ᵐ ω ∂P, (ξ ω).IsBoundedlyFinite := by
    filter_upwards [hR_int] with ω hω
    refine ⟨fun B hB => ?_⟩
    obtain ⟨k, hk⟩ := LocalizedSpace.exists_subset_seq hB
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ξ ω (LocalizedSpace.seq S k) = (n : ℝ≥0∞) := by
      simpa using hω ⟨LocalizedSpace.seq S k, hseq_mem_R k⟩ k
    exact lt_of_le_of_lt (measure_mono hk) (by rw [hn]; exact ENNReal.natCast_lt_top n)
  have hae_point : ∀ᵐ ω ∂P, (ξ ω).IsPointMeasure := by
    filter_upwards [hR_int] with ω hω
    intro B hB_meas hB_bdd
    obtain ⟨k, hBk⟩ := LocalizedSpace.exists_subset_seq hB_bdd
    let ν : Measure S := (ξ ω).restrict (LocalizedSpace.seq S k)
    have hν_fin : IsFiniteMeasure ν := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      obtain ⟨n, hn⟩ : ∃ n : ℕ, ξ ω (LocalizedSpace.seq S k) = (n : ℝ≥0∞) := by
        simpa using hω ⟨LocalizedSpace.seq S k, hseq_mem_R k⟩ k
      rw [hn]
      exact ENNReal.natCast_lt_top n
    have h'R : ∃ D : Set (Set S), D.Countable ∧ D ⊆ R ∧ ν (⋃₀ D)ᶜ = 0 := by
      refine ⟨R, hR_count, fun _ h => h, ?_⟩
      rw [hR_cover]
      simp
    have hint : ∀ A ∈ R, ∃ n : ℕ, ν A = (n : ℝ≥0∞) := by
      intro A hA
      rw [Measure.restrict_apply (hR_meas A hA)]
      exact hω ⟨A, hA⟩ k
    obtain ⟨n, hn⟩ :=
      exists_natCast_eq_of_isSetRing_approximation hR_ring h'R hgenR.symm hint B hB_meas
    have hνB : ν B = ξ ω B := by
      rw [Measure.restrict_apply hB_meas, Set.inter_eq_self_of_subset_left hBk]
    refine ⟨n, ?_⟩
    rw [← hνB]
    exact hn
  exact { measurable := hmeas, ae_isBoundedlyFinite := hae_bdd, ae_isPointMeasure := hae_point }

end Main

/-- For a Poisson process, the joint law of its values on finitely many measurable sets of finite
intensity is determined by the intensity. -/
private lemma jointLaw_eq_of_isPoissonProcess {Ω Ω' S : Type*} {m : MeasurableSpace Ω}
    {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [MeasurableSpace S] {μ : Measure S} {ξ : Ω → Measure S}
    {ξ' : Ω' → Measure S} (hξ : IsPoissonProcess ξ μ P) (hξ' : IsPoissonProcess ξ' μ P')
    {ι₀ : Type*} [Fintype ι₀] {B : ι₀ → Set S} (hB : ∀ i, MeasurableSet (B i)) (hfin : ∀ i, μ (B i) < ∞) :
    P.map (fun ω i => ξ ω (B i)) = P'.map (fun ω' i => ξ' ω' (B i)) := by
  classical
  let Pat := {σ : ι₀ → Bool // ∃ i, σ i = true}
  let D0 : (ι₀ → Bool) → Set S := fun b => ⋂ i, if b i then B i else (B i)ᶜ
  let D : Pat → Set S := fun σ => D0 σ.1
  have hD_meas : ∀ σ : Pat, MeasurableSet (D σ) := by
    intro σ
    refine MeasurableSet.iInter fun i => ?_
    cases hb : σ.1 i
    · simpa [D, D0, hb] using (hB i).compl
    · simpa [D, D0, hb] using hB i
  have hD_fin : ∀ σ : Pat, μ (D σ) < ∞ := by
    intro σ
    obtain ⟨i, hi⟩ := σ.2
    have hsub : D σ ⊆ B i := by
      intro x hx
      have hx' : x ∈ D0 σ.1 := hx
      have := Set.mem_iInter.mp hx' i
      simpa [hi] using this
    exact lt_of_le_of_lt (measure_mono hsub) (hfin i)
  have hD_pair : Pairwise (Function.onFun Disjoint D) := by
    intro σ τ hne
    have hneq : σ.1 ≠ τ.1 := fun h => hne (Subtype.ext h)
    have hdiff : ∃ i, σ.1 i ≠ τ.1 i := by
      by_contra h
      have halleq : ∀ i, σ.1 i = τ.1 i := by
        intro i
        by_contra hi
        exact h ⟨i, hi⟩
      exact hneq (funext halleq)
    obtain ⟨i, hi⟩ := hdiff
    change Disjoint (D σ) (D τ)
    rw [Set.disjoint_left]
    intro x hxσ hxτ
    have hxσ' : x ∈ D0 σ.1 := hxσ
    have hxτ' : x ∈ D0 τ.1 := hxτ
    have hσ := Set.mem_iInter.mp hxσ' i
    have hτ := Set.mem_iInter.mp hxτ' i
    cases hs : σ.1 i <;> cases ht : τ.1 i
    · exact hi (by rw [hs, ht])
    · simp [hs] at hσ
      simp [ht] at hτ
      exact hσ hτ
    · simp [hs] at hσ
      simp [ht] at hτ
      exact hτ hσ
    · exact hi (by rw [hs, ht])
  let e : Pat ≃ Fin (Fintype.card Pat) := Fintype.equivFin Pat
  let Dfin : Fin (Fintype.card Pat) → Set S := fun j => D (e.symm j)
  have hDfin_meas : ∀ j, MeasurableSet (Dfin j) := fun j => hD_meas _
  have hDfin_fin : ∀ j, μ (Dfin j) < ∞ := fun j => hD_fin _
  have hDfin_pair : Pairwise (Function.onFun Disjoint Dfin) := by
    intro j k hjk
    have hjk' : e.symm j ≠ e.symm k := fun h => hjk (e.symm.injective h)
    exact hD_pair hjk'
  have hindξ : iIndepFun (fun σ ω => ξ ω (D σ)) P := by
    have hind : iIndepFun (fun j ω => ξ ω (Dfin j)) P :=
      hξ.iIndepFun_apply (Fintype.card Pat) Dfin hDfin_meas
        (fun j => ne_of_lt (hDfin_fin j)) hDfin_pair
    let f : Pat → Ω → ℝ≥0∞ := fun σ ω => ξ ω (D σ)
    have hind' : iIndepFun (fun j ω => f (e.symm j) ω) P := hind
    exact iIndepFun.of_precomp (f := f) (g := e.symm) e.symm.surjective hind'
  have hindξ' : iIndepFun (fun σ ω => ξ' ω (D σ)) P' := by
    have hind : iIndepFun (fun j ω => ξ' ω (Dfin j)) P' :=
      hξ'.iIndepFun_apply (Fintype.card Pat) Dfin hDfin_meas
        (fun j => ne_of_lt (hDfin_fin j)) hDfin_pair
    let f : Pat → Ω' → ℝ≥0∞ := fun σ ω' => ξ' ω' (D σ)
    have hind' : iIndepFun (fun j ω' => f (e.symm j) ω') P' := hind
    exact iIndepFun.of_precomp (f := f) (g := e.symm) e.symm.surjective hind'
  have hmapξ : P.map (fun ω σ => ξ ω (D σ)) =
      Measure.pi (fun σ : Pat => (poissonMeasure (μ (D σ)).toNNReal).map fun n : ℕ => (n : ℝ≥0∞)) := by
    have hmeas : ∀ σ : Pat, AEMeasurable (fun ω => ξ ω (D σ)) P := fun σ =>
      ((Measure.measurable_coe (hD_meas σ)).comp hξ.measurable).aemeasurable
    have hpi := (iIndepFun_iff_map_fun_eq_pi_map (f := fun σ ω => ξ ω (D σ)) hmeas).mp hindξ
    have hmarg : ∀ σ : Pat, P.map (fun ω => ξ ω (D σ)) =
        (poissonMeasure (μ (D σ)).toNNReal).map (fun n : ℕ => (n : ℝ≥0∞)) :=
      fun σ => (hξ.hasLaw_apply (D σ) (hD_meas σ) (ne_of_lt (hD_fin σ))).map_eq
    rw [funext hmarg] at hpi
    exact hpi
  have hmapξ' : P'.map (fun ω' σ => ξ' ω' (D σ)) =
      Measure.pi (fun σ : Pat => (poissonMeasure (μ (D σ)).toNNReal).map fun n : ℕ => (n : ℝ≥0∞)) := by
    have hmeas : ∀ σ : Pat, AEMeasurable (fun ω' => ξ' ω' (D σ)) P' := fun σ =>
      ((Measure.measurable_coe (hD_meas σ)).comp hξ'.measurable).aemeasurable
    have hpi := (iIndepFun_iff_map_fun_eq_pi_map (f := fun σ ω' => ξ' ω' (D σ)) hmeas).mp hindξ'
    have hmarg : ∀ σ : Pat, P'.map (fun ω' => ξ' ω' (D σ)) =
        (poissonMeasure (μ (D σ)).toNNReal).map (fun n : ℕ => (n : ℝ≥0∞)) :=
      fun σ => (hξ'.hasLaw_apply (D σ) (hD_meas σ) (ne_of_lt (hD_fin σ))).map_eq
    rw [funext hmarg] at hpi
    exact hpi
  have hpi_eq : P.map (fun ω σ => ξ ω (D σ)) = P'.map (fun ω' σ => ξ' ω' (D σ)) := by
    rw [hmapξ, hmapξ']
  have hB_union (i : ι₀) :
      B i = ⋃ σ : {σ : Pat // σ.1 i = true}, D σ.1 := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hx
      let b : ι₀ → Bool := fun j => decide (x ∈ B j)
      have hbi : b i = true := by simp [b, hx]
      let σ0 : Pat := ⟨b, ⟨i, hbi⟩⟩
      let σ : {σ : Pat // σ.1 i = true} := ⟨σ0, hbi⟩
      refine ⟨σ, ?_⟩
      have hx' : x ∈ D0 b := by
        simp only [D0, Set.mem_iInter]
        intro j
        by_cases hj : x ∈ B j
        · have hbj : b j = true := by simp [b, hj]
          simp [hbj, hj]
        · have hbj : b j = false := by simp [b, hj]
          simp [hbj, hj]
      simpa [D, σ, σ0] using hx'
    · rintro ⟨σ, hxD⟩
      have hx' : x ∈ D0 σ.1.1 := hxD
      have hi : σ.1.1 i = true := σ.2
      have := Set.mem_iInter.mp hx' i
      simpa [hi] using this
  have hsum_any (m : Measure S) (i : ι₀) :
      (∑ σ : {σ : Pat // σ.1 i = true}, m (D σ.1)) = m (B i) := by
    have hbi := measure_biUnion_finset (μ := m)
      (s := (Finset.univ : Finset {σ : Pat // σ.1 i = true}))
      (f := fun σ : {σ : Pat // σ.1 i = true} => D σ.1)
      (hd := fun σ _ τ _ hστ => @hD_pair σ.1 τ.1 (fun h => hστ (Subtype.ext h)))
      (hm := fun σ _ => hD_meas σ.1)
    rw [hB_union i, ← hbi]
    congr 1
    simp
  let F : (Pat → ℝ≥0∞) → (ι₀ → ℝ≥0∞) := fun x i =>
    ∑ σ : {σ : Pat // σ.1 i = true}, x σ.1
  have hF_meas : Measurable F := by
    refine measurable_pi_iff.2 fun i => ?_
    exact Finset.measurable_sum Finset.univ fun σ _ => measurable_pi_apply σ.1
  have hjointξ_meas : Measurable (fun ω σ => ξ ω (D σ)) :=
    measurable_pi_iff.2 fun σ => (Measure.measurable_coe (hD_meas σ)).comp hξ.measurable
  have hjointξ'_meas : Measurable (fun ω' σ => ξ' ω' (D σ)) :=
    measurable_pi_iff.2 fun σ => (Measure.measurable_coe (hD_meas σ)).comp hξ'.measurable
  have hcompξ : (fun ω i => ξ ω (B i)) = F ∘ (fun ω σ => ξ ω (D σ)) := by
    funext ω i
    dsimp [F]
    exact (hsum_any (ξ ω) i).symm
  have hcompξ' : (fun ω' i => ξ' ω' (B i)) = F ∘ (fun ω' σ => ξ' ω' (D σ)) := by
    funext ω' i
    dsimp [F]
    exact (hsum_any (ξ' ω') i).symm
  calc
    P.map (fun ω i => ξ ω (B i))
        = P.map (F ∘ (fun ω σ => ξ ω (D σ))) := by rw [hcompξ]
    _ = (P.map (fun ω σ => ξ ω (D σ))).map F := by
          rw [Measure.map_map hF_meas hjointξ_meas]
    _ = (P'.map (fun ω' σ => ξ' ω' (D σ))).map F := by rw [hpi_eq]
    _ = P'.map (fun ω' i => ξ' ω' (B i)) := by
          rw [Measure.map_map hF_meas hjointξ'_meas, ← hcompξ']

section IdentDistrib

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]

/-- [kallenberg2021], after Lemma 15.1: the law of a Poisson process is determined by its intensity.
-/
theorem identDistrib_of_isPoissonProcess {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {ξ : Ω → Measure S} {ξ' : Ω' → Measure S} {μ : Measure S}
    (hξ : IsPoissonProcess ξ μ P) (hξ' : IsPoissonProcess ξ' μ P') :
    IdentDistrib ξ ξ' P P' := by
  have : SigmaFinite μ := hξ.sigmaFinite
  let T : ℕ → Set S := fun k => disjointed (spanningSets μ) k
  have hT_meas : ∀ k, MeasurableSet (T k) := fun k =>
    MeasurableSet.disjointed (measurableSet_spanningSets μ) k
  have hT_disj : Pairwise (Function.onFun Disjoint T) := disjoint_disjointed (spanningSets μ)
  have hT_union : (⋃ k, T k) = Set.univ := by
    dsimp [T]
    rw [iUnion_disjointed, iUnion_spanningSets]
  have hT_fin : ∀ k, μ (T k) < ∞ := fun k =>
    (measure_mono (disjointed_subset (spanningSets μ) k)).trans_lt (measure_spanningSets_lt_top μ k)
  have hmeasure_eq_tsum (ν : Measure S) {B : Set S} (hB : MeasurableSet B) :
      ν B = ⨆ N : ℕ, ∑ k : Fin N, ν (B ∩ T k) := by
    have hUnion : B = ⋃ k, B ∩ T k := by
      rw [← Set.inter_iUnion, hT_union, Set.inter_univ]
    have hdisj : Pairwise (Function.onFun Disjoint fun k => B ∩ T k) := by
      intro j k hjk
      exact (hT_disj hjk).mono Set.inter_subset_right Set.inter_subset_right
    have hmeas : ∀ k, MeasurableSet (B ∩ T k) := fun k => hB.inter (hT_meas k)
    have htsum : ν B = ∑' k : ℕ, ν (B ∩ T k) := by
      calc ν B = ν (⋃ k, B ∩ T k) := congrArg ν hUnion
        _ = ∑' k : ℕ, ν (B ∩ T k) := measure_iUnion hdisj hmeas
    rw [htsum, ENNReal.tsum_eq_iSup_nat]
    exact iSup_congr fun N => (Fin.sum_univ_eq_sum_range (fun k => ν (B ∩ T k)) N).symm
  have hsum_mono (ν : Measure S) :
      ∀ (m m' : ℕ), m ≤ m' → ∀ (B : Set S),
        (∑ k : Fin m, ν (B ∩ T k)) ≤ ∑ k : Fin m', ν (B ∩ T k) := by
    intro m m' hmm' B
    rw [Fin.sum_univ_eq_sum_range (fun k => ν (B ∩ T k)),
      Fin.sum_univ_eq_sum_range (fun k => ν (B ∩ T k))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmm')
      (fun _ _ _ => zero_le)
  have hfinite_eq :
      ∀ (n : ℕ) (B : Fin n → Set S) (a : Fin n → ℝ≥0∞),
        (∀ i, MeasurableSet (B i)) →
        P (⋂ i, {ω | ξ ω (B i) ≤ a i}) =
          P' (⋂ i, {ω' | ξ' ω' (B i) ≤ a i}) := by
    intro n B a hB
    let F : ℕ → Set Ω := fun m => ⋂ i, {ω | (∑ k : Fin m, ξ ω (B i ∩ T k)) ≤ a i}
    let F' : ℕ → Set Ω' := fun m => ⋂ i, {ω' | (∑ k : Fin m, ξ' ω' (B i ∩ T k)) ≤ a i}
    have hF_inter : (⋂ i, {ω | ξ ω (B i) ≤ a i}) = ⋂ m, F m := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, F]
      constructor
      · intro h m i
        have hi := h i
        rw [hmeasure_eq_tsum (ξ ω) (hB i)] at hi
        exact (iSup_le_iff.mp hi) m
      · intro h i
        rw [hmeasure_eq_tsum (ξ ω) (hB i)]
        exact iSup_le fun m => h m i
    have hF'_inter : (⋂ i, {ω' | ξ' ω' (B i) ≤ a i}) = ⋂ m, F' m := by
      ext ω'
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, F']
      constructor
      · intro h m i
        have hi := h i
        rw [hmeasure_eq_tsum (ξ' ω') (hB i)] at hi
        exact (iSup_le_iff.mp hi) m
      · intro h i
        rw [hmeasure_eq_tsum (ξ' ω') (hB i)]
        exact iSup_le fun m => h m i
    have hF_anti : Antitone F := by
      intro m m' hmm' ω hω
      simp only [F, Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢
      intro i
      exact le_trans (hsum_mono (ξ ω) m m' hmm' (B i)) (hω i)
    have hF'_anti : Antitone F' := by
      intro m m' hmm' ω' hω
      simp only [F', Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢
      intro i
      exact le_trans (hsum_mono (ξ' ω') m m' hmm' (B i)) (hω i)
    have hF_meas : ∀ m, MeasurableSet (F m) := by
      intro m
      refine MeasurableSet.iInter fun i => ?_
      have hsum_meas : Measurable fun ω => ∑ k : Fin m, ξ ω (B i ∩ T k) :=
        Finset.measurable_sum Finset.univ fun k _ =>
          (Measure.measurable_coe ((hB i).inter (hT_meas k))).comp hξ.measurable
      exact measurableSet_Iic.preimage hsum_meas
    have hF'_meas : ∀ m, MeasurableSet (F' m) := by
      intro m
      refine MeasurableSet.iInter fun i => ?_
      have hsum_meas : Measurable fun ω' => ∑ k : Fin m, ξ' ω' (B i ∩ T k) :=
        Finset.measurable_sum Finset.univ fun k _ =>
          (Measure.measurable_coe ((hB i).inter (hT_meas k))).comp hξ'.measurable
      exact measurableSet_Iic.preimage hsum_meas
    have hF_prob : ∀ m, P (F m) = P' (F' m) := by
      intro m
      let Bm : Fin n × Fin m → Set S := fun p => B p.1 ∩ T p.2
      have hBm_meas : ∀ p, MeasurableSet (Bm p) := fun p => (hB p.1).inter (hT_meas p.2)
      have hBm_fin : ∀ p, μ (Bm p) < ∞ := fun p =>
        lt_of_le_of_lt (measure_mono Set.inter_subset_right) (hT_fin p.2)
      have hjoint := jointLaw_eq_of_isPoissonProcess hξ hξ' hBm_meas hBm_fin
      let G : Set (Fin n × Fin m → ℝ≥0∞) :=
        {x | ∀ i, (∑ k : Fin m, x (i, k)) ≤ a i}
      have hG_meas : MeasurableSet G := by
        have hset : G = ⋂ i, {x : Fin n × Fin m → ℝ≥0∞ | (∑ k : Fin m, x (i, k)) ≤ a i} := by
          ext x
          simp [G]
        rw [hset]
        exact MeasurableSet.iInter fun i =>
          measurableSet_Iic.preimage
            (Finset.measurable_sum (s := Finset.univ)
              (f := fun k : Fin m => fun x : Fin n × Fin m → ℝ≥0∞ => x (i, k))
              fun k _ => measurable_pi_apply (i, k))
      have hX_meas : Measurable fun ω p => ξ ω (Bm p) :=
        measurable_pi_iff.2 fun p => (Measure.measurable_coe (hBm_meas p)).comp hξ.measurable
      have hX'_meas : Measurable fun ω' p => ξ' ω' (Bm p) :=
        measurable_pi_iff.2 fun p => (Measure.measurable_coe (hBm_meas p)).comp hξ'.measurable
      have hF_eq : F m = (fun ω p => ξ ω (Bm p)) ⁻¹' G := by
        ext ω
        simp only [F, G, Bm, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
      have hF'_eq : F' m = (fun ω' p => ξ' ω' (Bm p)) ⁻¹' G := by
        ext ω'
        simp only [F', G, Bm, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
      have hmap := congrArg (fun ρ => ρ G) hjoint
      rw [Measure.map_apply hX_meas hG_meas, Measure.map_apply hX'_meas hG_meas] at hmap
      rw [hF_eq, hF'_eq]
      exact hmap
    have hlim : Tendsto (fun m => P (F m)) atTop (𝓝 (P (⋂ m, F m))) :=
      tendsto_measure_iInter_atTop (μ := P) (s := F)
        (fun m => (hF_meas m).nullMeasurableSet) hF_anti ⟨0, measure_ne_top P _⟩
    have hlim' : Tendsto (fun m => P' (F' m)) atTop (𝓝 (P' (⋂ m, F' m))) :=
      tendsto_measure_iInter_atTop (μ := P') (s := F')
        (fun m => (hF'_meas m).nullMeasurableSet) hF'_anti ⟨0, measure_ne_top P' _⟩
    have hseq : (fun m => P (F m)) = fun m => P' (F' m) := funext hF_prob
    rw [hseq] at hlim
    have hlim_eq : P (⋂ m, F m) = P' (⋂ m, F' m) := tendsto_nhds_unique hlim hlim'
    rw [hF_inter, hF'_inter]
    exact hlim_eq
  let π : Set (Set (Measure S)) :=
    {t | ∃ (n : ℕ) (B : Fin n → Set S) (a : Fin n → ℝ≥0∞),
      (∀ i, MeasurableSet (B i)) ∧
      t = ⋂ i, (fun ν : Measure S => ν (B i)) ⁻¹' Set.Iic (a i)}
  have hπ_meas : ∀ t ∈ π, MeasurableSet t := by
    rintro t ⟨n, B, a, hB, rfl⟩
    exact MeasurableSet.iInter fun i =>
      measurableSet_Iic.preimage (Measure.measurable_coe (hB i))
  have hπ_gen : (inferInstance : MeasurableSpace (Measure S)) = MeasurableSpace.generateFrom π := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le hπ_meas)
    refine iSup₂_le fun B hB => ?_
    rw [borel_eq_generateFrom_Iic ℝ≥0∞, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_mono ?_
    rintro t ⟨u, ⟨a, rfl⟩, rfl⟩
    refine ⟨1, fun _ : Fin 1 => B, fun _ : Fin 1 => a, fun _ => hB, ?_⟩
    ext ν
    simp
  have hπ_pi : IsPiSystem π := by
    rintro t1 ⟨n, B1, a1, hB1, rfl⟩ t2 ⟨m, B2, a2, hB2, rfl⟩ _
    refine ⟨n + m, Fin.append B1 B2, Fin.append a1 a2, ?_, ?_⟩
    · intro i
      exact Fin.addCases (fun j => by simpa using hB1 j) (fun j => by simpa using hB2 j) i
    · ext ν
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
      constructor
      · rintro ⟨h1, h2⟩ k
        refine Fin.addCases ?_ ?_ k
        · intro j
          simpa using h1 j
        · intro j
          simpa using h2 j
      · intro h
        constructor
        · intro j
          simpa using h (Fin.castAdd m j)
        · intro j
          simpa using h (Fin.natAdd n j)
  have hπ_eq : ∀ t ∈ π, (P.map ξ) t = (P'.map ξ') t := by
    rintro t ⟨n, B, a, hB, rfl⟩
    have ht_meas : MeasurableSet (⋂ i, (fun ν : Measure S => ν (B i)) ⁻¹' Set.Iic (a i)) :=
      hπ_meas _ ⟨n, B, a, hB, rfl⟩
    rw [Measure.map_apply hξ.measurable ht_meas, Measure.map_apply hξ'.measurable ht_meas]
    have hpre : ξ ⁻¹' (⋂ i, (fun ν : Measure S => ν (B i)) ⁻¹' Set.Iic (a i)) =
        ⋂ i, {ω | ξ ω (B i) ≤ a i} := by
      ext ω
      simp [Set.mem_iInter]
    have hpre' : ξ' ⁻¹' (⋂ i, (fun ν : Measure S => ν (B i)) ⁻¹' Set.Iic (a i)) =
        ⋂ i, {ω' | ξ' ω' (B i) ≤ a i} := by
      ext ω'
      simp [Set.mem_iInter]
    rw [hpre, hpre']
    exact hfinite_eq n B a hB
  refine ⟨hξ.measurable.aemeasurable, hξ'.measurable.aemeasurable, ?_⟩
  refine Measure.ext_of_generateFrom_of_cover_subset (S := π) (T := {Set.univ})
    hπ_gen hπ_pi ?_ (Set.countable_singleton _) ?_ ?_ ?_
  · rintro _ rfl
    refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, ?_⟩
    ext ν
    simp
  · simp
  · simp
  · intro t ht
    exact hπ_eq t ht

end IdentDistrib
