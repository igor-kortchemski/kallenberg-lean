/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.ErgodicTheory.HarrisInvariantMeasure
public import Kallenberg.Internal.ErgodicTheory.HarrisRecurrenceErgodicity
public import Kallenberg.Internal.ErgodicTheory.ConditionalTotalVariationLimits
public import Kallenberg.Internal.ErgodicTheory.CompositionOperatorIterates
public import Kallenberg.ErgodicTheory.OperatorErgodic
public import Kallenberg.Internal.ErgodicTheory.FlowErgodicAverages
public import Mathlib.Topology.Compactness.SigmaCompact

/-! # Auxiliary results: averages of occupation times in the null-recurrent case

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.RecurrentLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
  {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)} {ρ lam : Measure S}

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [BorelSpace S] in
private lemma measurable_eval_zero_cadlagPath :
    Measurable fun ω : CadlagPath S ↦ ω.1 0 :=
  (measurable_pi_apply (0 : ℝ≥0)).comp measurable_subtype_coe

private lemma measure_eval_zero_eq_indicator (hP : IsConservativeFellerFamily κ P)
    (A : Set S) (x : S) :
    P x {ω : CadlagPath S | ω.1 0 ∈ A} = A.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
  have hM := (isMarkovFamily_of_isConservativeFellerFamily hP).1
  have hprob : IsProbabilityMeasure (P x) := hM.isMarkovKernel.isProbabilityMeasure x
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx]
    have hae : ∀ᵐ ω ∂P x, ω.1 0 ∈ A := by
      filter_upwards [hM.ae_eval_zero x] with ω hω
      rw [hω]
      exact hx
    have hcongr : {ω : CadlagPath S | ω.1 0 ∈ A} =ᵐ[P x] Set.univ := by
      filter_upwards [hae] with ω hω
      simp [hω]
    rw [MeasureTheory.measure_congr hcongr, hprob.measure_univ]
  · rw [Set.indicator_of_notMem hx]
    have hae : ∀ᵐ ω ∂P x, ω.1 0 ∉ A := by
      filter_upwards [hM.ae_eval_zero x] with ω hω
      rw [hω]
      exact hx
    have hcongr : {ω : CadlagPath S | ω.1 0 ∈ A} =ᵐ[P x] (∅ : Set (CadlagPath S)) := by
      filter_upwards [hae] with ω hω
      simp [hω]
    rw [MeasureTheory.measure_congr hcongr]
    simp

private lemma map_eval_zero_bind_eq (hP : IsConservativeFellerFamily κ P) (lam : Measure S) :
    (lam.bind P).map (fun ω : CadlagPath S ↦ ω.1 0) = lam := by
  have heval : Measurable fun ω : CadlagPath S ↦ ω.1 0 := measurable_eval_zero_cadlagPath
  ext A hA
  rw [Measure.map_apply heval hA]
  have hpre : MeasurableSet ((fun ω : CadlagPath S ↦ ω.1 0) ⁻¹' A) := heval hA
  rw [Measure.bind_apply hpre P.aemeasurable]
  change ∫⁻ x, P x {ω : CadlagPath S | ω.1 0 ∈ A} ∂lam = lam A
  simp_rw [measure_eval_zero_eq_indicator hP A]
  rw [lintegral_indicator hA, setLIntegral_const]
  simp

private lemma map_shift_bind_measurePreserving (hP : IsConservativeFellerFamily κ P)
    (hκ : ∀ t, (κ t).Invariant lam) (t : ℝ≥0) :
    MeasurePreserving (CadlagPath.shift (S := S) t) (lam.bind P) (lam.bind P) :=
  ⟨measurable_shift_cadlagPath t, map_shift_bind_of_invariant hP hκ t⟩

private lemma map_eval_shift_eq (hP : IsConservativeFellerFamily κ P)
    (hκ : ∀ t, (κ t).Invariant lam) (s : ℝ≥0) :
    (lam.bind P).map (fun ω : CadlagPath S ↦ ω.1 s) = lam := by
  have hshift : (fun ω : CadlagPath S ↦ ω.1 s) =
      (fun η : CadlagPath S ↦ η.1 0) ∘ (CadlagPath.shift (S := S) s) := by
    funext ω
    simp [CadlagPath.shift, shiftPath]
  rw [hshift]
  rw [← Measure.map_map (measurable_eval_zero_cadlagPath (S := S)) (measurable_shift_cadlagPath s)]
  rw [map_shift_bind_of_invariant hP hκ s]
  exact map_eval_zero_bind_eq hP lam

private noncomputable def occupationLin (K : Set S) (ω : CadlagPath S) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ioc (0 : ℝ≥0) t, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 s) ∂lebesgueNNReal

private noncomputable def occupation (K : Set S) (ω : CadlagPath S) (t : ℝ≥0) : ℝ :=
  ∫ s in Set.Ioc (0 : ℝ≥0) t, K.indicator (fun _ ↦ (1 : ℝ)) (ω.1 s) ∂lebesgueNNReal

private noncomputable def blockOccupation (K : Set S) (ω : CadlagPath S) : ℝ :=
  occupation K ω 1

private lemma occupation_measurable_in_time (ω : CadlagPath S) {K : Set S} (hK : MeasurableSet K) :
    Measurable fun s : ℝ≥0 ↦ K.indicator (fun _ ↦ (1 : ℝ)) (ω.1 s) := by
  have hsec : Measurable fun s : ℝ≥0 ↦ ω.1 s :=
    measurable_eval_and_shift_cadlagPath.1.comp (measurable_id.prodMk measurable_const)
  exact (measurable_const.indicator hK).comp hsec

private lemma occupation_eq_toReal {K : Set S} (hK : MeasurableSet K) (ω : CadlagPath S) (t : ℝ≥0) :
    occupation K ω t = (occupationLin K ω t).toReal := by
  unfold occupation occupationLin
  rw [← integral_indicator measurableSet_Ioc]
  have hmeas := occupation_measurable_in_time ω hK
  have hnn : 0 ≤ᵐ[lebesgueNNReal] (Set.Ioc (0 : ℝ≥0) t).indicator
      (fun s : ℝ≥0 ↦ K.indicator (fun _ ↦ (1 : ℝ)) (ω.1 s)) := by
    filter_upwards with s
    by_cases hs : s ∈ Set.Ioc (0 : ℝ≥0) t
    · rw [Set.indicator_of_mem hs]
      exact Set.indicator_nonneg (fun _ _ => by norm_num) _
    · rw [Set.indicator_of_notMem hs]
      simp
  have hsm : AEStronglyMeasurable ((Set.Ioc (0 : ℝ≥0) t).indicator
      (fun s : ℝ≥0 ↦ K.indicator (fun _ ↦ (1 : ℝ)) (ω.1 s))) lebesgueNNReal :=
    (hmeas.indicator measurableSet_Ioc).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnn hsm]
  congr 1
  rw [← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun s ↦ ?_
  by_cases hs : s ∈ Set.Ioc (0 : ℝ≥0) t
  · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs]
    by_cases hx : ω.1 s ∈ K <;> simp [hx]
  · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs]
    simp

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S] in
private lemma occupationLin_le (K : Set S) (ω : CadlagPath S) (t : ℝ≥0) :
    occupationLin K ω t ≤ (t : ℝ≥0∞) := by
  unfold occupationLin
  calc ∫⁻ s in Set.Ioc (0 : ℝ≥0) t, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 s) ∂lebesgueNNReal
      ≤ ∫⁻ _ in Set.Ioc (0 : ℝ≥0) t, (1 : ℝ≥0∞) ∂lebesgueNNReal := by
        refine lintegral_mono fun s ↦ ?_
        by_cases hs : ω.1 s ∈ K
        · rw [Set.indicator_of_mem hs]
        · rw [Set.indicator_of_notMem hs]
          simp
    _ = (t : ℝ≥0∞) := by
        rw [setLIntegral_const, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
        simp

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S] in
private lemma occupationLin_lt_top (K : Set S) (ω : CadlagPath S) (t : ℝ≥0) :
    occupationLin K ω t < ∞ :=
  (occupationLin_le K ω t).trans_lt ENNReal.coe_lt_top

private lemma ofReal_blockOccupation {K : Set S} (hK : MeasurableSet K) (ω : CadlagPath S) :
    ENNReal.ofReal (blockOccupation K ω) = occupationLin K ω 1 := by
  rw [blockOccupation, occupation_eq_toReal hK]
  exact ENNReal.ofReal_toReal (occupationLin_lt_top K ω 1).ne

private lemma blockOccupation_measurable {K : Set S} (hK : MeasurableSet K) :
    Measurable (blockOccupation K) := by
  have hSF : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hbase : Measurable fun p : CadlagPath S × ℝ≥0 ↦
      K.indicator (fun _ ↦ (1 : ℝ)) (p.1.1 p.2) := by
    have hX : Measurable fun p : CadlagPath S × ℝ≥0 ↦ p.1.1 p.2 :=
      measurable_eval_and_shift_cadlagPath.1.comp measurable_swap
    exact (measurable_const.indicator hK).comp hX
  let g : CadlagPath S × ℝ≥0 → ℝ := fun p ↦
    (Set.Ioc (0 : ℝ≥0) 1).indicator (fun s : ℝ≥0 ↦ K.indicator (fun _ ↦ (1 : ℝ)) (p.1.1 s)) p.2
  have hg : Measurable g := by
    have hset : MeasurableSet {p : CadlagPath S × ℝ≥0 | p.2 ∈ Set.Ioc (0 : ℝ≥0) 1} :=
      measurable_snd measurableSet_Ioc
    have hg_eq : g = {p : CadlagPath S × ℝ≥0 | p.2 ∈ Set.Ioc (0 : ℝ≥0) 1}.indicator
        (fun p : CadlagPath S × ℝ≥0 ↦ K.indicator (fun _ ↦ (1 : ℝ)) (p.1.1 p.2)) := by
      funext p
      by_cases hp : p.2 ∈ Set.Ioc (0 : ℝ≥0) 1
      · have hp' : p ∈ {p : CadlagPath S × ℝ≥0 | p.2 ∈ Set.Ioc (0 : ℝ≥0) 1} := hp
        simp only [g, Set.indicator_of_mem hp, Set.indicator_of_mem hp']
      · have hp' : p ∉ {p : CadlagPath S × ℝ≥0 | p.2 ∈ Set.Ioc (0 : ℝ≥0) 1} := hp
        simp only [g, Set.indicator_of_notMem hp, Set.indicator_of_notMem hp']
    rw [hg_eq]
    exact hbase.indicator hset
  have hint : StronglyMeasurable fun ω : CadlagPath S ↦ ∫ s : ℝ≥0, g (ω, s) ∂lebesgueNNReal :=
    StronglyMeasurable.integral_prod_right' hg.stronglyMeasurable
  have hEq : (fun ω : CadlagPath S ↦ ∫ s : ℝ≥0, g (ω, s) ∂lebesgueNNReal) = blockOccupation K := by
    funext ω
    have hgω : (fun s : ℝ≥0 ↦ g (ω, s)) =
        (Set.Ioc (0 : ℝ≥0) 1).indicator (fun s : ℝ≥0 ↦ K.indicator (fun _ ↦ (1 : ℝ)) (ω.1 s)) := by
      funext s
      by_cases hs : s ∈ Set.Ioc (0 : ℝ≥0) 1 <;> simp [g, hs]
    rw [hgω, integral_indicator measurableSet_Ioc]
    unfold blockOccupation occupation
    rfl
  rw [← hEq]
  exact hint.measurable

private lemma setLIntegral_Ioc_le_length {F : ℝ≥0 → ℝ≥0∞} (hF : ∀ s, F s ≤ 1) {a b : ℝ≥0} :
    ∫⁻ s in Set.Ioc a b, F s ∂lebesgueNNReal ≤ ((b - a : ℝ≥0) : ℝ≥0∞) := by
  by_cases hab : a ≤ b
  · have htrans : ∫⁻ s in Set.Ioc a b, F s ∂lebesgueNNReal =
        ∫⁻ s in Set.Ioc 0 (b - a), F (s + a) ∂lebesgueNNReal := by
      have h := setLIntegral_Ioc_add_eq F a (b - a)
      rwa [add_tsub_cancel_of_le hab] at h
    rw [htrans]
    calc ∫⁻ s in Set.Ioc (0 : ℝ≥0) (b - a), F (s + a) ∂lebesgueNNReal
        ≤ ∫⁻ _ in Set.Ioc (0 : ℝ≥0) (b - a), (1 : ℝ≥0∞) ∂lebesgueNNReal :=
          lintegral_mono fun s => hF _
      _ = ((b - a : ℝ≥0) : ℝ≥0∞) := by
          rw [setLIntegral_const, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
          simp
  · have hnil : Set.Ioc a b = ∅ := Set.Ioc_eq_empty_of_le (le_of_not_ge hab)
    rw [hnil]
    simp

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S] in
private lemma shift_one_iterate (k : ℕ) (ω : CadlagPath S) :
    ((CadlagPath.shift (S := S) (1 : ℝ≥0))^[k]) ω =
      CadlagPath.shift (S := S) (k : ℝ≥0) ω := by
  induction k with
  | zero =>
      ext s
      simp [CadlagPath.shift, shiftPath]
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      ext s
      simp [CadlagPath.shift, shiftPath, Nat.cast_succ, add_comm, add_left_comm]

private lemma occupationLin_natCast_eq_sum (K : Set S) (ω : CadlagPath S) (n : ℕ) :
    occupationLin K ω (n : ℝ≥0) =
      ∑ k ∈ Finset.range n, occupationLin K (((CadlagPath.shift (S := S) (1 : ℝ≥0))^[k]) ω) 1 := by
  let T : ℝ≥0 → CadlagPath S → CadlagPath S := fun t ω => CadlagPath.shift t ω
  have hT : IsMeasurableFlow T := isMeasurableFlow_shift_cadlagPath
  let f : CadlagPath S → ℝ≥0∞ := fun η ↦ K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (η.1 0)
  have hnat := IsMeasurableFlow.setLIntegral_Ioc_natCast hT f n ω
  have hL : (∫⁻ s in Set.Ioc (0 : ℝ≥0) (n : ℝ≥0), f (T s ω) ∂lebesgueNNReal) =
      occupationLin K ω (n : ℝ≥0) := by
    unfold occupationLin
    refine lintegral_congr fun s => ?_
    simp [f, T, CadlagPath.shift, shiftPath]
  have hR : (∑ k ∈ Finset.range n, ∫⁻ s in Set.Ioc (0 : ℝ≥0) 1, f (T s ((T 1)^[k] ω)) ∂lebesgueNNReal) =
      ∑ k ∈ Finset.range n, occupationLin K (((CadlagPath.shift (S := S) (1 : ℝ≥0))^[k]) ω) 1 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold occupationLin
    refine lintegral_congr fun s => ?_
    have hiter := shift_one_iterate (S := S) k ω
    simp only [T, hiter, f]
    rw [shift_shift_cadlagPath ω (k : ℝ≥0) s]
    simp [CadlagPath.shift, shiftPath, add_comm]
  rw [← hL, hnat, hR]

private lemma birkhoffSum_blockOccupation_eq_toReal {K : Set S} (hK : MeasurableSet K)
    (ω : CadlagPath S) (n : ℕ) :
    birkhoffSum (CadlagPath.shift (S := S) (1 : ℝ≥0)) (blockOccupation K) n ω =
      (occupationLin K ω (n : ℝ≥0)).toReal := by
  unfold birkhoffSum
  rw [occupationLin_natCast_eq_sum]
  rw [ENNReal.toReal_sum (fun k _ => ne_of_lt (occupationLin_lt_top K _ 1))]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold blockOccupation
  exact occupation_eq_toReal hK _ 1

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S] in
private lemma occupationLin_shift_eq (K : Set S) (ω : CadlagPath S) (u t : ℝ≥0) :
    occupationLin K (CadlagPath.shift (S := S) u ω) t =
      ∫⁻ s in Set.Ioc u (u + t), K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 s) ∂lebesgueNNReal := by
  unfold occupationLin
  have h : (fun s : ℝ≥0 ↦ K.indicator (fun _ ↦ (1 : ℝ≥0∞))
      ((CadlagPath.shift (S := S) u ω).1 s)) =
      (fun s : ℝ≥0 ↦ K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 (s + u))) := by
    funext s
    simp [CadlagPath.shift, shiftPath]
  rw [h]
  exact (setLIntegral_Ioc_add_eq (fun s => K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 s)) u t).symm

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S] in
private lemma occupationLin_shift_le_add (K : Set S) (ω : CadlagPath S) (u t : ℝ≥0) :
    occupationLin K (CadlagPath.shift (S := S) u ω) t ≤ occupationLin K ω t + (u : ℝ≥0∞) ∧
      occupationLin K ω t ≤ occupationLin K (CadlagPath.shift (S := S) u ω) t + (u : ℝ≥0∞) := by
  let F : ℝ≥0 → ℝ≥0∞ := fun s => K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 s)
  have hF : ∀ s, F s ≤ 1 := by
    intro s
    by_cases hs : ω.1 s ∈ K <;> simp [F, hs]
  have hshift : occupationLin K (CadlagPath.shift (S := S) u ω) t =
      ∫⁻ s in Set.Ioc u (u + t), F s ∂lebesgueNNReal := occupationLin_shift_eq K ω u t
  have hbase : occupationLin K ω t = ∫⁻ s in Set.Ioc 0 t, F s ∂lebesgueNNReal := rfl
  constructor
  · by_cases hut : u ≤ t
    · rw [hshift, hbase]
      have hunion : Set.Ioc u (u + t) = Set.Ioc u t ∪ Set.Ioc t (u + t) := by
        rw [Set.Ioc_union_Ioc_eq_Ioc hut (le_add_of_nonneg_left zero_le)]
      rw [hunion]
      calc ∫⁻ s in Set.Ioc u t ∪ Set.Ioc t (u + t), F s ∂lebesgueNNReal
          ≤ ∫⁻ s in Set.Ioc u t, F s ∂lebesgueNNReal +
              ∫⁻ s in Set.Ioc t (u + t), F s ∂lebesgueNNReal := lintegral_union_le F _ _
        _ ≤ ∫⁻ s in Set.Ioc 0 t, F s ∂lebesgueNNReal + (u : ℝ≥0∞) := by
            refine add_le_add ?_ ?_
            · exact lintegral_mono_set (Set.Ioc_subset_Ioc_left zero_le)
            · have hlen := setLIntegral_Ioc_le_length hF (a := t) (b := u + t)
              have hsub : (u + t - t : ℝ≥0) = u := by simp
              simpa [hsub] using hlen
    · have hlt : t ≤ u := le_of_not_ge hut
      rw [hshift, hbase]
      have h1 : ∫⁻ s in Set.Ioc u (u + t), F s ∂lebesgueNNReal ≤ (t : ℝ≥0∞) := by
        have hlen := setLIntegral_Ioc_le_length hF (a := u) (b := u + t)
        have hsub : (u + t - u : ℝ≥0) = t := by simp
        simpa [hsub] using hlen
      have h2 : (t : ℝ≥0∞) ≤ (u : ℝ≥0∞) := by exact_mod_cast hlt
      exact h1.trans (h2.trans (le_add_of_nonneg_left zero_le))
  · by_cases hut : u ≤ t
    · rw [hshift, hbase]
      have hunion : Set.Ioc 0 t = Set.Ioc 0 u ∪ Set.Ioc u t := by
        rw [Set.Ioc_union_Ioc_eq_Ioc zero_le hut]
      rw [hunion]
      calc ∫⁻ s in Set.Ioc 0 u ∪ Set.Ioc u t, F s ∂lebesgueNNReal
          ≤ ∫⁻ s in Set.Ioc 0 u, F s ∂lebesgueNNReal +
              ∫⁻ s in Set.Ioc u t, F s ∂lebesgueNNReal := lintegral_union_le F _ _
        _ ≤ (u : ℝ≥0∞) + ∫⁻ s in Set.Ioc u (u + t), F s ∂lebesgueNNReal := by
            refine add_le_add ?_ ?_
            · have hlen := setLIntegral_Ioc_le_length hF (a := 0) (b := u)
              simpa using hlen
            · exact lintegral_mono_set (Set.Ioc_subset_Ioc_right (le_add_of_nonneg_left zero_le))
        _ = ∫⁻ s in Set.Ioc u (u + t), F s ∂lebesgueNNReal + (u : ℝ≥0∞) := add_comm _ _
    · have hlt : t ≤ u := le_of_not_ge hut
      rw [hshift, hbase]
      have h1 : ∫⁻ s in Set.Ioc 0 t, F s ∂lebesgueNNReal ≤ (t : ℝ≥0∞) := by
        have hlen := setLIntegral_Ioc_le_length hF (a := 0) (b := t)
        simpa using hlen
      have h2 : (t : ℝ≥0∞) ≤ (u : ℝ≥0∞) := by exact_mod_cast hlt
      exact h1.trans (h2.trans (le_add_of_nonneg_left zero_le))

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S] in
private lemma abs_toReal_sub_shift_le (K : Set S) (ω : CadlagPath S) (u : ℝ≥0) (t : ℝ≥0) :
    |(occupationLin K (CadlagPath.shift (S := S) u ω) t).toReal -
        (occupationLin K ω t).toReal| ≤ (u : ℝ) := by
  have hpair := occupationLin_shift_le_add K ω u t
  have hfinA : occupationLin K (CadlagPath.shift (S := S) u ω) t ≠ ∞ :=
    ne_of_lt (occupationLin_lt_top K _ t)
  have hfinB : occupationLin K ω t ≠ ∞ := ne_of_lt (occupationLin_lt_top K ω t)
  have ha : (occupationLin K (CadlagPath.shift (S := S) u ω) t).toReal ≤
      (occupationLin K ω t).toReal + (u : ℝ) := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfinB, ENNReal.coe_ne_top⟩) hpair.1
    rw [ENNReal.toReal_add hfinB ENNReal.coe_ne_top, ENNReal.coe_toReal] at h
    exact h
  have hb : (occupationLin K ω t).toReal ≤
      (occupationLin K (CadlagPath.shift (S := S) u ω) t).toReal + (u : ℝ) := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfinA, ENNReal.coe_ne_top⟩) hpair.2
    rw [ENNReal.toReal_add hfinA ENNReal.coe_ne_top, ENNReal.coe_toReal] at h
    exact h
  rw [abs_sub_le_iff]
  constructor <;> linarith

private lemma blockOccupation_mem_Icc {K : Set S} (hK : MeasurableSet K) (ω : CadlagPath S) :
    0 ≤ blockOccupation K ω ∧ blockOccupation K ω ≤ 1 := by
  unfold blockOccupation
  rw [occupation_eq_toReal hK]
  have hle := occupationLin_le K ω 1
  constructor
  · exact ENNReal.toReal_nonneg
  · rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (by simpa using hle)

private lemma abs_birkhoffSum_blockOccupation_shift_sub_le {K : Set S} (hK : MeasurableSet K)
    (ω : CadlagPath S) (u : ℝ≥0) (n : ℕ) :
    |birkhoffSum (CadlagPath.shift (S := S) (1 : ℝ≥0)) (blockOccupation K) n
        (CadlagPath.shift (S := S) u ω) -
      birkhoffSum (CadlagPath.shift (S := S) (1 : ℝ≥0)) (blockOccupation K) n ω| ≤ (u : ℝ) := by
  have h1 := birkhoffSum_blockOccupation_eq_toReal hK (CadlagPath.shift (S := S) u ω) n
  have h2 := birkhoffSum_blockOccupation_eq_toReal hK ω n
  rw [h1, h2]
  exact abs_toReal_sub_shift_le K ω u (n : ℝ≥0)

private lemma limsup_blockOccupation_shift_eq {K : Set S} (hK : MeasurableSet K)
    (u : ℝ≥0) (ω : CadlagPath S) :
    limsup (fun n : ℕ => (n : ℝ)⁻¹ *
        birkhoffSum (CadlagPath.shift (S := S) (1 : ℝ≥0)) (blockOccupation K) n
          (CadlagPath.shift (S := S) u ω)) atTop =
      limsup (fun n : ℕ => (n : ℝ)⁻¹ *
        birkhoffSum (CadlagPath.shift (S := S) (1 : ℝ≥0)) (blockOccupation K) n ω) atTop := by
  let F := blockOccupation K
  let θ := CadlagPath.shift (S := S) (1 : ℝ≥0)
  let v : ℕ → ℝ := fun n => (n : ℝ)⁻¹ * birkhoffSum θ F n ω
  let w : ℕ → ℝ := fun n => (n : ℝ)⁻¹ * birkhoffSum θ F n (CadlagPath.shift (S := S) u ω)
  have hFb : ∀ η, 0 ≤ F η ∧ F η ≤ 1 := fun η => blockOccupation_mem_Icc hK η
  have hbirk_bound : ∀ (η : CadlagPath S) (n : ℕ),
      0 ≤ birkhoffSum θ F n η ∧ birkhoffSum θ F n η ≤ (n : ℝ) := by
    intro η n
    constructor
    · unfold birkhoffSum
      exact Finset.sum_nonneg fun k _ => (hFb _).1
    · unfold birkhoffSum
      calc ∑ k ∈ Finset.range n, F (θ^[k] η) ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ => (hFb _).2
        _ = (n : ℝ) := by simp
  have hbds : ∀ (η : CadlagPath S) (n : ℕ),
      0 ≤ (n : ℝ)⁻¹ * birkhoffSum θ F n η ∧ (n : ℝ)⁻¹ * birkhoffSum θ F n η ≤ 1 := by
    intro η n
    have hb := hbirk_bound η n
    by_cases hn : n = 0
    · subst n; simp
    · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      constructor
      · exact mul_nonneg (inv_nonneg.2 hnpos.le) hb.1
      · calc (n : ℝ)⁻¹ * birkhoffSum θ F n η ≤ (n : ℝ)⁻¹ * (n : ℝ) :=
              mul_le_mul_of_nonneg_left hb.2 (inv_nonneg.2 hnpos.le)
          _ = 1 := inv_mul_cancel₀ hnpos.ne'
  have hv0 : ∀ n, 0 ≤ v n := fun n => (hbds ω n).1
  have hv1 : ∀ n, v n ≤ 1 := fun n => (hbds ω n).2
  have hw0 : ∀ n, 0 ≤ w n := fun n => (hbds (CadlagPath.shift u ω) n).1
  have hw1 : ∀ n, w n ≤ 1 := fun n => (hbds (CadlagPath.shift u ω) n).2
  have hδ : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (u : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using h1.mul_const (u : ℝ)
  have hdiff : ∀ n, |w n - v n| ≤ (n : ℝ)⁻¹ * (u : ℝ) := by
    intro n
    have h := abs_birkhoffSum_blockOccupation_shift_sub_le (K := K) hK ω u n
    have hinv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
    calc |w n - v n|
        = |(n : ℝ)⁻¹ * (birkhoffSum θ F n (CadlagPath.shift u ω) - birkhoffSum θ F n ω)| := by
            rw [mul_sub]
      _ = |(n : ℝ)⁻¹| * |birkhoffSum θ F n (CadlagPath.shift u ω) - birkhoffSum θ F n ω| := abs_mul _ _
      _ = (n : ℝ)⁻¹ * |birkhoffSum θ F n (CadlagPath.shift u ω) - birkhoffSum θ F n ω| := by rw [abs_of_nonneg hinv]
      _ ≤ (n : ℝ)⁻¹ * (u : ℝ) := mul_le_mul_of_nonneg_left h hinv
  have hle : ∀ {a b : ℕ → ℝ}, (∀ n, 0 ≤ a n) → (∀ n, a n ≤ 1) → (∀ n, 0 ≤ b n) → (∀ n, b n ≤ 1) →
      (∀ n, |a n - b n| ≤ (n : ℝ)⁻¹ * (u : ℝ)) →
      limsup a atTop ≤ limsup b atTop := by
    intro a b ha0 ha1 hb0 hb1 habdiff
    have hca : IsCoboundedUnder (· ≤ ·) (atTop : Filter ℕ) a :=
      Filter.isCoboundedUnder_le_of_le (atTop : Filter ℕ) fun n => by simpa using ha0 n
    have hba : IsBoundedUnder (· ≤ ·) (atTop : Filter ℕ) a :=
      Filter.isBoundedUnder_of_eventually_le (a := 1) (Eventually.of_forall ha1)
    have hbb : IsBoundedUnder (· ≤ ·) (atTop : Filter ℕ) b :=
      Filter.isBoundedUnder_of_eventually_le (a := 1) (Eventually.of_forall hb1)
    rw [Filter.limsup_le_iff hca hba]
    intro y hy
    have hpos : 0 < y - limsup b atTop := sub_pos.2 hy
    let m := (limsup b atTop + y) / 2
    have hm1 : limsup b atTop < m := by dsimp [m]; linarith
    have hm2 : m < y := by dsimp [m]; linarith
    have hb_ev : ∀ᶠ n : ℕ in (atTop : Filter ℕ), b n < m := Filter.eventually_lt_of_limsup_lt hm1 hbb
    have hδ_ev : ∀ᶠ n : ℕ in (atTop : Filter ℕ), (n : ℝ)⁻¹ * (u : ℝ) < y - m :=
      (tendsto_order.1 hδ).2 (y - m) (sub_pos.2 hm2)
    filter_upwards [hb_ev, hδ_ev] with n hbn hδn
    have h1 : a n - b n ≤ |a n - b n| := le_abs_self _
    have h2 : a n ≤ b n + |a n - b n| := by linarith
    have h3 : b n + |a n - b n| < b n + (y - m) := by linarith [habdiff n]
    linarith
  apply le_antisymm
  · exact hle hw0 hw1 hv0 hv1 hdiff
  · refine hle hv0 hv1 hw0 hw1 ?_
    intro n
    rw [abs_sub_comm]
    exact hdiff n

private lemma measurable_birkhoffSum_blockOccupation {K : Set S} (hK : MeasurableSet K) (n : ℕ) :
    Measurable fun ω : CadlagPath S =>
      (n : ℝ)⁻¹ * birkhoffSum (CadlagPath.shift (S := S) (1 : ℝ≥0)) (blockOccupation K) n ω := by
  have hF : Measurable (blockOccupation K) := blockOccupation_measurable hK
  have hθ : Measurable (CadlagPath.shift (S := S) (1 : ℝ≥0)) := measurable_shift_cadlagPath 1
  have hsum : Measurable fun ω : CadlagPath S =>
      birkhoffSum (CadlagPath.shift (S := S) (1 : ℝ≥0)) (blockOccupation K) n ω := by
    unfold birkhoffSum
    exact Finset.measurable_sum (Finset.range n) fun k _ => hF.comp (hθ.iterate k)
  exact measurable_const.mul hsum

private noncomputable def highOccupancyLimitSet (K : Set S) (q : ℝ) : Set (CadlagPath S) :=
  {ω | q < limsup (fun n : ℕ => (n : ℝ)⁻¹ *
    birkhoffSum (CadlagPath.shift (S := S) (1 : ℝ≥0)) (blockOccupation K) n ω) atTop}

private lemma measurableSet_highOccupancyLimitSet {K : Set S} (hK : MeasurableSet K) (q : ℝ) :
    MeasurableSet (highOccupancyLimitSet K q) := by
  have hmeas : Measurable fun ω : CadlagPath S =>
      limsup (fun n : ℕ => (n : ℝ)⁻¹ *
        birkhoffSum (CadlagPath.shift (S := S) (1 : ℝ≥0)) (blockOccupation K) n ω) atTop :=
    Measurable.limsup fun n => measurable_birkhoffSum_blockOccupation hK n
  exact measurableSet_lt measurable_const hmeas

private lemma highOccupancyLimitSet_shift {K : Set S} (hK : MeasurableSet K) (q : ℝ) (u : ℝ≥0) :
    (CadlagPath.shift (S := S) u) ⁻¹' (highOccupancyLimitSet K q) = highOccupancyLimitSet K q := by
  ext ω
  simp only [Set.mem_preimage, highOccupancyLimitSet, Set.mem_ofPred_eq]
  rw [limsup_blockOccupation_shift_eq hK u ω]

private lemma measurableSet_highOccupancyLimitSet_shiftTail {K : Set S} (hK : MeasurableSet K) (q : ℝ) :
    MeasurableSet[MeasurableSpace.shiftTail
      (CadlagPath.shift (S := S) : ℝ≥0 → CadlagPath S → CadlagPath S)]
      (highOccupancyLimitSet K q) := by
  rw [MeasurableSpace.shiftTail, MeasurableSpace.measurableSet_iInf]
  intro u
  rw [MeasurableSpace.measurableSet_comap]
  exact ⟨highOccupancyLimitSet K q, measurableSet_highOccupancyLimitSet hK q,
    highOccupancyLimitSet_shift hK q u⟩

private lemma measure_bind_eval_zero_eq (hP : IsConservativeFellerFamily κ P) (lam : Measure S)
    {A : Set S} (hA : MeasurableSet A) :
    (lam.bind P) {ω : CadlagPath S | ω.1 0 ∈ A} = lam A := by
  have hmap := congrArg (fun ν : Measure S ↦ ν A) (map_eval_zero_bind_eq hP lam)
  have heval : Measurable fun ω : CadlagPath S ↦ ω.1 0 := measurable_eval_zero_cadlagPath
  rw [Measure.map_apply heval hA] at hmap
  exact hmap

private lemma measure_bind_eval_s_eq (hP : IsConservativeFellerFamily κ P)
    (hκ : ∀ t, (κ t).Invariant lam) (s : ℝ≥0) {A : Set S} (hA : MeasurableSet A) :
    (lam.bind P) {ω : CadlagPath S | ω.1 s ∈ A} = lam A := by
  have hmap := congrArg (fun ν : Measure S ↦ ν A) (map_eval_shift_eq hP hκ (lam := lam) s)
  have heval : Measurable fun ω : CadlagPath S ↦ ω.1 s :=
    (measurable_pi_apply s).comp measurable_subtype_coe
  rw [Measure.map_apply heval hA] at hmap
  exact hmap

private lemma sigmaFinite_bind_of_isLocallyFiniteMeasure (hP : IsConservativeFellerFamily κ P)
    [IsLocallyFiniteMeasure lam] : SigmaFinite (lam.bind P) := by
  let L : CompactExhaustion S := CompactExhaustion.choice S
  let B : ℕ → Set (CadlagPath S) := fun n => {ω | ω.1 0 ∈ L n}
  have hLmeas : ∀ n, MeasurableSet (L n) := fun n => (L.isCompact n).isClosed.measurableSet
  have hBmeas : ∀ n, MeasurableSet (B n) := fun n =>
    ((measurable_pi_apply (0 : ℝ≥0)).comp measurable_subtype_coe) (hLmeas n)
  have hBfin : ∀ n, (lam.bind P) (B n) < ∞ := fun n => by
    rw [measure_bind_eval_zero_eq hP lam (hLmeas n)]
    exact (L.isCompact n).measure_lt_top
  have hBcov : ⋃ n, B n = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, B, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have h : ω.1 0 ∈ ⋃ n, L n := by rw [L.iUnion_eq]; trivial
    exact Set.mem_iUnion.1 h
  exact ⟨⟨B, fun _ => trivial, hBfin, hBcov⟩⟩

private lemma lintegral_indicator_eval_s_bind (hP : IsConservativeFellerFamily κ P)
    (hκ : ∀ t, (κ t).Invariant lam) (s : ℝ≥0) {K : Set S} (hK : MeasurableSet K) :
    ∫⁻ ω, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 s) ∂(lam.bind P) = lam K := by
  have hset : MeasurableSet {ω : CadlagPath S | ω.1 s ∈ K} :=
    ((measurable_pi_apply s).comp measurable_subtype_coe) hK
  have hfun : (fun ω : CadlagPath S ↦ K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 s)) =
      ({ω : CadlagPath S | ω.1 s ∈ K}).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    funext ω
    by_cases hω : ω.1 s ∈ K <;> simp [hω]
  rw [hfun, lintegral_indicator hset, setLIntegral_const, one_mul]
  exact measure_bind_eval_s_eq hP hκ s hK

private lemma lintegral_occupationLin_bind_eq (hP : IsConservativeFellerFamily κ P)
    (hκ : ∀ t, (κ t).Invariant lam) [IsLocallyFiniteMeasure lam] {K : Set S} (hK : MeasurableSet K)
    (t : ℝ≥0) :
    ∫⁻ ω, occupationLin K ω t ∂(lam.bind P) = (t : ℝ≥0∞) * lam K := by
  have hSF : SigmaFinite (lam.bind P) := sigmaFinite_bind_of_isLocallyFiniteMeasure hP
  have hSFt : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  let g : CadlagPath S → ℝ≥0 → ℝ≥0∞ := fun ω s => K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 s)
  let gI : CadlagPath S → ℝ≥0 → ℝ≥0∞ := fun ω s =>
    (Set.Ioc (0 : ℝ≥0) t).indicator (fun s => g ω s) s
  have hgI_meas : Measurable (Function.uncurry gI) := by
    have hX : Measurable fun p : CadlagPath S × ℝ≥0 ↦ p.1.1 p.2 :=
      measurable_eval_and_shift_cadlagPath.1.comp measurable_swap
    have hg : Measurable (Function.uncurry g) := (measurable_const.indicator hK).comp hX
    have hset : MeasurableSet {p : CadlagPath S × ℝ≥0 | p.2 ∈ Set.Ioc (0 : ℝ≥0) t} :=
      measurable_snd measurableSet_Ioc
    have hgI_eq : Function.uncurry gI =
        ({p : CadlagPath S × ℝ≥0 | p.2 ∈ Set.Ioc (0 : ℝ≥0) t}).indicator (Function.uncurry g) := by
      funext p
      by_cases hp : p.2 ∈ Set.Ioc (0 : ℝ≥0) t
      · have hp' : p ∈ {p : CadlagPath S × ℝ≥0 | p.2 ∈ Set.Ioc (0 : ℝ≥0) t} := hp
        simp only [gI, Function.uncurry, Set.indicator_of_mem hp, Set.indicator_of_mem hp']
      · have hp' : p ∉ {p : CadlagPath S × ℝ≥0 | p.2 ∈ Set.Ioc (0 : ℝ≥0) t} := hp
        simp only [gI, Function.uncurry, Set.indicator_of_notMem hp, Set.indicator_of_notMem hp']
    rw [hgI_eq]
    exact hg.indicator hset
  have hocc : ∀ ω : CadlagPath S, occupationLin K ω t = ∫⁻ s, gI ω s ∂lebesgueNNReal := by
    intro ω
    unfold occupationLin
    rw [lintegral_indicator measurableSet_Ioc]
  simp_rw [hocc]
  rw [lintegral_lintegral_swap hgI_meas.aemeasurable]
  have hinner : ∀ s : ℝ≥0, ∫⁻ ω, gI ω s ∂(lam.bind P) =
      (Set.Ioc (0 : ℝ≥0) t).indicator (fun _ : ℝ≥0 => lam K) s := by
    intro s
    by_cases hs : s ∈ Set.Ioc (0 : ℝ≥0) t
    · rw [Set.indicator_of_mem hs]
      have hcongr : (fun ω : CadlagPath S => gI ω s) = (fun ω => g ω s) := by
        funext ω; simp [gI, hs]
      rw [hcongr]
      exact lintegral_indicator_eval_s_bind hP hκ s hK
    · rw [Set.indicator_of_notMem hs]
      have hzero : (fun ω : CadlagPath S => gI ω s) = 0 := by
        funext ω; simp [gI, hs]
      rw [hzero]
      exact lintegral_zero
  simp_rw [hinner]
  rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
  rw [ENNReal.coe_zero, tsub_zero]
  exact mul_comm (lam K) ((t : ℝ≥0∞))

private lemma integral_blockOccupation_bind_eq (hP : IsConservativeFellerFamily κ P)
    (hκ : ∀ t, (κ t).Invariant lam) [IsLocallyFiniteMeasure lam] {K : Set S} (hK : MeasurableSet K) :
    ∫ ω, blockOccupation K ω ∂(lam.bind P) = (lam K).toReal := by
  have hnn : 0 ≤ᵐ[lam.bind P] blockOccupation K :=
    Eventually.of_forall fun ω => (blockOccupation_mem_Icc hK ω).1
  have hsm : AEStronglyMeasurable (blockOccupation K) (lam.bind P) :=
    (blockOccupation_measurable hK).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnn hsm]
  congr 1
  rw [lintegral_congr (ofReal_blockOccupation hK), lintegral_occupationLin_bind_eq hP hκ hK 1]
  simp

private lemma integrable_blockOccupation_bind (hP : IsConservativeFellerFamily κ P)
    (hκ : ∀ t, (κ t).Invariant lam) [IsLocallyFiniteMeasure lam] {K : Set S} (hK : MeasurableSet K)
    (hKfin : lam K < ∞) :
    Integrable (blockOccupation K) (lam.bind P) := by
  refine ⟨(blockOccupation_measurable hK).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => (blockOccupation_mem_Icc hK ω).1)]
  rw [lintegral_congr (ofReal_blockOccupation hK), lintegral_occupationLin_bind_eq hP hκ hK 1]
  simpa using hKfin

private lemma birkhoffAverage_blockOccupation_mem_Icc {K : Set S} (hK : MeasurableSet K)
    (n : ℕ) (ω : CadlagPath S) :
    0 ≤ (n : ℝ)⁻¹ * birkhoffSum (CadlagPath.shift (S := S) (1 : ℝ≥0)) (blockOccupation K) n ω ∧
      (n : ℝ)⁻¹ * birkhoffSum (CadlagPath.shift (S := S) (1 : ℝ≥0)) (blockOccupation K) n ω ≤ 1 := by
  have hFb : ∀ η, 0 ≤ blockOccupation K η ∧ blockOccupation K η ≤ 1 :=
    fun η => blockOccupation_mem_Icc hK η
  have hbirk_bound : ∀ (η : CadlagPath S),
      0 ≤ birkhoffSum (CadlagPath.shift (S := S) (1 : ℝ≥0)) (blockOccupation K) n η ∧
        birkhoffSum (CadlagPath.shift (S := S) (1 : ℝ≥0)) (blockOccupation K) n η ≤ (n : ℝ) := by
    intro η
    constructor
    · unfold birkhoffSum
      exact Finset.sum_nonneg fun k _ => (hFb _).1
    · unfold birkhoffSum
      calc ∑ k ∈ Finset.range n, blockOccupation K ((CadlagPath.shift (S := S) (1 : ℝ≥0))^[k] η)
          ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ => (hFb _).2
        _ = (n : ℝ) := by simp
  have hb := hbirk_bound ω
  by_cases hn : n = 0
  · subst n; simp
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    constructor
    · exact mul_nonneg (inv_nonneg.2 hnpos.le) hb.1
    · calc (n : ℝ)⁻¹ * birkhoffSum (CadlagPath.shift (S := S) (1 : ℝ≥0)) (blockOccupation K) n ω
          ≤ (n : ℝ)⁻¹ * (n : ℝ) := mul_le_mul_of_nonneg_left hb.2 (inv_nonneg.2 hnpos.le)
        _ = 1 := inv_mul_cancel₀ hnpos.ne'

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [BorelSpace S] in
private lemma lam_univ_eq_top_of_isNullRecurrent (h : IsNullRecurrent κ P ρ)
    {lam : Measure S} (hlam_inv : ∀ t, (κ t).Invariant lam)
    (hlam_ac : lam ≪ ρ) (hlam_rac : ρ ≪ lam) :
    lam Set.univ = ∞ := by
  by_contra hne
  have hfin : lam Set.univ < ∞ := lt_top_iff_ne_top.2 hne
  have hI : IsFiniteMeasure lam := ⟨hfin⟩
  exact h.not_isPositiveRecurrent
    ⟨h.isHarrisRecurrent, lam, hI, hlam_ac, hlam_rac, hlam_inv⟩

private lemma measure_highOccupancyLimitSet_eq_zero_of_isNullRecurrent
    (h : IsNullRecurrent κ P ρ) (μ : Measure S) [IsProbabilityMeasure μ]
    {K : Set S} (hK : IsCompact K) {q : ℝ} (hq : 0 < q) :
    (μ.bind P) (highOccupancyLimitSet K q) = 0 := by
  have hHarris := h.isHarrisRecurrent
  have hP := hHarris.isConservativeFellerFamily
  obtain ⟨lam, hlam_locfin, hlam_inv, hlam_ac, hlam_rac, -⟩ :=
    exists_invariant_of_isHarrisRecurrent hHarris
  have hlam_top : lam Set.univ = ∞ :=
    lam_univ_eq_top_of_isNullRecurrent h hlam_inv hlam_ac hlam_rac
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  have hKfin : lam K < ∞ := hK.measure_lt_top
  let E := highOccupancyLimitSet K q
  have hEmeas : MeasurableSet E := measurableSet_highOccupancyLimitSet hKmeas q
  have hEtail : MeasurableSet[MeasurableSpace.shiftTail
      (CadlagPath.shift (S := S) : ℝ≥0 → CadlagPath S → CadlagPath S)] E :=
    measurableSet_highOccupancyLimitSet_shiftTail hKmeas q
  have hμE0or1 : (μ.bind P) E = 0 ∨ (μ.bind P) E = 1 :=
    (isStronglyErgodic_of_isHarrisRecurrent hHarris).2.1 μ E hEtail
  by_contra hne
  have hμE : (μ.bind P) E = 1 := by
    rcases hμE0or1 with h0 | h1
    · exact absurd h0 hne
    · exact h1
  have hνE : ∀ (ν : Measure S) [IsProbabilityMeasure ν], (ν.bind P) E = 1 := by
    intro ν _
    have hEq := measure_bind_eq_of_shiftTail hHarris hEtail μ ν
    rw [hμE] at hEq
    exact hEq.symm
  have hPxE : ∀ x : S, P x E = 1 := by
    intro x
    have hdx : IsProbabilityMeasure (Measure.dirac x) := inferInstance
    have h := hνE (Measure.dirac x)
    rw [Measure.dirac_bind P.measurable] at h
    exact h
  have hEcompl : (lam.bind P) Eᶜ = 0 := by
    rw [Measure.bind_apply hEmeas.compl P.aemeasurable]
    have hzero : ∀ x : S, P x Eᶜ = 0 := by
      intro x
      have hprob : IsProbabilityMeasure (P x) :=
        (isMarkovFamily_of_isConservativeFellerFamily hP).1.isMarkovKernel.isProbabilityMeasure x
      rw [MeasureTheory.measure_compl hEmeas (measure_ne_top (P x) E), hprob.measure_univ, hPxE x]
      simp
    simp_rw [hzero]
    exact lintegral_zero
  have hEae : ∀ᵐ ω ∂(lam.bind P), ω ∈ E := by
    rw [MeasureTheory.ae_iff]
    change (lam.bind P) Eᶜ = 0
    exact hEcompl
  let θ : CadlagPath S → CadlagPath S := CadlagPath.shift (1 : ℝ≥0)
  have hθ : MeasurePreserving θ (lam.bind P) (lam.bind P) :=
    map_shift_bind_measurePreserving hP hlam_inv 1
  let T : Lp ℝ 1 (lam.bind P) →L[ℝ] Lp ℝ 1 (lam.bind P) :=
    (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 1) ℝ θ hθ).toContinuousLinearMap
  have hT : IsPositiveLpContraction T :=
    isPositiveLpContraction_compMeasurePreserving_one hθ
  let L : CompactExhaustion S := CompactExhaustion.choice S
  let A : ℕ → Set (CadlagPath S) := fun j => {ω | ω.1 0 ∈ L j}
  have hLmeas : ∀ j, MeasurableSet (L j) := fun j => (L.isCompact j).isClosed.measurableSet
  have hAmeas : ∀ j, MeasurableSet (A j) := fun j =>
    ((measurable_pi_apply (0 : ℝ≥0)).comp measurable_subtype_coe) (hLmeas j)
  have hAmeasure : ∀ j, (lam.bind P) (A j) = lam (L j) :=
    fun j => measure_bind_eval_zero_eq hP lam (hLmeas j)
  have hLfin : ∀ j, lam (L j) < ∞ := fun j => (L.isCompact j).measure_lt_top
  let ind : ℕ → CadlagPath S → ℝ := fun j => (A j).indicator (fun _ => (1 : ℝ))
  let G : ℕ → CadlagPath S → ℝ := fun j ω => blockOccupation K ω - q * ind j ω
  have hFint : Integrable (blockOccupation K) (lam.bind P) :=
    integrable_blockOccupation_bind hP hlam_inv hKmeas hKfin
  have hindInt : ∀ j, Integrable (ind j) (lam.bind P) := by
    intro j
    rw [show ind j = (A j).indicator (fun _ => (1 : ℝ)) from rfl, integrable_indicator_iff (hAmeas j)]
    have hAfin : (lam.bind P) (A j) ≠ ∞ := by
      rw [hAmeasure j]
      exact ne_of_lt (hLfin j)
    exact integrableOn_const (C := (1 : ℝ)) (hs := hAfin)
  have hGint : ∀ j, Integrable (G j) (lam.bind P) := fun j => hFint.sub ((hindInt j).const_mul q)
  have hGpos_ae : ∀ j, ∀ᵐ ω ∂(lam.bind P), 0 < maximalAverage T ((hGint j).toL1) ω := by
    intro j
    have hsum_ae := ae_birkhoffSum_compMeasurePreserving_eq hθ (hGint j)
    have havg_ae : ∀ᵐ ω ∂(lam.bind P), ∀ n : ℕ,
        (birkhoffAverage ℝ T id n ((hGint j).toL1) : Lp ℝ 1 (lam.bind P)) ω =
          (n : ℝ)⁻¹ * (birkhoffSum T id n ((hGint j).toL1) : Lp ℝ 1 (lam.bind P)) ω := by
      rw [MeasureTheory.ae_all_iff]
      intro n
      filter_upwards [Lp.coeFn_smul (n : ℝ)⁻¹
        (birkhoffSum T id n ((hGint j).toL1) : Lp ℝ 1 (lam.bind P))] with ω hω
      simpa [birkhoffAverage, smul_eq_mul] using hω
    filter_upwards [hEae, hsum_ae, havg_ae] with ω hωE hsum havg
    have hcob : IsCoboundedUnder (· ≤ ·) (atTop : Filter ℕ) (fun n : ℕ =>
        (n : ℝ)⁻¹ * birkhoffSum θ (blockOccupation K) n ω) :=
      Filter.isCoboundedUnder_le_of_le (atTop : Filter ℕ)
        fun n => (birkhoffAverage_blockOccupation_mem_Icc hKmeas n ω).1
    have hfreq : ∃ᶠ n : ℕ in (atTop : Filter ℕ),
        q < (n : ℝ)⁻¹ * birkhoffSum θ (blockOccupation K) n ω :=
      Filter.frequently_lt_of_lt_limsup hcob hωE
    obtain ⟨n, hn⟩ := hfreq.exists
    have hn0 : n ≠ 0 := by
      intro hn_eq
      subst n
      simp at hn
      linarith
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hnRpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
    have hSq : q * (n : ℝ) < birkhoffSum θ (blockOccupation K) n ω := by
      have hmul := mul_lt_mul_of_pos_right hn hnRpos
      have hrhs : ((n : ℝ)⁻¹ * birkhoffSum θ (blockOccupation K) n ω) * (n : ℝ) =
          birkhoffSum θ (blockOccupation K) n ω := by
        rw [mul_assoc, mul_comm (birkhoffSum θ (blockOccupation K) n ω), ← mul_assoc,
          inv_mul_cancel₀ hnRpos.ne', one_mul]
      rwa [hrhs] at hmul
    have hind_le : birkhoffSum θ (ind j) n ω ≤ (n : ℝ) := by
      unfold birkhoffSum
      calc ∑ k ∈ Finset.range n, ind j (θ^[k] ω)
          ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            by_cases hk : θ^[k] ω ∈ A j <;> simp [ind, hk]
        _ = (n : ℝ) := by simp
    have hsumG : birkhoffSum θ (G j) n ω =
        birkhoffSum θ (blockOccupation K) n ω - q * birkhoffSum θ (ind j) n ω := by
      unfold birkhoffSum G
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hbGpos : 0 < birkhoffSum θ (G j) n ω := by
      rw [hsumG]
      have hqle : q * birkhoffSum θ (ind j) n ω ≤ q * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hind_le hq.le
      linarith
    have hSpos : 0 < (birkhoffSum T id n ((hGint j).toL1) : Lp ℝ 1 (lam.bind P)) ω := by
      rw [hsum n]
      exact hbGpos
    have hAvgpos : 0 < (birkhoffAverage ℝ T id n ((hGint j).toL1) : Lp ℝ 1 (lam.bind P)) ω := by
      rw [havg n]
      exact mul_pos (inv_pos.mpr hnRpos) hSpos
    have hcoe : (0 : EReal) <
        ((birkhoffAverage ℝ T id n ((hGint j).toL1) : Lp ℝ 1 (lam.bind P)) ω : ℝ) :=
      EReal.coe_pos.mpr hAvgpos
    have hidx : n - 1 + 1 = n := Nat.sub_add_cancel hnpos
    have hle := le_iSup (fun m : ℕ =>
      (((birkhoffAverage ℝ T id (m + 1) ((hGint j).toL1) : Lp ℝ 1 (lam.bind P)) ω : ℝ) : EReal)) (n - 1)
    rw [hidx] at hle
    exact lt_of_lt_of_le hcoe hle
  have hG_nonneg : ∀ j, 0 ≤ ∫ ω, G j ω ∂(lam.bind P) := by
    intro j
    have hmax := setIntegral_maximalAverage_pos_nonneg hT ((hGint j).toL1)
    have hset_ae : {ω : CadlagPath S | 0 < maximalAverage T ((hGint j).toL1) ω} =ᵐ[lam.bind P] Set.univ :=
      MeasureTheory.ae_eq_univ.2 (MeasureTheory.ae_iff.1 (hGpos_ae j))
    rw [MeasureTheory.setIntegral_congr_set hset_ae, MeasureTheory.setIntegral_univ] at hmax
    rw [MeasureTheory.integral_congr_ae (hGint j).coeFn_toL1] at hmax
    exact hmax
  have hbound_enn : ∀ j : ℕ, lam (L j) ≤ ENNReal.ofReal ((lam K).toReal / q) := by
    intro j
    have hsub : ∫ ω, G j ω ∂(lam.bind P) =
        ∫ ω, blockOccupation K ω ∂(lam.bind P) - ∫ ω, q * ind j ω ∂(lam.bind P) :=
      integral_sub hFint ((hindInt j).const_mul q)
    have hmul : ∫ ω, q * ind j ω ∂(lam.bind P) = q * ∫ ω, ind j ω ∂(lam.bind P) :=
      integral_const_mul q (ind j)
    have hind : ∫ ω, ind j ω ∂(lam.bind P) = (lam (L j)).toReal := by
      unfold ind
      rw [integral_indicator (hAmeas j), setIntegral_const, smul_eq_mul, mul_one]
      change ((lam.bind P) (A j)).toReal = (lam (L j)).toReal
      rw [hAmeasure j]
    have hGint_eq : ∫ ω, G j ω ∂(lam.bind P) = (lam K).toReal - q * (lam (L j)).toReal := by
      rw [hsub, hmul, hind, integral_blockOccupation_bind_eq hP hlam_inv hKmeas]
    have hreal : q * (lam (L j)).toReal ≤ (lam K).toReal := by
      have h := hG_nonneg j
      linarith [hGint_eq]
    have hdiv : (lam (L j)).toReal ≤ (lam K).toReal / q := by
      rw [le_div_iff₀ hq]
      simpa [mul_comm] using hreal
    rw [← ENNReal.ofReal_toReal (ne_of_lt (hLfin j))]
    rw [ENNReal.ofReal_le_ofReal_iff (div_nonneg ENNReal.toReal_nonneg hq.le)]
    exact hdiv
  have hcontra : lam Set.univ ≤ ENNReal.ofReal ((lam K).toReal / q) := by
    have hunion : (⋃ j : ℕ, L j) = Set.univ := L.iUnion_eq
    have htend := MeasureTheory.tendsto_measure_iUnion_atTop (μ := lam) (s := fun j => L j) (fun a b hab => L.subset hab)
    rw [hunion] at htend
    exact le_of_tendsto' htend hbound_enn
  rw [hlam_top] at hcontra
  exact not_le_of_gt ENNReal.ofReal_lt_top hcontra

private lemma tendsto_average_of_highOccupancyLimitSet_null
    (μ : Measure S) {K : Set S} (hK : IsCompact K)
    (hzero : ∀ q : ℚ, 0 < q → (μ.bind P) (highOccupancyLimitSet K (q : ℝ)) = 0) :
    ∀ᵐ ω ∂(μ.bind P), Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ * ∫ s in Set.Iic t,
      K.indicator (fun _ ↦ (1 : ℝ)) (ω.1 s) ∂lebesgueNNReal) atTop (𝓝 0) := by
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  have hae : ∀ᵐ ω ∂(μ.bind P), ∀ q : ℚ, 0 < q → ω ∉ highOccupancyLimitSet K (q : ℝ) := by
    rw [MeasureTheory.ae_all_iff]
    intro q
    by_cases hq : 0 < q
    · exact MeasureTheory.ae_iff.2 (by simpa [hq] using hzero q hq)
    · exact Filter.Eventually.of_forall fun ω hωq => absurd hωq hq
  filter_upwards [hae] with ω hω
  let θ := CadlagPath.shift (S := S) (1 : ℝ≥0)
  let u : ℕ → ℝ := fun n => (n : ℝ)⁻¹ * birkhoffSum θ (blockOccupation K) n ω
  have hlim_le : limsup u atTop ≤ 0 := by
    by_contra h
    have hpos : 0 < limsup u atTop := lt_of_not_ge h
    obtain ⟨q, hq0, hqlt⟩ := exists_pos_rat_lt hpos
    have hlen : limsup u atTop ≤ (q : ℝ) := le_of_not_gt (hω q hq0)
    linarith
  have hbds (n : ℕ) : 0 ≤ u n ∧ u n ≤ 1 :=
    birkhoffAverage_blockOccupation_mem_Icc hKmeas n ω
  have hbdd_ge : IsBoundedUnder (fun x1 x2 : ℝ => x2 ≤ x1) (atTop : Filter ℕ) u :=
    Filter.isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun n => (hbds n).1)
  have hbdd_le : IsBoundedUnder (fun x1 x2 : ℝ => x1 ≤ x2) (atTop : Filter ℕ) u :=
    Filter.isBoundedUnder_of_eventually_le (a := 1) (Eventually.of_forall fun n => (hbds n).2)
  have hcob_ge : IsCoboundedUnder (fun x1 x2 : ℝ => x2 ≤ x1) (atTop : Filter ℕ) u :=
    Filter.isCoboundedUnder_ge_of_eventually_le (atTop : Filter ℕ)
      (Eventually.of_forall fun n => (hbds n).2)
  have hlinf : (0 : ℝ) ≤ liminf u atTop :=
    Filter.le_liminf_of_le hcob_ge (Eventually.of_forall fun n => (hbds n).1)
  have hu_tendsto : Tendsto u atTop (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le hlinf hlim_le hbdd_le hbdd_ge
  let a : ℝ≥0 → ℝ := fun t =>
    (t : ℝ)⁻¹ * ∫ s in Set.Iic t, K.indicator (fun _ ↦ (1 : ℝ)) (ω.1 s) ∂lebesgueNNReal
  let w : ℝ≥0 → ℝ := fun t =>
    (1 + (Nat.floor t : ℝ)⁻¹) * u (Nat.floor t + 1)
  have ha_eq (t : ℝ≥0) : a t = (t : ℝ)⁻¹ * (occupationLin K ω t).toReal := by
    unfold a
    rw [setIntegral_congr_set (Iic_ae_eq_Ioc_zero t)]
    change (t : ℝ)⁻¹ * occupation K ω t = (t : ℝ)⁻¹ * (occupationLin K ω t).toReal
    rw [occupation_eq_toReal hKmeas ω t]
  have hcoef : Tendsto (fun n : ℕ => (1 + (n : ℝ)⁻¹) * u (n + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    have h2 : Tendsto (fun n : ℕ => u (n + 1)) atTop (𝓝 0) :=
      hu_tendsto.comp (tendsto_add_atTop_nat 1)
    simpa using h1.mul h2
  have hw_tendsto : Tendsto w atTop (𝓝 0) :=
    hcoef.comp (tendsto_nat_floor_atTop (α := ℝ≥0))
  have hev : ∀ᶠ t : ℝ≥0 in atTop, 0 ≤ a t ∧ a t ≤ w t := by
    filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
    constructor
    · unfold a
      refine mul_nonneg (inv_nonneg.2 (NNReal.coe_nonneg t)) ?_
      exact MeasureTheory.setIntegral_nonneg measurableSet_Iic fun s _ =>
        Set.indicator_nonneg (fun _ _ => by norm_num) _
    · have hnpos : 0 < Nat.floor t := Nat.floor_pos.2 ht
      have hnposR : (0 : ℝ) < (Nat.floor t : ℝ) := by exact_mod_cast hnpos
      have htpos : (0 : ℝ) < (t : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le (zero_lt_one : (0 : ℝ≥0) < 1) ht)
      have hle_floor : (Nat.floor t : ℝ≥0) ≤ t := Nat.floor_le zero_le
      have hlt_floor : t ≤ ((Nat.floor t + 1 : ℕ) : ℝ≥0) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact (Nat.lt_floor_add_one t).le
      have hmono : occupationLin K ω t ≤
          occupationLin K ω ((Nat.floor t + 1 : ℕ) : ℝ≥0) := by
        unfold occupationLin
        exact lintegral_mono_set (Set.Ioc_subset_Ioc_right hlt_floor)
      have htoReal_mono : (occupationLin K ω t).toReal ≤
          (occupationLin K ω ((Nat.floor t + 1 : ℕ) : ℝ≥0)).toReal :=
        ENNReal.toReal_mono (ne_of_lt (occupationLin_lt_top K ω _)) hmono
      have hinv_le : (t : ℝ)⁻¹ ≤ (Nat.floor t : ℝ)⁻¹ := by
        exact (inv_le_inv₀ htpos hnposR).2 (by exact_mod_cast hle_floor)
      have h1 : (t : ℝ)⁻¹ * (occupationLin K ω t).toReal ≤
          (Nat.floor t : ℝ)⁻¹ * (occupationLin K ω ((Nat.floor t + 1 : ℕ) : ℝ≥0)).toReal := by
        calc (t : ℝ)⁻¹ * (occupationLin K ω t).toReal
            ≤ (Nat.floor t : ℝ)⁻¹ * (occupationLin K ω t).toReal :=
              mul_le_mul_of_nonneg_right hinv_le ENNReal.toReal_nonneg
          _ ≤ (Nat.floor t : ℝ)⁻¹ *
              (occupationLin K ω ((Nat.floor t + 1 : ℕ) : ℝ≥0)).toReal :=
              mul_le_mul_of_nonneg_left htoReal_mono (inv_nonneg.2 hnposR.le)
      have hbirk : (occupationLin K ω ((Nat.floor t + 1 : ℕ) : ℝ≥0)).toReal =
          birkhoffSum θ (blockOccupation K) (Nat.floor t + 1) ω :=
        (birkhoffSum_blockOccupation_eq_toReal hKmeas ω (Nat.floor t + 1)).symm
      calc a t
          = (t : ℝ)⁻¹ * (occupationLin K ω t).toReal := ha_eq t
        _ ≤ (Nat.floor t : ℝ)⁻¹ *
              (occupationLin K ω ((Nat.floor t + 1 : ℕ) : ℝ≥0)).toReal := h1
        _ = (Nat.floor t : ℝ)⁻¹ * birkhoffSum θ (blockOccupation K) (Nat.floor t + 1) ω := by rw [hbirk]
        _ = w t := by
            unfold w u
            have hn0 : (Nat.floor t : ℝ) ≠ 0 := hnposR.ne'
            have hn1 : ((Nat.floor t + 1 : ℕ) : ℝ) ≠ 0 := by
              exact_mod_cast (Nat.succ_ne_zero (Nat.floor t))
            have hcoef_eq : (1 + (Nat.floor t : ℝ)⁻¹) * (((Nat.floor t + 1 : ℕ) : ℝ)⁻¹) =
                (Nat.floor t : ℝ)⁻¹ := by
              have hcast : ((Nat.floor t + 1 : ℕ) : ℝ) = (Nat.floor t : ℝ) + 1 := by
                push_cast
                ring
              rw [hcast]
              field_simp
            rw [← mul_assoc, hcoef_eq]
  have ha_tendsto : Tendsto a atTop (𝓝 0) :=
    squeeze_zero' (hev.mono fun t ht => ht.1) (hev.mono fun t ht => ht.2) hw_tendsto
  simpa [a] using ha_tendsto

/-- [kallenberg2021], Theorem 26.21 (ii): if the process is null-recurrent, then for every initial
distribution `μ`, almost surely for `P_μ`, the proportion `t⁻¹ ∫_0^t 1_K(X_s) ds` of the time spent
in `K` tends to `0` as `t → ∞`, for every compact set `K`. One null set serves all the compact sets.
-/
theorem ae_tendsto_average_indicator_of_isNullRecurrent
    (h : IsNullRecurrent κ P ρ) (μ : Measure S) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂(μ.bind P), ∀ K : Set S, IsCompact K →
      Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ * ∫ s in Set.Iic t,
        K.indicator (fun _ ↦ (1 : ℝ)) (ω.1 s) ∂lebesgueNNReal) atTop (𝓝 0) := by
  let L : CompactExhaustion S := CompactExhaustion.choice S
  have hgood : ∀ n : ℕ, ∀ᵐ ω ∂(μ.bind P), Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ *
      ∫ s in Set.Iic t, (L n).indicator (fun _ ↦ (1 : ℝ)) (ω.1 s) ∂lebesgueNNReal) atTop (𝓝 0) := by
    intro n
    exact tendsto_average_of_highOccupancyLimitSet_null μ (L.isCompact n)
      (fun q hq => measure_highOccupancyLimitSet_eq_zero_of_isNullRecurrent h μ (L.isCompact n) (by exact_mod_cast hq))
  have hall : ∀ᵐ ω ∂(μ.bind P), ∀ n : ℕ, Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ *
      ∫ s in Set.Iic t, (L n).indicator (fun _ ↦ (1 : ℝ)) (ω.1 s) ∂lebesgueNNReal) atTop (𝓝 0) :=
    MeasureTheory.ae_all_iff.2 hgood
  filter_upwards [hall] with ω hω K hK
  obtain ⟨n, hKsub⟩ := L.exists_superset_of_isCompact hK
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  have hLnmeas : MeasurableSet (L n) := (L.isCompact n).isClosed.measurableSet
  have hocc_le (t : ℝ≥0) : occupationLin K ω t ≤ occupationLin (L n) ω t := by
    unfold occupationLin
    refine lintegral_mono fun s => ?_
    by_cases hs : ω.1 s ∈ K
    · have hs' : ω.1 s ∈ L n := hKsub hs
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs']
    · rw [Set.indicator_of_notMem hs]
      exact zero_le
  have hK_eq (t : ℝ≥0) : ∫ s in Set.Iic t,
      K.indicator (fun _ ↦ (1 : ℝ)) (ω.1 s) ∂lebesgueNNReal =
      (occupationLin K ω t).toReal := by
    rw [setIntegral_congr_set (Iic_ae_eq_Ioc_zero t)]
    change occupation K ω t = (occupationLin K ω t).toReal
    exact occupation_eq_toReal hKmeas ω t
  have hLn_eq (t : ℝ≥0) : ∫ s in Set.Iic t,
      (L n).indicator (fun _ ↦ (1 : ℝ)) (ω.1 s) ∂lebesgueNNReal =
      (occupationLin (L n) ω t).toReal := by
    rw [setIntegral_congr_set (Iic_ae_eq_Ioc_zero t)]
    change occupation (L n) ω t = (occupationLin (L n) ω t).toReal
    exact occupation_eq_toReal hLnmeas ω t
  have hnn : ∀ᶠ t : ℝ≥0 in atTop, 0 ≤ (t : ℝ)⁻¹ * ∫ s in Set.Iic t,
      K.indicator (fun _ ↦ (1 : ℝ)) (ω.1 s) ∂lebesgueNNReal := by
    refine Filter.Eventually.of_forall fun t => ?_
    refine mul_nonneg (inv_nonneg.2 t.coe_nonneg) ?_
    exact MeasureTheory.setIntegral_nonneg measurableSet_Iic fun s _ =>
      Set.indicator_nonneg (fun _ _ => by norm_num) _
  have hle : ∀ᶠ t : ℝ≥0 in atTop, (t : ℝ)⁻¹ * ∫ s in Set.Iic t,
      K.indicator (fun _ ↦ (1 : ℝ)) (ω.1 s) ∂lebesgueNNReal ≤
      (t : ℝ)⁻¹ * ∫ s in Set.Iic t,
        (L n).indicator (fun _ ↦ (1 : ℝ)) (ω.1 s) ∂lebesgueNNReal := by
    refine Filter.Eventually.of_forall fun t => ?_
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 t.coe_nonneg)
    rw [hK_eq t, hLn_eq t]
    exact ENNReal.toReal_mono (ne_of_lt (occupationLin_lt_top (L n) ω t)) (hocc_le t)
  exact squeeze_zero' hnn hle (hω n)

end Kallenberg.Internal.ErgodicTheory
