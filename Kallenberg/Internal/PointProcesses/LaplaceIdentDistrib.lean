/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.Internal.PointProcesses.DissectingSemiring
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Kallenberg.Internal.InfinitelyDivisible.PoissonExistence
public import Kallenberg.Internal.InfinitelyDivisible.Uniqueness
public import Kallenberg.Internal.PointProcesses.SimpleLaplaceFunctions

/-! Identification of random measures in law from their Laplace functionals on simple functions over
a generating pi-system. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Kallenberg.Internal.PointProcesses

/-- The measure underlying the boundedly finite version of a random measure. -/
private noncomputable def boundedVersionMeasure {Ω S : Type*}
    [MeasurableSpace S] [Bornology S] (ξ : Ω → Measure S) : Ω → Measure S := by
  classical
  exact fun ω => if h : (ξ ω).IsBoundedlyFinite then ξ ω else 0

/-- The measure underlying the boundedly finite version is finite on bounded sets. -/
private lemma boundedVersionMeasure_isBoundedlyFinite {Ω S : Type*}
    [MeasurableSpace S] [Bornology S] (ξ : Ω → Measure S) (ω : Ω) :
    (boundedVersionMeasure ξ ω).IsBoundedlyFinite := by
  classical
  unfold boundedVersionMeasure
  split_ifs with h
  · exact h
  · infer_instance

/-- A random measure viewed almost surely as a boundedly finite measure. -/
private noncomputable def boundedVersion {Ω S : Type*} [MeasurableSpace S]
    [Bornology S] (ξ : Ω → Measure S) :
    Ω → BoundedlyFiniteMeasure S :=
  fun ω => ⟨boundedVersionMeasure ξ ω, boundedVersionMeasure_isBoundedlyFinite ξ ω⟩

/-- The measure underlying the boundedly finite version is measurable. -/
private lemma measurable_boundedVersionMeasure {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} {P : Measure Ω}
    (hξ : IsRandomMeasure ξ P) : Measurable (boundedVersionMeasure ξ) := by
  classical
  have hp : MeasurableSet {μ : Measure S | μ.IsBoundedlyFinite} :=
    BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite
  unfold boundedVersionMeasure
  exact Measurable.ite (hξ.measurable hp) hξ.measurable measurable_const

/-- The boundedly finite version is measurable. -/
private lemma measurable_boundedVersion {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} {P : Measure Ω} (hξ : IsRandomMeasure ξ P) :
    Measurable (boundedVersion ξ) := by
  have hg : Measurable (boundedVersionMeasure ξ) := measurable_boundedVersionMeasure hξ
  have hsub : Measurable fun ω => (⟨boundedVersionMeasure ξ ω,
      boundedVersionMeasure_isBoundedlyFinite ξ ω⟩ : {μ : Measure S // μ.IsBoundedlyFinite}) :=
    Measurable.subtype_mk hg
  exact hsub

/-- The underlying measure of the boundedly finite version agrees with the random measure
almost surely. -/
private lemma val_boundedVersion_ae {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [Bornology S] {ξ : Ω → Measure S} {P : Measure Ω} (hξ : IsRandomMeasure ξ P) :
    (fun ω => (boundedVersion ξ ω : Measure S)) =ᵐ[P] ξ := by
  classical
  filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
  change boundedVersionMeasure ξ ω = ξ ω
  unfold boundedVersionMeasure
  rw [dite_eq_left hω]

/-- Cylinder sets of evaluations over a family `C` of sets. -/
private def IsEvalCylinder {S : Type*} [MeasurableSpace S] [Bornology S]
    (C : Set (Set S)) (s : Set (BoundedlyFiniteMeasure S)) : Prop :=
  ∃ (n : ℕ) (B : Fin n → Set S) (I : Fin n → Set ℝ≥0∞),
    (∀ i, B i ∈ C) ∧ (∀ i, MeasurableSet (I i)) ∧
      s = {μ : BoundedlyFiniteMeasure S | ∀ i, μ.1 (B i) ∈ I i}

/-- Cylinder sets of evaluations over a π-system form a π-system. -/
private lemma isPiSystem_evalCylinder {S : Type*} [MeasurableSpace S] [Bornology S]
    (C : Set (Set S)) :
    IsPiSystem {s : Set (BoundedlyFiniteMeasure S) | IsEvalCylinder C s} := by
  rintro s ⟨n, B, I, hBC, hIm, rfl⟩ t ⟨m, B', I', hBC', hIm', rfl⟩ -
  refine ⟨n + m, Fin.append B B', Fin.append I I', ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact hBC j
    · rw [Fin.append_right]
      exact hBC' j
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact hIm j
    · rw [Fin.append_right]
      exact hIm' j
  · ext μ
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [Fin.append_left] using h.1 j
      · simpa only [Fin.append_right] using h.2 j
    · intro h
      constructor
      · intro i
        have := h (Fin.castAdd m i)
        simpa only [Fin.append_left] using this
      · intro i
        have := h (Fin.natAdd n i)
        simpa only [Fin.append_right] using this

/-- Cylinder probabilities for a finite tuple agree when the tuple of masses is identically
distributed. -/
private lemma measure_evalCylinder_eq_of_identDistrib {Ω Ω' S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {P : Measure Ω} {P' : Measure Ω'}
    {ξ : Ω → Measure S} {η : Ω' → Measure S} (hξ : IsRandomMeasure ξ P) (hη : IsRandomMeasure η P')
    {n : ℕ} {B : Fin n → Set S} (hBm : ∀ i, MeasurableSet (B i)) {I : Fin n → Set ℝ≥0∞}
    (hIm : ∀ i, MeasurableSet (I i))
    (hident : IdentDistrib (fun ω (i : Fin n) => ξ ω (B i))
      (fun ω' (i : Fin n) => η ω' (B i)) P P') :
    (P.map (boundedVersion ξ)) {μ : BoundedlyFiniteMeasure S | ∀ i, μ.1 (B i) ∈ I i} =
    (P'.map (boundedVersion η)) {μ : BoundedlyFiniteMeasure S | ∀ i, μ.1 (B i) ∈ I i} := by
  classical
  let J : Set (Fin n → ℝ≥0∞) := {x | ∀ i, x i ∈ I i}
  have hJ : MeasurableSet J := by
    have h : MeasurableSet (Set.univ.pi I) := MeasurableSet.univ_pi (fun i : Fin n => hIm i)
    rwa [show Set.univ.pi I = J by ext x; simp [J]] at h
  let E : BoundedlyFiniteMeasure S → (Fin n → ℝ≥0∞) := fun μ i => μ.1 (B i)
  have hE : Measurable E := by
    refine measurable_pi_iff.2 fun i => ?_
    exact (Measure.measurable_coe (hBm i)).comp
      BoundedlyFiniteMeasure.measurableEmbedding_val.measurable
  have hbξ : Measurable (boundedVersion ξ) := measurable_boundedVersion hξ
  have hbη : Measurable (boundedVersion η) := measurable_boundedVersion hη
  have hEξ : Measurable (E ∘ boundedVersion ξ) := hE.comp hbξ
  have hEη : Measurable (E ∘ boundedVersion η) := hE.comp hbη
  have hUξ : Measurable fun ω (i : Fin n) => ξ ω (B i) :=
    measurable_pi_iff.2 fun i => (Measure.measurable_coe (hBm i)).comp hξ.measurable
  have hUη : Measurable fun ω' (i : Fin n) => η ω' (B i) :=
    measurable_pi_iff.2 fun i => (Measure.measurable_coe (hBm i)).comp hη.measurable
  have hEqξ : (E ∘ boundedVersion ξ) =ᵐ[P] (fun ω (i : Fin n) => ξ ω (B i)) := by
    filter_upwards [val_boundedVersion_ae hξ] with ω hω
    funext i
    exact congrArg (fun μ : Measure S => μ (B i)) hω
  have hEqη : (E ∘ boundedVersion η) =ᵐ[P'] (fun ω' (i : Fin n) => η ω' (B i)) := by
    filter_upwards [val_boundedVersion_ae hη] with ω' hω
    funext i
    exact congrArg (fun μ : Measure S => μ (B i)) hω
  have hmapξ : P.map (E ∘ boundedVersion ξ) = P.map (fun ω (i : Fin n) => ξ ω (B i)) :=
    Measure.map_congr hEqξ
  have hmapη : P'.map (E ∘ boundedVersion η) = P'.map (fun ω' (i : Fin n) => η ω' (B i)) :=
    Measure.map_congr hEqη
  have hset : {μ : BoundedlyFiniteMeasure S | ∀ i, μ.1 (B i) ∈ I i} = E ⁻¹' J := by
    ext μ
    rfl
  rw [hset]
  calc
    (P.map (boundedVersion ξ)) (E ⁻¹' J) = P (boundedVersion ξ ⁻¹' (E ⁻¹' J)) :=
      Measure.map_apply hbξ (hE hJ)
    _ = P ((E ∘ boundedVersion ξ) ⁻¹' J) := rfl
    _ = (P.map (E ∘ boundedVersion ξ)) J := (Measure.map_apply hEξ hJ).symm
    _ = (P.map (fun ω (i : Fin n) => ξ ω (B i))) J := by rw [hmapξ]
    _ = P ((fun ω (i : Fin n) => ξ ω (B i)) ⁻¹' J) := Measure.map_apply hUξ hJ
    _ = P' ((fun ω' (i : Fin n) => η ω' (B i)) ⁻¹' J) := hident.measure_mem_eq hJ
    _ = (P'.map (fun ω' (i : Fin n) => η ω' (B i))) J :=
      (Measure.map_apply hUη hJ).symm
    _ = (P'.map (E ∘ boundedVersion η)) J := by rw [hmapη]
    _ = P' ((E ∘ boundedVersion η) ⁻¹' J) := Measure.map_apply hEη hJ
    _ = P' (boundedVersion η ⁻¹' (E ⁻¹' J)) := rfl
    _ = (P'.map (boundedVersion η)) (E ⁻¹' J) := (Measure.map_apply hbη (hE hJ)).symm

/-- The σ-algebra on boundedly finite measures generated by evaluations on `C`. -/
abbrev basicEvalSpace {S : Type*} [MeasurableSpace S] [Bornology S] (C : Set (Set S)) :
    MeasurableSpace (BoundedlyFiniteMeasure S) :=
  MeasurableSpace.generateFrom
    {t : Set (BoundedlyFiniteMeasure S) |
      ∃ B ∈ C, ∃ I : Set ℝ≥0∞, MeasurableSet I ∧ t = {μ | μ.1 B ∈ I}}

/-- Evaluations on sets of `C` are measurable for the σ-algebra generated by them. -/
lemma measurable_eval_of_mem_basicEvalSpace {S : Type*} [MeasurableSpace S] [Bornology S]
    {C : Set (Set S)} {B : Set S} (hB : B ∈ C) :
    @Measurable _ _ (basicEvalSpace C) _ (fun μ : BoundedlyFiniteMeasure S => μ.1 B) := by
  intro I hI
  exact MeasurableSpace.measurableSet_generateFrom ⟨B, hB, I, hI, rfl⟩

/-- The evaluation of an element of the ring generated by a semiring is measurable for the
σ-algebra generated by evaluations on the semiring. -/
private lemma measurable_eval_of_mem_supClosure {S : Type*} [MeasurableSpace S] [Bornology S]
    {C : Set (Set S)} (hCsemi : IsSetSemiring C) (hm : ∀ B ∈ C, MeasurableSet B)
    {U : Set S} (hU : U ∈ supClosure C) :
    @Measurable _ _ (basicEvalSpace C) _ (fun μ : BoundedlyFiniteMeasure S => μ.1 U) := by
  classical
  obtain ⟨P, hP⟩ := hCsemi.mem_supClosure_iff.mp hU
  have hmeas : ∀ Q ∈ P.parts, @Measurable _ _ (basicEvalSpace C) _
      (fun μ : BoundedlyFiniteMeasure S => μ.1 Q) :=
    fun Q hQ => measurable_eval_of_mem_basicEvalSpace (hP hQ)
  have hsum_meas : @Measurable _ _ (basicEvalSpace C) _
      (fun μ : BoundedlyFiniteMeasure S => ∑ Q ∈ P.parts, μ.1 Q) :=
    Finset.measurable_fun_sum P.parts hmeas
  have hfun : (fun μ : BoundedlyFiniteMeasure S => μ.1 U) =
      fun μ => ∑ Q ∈ P.parts, μ.1 Q := by
    funext μ
    have hUnion : (⋃ Q ∈ P.parts, Q) = P.parts.sup id := by
      ext x
      simp
    have hUEq : (⋃ Q ∈ P.parts, Q) = U := hUnion.trans P.sup_parts
    calc
      μ.1 U = μ.1 (⋃ Q ∈ P.parts, Q) := congrArg μ.1 hUEq.symm
      _ = ∑ Q ∈ P.parts, μ.1 Q :=
        measure_biUnion_finset P.disjoint (fun Q hQ => hm Q (hP hQ))
  rw [hfun]
  exact hsum_meas

/-- The evaluation of `I ∩ U`, with `I` in a semiring `C` and `U` in the ring generated by `C`,
is measurable for the σ-algebra generated by evaluations on `C`. -/
private lemma measurable_eval_inter_of_mem_supClosure {S : Type*} [MeasurableSpace S]
    [Bornology S] {C : Set (Set S)} (hCsemi : IsSetSemiring C) (hm : ∀ B ∈ C, MeasurableSet B)
    {I U : Set S} (hI : I ∈ C) (hU : U ∈ supClosure C) :
    @Measurable _ _ (basicEvalSpace C) _ (fun μ : BoundedlyFiniteMeasure S => μ.1 (I ∩ U)) := by
  classical
  obtain ⟨P, hP⟩ := hCsemi.mem_supClosure_iff.mp hU
  have hmeas : ∀ Q ∈ P.parts, @Measurable _ _ (basicEvalSpace C) _
      (fun μ : BoundedlyFiniteMeasure S => μ.1 (I ∩ Q)) :=
    fun Q hQ => measurable_eval_of_mem_basicEvalSpace (hCsemi.inter_mem I hI Q (hP hQ))
  have hsum_meas : @Measurable _ _ (basicEvalSpace C) _
      (fun μ : BoundedlyFiniteMeasure S => ∑ Q ∈ P.parts, μ.1 (I ∩ Q)) :=
    Finset.measurable_fun_sum P.parts hmeas
  have hUnion : (⋃ Q ∈ P.parts, Q) = P.parts.sup id := by
    ext x
    simp
  have hUEq : (⋃ Q ∈ P.parts, Q) = U := hUnion.trans P.sup_parts
  have hEq : I ∩ U = ⋃ Q ∈ P.parts, (I ∩ Q) := by
    calc
      I ∩ U = I ∩ (⋃ Q ∈ P.parts, Q) := congrArg (fun A => I ∩ A) hUEq.symm
      _ = ⋃ Q ∈ P.parts, (I ∩ Q) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨hIx, Q, hQ, hxQ⟩
          exact ⟨Q, hQ, hIx, hxQ⟩
        · rintro ⟨Q, hQ, hIx, hxQ⟩
          exact ⟨hIx, Q, hQ, hxQ⟩
  have hdisj : Set.PairwiseDisjoint (↑P.parts : Set (Set S)) (fun Q => I ∩ Q) := by
    intro Q₁ hQ₁ Q₂ hQ₂ hne
    exact (P.disjoint hQ₁ hQ₂ hne).mono Set.inter_subset_right Set.inter_subset_right
  have hfun : (fun μ : BoundedlyFiniteMeasure S => μ.1 (I ∩ U)) =
      fun μ => ∑ Q ∈ P.parts, μ.1 (I ∩ Q) := by
    funext μ
    calc
      μ.1 (I ∩ U) = μ.1 (⋃ Q ∈ P.parts, (I ∩ Q)) := congrArg μ.1 hEq
      _ = ∑ Q ∈ P.parts, μ.1 (I ∩ Q) :=
        measure_biUnion_finset hdisj
          (fun Q hQ => hm (I ∩ Q) (hCsemi.inter_mem I hI Q (hP hQ)))
  rw [hfun]
  exact hsum_meas

/-- The evaluation of a countable disjoint union of measurable sets is measurable when all the
individual evaluations are measurable. -/
private lemma measurable_eval_iUnion_disjoint {S : Type*} [MeasurableSpace S] [Bornology S]
    {m : MeasurableSpace (BoundedlyFiniteMeasure S)} {A : ℕ → Set S}
    (hAm : ∀ n, MeasurableSet (A n)) (hAd : Pairwise fun i j => Disjoint (A i) (A j))
    (hAmeas : ∀ n, @Measurable _ _ m _ (fun μ : BoundedlyFiniteMeasure S => μ.1 (A n))) :
    @Measurable _ _ m _ (fun μ : BoundedlyFiniteMeasure S => μ.1 (⋃ n, A n)) := by
  classical
  let P : ℕ → Set S := fun n => ⋃ i ∈ Finset.range (n + 1), A i
  have hPmono : Monotone P := by
    intro m n hmn x hx
    simp only [P, Set.mem_iUnion, Finset.mem_range] at hx ⊢
    obtain ⟨i, hi, hxi⟩ := hx
    exact ⟨i, by omega, hxi⟩
  have hPmeas : ∀ n, @Measurable _ _ m _ (fun μ : BoundedlyFiniteMeasure S => μ.1 (P n)) := by
    intro n
    have hsum_meas : @Measurable _ _ m _
        (fun μ : BoundedlyFiniteMeasure S => ∑ i ∈ Finset.range (n + 1), μ.1 (A i)) :=
      Finset.measurable_fun_sum _ (fun i _ => hAmeas i)
    have hfun : (fun μ : BoundedlyFiniteMeasure S => μ.1 (P n)) =
        fun μ => ∑ i ∈ Finset.range (n + 1), μ.1 (A i) := by
      funext μ
      exact measure_biUnion_finset
        (fun i _ j _ hij => hAd hij) (fun i _ => hAm i)
    rw [hfun]
    exact hsum_meas
  have hsupmeas : @Measurable _ _ m _
      (fun μ : BoundedlyFiniteMeasure S => ⨆ n, μ.1 (P n)) :=
    Measurable.iSup hPmeas
  have hfun : (fun μ : BoundedlyFiniteMeasure S => μ.1 (⋃ n, A n)) =
      fun μ => ⨆ n, μ.1 (P n) := by
    funext μ
    have hEq : (⋃ n, A n) = ⋃ n, P n := by
      ext x
      simp only [Set.mem_iUnion, P, Finset.mem_range]
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨n, n, by omega, hn⟩
      · rintro ⟨n, i, hi, hx⟩
        exact ⟨i, hx⟩
    rw [hEq]
    exact hPmono.measure_iUnion (μ := μ.1)
  rw [hfun]
  exact hsupmeas

/-- Preimages under a subtype inclusion generate the subtype σ-algebra when `C` generates the
ambient σ-algebra. -/
private lemma generateFrom_preimage_val {S : Type*} [MeasurableSpace S] {C : Set (Set S)}
    (hgen : MeasurableSpace.generateFrom C = ‹MeasurableSpace S›) (U : Set S) :
    MeasurableSpace.generateFrom
        {t : Set U | ∃ I ∈ C, t = (Subtype.val : U → S) ⁻¹' I} =
      (inferInstance : MeasurableSpace U) := by
  have hsub : (inferInstance : MeasurableSpace U) =
      MeasurableSpace.comap (Subtype.val : U → S) (MeasurableSpace.generateFrom C) := by
    rw [hgen]
    rfl
  rw [hsub, MeasurableSpace.comap_generateFrom]
  congr 1
  ext t
  constructor
  · rintro ⟨I, hI, rfl⟩
    exact ⟨I, hI, rfl⟩
  · rintro ⟨I, hI, rfl⟩
    exact ⟨I, hI, rfl⟩

/-- Preimages of a π-system under a subtype inclusion form a π-system. -/
private lemma isPiSystem_preimage_val {S : Type*} {C : Set (Set S)}
    (hCpi : IsPiSystem C) (U : Set S) :
    IsPiSystem {t : Set U | ∃ I ∈ C, t = (Subtype.val : U → S) ⁻¹' I} := by
  rintro t ⟨I, hI, rfl⟩ t' ⟨I', hI', rfl⟩ hne
  refine ⟨I ∩ I', ?_, ?_⟩
  · refine hCpi I hI I' hI' ?_
    rcases hne with ⟨x, hx1, hx2⟩
    exact ⟨(Subtype.val x), hx1, hx2⟩
  · ext x
    simp

/-- If evaluations on a covering family are measurable and evaluations of intersections with `C`
are measurable, then all bounded measurable evaluations are measurable for the σ-algebra
generated by evaluations on `C`. -/
private lemma eval_measurable_of_generateFrom {S : Type*} [MeasurableSpace S] [Bornology S]
    {C M : Set (Set S)} (hCpi : IsPiSystem C)
    (hCgen : MeasurableSpace.generateFrom C = ‹MeasurableSpace S›)
    (hcover : ∀ B : Set S, MeasurableSet B → Bornology.IsBounded B → ∃ U ∈ M, B ⊆ U)
    (hUM : ∀ U ∈ M, MeasurableSet U ∧ Bornology.IsBounded U)
    (hUmeas : ∀ U ∈ M, @Measurable _ _ (basicEvalSpace C) _
      (fun μ : BoundedlyFiniteMeasure S => μ.1 U))
    (hIM : ∀ I ∈ C, ∀ U ∈ M, @Measurable _ _ (basicEvalSpace C) _
      (fun μ : BoundedlyFiniteMeasure S => μ.1 (I ∩ U)))
    {B : Set S} (hBm : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    @Measurable _ _ (basicEvalSpace C) _
      (fun μ : BoundedlyFiniteMeasure S => μ.1 B) := by
  classical
  obtain ⟨U, hUMem, hBU⟩ := hcover B hBm hBb
  have hUmb := hUM U hUMem
  have hgen := generateFrom_preimage_val hCgen U
  have hpi := isPiSystem_preimage_val hCpi U
  have hpred : ∀ t : Set U, MeasurableSet t →
      @Measurable _ _ (basicEvalSpace C) _
        (fun μ : BoundedlyFiniteMeasure S => μ.1 ((Subtype.val : U → S) '' t)) := by
    intro t ht
    refine MeasurableSpace.induction_on_inter
      (C := fun t _ => @Measurable _ _ (basicEvalSpace C) _
        (fun μ : BoundedlyFiniteMeasure S => μ.1 ((Subtype.val : U → S) '' t)))
      hgen.symm hpi ?_ ?_ ?_ ?_ t ht
    · simp only [Set.image_empty]
      have hzero : (fun μ : BoundedlyFiniteMeasure S => μ.1 (∅ : Set S)) =
          fun _ => (0 : ℝ≥0∞) := by
        funext μ
        simp
      rw [hzero]
      exact measurable_const
    · rintro t ⟨I, hI, rfl⟩
      have himg : (Subtype.val : U → S) '' ((Subtype.val : U → S) ⁻¹' I) = I ∩ U := by
        rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
      rw [himg]
      exact hIM I hI U hUMem
    · intro t htm iht
      have himg : (Subtype.val : U → S) '' tᶜ = U \ (Subtype.val '' t) := by
        rw [Set.image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe]
      rw [himg]
      have hUeval : @Measurable _ _ (basicEvalSpace C) _
          (fun μ : BoundedlyFiniteMeasure S => μ.1 U) := hUmeas U hUMem
      have heq : (fun μ : BoundedlyFiniteMeasure S => μ.1 (U \ (Subtype.val '' t))) =
          fun μ => μ.1 U - μ.1 (Subtype.val '' t) := by
        funext μ
        have hsub : (Subtype.val : U → S) '' t ⊆ U := by
          rintro x ⟨y, -, rfl⟩
          exact y.2
        have hmeasA : MeasurableSet ((Subtype.val : U → S) '' t) :=
          MeasurableSet.subtype_image hUmb.1 htm
        have hfinA : μ.1 ((Subtype.val : U → S) '' t) ≠ ∞ := by
          have hle : μ.1 ((Subtype.val : U → S) '' t) ≤ μ.1 U := measure_mono hsub
          exact ne_of_lt (lt_of_le_of_lt hle
            (@Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded S _ _ μ.1 μ.2 U hUmb.2))
        exact measure_sdiff hsub hmeasA.nullMeasurableSet hfinA
      rw [heq]
      exact hUeval.sub iht
    · intro f hfd hfm ihf
      rw [Set.image_iUnion]
      have hAm : ∀ i, MeasurableSet ((Subtype.val : U → S) '' f i) :=
        fun i => MeasurableSet.subtype_image hUmb.1 (hfm i)
      have hAd : Pairwise fun i j => Disjoint
          ((Subtype.val : U → S) '' f i) ((Subtype.val : U → S) '' f j) := by
        intro i j hij
        exact Set.disjoint_image_of_injective Subtype.val_injective (hfd hij)
      exact measurable_eval_iUnion_disjoint hAm hAd ihf
  have hBimage : (Subtype.val : U → S) '' ((Subtype.val : U → S) ⁻¹' B) = B := by
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
    ext x
    constructor
    · intro hx
      exact hx.1
    · intro hx
      exact ⟨hx, hBU hx⟩
  have h := hpred ((Subtype.val : U → S) ⁻¹' B) (hBm.preimage measurable_subtype_coe)
  simpa only [hBimage] using h

/-- Elements of the ring generated by a semiring are measurable. -/
private lemma measurableSet_of_mem_supClosure {S : Type*} [MeasurableSpace S]
    {C : Set (Set S)} (hCsemi : IsSetSemiring C) (hm : ∀ B ∈ C, MeasurableSet B)
    {U : Set S} (hU : U ∈ supClosure C) : MeasurableSet U := by
  classical
  obtain ⟨P, hP⟩ := hCsemi.mem_supClosure_iff.mp hU
  have hUnion : (⋃ Q ∈ P.parts, Q) = P.parts.sup id := by
    ext x
    simp
  have hUEq : (⋃ Q ∈ P.parts, Q) = U := hUnion.trans P.sup_parts
  rw [← hUEq]
  exact MeasurableSet.biUnion (Finset.countable_toSet P.parts) (fun Q hQ => hm Q (hP hQ))

/-- Elements of the ring generated by a semiring of bounded sets are bounded. -/
private lemma isBounded_of_mem_supClosure {S : Type*} [Bornology S]
    {C : Set (Set S)} (hCsemi : IsSetSemiring C) (hb : ∀ B ∈ C, Bornology.IsBounded B)
    {U : Set S} (hU : U ∈ supClosure C) : Bornology.IsBounded U := by
  classical
  obtain ⟨P, hP⟩ := hCsemi.mem_supClosure_iff.mp hU
  have hUnion : (⋃ Q ∈ P.parts, Q) = P.parts.sup id := by
    ext x
    simp
  have hUEq : (⋃ Q ∈ P.parts, Q) = U := hUnion.trans P.sup_parts
  rw [← hUEq]
  exact (Bornology.isBounded_biUnion_finset P.parts).mpr (fun Q hQ => hb Q (hP hQ))

/-- The σ-algebra generated by evaluations on `C` is the ambient σ-algebra on boundedly finite
measures, when `C` generates the ambient σ-algebra on `S`. -/
private lemma basicEvalSpace_eq_ambient {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {C M : Set (Set S)} (hCpi : IsPiSystem C)
    (hCgen : MeasurableSpace.generateFrom C = ‹MeasurableSpace S›)
    (hm : ∀ B ∈ C, MeasurableSet B)
    (hcover : ∀ B : Set S, MeasurableSet B → Bornology.IsBounded B → ∃ U ∈ M, B ⊆ U)
    (hUM : ∀ U ∈ M, MeasurableSet U ∧ Bornology.IsBounded U)
    (hUmeas : ∀ U ∈ M, @Measurable _ _ (basicEvalSpace C) _
      (fun μ : BoundedlyFiniteMeasure S => μ.1 U))
    (hIM : ∀ I ∈ C, ∀ U ∈ M, @Measurable _ _ (basicEvalSpace C) _
      (fun μ : BoundedlyFiniteMeasure S => μ.1 (I ∩ U))) :
    basicEvalSpace C = (inferInstance : MeasurableSpace (BoundedlyFiniteMeasure S)) := by
  apply le_antisymm
  · refine MeasurableSpace.generateFrom_le ?_
    rintro t ⟨B, hB, I, hI, rfl⟩
    have heval : Measurable fun μ : BoundedlyFiniteMeasure S => μ.1 B :=
      (Measure.measurable_coe (hm B hB)).comp
        BoundedlyFiniteMeasure.measurableEmbedding_val.measurable
    exact heval hI
  · have hid : @Measurable (BoundedlyFiniteMeasure S) (BoundedlyFiniteMeasure S)
        (basicEvalSpace C) (inferInstance : MeasurableSpace (BoundedlyFiniteMeasure S)) id := by
      refine (@BoundedlyFiniteMeasure.measurable_iff S _ _ _ (BoundedlyFiniteMeasure S)
        (basicEvalSpace C) id).mpr ?_
      intro B hBm hBb
      exact eval_measurable_of_generateFrom hCpi hCgen hcover hUM hUmeas hIM hBm hBb
    intro E hE
    exact hid hE

/-- Cylinder sets of evaluations on `C` generate the σ-algebra generated by evaluations on `C`. -/
private lemma generateFrom_evalCylinder_eq_basicEvalSpace {S : Type*} [MeasurableSpace S]
    [Bornology S] (C : Set (Set S)) :
    MeasurableSpace.generateFrom {s : Set (BoundedlyFiniteMeasure S) | IsEvalCylinder C s} =
      basicEvalSpace C := by
  apply le_antisymm
  · refine MeasurableSpace.generateFrom_le ?_
    rintro s ⟨n, B, I, hBC, hIm, rfl⟩
    have hset : {μ : BoundedlyFiniteMeasure S | ∀ i, μ.1 (B i) ∈ I i} =
        ⋂ i : Fin n, {μ : BoundedlyFiniteMeasure S | μ.1 (B i) ∈ I i} := by
      ext μ
      simp [Set.mem_iInter]
    rw [hset]
    exact MeasurableSet.iInter fun i =>
      (measurable_eval_of_mem_basicEvalSpace (hBC i)) (hIm i)
  · refine MeasurableSpace.generateFrom_le ?_
    rintro t ⟨B, hB, I, hI, rfl⟩
    have hcyl : IsEvalCylinder C {μ : BoundedlyFiniteMeasure S | μ.1 B ∈ I} := by
      refine ⟨1, fun _ => B, fun _ => I, fun _ => hB, fun _ => hI, ?_⟩
      ext μ
      simp
    exact MeasurableSpace.measurableSet_generateFrom hcyl

/-- Equality of the laws of the boundedly finite versions from Laplace identities on simple
functions over `C`. -/
private lemma map_boundedVersion_eq_of_laplace_simple {Ω Ω' S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ξ : Ω → Measure S} {η : Ω' → Measure S} (hξ : IsRandomMeasure ξ P) (hη : IsRandomMeasure η P')
    {C M : Set (Set S)} (hCpi : IsPiSystem C)
    (hCgen : MeasurableSpace.generateFrom C = ‹MeasurableSpace S›)
    (hm : ∀ B ∈ C, MeasurableSet B) (hb : ∀ B ∈ C, Bornology.IsBounded B)
    (hcover : ∀ B : Set S, MeasurableSet B → Bornology.IsBounded B → ∃ U ∈ M, B ⊆ U)
    (hUM : ∀ U ∈ M, MeasurableSet U ∧ Bornology.IsBounded U)
    (hUmeas : ∀ U ∈ M, @Measurable _ _ (basicEvalSpace C) _
      (fun μ : BoundedlyFiniteMeasure S => μ.1 U))
    (hIM : ∀ I ∈ C, ∀ U ∈ M, @Measurable _ _ (basicEvalSpace C) _
      (fun μ : BoundedlyFiniteMeasure S => μ.1 (I ∩ U)))
    (hLap : ∀ f : S → ℝ≥0, IsSimpleOver C f →
      ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω) ∂P =
      ∫ ω', ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂η ω') ∂P') :
    P.map (boundedVersion ξ) = P'.map (boundedVersion η) := by
  classical
  let μ : Measure (BoundedlyFiniteMeasure S) := P.map (boundedVersion ξ)
  let ν : Measure (BoundedlyFiniteMeasure S) := P'.map (boundedVersion η)
  have hprobμ : μ Set.univ = 1 := by
    dsimp only [μ]
    rw [Measure.map_apply (measurable_boundedVersion hξ) MeasurableSet.univ]
    simp
  have hprobν : ν Set.univ = 1 := by
    dsimp only [ν]
    rw [Measure.map_apply (measurable_boundedVersion hη) MeasurableSet.univ]
    simp
  have : IsFiniteMeasure μ := ⟨by rw [hprobμ]; simp⟩
  have hAmbient : (inferInstance : MeasurableSpace (BoundedlyFiniteMeasure S)) =
      MeasurableSpace.generateFrom {s : Set (BoundedlyFiniteMeasure S) | IsEvalCylinder C s} := by
    have h1 : MeasurableSpace.generateFrom {s : Set (BoundedlyFiniteMeasure S) | IsEvalCylinder C s} =
        basicEvalSpace C := generateFrom_evalCylinder_eq_basicEvalSpace C
    have h2 : basicEvalSpace C =
        (inferInstance : MeasurableSpace (BoundedlyFiniteMeasure S)) :=
      basicEvalSpace_eq_ambient hCpi hCgen hm hcover hUM hUmeas hIM
    exact h2.symm.trans h1.symm
  have hPi : IsPiSystem {s : Set (BoundedlyFiniteMeasure S) | IsEvalCylinder C s} :=
    isPiSystem_evalCylinder C
  have hcyl : ∀ s ∈ {s : Set (BoundedlyFiniteMeasure S) | IsEvalCylinder C s}, μ s = ν s := by
    rintro s ⟨n, B, I, hBC, hIm, rfl⟩
    have hident := identDistrib_eval_tuple_of_laplace_simple hξ hη hm hb hLap hBC
    exact measure_evalCylinder_eq_of_identDistrib hξ hη (fun i => hm (B i) (hBC i)) hIm hident
  have huniv : μ Set.univ = ν Set.univ := by rw [hprobμ, hprobν]
  exact MeasureTheory.ext_of_generate_finite _ hAmbient hPi hcyl huniv

/-- Equality of the laws of the boundedly finite versions gives equality in law of the random
measures. -/
private lemma identDistrib_of_map_boundedVersion_eq {Ω Ω' S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {P : Measure Ω} {P' : Measure Ω'}
    {ξ : Ω → Measure S} {η : Ω' → Measure S} (hξ : IsRandomMeasure ξ P) (hη : IsRandomMeasure η P')
    (h : P.map (boundedVersion ξ) = P'.map (boundedVersion η)) :
    IdentDistrib ξ η P P' := by
  have hval : Measurable (fun μ : BoundedlyFiniteMeasure S => (μ : Measure S)) :=
    BoundedlyFiniteMeasure.measurableEmbedding_val.measurable
  have hmapξ : (P.map (boundedVersion ξ)).map
      (fun μ : BoundedlyFiniteMeasure S => (μ : Measure S)) = P.map ξ := by
    rw [Measure.map_map hval (measurable_boundedVersion hξ)]
    exact Measure.map_congr (val_boundedVersion_ae hξ)
  have hmapη : (P'.map (boundedVersion η)).map
      (fun μ : BoundedlyFiniteMeasure S => (μ : Measure S)) = P'.map η := by
    rw [Measure.map_map hval (measurable_boundedVersion hη)]
    exact Measure.map_congr (val_boundedVersion_ae hη)
  have hmap_eq : P.map ξ = P'.map η := by
    calc
      P.map ξ = (P.map (boundedVersion ξ)).map
          (fun μ : BoundedlyFiniteMeasure S => (μ : Measure S)) := hmapξ.symm
      _ = (P'.map (boundedVersion η)).map
          (fun μ : BoundedlyFiniteMeasure S => (μ : Measure S)) := by rw [h]
      _ = P'.map η := hmapη
  exact ⟨hξ.measurable.aemeasurable, hη.measurable.aemeasurable, hmap_eq⟩

/-- Equality of Laplace integrals on simple functions over `C` gives equality in law of the
random measures. -/
lemma identDistrib_of_laplace_simple {Ω Ω' S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ξ : Ω → Measure S} {η : Ω' → Measure S} (hξ : IsRandomMeasure ξ P) (hη : IsRandomMeasure η P')
    {C M : Set (Set S)} (hCpi : IsPiSystem C)
    (hCgen : MeasurableSpace.generateFrom C = ‹MeasurableSpace S›)
    (hm : ∀ B ∈ C, MeasurableSet B) (hb : ∀ B ∈ C, Bornology.IsBounded B)
    (hcover : ∀ B : Set S, MeasurableSet B → Bornology.IsBounded B → ∃ U ∈ M, B ⊆ U)
    (hUM : ∀ U ∈ M, MeasurableSet U ∧ Bornology.IsBounded U)
    (hUmeas : ∀ U ∈ M, @Measurable _ _ (basicEvalSpace C) _
      (fun μ : BoundedlyFiniteMeasure S => μ.1 U))
    (hIM : ∀ I ∈ C, ∀ U ∈ M, @Measurable _ _ (basicEvalSpace C) _
      (fun μ : BoundedlyFiniteMeasure S => μ.1 (I ∩ U)))
    (hLap : ∀ f : S → ℝ≥0, IsSimpleOver C f →
      ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω) ∂P =
      ∫ ω', ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂η ω') ∂P') :
    IdentDistrib ξ η P P' :=
  identDistrib_of_map_boundedVersion_eq hξ hη
    (map_boundedVersion_eq_of_laplace_simple hξ hη hCpi hCgen hm hb hcover hUM hUmeas hIM hLap)

/-! ### The statements -/

/-- [kallenberg2021], Lemma 15.1, closing sentence, for (ii): it is enough to take `f ≤ 1`, and
moreover `f` simple over a dissecting semiring. No topology is needed. -/
theorem identDistrib_of_integral_expNeg_eq_simple_le_one {Ω Ω' S : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure S} {η : Ω' → Measure S} (hξ : IsRandomMeasure ξ P) (hη : IsRandomMeasure η P')
    {C : Set (Set S)} (hC : IsDissectingSemiring C)
    (h : ∀ f : S → ℝ≥0, IsSimpleOver C f → (∀ s, f s ≤ 1) →
      ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω) ∂P =
      ∫ ω', ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂η ω') ∂P') :
    IdentDistrib ξ η P P' := by
  classical
  let M : Set (Set S) := supClosure C
  have hm : ∀ B ∈ C, MeasurableSet B := fun B hB => (hC.measurableAndBounded B hB).1
  have hb : ∀ B ∈ C, Bornology.IsBounded B := fun B hB => (hC.measurableAndBounded B hB).2
  have hcover : ∀ B : Set S, MeasurableSet B → Bornology.IsBounded B → ∃ U ∈ M, B ⊆ U := by
    intro B hBm hBb
    obtain ⟨F, hFC, hBcover⟩ := hC.finiteCover B hBm hBb
    have hring := hC.isSetSemiring.isSetRing_supClosure
    have hUmem : F.sup id ∈ supClosure C :=
      hring.finsetSup_mem (s := id) (t := F) (fun Q hQ => subset_supClosure (hFC hQ))
    have hUeq : (⋃₀ (↑F : Set (Set S))) = F.sup id := by
      ext x
      simp
    refine ⟨F.sup id, hUmem, hBcover.trans (le_of_eq hUeq)⟩
  have hUM : ∀ U ∈ M, MeasurableSet U ∧ Bornology.IsBounded U := by
    intro U hU
    exact ⟨measurableSet_of_mem_supClosure hC.isSetSemiring hm hU,
      isBounded_of_mem_supClosure hC.isSetSemiring hb hU⟩
  have hUmeas : ∀ U ∈ M, @Measurable _ _ (basicEvalSpace C) _
      (fun μ : BoundedlyFiniteMeasure S => μ.1 U) :=
    fun U hU => measurable_eval_of_mem_supClosure hC.isSetSemiring hm hU
  have hIM : ∀ I ∈ C, ∀ U ∈ M, @Measurable _ _ (basicEvalSpace C) _
      (fun μ : BoundedlyFiniteMeasure S => μ.1 (I ∩ U)) :=
    fun I hI U hU => measurable_eval_inter_of_mem_supClosure hC.isSetSemiring hm hI hU
  have hLap : ∀ f : S → ℝ≥0, IsSimpleOver C f →
      ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω) ∂P =
      ∫ ω', ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂η ω') ∂P' :=
    fun f hf => laplace_eq_of_isSimpleOver hξ hη (fun B hB => (hC.measurableAndBounded B hB).1) h hf
  exact identDistrib_of_laplace_simple hξ hη hC.isSetSemiring.isPiSystem hC.generate hm hb
    hcover hUM hUmeas hIM hLap

/-- [kallenberg2021], Lemma 15.1, closing sentence, for (i): it is enough to take `f ≤ 1`. No
topology is needed. -/
theorem identDistrib_of_identDistrib_lintegral_simple_le_one {Ω Ω' S : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure S} {η : Ω' → Measure S} (hξ : IsRandomMeasure ξ P) (hη : IsRandomMeasure η P')
    {C : Set (Set S)} (hC : IsDissectingSemiring C)
    (h : ∀ f : S → ℝ≥0, IsSimpleOver C f → (∀ s, f s ≤ 1) →
      IdentDistrib (fun ω ↦ ∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω) (fun ω ↦ ∫⁻ s, (f s : ℝ≥0∞) ∂η ω) P P') :
    IdentDistrib ξ η P P' := by
  refine identDistrib_of_integral_expNeg_eq_simple_le_one hξ hη hC ?_
  intro f hf hfle
  have hident := h f hf hfle
  have hcomp : IdentDistrib (fun ω => ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω))
      (fun ω => ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂η ω)) P P' :=
    hident.comp measurable_expNeg
  exact hcomp.integral_eq

/-- [kallenberg2021], Lemma 15.1 (i): two random measures have the same law if `ξ f` and `η f`
have the same law for all simple functions `f ≥ 0` over a dissecting semiring. The semiring need
not be countable. -/
theorem identDistrib_of_identDistrib_lintegral_simple {Ω Ω' S : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure S} {η : Ω' → Measure S} (hξ : IsRandomMeasure ξ P) (hη : IsRandomMeasure η P')
    {C : Set (Set S)} (hC : IsDissectingSemiring C)
    (h : ∀ f : S → ℝ≥0, IsSimpleOver C f →
      IdentDistrib (fun ω ↦ ∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω) (fun ω ↦ ∫⁻ s, (f s : ℝ≥0∞) ∂η ω) P P') :
    IdentDistrib ξ η P P' :=
  identDistrib_of_identDistrib_lintegral_simple_le_one hξ hη hC (fun f hf _ => h f hf)

end Kallenberg.Internal.PointProcesses
