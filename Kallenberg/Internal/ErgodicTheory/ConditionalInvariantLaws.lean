/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.EmpiricalLimitErgodicity
public import Kallenberg.Internal.ErgodicTheory.ConvexAveragingSequences
public import Kallenberg.Internal.ErgodicTheory.WienerNonnegativeConvergence
public import Kallenberg.Internal.ErgodicTheory.BirkhoffPointwiseConvergence
public import Kallenberg.Internal.LevyProcesses.RationalTimes
public import Kallenberg.Internal.Exchangeability.DeFinettiRepresentation

/-! # Auxiliary results: The conditional law given the invariant σ-field is invariant and ergodic

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ErgodicDecomposition`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

universe u v w

namespace Kallenberg.Internal.ErgodicTheory

/-- Two elements of `[0, ∞]` that are less than the same rational numbers are equal. -/
private theorem eq_of_forall_nnrat_lt_iff {a b : ℝ≥0∞}
    (h : ∀ q : ℚ≥0, a < (q : ℝ≥0∞) ↔ b < (q : ℝ≥0∞)) : a = b := by
  refine le_antisymm ?_ ?_
  · by_contra hle
    have hba : b < a := not_le.mp hle
    obtain ⟨r, hbr, hra⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hba
    obtain ⟨s, hrs_e, hsa⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hra
    have hrs : r < s := ENNReal.coe_lt_coe.mp hrs_e
    obtain ⟨q, hrq, hqs⟩ := Kallenberg.Internal.LevyProcesses.exists_nnrat_btwn hrs
    have hq_a : ¬ a < (q : ℝ≥0∞) := by
      have hq_s : (q : ℝ≥0∞) < (s : ℝ≥0∞) := by exact_mod_cast hqs
      exact not_lt.mpr (le_of_lt (lt_trans hq_s hsa))
    have hq_b : b < (q : ℝ≥0∞) := by
      have hrq' : (r : ℝ≥0∞) < (q : ℝ≥0∞) := by exact_mod_cast hrq
      exact lt_trans hbr hrq'
    exact hq_a ((h q).2 hq_b)
  · by_contra hle
    have hab : a < b := not_le.mp hle
    obtain ⟨r, har, hrb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hab
    obtain ⟨s, hrs_e, hsb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hrb
    have hrs : r < s := ENNReal.coe_lt_coe.mp hrs_e
    obtain ⟨q, hrq, hqs⟩ := Kallenberg.Internal.LevyProcesses.exists_nnrat_btwn hrs
    have hq_a : a < (q : ℝ≥0∞) := by
      have hrq' : (r : ℝ≥0∞) < (q : ℝ≥0∞) := by exact_mod_cast hrq
      exact lt_trans har hrq'
    have hq_b : ¬ b < (q : ℝ≥0∞) := by
      have hq_s : (q : ℝ≥0∞) < (s : ℝ≥0∞) := by exact_mod_cast hqs
      exact not_lt.mpr (le_of_lt (lt_trans hq_s hsb))
    exact hq_b ((h q).1 hq_a)

/-- A conditional-law version of the identity: on a set in the conditioning σ-field, the conditional
law gives mass `1` to the set itself and `0` to its complement. -/
private theorem measure_eq_indicator_ae
    {A S : Type*} [MeasurableSpace S] {T : A → S → S} {P : Measure S} [IsProbabilityMeasure P]
    {κ : S → Measure S}
    (hκ_prob : ∀ x, IsProbabilityMeasure (κ x))
    (hκ_law : HasConditionalLaw (MeasurableSpace.jointInvariants T) id κ P)
    {I : Set S} (hI : MeasurableSet[MeasurableSpace.jointInvariants T] I) :
    (fun x ↦ κ x I) =ᵐ[P] fun x ↦ (I.indicator (1 : S → ℝ≥0∞)) x := by
  have hJ : MeasurableSpace.jointInvariants T ≤ ‹MeasurableSpace S› := jointInvariants_le T
  have hI_meas : MeasurableSet I := hJ I hI
  have hcond : P[I.indicator (fun _ : S ↦ (1 : ℝ)) | MeasurableSpace.jointInvariants T] = I.indicator (fun _ : S ↦ (1 : ℝ)) := by
    refine condExp_of_stronglyMeasurable hJ ?_ ?_
    · exact (measurable_const.indicator hI).stronglyMeasurable
    · exact (integrable_const (1 : ℝ)).indicator hI_meas
  have hlaw : P[I.indicator (fun _ : S ↦ (1 : ℝ)) | MeasurableSpace.jointInvariants T] =ᵐ[P] fun x ↦ (κ x).real I := by
    simpa using hκ_law.condExp_eq I hI_meas
  have heq_real : (fun x ↦ (κ x).real I) =ᵐ[P] fun x ↦ (I.indicator (fun _ : S ↦ (1 : ℝ))) x :=
    hlaw.symm.trans (Eventually.of_forall (congrFun hcond))
  filter_upwards [heq_real] with x hx
  have h1 : ENNReal.ofReal ((κ x).real I) = κ x I := by
    rw [Measure.real]
    exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one)
  have h2 : ENNReal.ofReal ((I.indicator (fun _ : S ↦ (1 : ℝ))) x) =
      (I.indicator (1 : S → ℝ≥0∞)) x := by
    by_cases h : x ∈ I <;> simp [Set.indicator, h]
  calc κ x I = ENNReal.ofReal ((κ x).real I) := h1.symm
    _ = ENNReal.ofReal ((I.indicator (fun _ : S ↦ (1 : ℝ))) x) := congrArg ENNReal.ofReal hx
    _ = (I.indicator (1 : S → ℝ≥0∞)) x := h2

/-- Let `κ` be the conditional law of the identity given the jointly invariant σ-field. The
`[0, ∞]`-valued conditional expectation of the indicator of a measurable set `B` is `x ↦ κ x B`,
almost everywhere. -/
theorem condLExp_indicator_eq_measure_ae
    {A S : Type*} [MeasurableSpace S] {T : A → S → S} {Q : Measure S} [IsProbabilityMeasure Q]
    {κ : S → Measure S}
    (hκ_prob : ∀ x, IsProbabilityMeasure (κ x))
    (hκ_law : HasConditionalLaw (MeasurableSpace.jointInvariants T) id κ Q)
    {B : Set S} (hB : MeasurableSet B) :
    Q⁻[B.indicator (1 : S → ℝ≥0∞) | MeasurableSpace.jointInvariants T] =ᵐ[Q] fun x ↦ κ x B := by
  have hf_int : Integrable (B.indicator (fun _ : S ↦ (1 : ℝ))) Q :=
    (integrable_const (1 : ℝ)).indicator hB
  have hf_nonneg : 0 ≤ᵐ[Q] (B.indicator (fun _ : S ↦ (1 : ℝ))) :=
    Eventually.of_forall fun x ↦ by by_cases h : x ∈ B <;> simp [Set.indicator, h]
  have hofreal := condLExp_ofReal (MeasurableSpace.jointInvariants T) hf_int hf_nonneg
  have hfun : (fun x ↦ ENNReal.ofReal ((B.indicator (fun _ : S ↦ (1 : ℝ))) x)) =
      B.indicator (1 : S → ℝ≥0∞) := by
    funext x
    by_cases h : x ∈ B <;> simp [Set.indicator, h]
  have hlaw : Q[B.indicator (fun _ : S ↦ (1 : ℝ)) | MeasurableSpace.jointInvariants T] =ᵐ[Q] fun x ↦ (κ x).real B := by
    simpa using hκ_law.condExp_eq B hB
  have hreal : (fun x ↦ ENNReal.ofReal (Q[B.indicator (fun _ : S ↦ (1 : ℝ)) | MeasurableSpace.jointInvariants T] x)) =ᵐ[Q]
      fun x ↦ κ x B := by
    filter_upwards [hlaw] with x hx
    rw [hx, Measure.real]
    exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one)
  rw [hfun] at hofreal
  exact hofreal.trans hreal

/-- The conditional law is a disintegration of the measure it conditions. -/
private theorem bind_eq_of_hasConditionalLaw
    {A S : Type*} [MeasurableSpace S] {T : A → S → S} {Q : Measure S} [IsProbabilityMeasure Q]
    {κ : S → Measure S}
    (hκ_meas : Measurable[MeasurableSpace.jointInvariants T] κ)
    (hκ_prob : ∀ x, IsProbabilityMeasure (κ x))
    (hκ_law : HasConditionalLaw (MeasurableSpace.jointInvariants T) id κ Q) :
    Q.bind κ = Q := by
  have hJ : MeasurableSpace.jointInvariants T ≤ ‹MeasurableSpace S› := jointInvariants_le T
  have hκ_amb : Measurable κ := hκ_meas.mono hJ le_rfl
  ext B hB
  rw [Measure.bind_apply hB hκ_amb.aemeasurable]
  calc ∫⁻ x, κ x B ∂Q
      = ∫⁻ x, Q⁻[B.indicator (1 : S → ℝ≥0∞) | MeasurableSpace.jointInvariants T] x ∂Q :=
        lintegral_congr_ae (condLExp_indicator_eq_measure_ae hκ_prob hκ_law hB).symm
    _ = ∫⁻ x, B.indicator (1 : S → ℝ≥0∞) x ∂Q := lintegral_condLExp hJ Q _
    _ = Q B := lintegral_indicator_one hB

/-- A random measure which is a conditional law is almost surely a probability measure. -/
private theorem ae_isProbabilityMeasure_of_hasConditionalLaw
    {Ω S : Type*} [MeasurableSpace S] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓖 : MeasurableSpace Ω} {Y : Ω → S} {η : Ω → Measure S}
    (h𝓖 : 𝓖 ≤ m) (hη : HasConditionalLaw 𝓖 Y η P) :
    ∀ᵐ ω ∂P, IsProbabilityMeasure (η ω) := by
  have hcond : P[Set.univ.indicator (fun _ : Ω ↦ (1 : ℝ)) | 𝓖] = fun _ ↦ (1 : ℝ) := by
    have h1 : (Set.univ.indicator (fun _ : Ω ↦ (1 : ℝ))) = fun _ : Ω ↦ (1 : ℝ) := by
      funext ω; simp
    rw [h1]
    exact condExp_const h𝓖 (1 : ℝ)
  have hlaw := hη.condExp_eq Set.univ MeasurableSet.univ
  have hpre : Y ⁻¹' Set.univ = Set.univ := Set.preimage_univ
  have heq : ∀ᵐ ω ∂P, (η ω).real Set.univ = 1 := by
    filter_upwards [hlaw] with ω hω
    have hω' : (η ω).real Set.univ = (P⟦Y ⁻¹' Set.univ | 𝓖⟧) ω := hω.symm
    rw [hω', hpre]
    change (P[Set.univ.indicator (fun _ : Ω ↦ (1 : ℝ)) | 𝓖]) ω = 1
    rw [hcond]
  filter_upwards [heq] with ω hω
  constructor
  have hfin : (η ω) Set.univ ≠ ∞ := by
    intro htop
    rw [Measure.real, htop] at hω
    simp at hω
  have hcoe : ENNReal.ofReal ((η ω).real Set.univ) = (η ω) Set.univ := by
    rw [Measure.real]
    exact ENNReal.ofReal_toReal hfin
  rw [← hcoe, hω]
  simp

/-- The canonical conditional law given the invariant σ-field is almost surely supported on its own
fibre: for almost every `x`, `κ x`-almost every `y` has `κ y = κ x`. -/
private theorem ae_ae_measure_eq_of_hasConditionalLaw
    {A S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {T : A → S → S} {Q : Measure S} [IsProbabilityMeasure Q]
    {κ : S → Measure S}
    (hκ_meas : Measurable[MeasurableSpace.jointInvariants T] κ)
    (hκ_prob : ∀ x, IsProbabilityMeasure (κ x))
    (hκ_law : HasConditionalLaw (MeasurableSpace.jointInvariants T) id κ Q) :
    ∀ᵐ x ∂Q, ∀ᵐ y ∂κ x, κ y = κ x := by
  obtain ⟨A, hA_meas, hApi, hAgen, _⟩ := exists_measureDetermining_sequence S
  let B : ℕ × ℚ≥0 → Set S := fun p ↦ {y | κ y (A p.1) < (p.2 : ℝ≥0∞)}
  have hB_J : ∀ p : ℕ × ℚ≥0,
      MeasurableSet[MeasurableSpace.jointInvariants T] (B p) := by
    intro p
    have heval : Measurable[MeasurableSpace.jointInvariants T]
        (fun y : S ↦ κ y (A p.1)) :=
      (Measure.measurable_coe (hA_meas p.1)).comp hκ_meas
    exact heval measurableSet_Iio
  have hstep : ∀ p : ℕ × ℚ≥0, ∀ᵐ x ∂Q, ∀ᵐ y ∂κ x, (y ∈ B p ↔ x ∈ B p) := by
    intro p
    have hJ : MeasurableSpace.jointInvariants T ≤ ‹MeasurableSpace S› := jointInvariants_le T
    have hB_amb : MeasurableSet (B p) := hJ (B p) (hB_J p)
    have hpb := measure_eq_indicator_ae hκ_prob hκ_law (hB_J p)
    filter_upwards [hpb] with x hx
    have hxval : κ x (B p) = (B p).indicator (1 : S → ℝ≥0∞) x := hx
    by_cases hxB : x ∈ B p
    · have h1 : κ x (B p) = 1 := by
        rw [hxval]
        simp [Set.indicator, hxB]
      have hcomp : κ x (B p)ᶜ = 0 := by
        rw [measure_compl hB_amb (measure_ne_top (κ x) (B p)), h1, measure_univ]
        simp
      have hae : ∀ᵐ y ∂κ x, y ∈ B p := by
        rw [ae_iff]
        change κ x (B p)ᶜ = 0
        exact hcomp
      filter_upwards [hae] with y hy
      simp [hxB, hy]
    · have h0 : κ x (B p) = 0 := by
        rw [hxval]
        simp [Set.indicator, hxB]
      have hae : ∀ᵐ y ∂κ x, y ∉ B p := by
        rw [ae_iff]
        simpa using h0
      filter_upwards [hae] with y hy
      simp [hxB, hy]
  have hall : ∀ᵐ x ∂Q, ∀ p : ℕ × ℚ≥0,
      ∀ᵐ y ∂κ x, (y ∈ B p ↔ x ∈ B p) := ae_all_iff.2 hstep
  filter_upwards [hall] with x hx
  have hxy : ∀ᵐ y ∂κ x, ∀ p : ℕ × ℚ≥0, (y ∈ B p ↔ x ∈ B p) :=
    ae_all_iff.2 fun p ↦ hx p
  filter_upwards [hxy] with y hy
  refine ext_of_generate_finite (Set.range A) hAgen hApi (fun C hC ↦ ?_) ?_
  · obtain ⟨k, rfl⟩ := hC
    exact eq_of_forall_nnrat_lt_iff fun q ↦ hy (k, q)
  · rw [measure_univ, measure_univ]

/-- Almost every measure in the support of the conditional law is concentrated on its own fibre. -/
private theorem ae_measure_eq_self_of_hasConditionalLaw
    {A S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {T : A → S → S} {Q : Measure S} [IsProbabilityMeasure Q]
    {κ : S → Measure S}
    (hκ_meas : Measurable[MeasurableSpace.jointInvariants T] κ)
    (hκ_prob : ∀ x, IsProbabilityMeasure (κ x))
    (hκ_law : HasConditionalLaw (MeasurableSpace.jointInvariants T) id κ Q) :
    ∀ᵐ x ∂Q, κ x {y | κ y = κ x} = 1 := by
  have h := ae_ae_measure_eq_of_hasConditionalLaw hκ_meas hκ_prob hκ_law
  filter_upwards [h] with x hx
  have h0 : κ x {y | ¬ κ y = κ x} = 0 := ae_iff.mp hx
  have hsub : (Set.univ : Set S) ⊆ {y | ¬ κ y = κ x} ∪ {y | κ y = κ x} := by
    intro y _
    by_cases hy : κ y = κ x
    · exact Or.inr hy
    · exact Or.inl hy
  have hle : κ x {y | κ y = κ x} ≤ 1 := by
    calc κ x {y | κ y = κ x} ≤ κ x Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  refine le_antisymm hle ?_
  calc (1 : ℝ≥0∞) = κ x Set.univ := (measure_univ).symm
    _ ≤ κ x ({y | ¬ κ y = κ x} ∪ {y | κ y = κ x}) := measure_mono hsub
    _ ≤ κ x {y | ¬ κ y = κ x} + κ x {y | κ y = κ x} := measure_union_le _ _
    _ = κ x {y | κ y = κ x} := by rw [h0, zero_add]

/-- The canonical conditional law given the invariant σ-field is almost surely invariant under all
maps of the measurable flow. -/
private theorem ae_measurePreserving_of_hasConditionalLaw
    {d : ℕ} {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {T : EuclideanSpace ℝ (Fin d) → S → S}
    {Q : Measure S} [IsProbabilityMeasure Q]
    (hT : IsMeasurableFlow T)
    (hTQ : ∀ s, MeasurePreserving (T s) Q Q)
    {κ : S → Measure S}
    (hκ_meas : Measurable[MeasurableSpace.jointInvariants T] κ)
    (hκ_prob : ∀ x, IsProbabilityMeasure (κ x))
    (hκ_law : HasConditionalLaw (MeasurableSpace.jointInvariants T) id κ Q) :
    ∀ᵐ x ∂Q, ∀ s, MeasurePreserving (T s) (κ x) (κ x) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨A, hA_meas, -, -, hAdet⟩ := exists_measureDetermining_sequence S
  have hJ : MeasurableSpace.jointInvariants T ≤ ‹MeasurableSpace S› := jointInvariants_le T
  have hκ_amb : Measurable κ := hκ_meas.mono hJ le_rfl
  have hTmeas : ∀ s : E, Measurable (T s) := fun s ↦
    hT.measurable_uncurry.comp (measurable_id.prodMk measurable_const)
  have hKB : ∀ {B : Set S}, MeasurableSet B →
      Q⁻[B.indicator (1 : S → ℝ≥0∞) | MeasurableSpace.jointInvariants T] =ᵐ[Q]
        fun x ↦ κ x B :=
    fun hB ↦ condLExp_indicator_eq_measure_ae hκ_prob hκ_law hB
  have hfixed : ∀ (s : E) {B : Set S}, MeasurableSet B →
      ∀ᵐ x ∂Q, κ x ((T s) ⁻¹' B) = κ x B := by
    intro s B hB
    have hTm := hTmeas s
    have hBpre : MeasurableSet ((T s) ⁻¹' B) := hTm hB
    have hY : Measurable[MeasurableSpace.jointInvariants T] fun x : S ↦ κ x B :=
      (Measure.measurable_coe hB).comp hκ_meas
    have hYae : (fun x : S ↦ κ x B) =ᵐ[Q]
        Q⁻[((T s) ⁻¹' B).indicator (1 : S → ℝ≥0∞) | MeasurableSpace.jointInvariants T] := by
      refine ae_eq_condLExp hJ Q _ hY fun I hI ↦ ?_
      have hI_meas : MeasurableSet I := hJ I hI
      have hL : ∫⁻ x in I, κ x B ∂Q = Q (I ∩ B) := by
        calc ∫⁻ x in I, κ x B ∂Q
            = ∫⁻ x in I, Q⁻[B.indicator (1 : S → ℝ≥0∞) | MeasurableSpace.jointInvariants T] x ∂Q := by
              rw [← lintegral_indicator hI_meas, ← lintegral_indicator hI_meas]
              refine lintegral_congr_ae ?_
              filter_upwards [hKB hB] with x hx
              by_cases h : x ∈ I <;> simp [Set.indicator, h, hx]
          _ = ∫⁻ x in I, B.indicator (1 : S → ℝ≥0∞) x ∂Q :=
              setLIntegral_condLExp hJ Q _ hI
          _ = Q (I ∩ B) := by
              calc ∫⁻ x in I, B.indicator (1 : S → ℝ≥0∞) x ∂Q
                  = ∫⁻ x, I.indicator (B.indicator (1 : S → ℝ≥0∞)) x ∂Q :=
                    (lintegral_indicator hI_meas _).symm
                _ = ∫⁻ x, (I ∩ B).indicator (1 : S → ℝ≥0∞) x ∂Q := by
                    congr 1
                    funext x
                    by_cases h1 : x ∈ I <;> by_cases h2 : x ∈ B <;>
                      simp [Set.indicator, h1, h2]
                _ = Q (I ∩ B) := lintegral_indicator_one (hI_meas.inter hB)
      have hR : ∫⁻ x in I, ((T s) ⁻¹' B).indicator (1 : S → ℝ≥0∞) x ∂Q =
          Q (I ∩ B) := by
        calc ∫⁻ x in I, ((T s) ⁻¹' B).indicator (1 : S → ℝ≥0∞) x ∂Q
            = Q (I ∩ ((T s) ⁻¹' B)) := by
              calc ∫⁻ x in I, ((T s) ⁻¹' B).indicator (1 : S → ℝ≥0∞) x ∂Q
                  = ∫⁻ x, I.indicator (((T s) ⁻¹' B).indicator (1 : S → ℝ≥0∞)) x ∂Q :=
                    (lintegral_indicator hI_meas _).symm
                _ = ∫⁻ x, (I ∩ ((T s) ⁻¹' B)).indicator (1 : S → ℝ≥0∞) x ∂Q := by
                    congr 1
                    funext x
                    by_cases h1 : x ∈ I <;> by_cases h2 : x ∈ (T s) ⁻¹' B <;>
                      simp [Set.indicator, h1, h2]
                _ = Q (I ∩ ((T s) ⁻¹' B)) := lintegral_indicator_one (hI_meas.inter hBpre)
          _ = Q ((T s) ⁻¹' (I ∩ B)) := by
              have hset : I ∩ ((T s) ⁻¹' B) = (T s) ⁻¹' (I ∩ B) := by
                rw [Set.preimage_inter, (measurableSet_jointInvariants_iff.mp hI).2 s]
              rw [hset]
          _ = Q (I ∩ B) := by
              rw [← Measure.map_apply hTm (hI_meas.inter hB), (hTQ s).map_eq]
      exact hL.trans hR.symm
    have hKpre := hKB hBpre
    filter_upwards [hYae, hKpre] with x h1 h2
    exact (h1.trans h2).symm
  have hjoint : ∀ {B : Set S}, MeasurableSet B →
      Measurable fun p : S × E ↦ κ p.1 ((T p.2) ⁻¹' B) := by
    intro B hB
    let η : Kernel (S × E) S := Kernel.mk (fun p ↦ κ p.1) (hκ_amb.comp measurable_fst)
    have : IsMarkovKernel η := ⟨fun p ↦ hκ_prob p.1⟩
    have hset : MeasurableSet {q : (S × E) × S | T q.1.2 q.2 ∈ B} := by
      have hmap : Measurable fun q : (S × E) × S ↦ (q.2, q.1.2) :=
        measurable_snd.prodMk (measurable_snd.comp measurable_fst)
      exact (hT.measurable_uncurry.comp hmap) hB
    have h := Kernel.measurable_kernel_prodMk_left (κ := η) hset
    simpa [η, Kernel.coe_mk, Set.preimage] using h
  have hcomm_each : ∀ k : ℕ,
      ∀ᵐ x ∂Q, ∀ᵐ s ∂(volume : Measure E),
        κ x ((T s) ⁻¹' A k) = κ x (A k) := by
    intro k
    have hEmeas : MeasurableSet {p : S × E | κ p.1 ((T p.2) ⁻¹' A k) = κ p.1 (A k)} :=
      measurableSet_eq_fun (hjoint (hA_meas k))
        ((Measure.measurable_coe (hA_meas k)).comp (hκ_amb.comp measurable_fst))
    have hright : ∀ᵐ s ∂(volume : Measure E), ∀ᵐ x ∂Q,
        κ x ((T s) ⁻¹' A k) = κ x (A k) :=
      Eventually.of_forall fun s ↦ hfixed s (hA_meas k)
    exact (Measure.ae_ae_comm (μ := Q) (ν := (volume : Measure E))
      (p := fun x s ↦ κ x ((T s) ⁻¹' A k) = κ x (A k)) hEmeas).2 hright
  have hcomm_all : ∀ᵐ x ∂Q, ∀ k : ℕ,
      ∀ᵐ s ∂(volume : Measure E), κ x ((T s) ⁻¹' A k) = κ x (A k) :=
    ae_all_iff.2 hcomm_each
  filter_upwards [hcomm_all] with x hx
  have hvol_all : ∀ᵐ s ∂(volume : Measure E), ∀ k : ℕ,
      κ x ((T s) ⁻¹' A k) = κ x (A k) := ae_all_iff.2 fun k ↦ hx k
  have hmap_ae : ∀ᵐ s ∂(volume : Measure E), (κ x).map (T s) = κ x := by
    filter_upwards [hvol_all] with s hs
    have hTm := hTmeas s
    have hprob_map : IsProbabilityMeasure ((κ x).map (T s)) :=
      (Measure.isProbabilityMeasure_map_iff hTm.aemeasurable).2 (hκ_prob x)
    refine hAdet.2 ((κ x).map (T s)) (κ x) hprob_map (hκ_prob x) ?_
    rintro B ⟨k, rfl⟩
    rw [Measure.map_apply hTm (hA_meas k)]
    exact hs k
  have : IsProbabilityMeasure (κ x) := hκ_prob x
  exact measurePreserving_of_ae_measurePreserving hT hmap_ae

/-- The canonical conditional law given the invariant σ-field is almost surely ergodic. -/
private theorem ae_ergodicFamily_of_hasConditionalLaw
    {d : ℕ} {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {T : EuclideanSpace ℝ (Fin d) → S → S}
    {Q : Measure S} [IsProbabilityMeasure Q]
    (hT : IsMeasurableFlow T)
    (hTQ : ∀ s, MeasurePreserving (T s) Q Q)
    {κ : S → Measure S}
    (hκ_meas : Measurable[MeasurableSpace.jointInvariants T] κ)
    (hκ_prob : ∀ x, IsProbabilityMeasure (κ x))
    (hκ_law : HasConditionalLaw (MeasurableSpace.jointInvariants T) id κ Q)
    (hκ_inv : ∀ᵐ x ∂Q, ∀ s, MeasurePreserving (T s) (κ x) (κ x)) :
    ∀ᵐ x ∂Q, ErgodicFamily T (κ x) := by
  let E := EuclideanSpace ℝ (Fin d)
  let B : ℕ → Set E := fun n ↦ Metric.ball (0 : E) (n : ℝ)
  have hB : IsConvexAveragingSequence B := isConvexAveragingSequence_ball
  obtain ⟨A, hA_meas, -, -, hAdet⟩ := exists_measureDetermining_sequence S
  have hJ : MeasurableSpace.jointInvariants T ≤ ‹MeasurableSpace S› := jointInvariants_le T
  have hκ_amb : Measurable κ := hκ_meas.mono hJ le_rfl
  have hcond_eq : ∀ k : ℕ,
      Q⁻[(A k).indicator (1 : S → ℝ≥0∞) | MeasurableSpace.jointInvariants T]
        =ᵐ[Q] fun y ↦ κ y (A k) :=
    fun k ↦ condLExp_indicator_eq_measure_ae hκ_prob hκ_law (hA_meas k)
  have hconv_each : ∀ k : ℕ, ∀ᵐ y ∂Q,
      Tendsto (fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n,
        (A k).indicator (1 : S → ℝ≥0∞) (T s y)) atTop
        (𝓝 (κ y (A k))) := by
    intro k
    have hWie := ae_tendsto_inv_volume_mul_setLIntegral_indicator_condLExp
      (Q := Q) (T := T) (B := B) hT hTQ hB (hA_meas k)
    filter_upwards [hWie, hcond_eq k] with y hy hc
    rw [hc] at hy
    exact hy
  have hconv : ∀ᵐ y ∂Q, ∀ k : ℕ,
      Tendsto (fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n,
        (A k).indicator (1 : S → ℝ≥0∞) (T s y)) atTop
        (𝓝 (κ y (A k))) := ae_all_iff.2 hconv_each
  have hbind : Q.bind κ = Q := bind_eq_of_hasConditionalLaw hκ_meas hκ_prob hκ_law
  have hconv_kappa : ∀ᵐ x ∂Q, ∀ᵐ y ∂κ x, ∀ k : ℕ,
      Tendsto (fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n,
        (A k).indicator (1 : S → ℝ≥0∞) (T s y)) atTop
        (𝓝 (κ y (A k))) := by
    have hconv_bind : ∀ᵐ y ∂(κ ∘ₘ Q), ∀ k : ℕ,
        Tendsto (fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n,
          (A k).indicator (1 : S → ℝ≥0∞) (T s y)) atTop
          (𝓝 (κ y (A k))) := by
      rwa [show κ ∘ₘ Q = Q from hbind]
    exact Measure.ae_ae_of_ae_bind hκ_amb.aemeasurable hconv_bind
  have hfib : ∀ᵐ x ∂Q, ∀ᵐ y ∂κ x, κ y = κ x :=
    ae_ae_measure_eq_of_hasConditionalLaw hκ_meas hκ_prob hκ_law
  filter_upwards [hκ_inv, hconv_kappa, hfib] with x hinv hconvx hfibx
  have : IsProbabilityMeasure (κ x) := hκ_prob x
  have hTξ : ∀ s, MeasurePreserving (T s) ((κ x).map id) ((κ x).map id) := by
    intro s
    simpa [Measure.map_id] using hinv s
  have hlim : ∀ k : ℕ, ∀ᵐ y ∂κ x,
      Tendsto (fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n,
        (A k).indicator (1 : S → ℝ≥0∞) (T s (id y))) atTop
        (𝓝 ((κ x) (id ⁻¹' A k))) := by
    intro k
    filter_upwards [hconvx, hfibx] with y hy hfy
    have hval : κ y (A k) = κ x (A k) := by rw [hfy]
    simpa [hval] using hy k
  simpa [Measure.map_id] using
    ergodicFamily_of_ae_tendsto_empirical (ξ := id) measurable_id hT hTξ hB hA_meas hAdet hlim

/-- Step for [kallenberg2021], Proposition 25.22 (Farrell, Varadarajan), for the identity map: on a
Borel space, given a probability measure preserved by a measurable flow, there is a jointly
invariant measurable random probability measure which is a conditional law of the identity given the
jointly invariant σ-field, and which is almost surely invariant, ergodic, and carried by its own
fibre. -/
theorem exists_measurable_hasConditionalLaw_jointInvariants
    {d : ℕ} {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {T : EuclideanSpace ℝ (Fin d) → S → S} (hT : IsMeasurableFlow T)
    {Q : Measure S} [IsProbabilityMeasure Q]
    (hTQ : ∀ s, MeasurePreserving (T s) Q Q) :
    ∃ κ : S → Measure S,
      Measurable[MeasurableSpace.jointInvariants T] κ ∧
      (∀ x, IsProbabilityMeasure (κ x)) ∧
      HasConditionalLaw (MeasurableSpace.jointInvariants T) id κ Q ∧
      ∀ᵐ x ∂Q, (∀ s, MeasurePreserving (T s) (κ x) (κ x)) ∧
        ErgodicFamily T (κ x) ∧ κ x {y | κ y = κ x} = 1 := by
  have hJ : MeasurableSpace.jointInvariants T ≤ ‹MeasurableSpace S› := jointInvariants_le T
  obtain ⟨κ, hκ_meas, hκ_prob, hκ_law⟩ :=
    Kallenberg.Internal.Exchangeability.exists_measurable_hasConditionalLaw
      (P := Q) (𝓖 := MeasurableSpace.jointInvariants T) (Y := id) hJ measurable_id
  have hκ_inv := ae_measurePreserving_of_hasConditionalLaw hT hTQ hκ_meas hκ_prob hκ_law
  have hκ_erg := ae_ergodicFamily_of_hasConditionalLaw hT hTQ hκ_meas hκ_prob hκ_law hκ_inv
  have hκ_fib := ae_measure_eq_self_of_hasConditionalLaw hκ_meas hκ_prob hκ_law
  refine ⟨κ, hκ_meas, hκ_prob, hκ_law, ?_⟩
  filter_upwards [hκ_inv, hκ_erg, hκ_fib] with x h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- [kallenberg2021], Proposition 25.22 (Farrell, Varadarajan): let the maps of a measurable flow
`(T_s)`, `s ∈ ℝ^d`, preserve the law of the random element `ξ` of a Borel space. Let `η` be the
conditional law of `ξ` given `𝓘_ξ`, in any version. Then, almost surely, `η` is a probability
measure which is invariant under all the maps `T_s`, and ergodic. There is one null event for all
`s` and all invariant sets. -/
theorem ae_ergodicFamily_of_hasConditionalLaw_jointInvariants
    {d : ℕ} {S : Type*} [MeasurableSpace S] {T : EuclideanSpace ℝ (Fin d) → S → S}
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [StandardBorelSpace S] {ξ : Ω → S} (hξ : Measurable ξ) (hT : IsMeasurableFlow T)
    (hTξ : ∀ s, MeasurePreserving (T s) (P.map ξ) (P.map ξ)) {η : Ω → Measure S}
    (hη : HasConditionalLaw ((MeasurableSpace.jointInvariants T).comap ξ) ξ η P) :
    ∀ᵐ ω ∂P, IsProbabilityMeasure (η ω) ∧ ErgodicFamily T (η ω) := by
  let Q : Measure S := P.map ξ
  have hQprob : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).2 inferInstance
  have hJ : MeasurableSpace.jointInvariants T ≤ ‹MeasurableSpace S› := jointInvariants_le T
  obtain ⟨κ, hκ_meas, hκ_prob, hκ_law, hκ_ae⟩ :=
    exists_measurable_hasConditionalLaw_jointInvariants (Q := Q) hT hTξ
  have hκξ_law : HasConditionalLaw ((MeasurableSpace.jointInvariants T).comap ξ) ξ
      (fun ω ↦ κ (ξ ω)) P := by
    refine ⟨hξ.aemeasurable, fun B hB ↦ ?_⟩
    have hf_int : Integrable (B.indicator (fun _ : S ↦ (1 : ℝ))) Q :=
      (integrable_const (1 : ℝ)).indicator hB
    have hpull := condExp_comp_measurePreserving hJ (hξ.measurePreserving P) hf_int
    have hfun : ((B.indicator (fun _ : S ↦ (1 : ℝ))) ∘ ξ) =
        (ξ ⁻¹' B).indicator (fun _ : Ω ↦ (1 : ℝ)) := by
      funext ω
      by_cases h : ξ ω ∈ B <;> simp [Set.indicator, h, Set.mem_preimage]
    have hpull' : P[(ξ ⁻¹' B).indicator (fun _ : Ω ↦ (1 : ℝ)) |
          (MeasurableSpace.jointInvariants T).comap ξ]
        =ᵐ[P] Q[B.indicator (fun _ : S ↦ (1 : ℝ)) | MeasurableSpace.jointInvariants T] ∘ ξ := by
      rw [← hfun]
      exact hpull
    have hlaw_map : ∀ᵐ ω ∂P,
        Q[B.indicator (fun _ : S ↦ (1 : ℝ)) | MeasurableSpace.jointInvariants T] (ξ ω)
          = (κ (ξ ω)).real B := by
      have hlaw : Q[B.indicator (fun _ : S ↦ (1 : ℝ)) | MeasurableSpace.jointInvariants T]
          =ᵐ[Q] fun x ↦ (κ x).real B := by
        simpa using hκ_law.condExp_eq B hB
      exact ae_of_ae_map hξ.aemeasurable hlaw
    filter_upwards [hpull', hlaw_map] with ω h1 h2
    exact h1.trans h2
  have hη_prob : ∀ᵐ ω ∂P, IsProbabilityMeasure (η ω) :=
    ae_isProbabilityMeasure_of_hasConditionalLaw
      ((MeasurableSpace.comap_mono hJ).trans hξ.comap_le) hη
  have hκξ_prob : ∀ᵐ ω ∂P, IsProbabilityMeasure (κ (ξ ω)) :=
    Eventually.of_forall fun ω ↦ hκ_prob (ξ ω)
  have hη_eq : η =ᵐ[P] fun ω ↦ κ (ξ ω) :=
    Kallenberg.Internal.Exchangeability.ae_eq_of_hasConditionalLaw hη_prob hκξ_prob hη hκξ_law
  have hκ_ae_P : ∀ᵐ ω ∂P,
      (∀ s, MeasurePreserving (T s) (κ (ξ ω)) (κ (ξ ω))) ∧
      ErgodicFamily T (κ (ξ ω)) ∧ κ (ξ ω) {y | κ y = κ (ξ ω)} = 1 := by
    exact ae_of_ae_map hξ.aemeasurable hκ_ae
  filter_upwards [hη_prob, hη_eq, hκ_ae_P] with ω hprob heq hκprops
  refine ⟨hprob, ?_⟩
  rw [heq]
  exact hκprops.2.1

end Kallenberg.Internal.ErgodicTheory
