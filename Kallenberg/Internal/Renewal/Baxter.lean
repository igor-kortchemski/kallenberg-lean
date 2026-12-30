/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.RandomWalk.WienerHopfDefinitions
public import Kallenberg.Internal.Renewal.SpitzerAlgebra
public import Kallenberg.Internal.Renewal.WienerHopf
public import Kallenberg.Internal.Renewal.InitialLaws

/-! # Auxiliary results ([kallenberg2021], 12.17)

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.WienerHopf`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Renewal

/-! ### Measurability of ladder times and stopped values -/

/-- On a random walk, the event that a first ladder time is finite is null measurable. -/
private lemma baxter_nullMeasurableSet_ladderTime_one_lt_top
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRandomWalk X P) {r : ℝ → ℝ → Prop}
    (hr : MeasurableSet {p : ℝ × ℝ | r p.1 p.2}) :
    NullMeasurableSet {ω | ladderTime r (fun k => X k ω) 1 < ⊤} P := by
  let v : ℕ → Ω → ℝ := fun n =>
    (Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX n).mk (X n)
  have hv : ∀ n, Measurable (v n) := fun n =>
    (Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX n).measurable_mk
  have heq : ∀ᵐ ω ∂P, ∀ n, X n ω = v n ω :=
    ae_all_iff.mpr fun n =>
      (Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX n).ae_eq_mk
  have hmeas : MeasurableSet {ω | ladderTime r (fun k => v k ω) 1 < ⊤} :=
    measurableSet_ladderTime_one_lt_top hr hv
  have hset : {ω | ladderTime r (fun k => X k ω) 1 < ⊤} =ᵐ[P]
      {ω | ladderTime r (fun k => v k ω) 1 < ⊤} := by
    filter_upwards [heq] with ω hω
    have hseq : (fun k => X k ω) = (fun k => v k ω) := funext hω
    rw [hseq]
  exact hmeas.nullMeasurableSet.congr hset.symm

/-- On a random walk, the pair of a first ladder time and its height is almost everywhere
measurable. -/
private lemma baxter_aemeasurable_ladderPair_of_isRandomWalk
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRandomWalk X P) {r : ℝ → ℝ → Prop}
    (hr : MeasurableSet {p : ℝ × ℝ | r p.1 p.2}) :
    AEMeasurable (fun ω => ((ladderTime r (fun k => X k ω) 1).toNat,
      X (ladderTime r (fun k => X k ω) 1).toNat ω)) P := by
  let v : ℕ → Ω → ℝ := fun n =>
    (Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX n).mk (X n)
  have hv : ∀ n, Measurable (v n) := fun n =>
    (Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX n).measurable_mk
  have heq : ∀ᵐ ω ∂P, ∀ n, X n ω = v n ω :=
    ae_all_iff.mpr fun n =>
      (Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX n).ae_eq_mk
  have hmeas : Measurable (fun ω => ((ladderTime r (fun k => v k ω) 1).toNat,
      v (ladderTime r (fun k => v k ω) 1).toNat ω)) :=
    measurable_ladderTime_one_prodMk_apply hr hv
  have hpaeq : (fun ω => ((ladderTime r (fun k => X k ω) 1).toNat,
      X (ladderTime r (fun k => X k ω) 1).toNat ω)) =ᵐ[P]
      fun ω => ((ladderTime r (fun k => v k ω) 1).toNat,
        v (ladderTime r (fun k => v k ω) 1).toNat ω) := by
    filter_upwards [heq] with ω hω
    have hseq : (fun k => X k ω) = (fun k => v k ω) := funext hω
    simp only [hseq]
    rw [hω (ladderTime r (fun k => v k ω) 1).toNat]
  exact hmeas.aemeasurable.congr hpaeq.symm

/-- On a random walk, the transform `s^T e^{-u X_T}` at a first ladder time is almost everywhere
measurable. -/
private lemma baxter_aemeasurable_ladder_transform
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRandomWalk X P) {r : ℝ → ℝ → Prop}
    (hr : MeasurableSet {p : ℝ × ℝ | r p.1 p.2}) (s u : ℝ) :
    AEMeasurable (fun ω => s ^ (ladderTime r (fun k => X k ω) 1).toNat *
      Real.exp (-u * X (ladderTime r (fun k => X k ω) 1).toNat ω)) P := by
  have hpair := baxter_aemeasurable_ladderPair_of_isRandomWalk hX hr
  have hspow : Measurable (fun p : ℕ × ℝ => s ^ p.1) :=
    (measurable_of_countable (fun n : ℕ => s ^ n)).comp measurable_fst
  have hexp : Measurable (fun p : ℕ × ℝ => Real.exp (-u * p.2)) :=
    Real.measurable_exp.comp (measurable_const.mul measurable_snd)
  exact (hspow.mul hexp).comp_aemeasurable hpair

/-! ### Ladder laws and their support -/

/-- A ladder law has no mass at time zero. -/
private lemma baxter_ladderLaw_time_zero
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {r : ℝ → ℝ → Prop} (hr : MeasurableSet {p : ℝ × ℝ | r p.1 p.2})
    (hX : ∀ n, AEMeasurable (X n) P) :
    ladderLaw r X P ({0} ×ˢ Set.univ) = 0 := by
  rw [ladderLaw_singleton_prod hr hX 0 MeasurableSet.univ]
  have hempty : {ω | ladderTime r (fun k => X k ω) 1 = (0 : ℕ) ∧ X 0 ω ∈ Set.univ} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Set.mem_univ, and_true]
    intro h
    have hpos := ((Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff r (fun k => X k ω) 0).1 h).1
    omega
  rw [hempty, measure_empty]

/-- The strict ascending ladder law is carried by positive heights. -/
private lemma baxter_strictAscLaw_Ioi {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) :
    strictAscLaw X P {p | p.2 ∉ Set.Ioi (0 : ℝ)} = 0 := by
  have hXm : ∀ n, AEMeasurable (X n) P := fun n =>
    Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX n
  have hB : MeasurableSet {p : ℕ × ℝ | p.2 ∉ Set.Ioi (0 : ℝ)} :=
    measurable_snd measurableSet_Ioi.compl
  have hnull : P {ω | X 0 ω ≠ 0} = 0 := by
    simpa using (MeasureTheory.ae_iff.mp hX.zero_ae)
  rw [strictAscLaw, ladderLaw_apply measurableSet_lt' hXm hB]
  refine measure_mono_null (t := {ω | X 0 ω ≠ 0}) ?_ hnull
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_Ioi, not_lt] at hω
  obtain ⟨hT, hle⟩ := hω
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hT.ne
  have hlt : X 0 ω < X n ω :=
    ((Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff (· < ·) (fun k => X k ω) n).1 hn.symm).2.1
  have hto : (strictAscTime X 1 ω).toNat = n := by
    change (ladderTime (· < ·) (fun k => X k ω) 1).toNat = n
    rw [← hn]
    simp
  rw [hto] at hle
  exact ne_of_lt (lt_of_lt_of_le hlt hle)

/-- The weak descending ladder law is carried by nonpositive heights. -/
private lemma baxter_weakDescLaw_Ioi {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) :
    weakDescLaw X P {p | p.2 ∈ Set.Ioi (0 : ℝ)} = 0 := by
  have hXm : ∀ n, AEMeasurable (X n) P := fun n =>
    Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX n
  have hB : MeasurableSet {p : ℕ × ℝ | p.2 ∈ Set.Ioi (0 : ℝ)} :=
    measurable_snd measurableSet_Ioi
  have hrm : MeasurableSet {p : ℝ × ℝ | p.1 ≥ p.2} :=
    measurableSet_le measurable_snd measurable_fst
  have hnull : P {ω | X 0 ω ≠ 0} = 0 := by
    simpa using (MeasureTheory.ae_iff.mp hX.zero_ae)
  rw [weakDescLaw, ladderLaw_apply hrm hXm hB]
  refine measure_mono_null (t := {ω | X 0 ω ≠ 0}) ?_ hnull
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_Ioi] at hω
  obtain ⟨hT, hpos⟩ := hω
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hT.ne
  have hle : X n ω ≤ X 0 ω :=
    ((Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff (· ≥ ·) (fun k => X k ω) n).1 hn.symm).2.1
  have hto : (weakDescTime X 1 ω).toNat = n := by
    change (ladderTime (· ≥ ·) (fun k => X k ω) 1).toNat = n
    rw [← hn]
    simp
  rw [hto] at hpos
  exact ne_of_gt (lt_of_lt_of_le hpos hle)

/-- The weak ascending ladder law is carried by nonnegative heights. -/
private lemma baxter_weakAscLaw_Ici {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) :
    weakAscLaw X P {p | p.2 ∉ Set.Ici (0 : ℝ)} = 0 := by
  have hXm : ∀ n, AEMeasurable (X n) P := fun n =>
    Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX n
  have hB : MeasurableSet {p : ℕ × ℝ | p.2 ∉ Set.Ici (0 : ℝ)} :=
    measurable_snd measurableSet_Ici.compl
  have hnull : P {ω | X 0 ω ≠ 0} = 0 := by
    simpa using (MeasureTheory.ae_iff.mp hX.zero_ae)
  rw [weakAscLaw, ladderLaw_apply measurableSet_le' hXm hB]
  refine measure_mono_null (t := {ω | X 0 ω ≠ 0}) ?_ hnull
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_Ici, not_le] at hω
  obtain ⟨hT, hneg⟩ := hω
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hT.ne
  have hle : X 0 ω ≤ X n ω :=
    ((Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff (· ≤ ·) (fun k => X k ω) n).1 hn.symm).2.1
  have hto : (weakAscTime X 1 ω).toNat = n := by
    change (ladderTime (· ≤ ·) (fun k => X k ω) 1).toNat = n
    rw [← hn]
    simp
  rw [hto] at hneg
  exact ne_of_lt (lt_of_le_of_lt hle hneg)

/-- The strict descending ladder law is carried by negative heights. -/
private lemma baxter_strictDescLaw_Ici {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) :
    strictDescLaw X P {p | p.2 ∈ Set.Ici (0 : ℝ)} = 0 := by
  have hXm : ∀ n, AEMeasurable (X n) P := fun n =>
    Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX n
  have hB : MeasurableSet {p : ℕ × ℝ | p.2 ∈ Set.Ici (0 : ℝ)} :=
    measurable_snd measurableSet_Ici
  have hrm : MeasurableSet {p : ℝ × ℝ | p.1 > p.2} :=
    measurableSet_lt measurable_snd measurable_fst
  have hnull : P {ω | X 0 ω ≠ 0} = 0 := by
    simpa using (MeasureTheory.ae_iff.mp hX.zero_ae)
  rw [strictDescLaw, ladderLaw_apply hrm hXm hB]
  refine measure_mono_null (t := {ω | X 0 ω ≠ 0}) ?_ hnull
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_Ici] at hω
  obtain ⟨hT, hnonneg⟩ := hω
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hT.ne
  have hgt : X 0 ω > X n ω :=
    ((Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff (· > ·) (fun k => X k ω) n).1 hn.symm).2.1
  have hto : (strictDescTime X 1 ω).toNat = n := by
    change (ladderTime (· > ·) (fun k => X k ω) 1).toNat = n
    rw [← hn]
    simp
  rw [hto] at hnonneg
  exact ne_of_gt (lt_of_le_of_lt hnonneg hgt)

/-! ### Integral identities -/

/-- Integrating a function over a ladder law is integrating its pullback over the event that the
ladder time is finite. -/
private lemma baxter_integral_ladderLaw_eq
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRandomWalk X P) {r : ℝ → ℝ → Prop}
    (hr : MeasurableSet {p : ℝ × ℝ | r p.1 p.2}) {g : ℕ × ℝ → ℝ}
    (hg : AEStronglyMeasurable g (ladderLaw r X P)) :
    ∫ p, g p ∂ladderLaw r X P =
      ∫ ω in {ω | ladderTime r (fun k => X k ω) 1 < ⊤},
        g ((ladderTime r (fun k => X k ω) 1).toNat,
          X (ladderTime r (fun k => X k ω) 1).toNat ω) ∂P := by
  have hpair := baxter_aemeasurable_ladderPair_of_isRandomWalk hX hr
  rw [ladderLaw]
  exact integral_map (hpair.mono_measure Measure.restrict_le_self)
    (by simpa [ladderLaw] using hg)

/-- For a random walk, the integral of `e^{-u x}` over the positive half-line with respect to the
`n`-fold convolution power of the step law is the corresponding integral over `{X_n > 0}`. -/
private lemma baxter_integral_Ioi_exp_convPower_eq
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRandomWalk X P) (u : ℝ) (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-u * x) ∂((P.map (X 1)).convPower (n + 1)) =
      ∫ ω in {ω | 0 < X (n + 1) ω}, Real.exp (-u * X (n + 1) ω) ∂P := by
  let c12BaxterIsProbabilityMeasure : IsProbabilityMeasure P :=
    isProbabilityMeasure_of_isRandomWalk hX
  have hXm : ∀ k, AEMeasurable (X k) P := fun k =>
    Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX k
  have hlaw : HasLaw (X (n + 1)) ((P.map (X 1)).convPower (n + 1)) P :=
    isRandomWalk_hasLaw_convPower hX (hasLaw_map (hXm 1)) (n + 1)
  rw [← hlaw.map_eq]
  have hf : AEStronglyMeasurable (fun x : ℝ => Real.exp (-u * x))
      (Measure.map (X (n + 1)) P) :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
  rw [MeasureTheory.setIntegral_map measurableSet_Ioi hf (hXm (n + 1))]
  rfl

/-- For a random walk, the integral of `e^{-u x}` over the nonnegative half-line with respect to
the `n`-fold convolution power of the step law is the corresponding integral over `{X_n ≥ 0}`. -/
private lemma baxter_integral_Ici_exp_convPower_eq
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRandomWalk X P) (u : ℝ) (n : ℕ) :
    ∫ x in Set.Ici (0 : ℝ), Real.exp (-u * x) ∂((P.map (X 1)).convPower (n + 1)) =
      ∫ ω in {ω | 0 ≤ X (n + 1) ω}, Real.exp (-u * X (n + 1) ω) ∂P := by
  let c12BaxterIsProbabilityMeasure : IsProbabilityMeasure P :=
    isProbabilityMeasure_of_isRandomWalk hX
  have hXm : ∀ k, AEMeasurable (X k) P := fun k =>
    Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX k
  have hlaw : HasLaw (X (n + 1)) ((P.map (X 1)).convPower (n + 1)) P :=
    isRandomWalk_hasLaw_convPower hX (hasLaw_map (hXm 1)) (n + 1)
  rw [← hlaw.map_eq]
  have hf : AEStronglyMeasurable (fun x : ℝ => Real.exp (-u * x))
      (Measure.map (X (n + 1)) P) :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
  rw [MeasureTheory.setIntegral_map measurableSet_Ici hf (hXm (n + 1))]
  rfl

/-! ### Integrability -/

/-- A bounded function is integrable on a set of finite measure. -/
private lemma baxter_integrableOn_of_ae_bound
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {E : Set Ω} (hE : NullMeasurableSet E P) {f : Ω → ℝ}
    (hf : AEMeasurable f P) (hbound : ∀ᵐ ω ∂P, ω ∈ E → ‖f ω‖ ≤ 1) :
    IntegrableOn f E P := by
  rw [IntegrableOn]
  refine Integrable.of_bound (hf.mono_measure Measure.restrict_le_self).aestronglyMeasurable 1 ?_
  rwa [ae_restrict_iff'₀ hE]

/-- The exponential with nonnegative parameter is integrable on `{0 ≤ X_n}`. -/
private lemma baxter_integrableOn_exp_nonneg
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRandomWalk X P) {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    IntegrableOn (fun ω => Real.exp (-u * X n ω)) {ω | 0 ≤ X n ω} P := by
  let c12BaxterIsProbabilityMeasure : IsProbabilityMeasure P :=
    isProbabilityMeasure_of_isRandomWalk hX
  have hXm : AEMeasurable (X n) P :=
    Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX n
  have hE : NullMeasurableSet {ω | 0 ≤ X n ω} P :=
    hXm.nullMeasurableSet_preimage measurableSet_Ici
  have hf : AEMeasurable (fun ω => Real.exp (-u * X n ω)) P :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).comp_aemeasurable hXm
  refine baxter_integrableOn_of_ae_bound hE hf ?_
  refine Eventually.of_forall fun ω hω => ?_
  have hω' : 0 ≤ X n ω := hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  nlinarith [mul_nonneg hu hω']

/-- The ladder transform is integrable on the event that the first ladder time is finite. -/
private lemma baxter_integrableOn_ladder
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRandomWalk X P) {r : ℝ → ℝ → Prop}
    (hr : MeasurableSet {p : ℝ × ℝ | r p.1 p.2})
    (hheight : ∀ ω, X 0 ω = 0 → ladderTime r (fun k => X k ω) 1 < ⊤ →
      0 ≤ X (ladderTime r (fun k => X k ω) 1).toNat ω)
    {s u : ℝ} (hs : |s| < 1) (hu : 0 ≤ u) :
    IntegrableOn (fun ω => s ^ (ladderTime r (fun k => X k ω) 1).toNat *
        Real.exp (-u * X (ladderTime r (fun k => X k ω) 1).toNat ω))
      {ω | ladderTime r (fun k => X k ω) 1 < ⊤} P := by
  let c12BaxterIsProbabilityMeasure : IsProbabilityMeasure P :=
    isProbabilityMeasure_of_isRandomWalk hX
  have hE : NullMeasurableSet {ω | ladderTime r (fun k => X k ω) 1 < ⊤} P :=
    baxter_nullMeasurableSet_ladderTime_one_lt_top hX hr
  have hmeas : AEMeasurable (fun ω => s ^ (ladderTime r (fun k => X k ω) 1).toNat *
      Real.exp (-u * X (ladderTime r (fun k => X k ω) 1).toNat ω)) P :=
    baxter_aemeasurable_ladder_transform hX hr s u
  refine baxter_integrableOn_of_ae_bound hE hmeas ?_
  filter_upwards [hX.zero_ae] with ω h0 hT
  have hx0 : 0 ≤ X (ladderTime r (fun k => X k ω) 1).toNat ω := hheight ω h0 hT
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow]
  have hpow : |s| ^ (ladderTime r (fun k => X k ω) 1).toNat ≤ 1 :=
    pow_le_one₀ (abs_nonneg s) hs.le
  have hexp : Real.exp (-u * X (ladderTime r (fun k => X k ω) 1).toNat ω) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [mul_nonneg hu hx0]
  calc
    |s| ^ (ladderTime r (fun k => X k ω) 1).toNat *
        Real.exp (-u * X (ladderTime r (fun k => X k ω) 1).toNat ω) ≤ 1 * 1 :=
      mul_le_mul hpow hexp (Real.exp_pos _).le zero_le_one
    _ = 1 := by ring

/-! ### Targets -/

/-- [kallenberg2021], Theorem 12.17: the expectations in the ladder transform exist. -/
theorem integrableOn_ladder_transform {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) {s u : ℝ} (hs : |s| < 1) (hu : 0 ≤ u) :
    IntegrableOn (fun ω ↦ s ^ (strictAscTime X 1 ω).toNat * Real.exp (-u * X (strictAscTime X 1 ω).toNat ω))
        {ω | strictAscTime X 1 ω < ⊤} P ∧
      IntegrableOn (fun ω ↦ s ^ (weakAscTime X 1 ω).toNat * Real.exp (-u * X (weakAscTime X 1 ω).toNat ω))
        {ω | weakAscTime X 1 ω < ⊤} P ∧
      ∀ n, IntegrableOn (fun ω ↦ Real.exp (-u * X n ω)) {ω | 0 ≤ X n ω} P := by
  refine ⟨?_, ?_, fun n => baxter_integrableOn_exp_nonneg hX hu n⟩
  · refine baxter_integrableOn_ladder hX measurableSet_lt' ?_ hs hu
    intro ω h0 hT
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hT.ne
    have hlt : X 0 ω < X n ω :=
      ((Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff (· < ·) (fun k => X k ω) n).1 hn.symm).2.1
    have hT' : strictAscTime X 1 ω = (n : ℕ∞) := hn.symm
    have hto : (strictAscTime X 1 ω).toNat = n := by rw [hT']; simp
    change 0 ≤ X (strictAscTime X 1 ω).toNat ω
    rw [hto]
    rw [h0] at hlt
    exact hlt.le
  · refine baxter_integrableOn_ladder hX measurableSet_le' ?_ hs hu
    intro ω h0 hT
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hT.ne
    have hle : X 0 ω ≤ X n ω :=
      ((Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff (· ≤ ·) (fun k => X k ω) n).1 hn.symm).2.1
    have hT' : weakAscTime X 1 ω = (n : ℕ∞) := hn.symm
    have hto : (weakAscTime X 1 ω).toNat = n := by rw [hT']; simp
    change 0 ≤ X (weakAscTime X 1 ω).toNat ω
    rw [hto]
    rw [h0] at hle
    exact hle

/-- [kallenberg2021], Theorem 12.17 (Sparre–Andersen, Baxter), for the first strict ascending
ladder time. -/
theorem integral_strictAscTime_transform {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) {s u : ℝ} (hs : |s| < 1) (hu : 0 ≤ u) :
    (Summable fun n : ℕ ↦ s ^ (n + 1) / (n + 1) * ∫ ω in {ω | 0 < X (n + 1) ω}, Real.exp (-u * X (n + 1) ω) ∂P) ∧
      ∫ ω in {ω | strictAscTime X 1 ω < ⊤},
          s ^ (strictAscTime X 1 ω).toNat * Real.exp (-u * X (strictAscTime X 1 ω).toNat ω) ∂P =
        1 - Real.exp (-∑' n : ℕ,
          s ^ (n + 1) / (n + 1) * ∫ ω in {ω | 0 < X (n + 1) ω}, Real.exp (-u * X (n + 1) ω) ∂P) := by
  let c12BaxterIsProbabilityMeasure : IsProbabilityMeasure P :=
    isProbabilityMeasure_of_isRandomWalk hX
  have hXm : ∀ n, AEMeasurable (X n) P := fun n =>
    Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX n
  have hmain := integral_transform_eq_one_sub_exp
    (χ := strictAscLaw X P) (ψ := weakDescLaw X P) (μ := P.map (X 1))
    (A := Set.Ioi (0 : ℝ)) (Or.inl rfl)
    (baxter_ladderLaw_time_zero measurableSet_lt' hXm)
    (baxter_ladderLaw_time_zero (measurableSet_le measurable_snd measurable_fst) hXm)
    (baxter_strictAscLaw_Ioi hX)
    (baxter_weakDescLaw_Ioi hX)
    (wienerHopf_add_eq hX).1 hs hu
  have hterm : ∀ n : ℕ,
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-u * x) ∂((P.map (X 1)).convPower (n + 1)) =
        ∫ ω in {ω | 0 < X (n + 1) ω}, Real.exp (-u * X (n + 1) ω) ∂P :=
    fun n => baxter_integral_Ioi_exp_convPower_eq hX u n
  refine ⟨hmain.1.congr (fun n => by rw [hterm n]), ?_⟩
  have hspow : Measurable (fun p : ℕ × ℝ => s ^ p.1) :=
    (measurable_of_countable (fun n : ℕ => s ^ n)).comp measurable_fst
  have hexp : Measurable (fun p : ℕ × ℝ => Real.exp (-u * p.2)) :=
    Real.measurable_exp.comp (measurable_const.mul measurable_snd)
  have hgmeas : Measurable (fun p : ℕ × ℝ => s ^ p.1 * Real.exp (-u * p.2)) :=
    hspow.mul hexp
  have hleft : (∫ ω in {ω | strictAscTime X 1 ω < ⊤},
      s ^ (strictAscTime X 1 ω).toNat * Real.exp (-u * X (strictAscTime X 1 ω).toNat ω) ∂P) =
      ∫ p, s ^ p.1 * Real.exp (-u * p.2) ∂strictAscLaw X P :=
    (baxter_integral_ladderLaw_eq hX measurableSet_lt' hgmeas.aestronglyMeasurable).symm
  have htsum : (∑' n : ℕ, s ^ (n + 1) / (n + 1) *
      ∫ ω in {ω | 0 < X (n + 1) ω}, Real.exp (-u * X (n + 1) ω) ∂P) =
      ∑' n : ℕ, s ^ (n + 1) / (n + 1) *
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-u * x) ∂((P.map (X 1)).convPower (n + 1)) :=
    tsum_congr fun n => by rw [hterm n]
  rw [hleft, hmain.2, ← htsum]

/-- [kallenberg2021], Theorem 12.17 (Sparre–Andersen, Baxter), for the first weak ascending
ladder time. -/
theorem integral_weakAscTime_transform {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) {s u : ℝ} (hs : |s| < 1) (hu : 0 ≤ u) :
    (Summable fun n : ℕ ↦ s ^ (n + 1) / (n + 1) * ∫ ω in {ω | 0 ≤ X (n + 1) ω}, Real.exp (-u * X (n + 1) ω) ∂P) ∧
      ∫ ω in {ω | weakAscTime X 1 ω < ⊤},
          s ^ (weakAscTime X 1 ω).toNat * Real.exp (-u * X (weakAscTime X 1 ω).toNat ω) ∂P =
        1 - Real.exp (-∑' n : ℕ,
          s ^ (n + 1) / (n + 1) * ∫ ω in {ω | 0 ≤ X (n + 1) ω}, Real.exp (-u * X (n + 1) ω) ∂P) := by
  let c12BaxterIsProbabilityMeasure : IsProbabilityMeasure P :=
    isProbabilityMeasure_of_isRandomWalk hX
  have hXm : ∀ n, AEMeasurable (X n) P := fun n =>
    Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX n
  have hmain := integral_transform_eq_one_sub_exp
    (χ := weakAscLaw X P) (ψ := strictDescLaw X P) (μ := P.map (X 1))
    (A := Set.Ici (0 : ℝ)) (Or.inr rfl)
    (baxter_ladderLaw_time_zero measurableSet_le' hXm)
    (baxter_ladderLaw_time_zero (measurableSet_lt measurable_snd measurable_fst) hXm)
    (baxter_weakAscLaw_Ici hX)
    (baxter_strictDescLaw_Ici hX)
    (wienerHopf_add_eq hX).2 hs hu
  have hterm : ∀ n : ℕ,
      ∫ x in Set.Ici (0 : ℝ), Real.exp (-u * x) ∂((P.map (X 1)).convPower (n + 1)) =
        ∫ ω in {ω | 0 ≤ X (n + 1) ω}, Real.exp (-u * X (n + 1) ω) ∂P :=
    fun n => baxter_integral_Ici_exp_convPower_eq hX u n
  refine ⟨hmain.1.congr (fun n => by rw [hterm n]), ?_⟩
  have hspow : Measurable (fun p : ℕ × ℝ => s ^ p.1) :=
    (measurable_of_countable (fun n : ℕ => s ^ n)).comp measurable_fst
  have hexp : Measurable (fun p : ℕ × ℝ => Real.exp (-u * p.2)) :=
    Real.measurable_exp.comp (measurable_const.mul measurable_snd)
  have hgmeas : Measurable (fun p : ℕ × ℝ => s ^ p.1 * Real.exp (-u * p.2)) :=
    hspow.mul hexp
  have hleft : (∫ ω in {ω | weakAscTime X 1 ω < ⊤},
      s ^ (weakAscTime X 1 ω).toNat * Real.exp (-u * X (weakAscTime X 1 ω).toNat ω) ∂P) =
      ∫ p, s ^ p.1 * Real.exp (-u * p.2) ∂weakAscLaw X P :=
    (baxter_integral_ladderLaw_eq hX measurableSet_le' hgmeas.aestronglyMeasurable).symm
  have htsum : (∑' n : ℕ, s ^ (n + 1) / (n + 1) *
      ∫ ω in {ω | 0 ≤ X (n + 1) ω}, Real.exp (-u * X (n + 1) ω) ∂P) =
      ∑' n : ℕ, s ^ (n + 1) / (n + 1) *
        ∫ x in Set.Ici (0 : ℝ), Real.exp (-u * x) ∂((P.map (X 1)).convPower (n + 1)) :=
    tsum_congr fun n => by rw [hterm n]
  rw [hleft, hmain.2, ← htsum]

/-- [kallenberg2021], Theorem 12.17 at `u = 0`: the Wiener–Hopf factorization for the first strict
ascending and weak descending ladder times. -/
theorem one_sub_eq_strictAscTime_mul_weakDescTime_transform
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRandomWalk X P) {s : ℝ} (hs : |s| < 1) :
    1 - s =
      (1 - ∫ ω in {ω | strictAscTime X 1 ω < ⊤}, s ^ (strictAscTime X 1 ω).toNat ∂P) *
        (1 - ∫ ω in {ω | weakDescTime X 1 ω < ⊤}, s ^ (weakDescTime X 1 ω).toNat ∂P) := by
  let c12BaxterIsProbabilityMeasure : IsProbabilityMeasure P :=
    isProbabilityMeasure_of_isRandomWalk hX
  have hmain := one_sub_mul_eq_of_factorization
    (χ := strictAscLaw X P) (ψ := weakDescLaw X P) (μ := P.map (X 1))
    (wienerHopf_add_eq hX).1 hs
  have hgmeas : Measurable (fun p : ℕ × ℝ => s ^ p.1) :=
    (measurable_of_countable (fun n : ℕ => s ^ n)).comp measurable_fst
  have hleft : (∫ ω in {ω | strictAscTime X 1 ω < ⊤}, s ^ (strictAscTime X 1 ω).toNat ∂P) =
      ∫ p, s ^ p.1 ∂strictAscLaw X P :=
    (baxter_integral_ladderLaw_eq hX measurableSet_lt' hgmeas.aestronglyMeasurable).symm
  have hright : (∫ ω in {ω | weakDescTime X 1 ω < ⊤}, s ^ (weakDescTime X 1 ω).toNat ∂P) =
      ∫ p, s ^ p.1 ∂weakDescLaw X P :=
    (baxter_integral_ladderLaw_eq hX
      (show MeasurableSet {p : ℝ × ℝ | p.1 ≥ p.2} from
        measurableSet_le measurable_snd measurable_fst) hgmeas.aestronglyMeasurable).symm
  rw [hleft, hright]
  exact hmain

/-- [kallenberg2021], Theorem 12.17 at `u = 0`: the Wiener–Hopf factorization for the first weak
ascending and strict descending ladder times. -/
theorem one_sub_eq_weakAscTime_mul_strictDescTime_transform
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRandomWalk X P) {s : ℝ} (hs : |s| < 1) :
    1 - s =
      (1 - ∫ ω in {ω | weakAscTime X 1 ω < ⊤}, s ^ (weakAscTime X 1 ω).toNat ∂P) *
        (1 - ∫ ω in {ω | strictDescTime X 1 ω < ⊤}, s ^ (strictDescTime X 1 ω).toNat ∂P) := by
  let c12BaxterIsProbabilityMeasure : IsProbabilityMeasure P :=
    isProbabilityMeasure_of_isRandomWalk hX
  have hmain := one_sub_mul_eq_of_factorization
    (χ := weakAscLaw X P) (ψ := strictDescLaw X P) (μ := P.map (X 1))
    (wienerHopf_add_eq hX).2 hs
  have hgmeas : Measurable (fun p : ℕ × ℝ => s ^ p.1) :=
    (measurable_of_countable (fun n : ℕ => s ^ n)).comp measurable_fst
  have hleft : (∫ ω in {ω | weakAscTime X 1 ω < ⊤}, s ^ (weakAscTime X 1 ω).toNat ∂P) =
      ∫ p, s ^ p.1 ∂weakAscLaw X P :=
    (baxter_integral_ladderLaw_eq hX measurableSet_le' hgmeas.aestronglyMeasurable).symm
  have hright : (∫ ω in {ω | strictDescTime X 1 ω < ⊤}, s ^ (strictDescTime X 1 ω).toNat ∂P) =
      ∫ p, s ^ p.1 ∂strictDescLaw X P :=
    (baxter_integral_ladderLaw_eq hX
      (show MeasurableSet {p : ℝ × ℝ | p.1 > p.2} from
        measurableSet_lt measurable_snd measurable_fst) hgmeas.aestronglyMeasurable).symm
  rw [hleft, hright]
  exact hmain

end Kallenberg.Internal.Renewal
