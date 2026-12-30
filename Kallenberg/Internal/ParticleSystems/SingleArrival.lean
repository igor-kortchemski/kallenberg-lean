/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.MotionLaws
public import Kallenberg.Internal.PalmMeasures.MixedPoissonPalmMeasures
-- `import all` for the private `mecke_poissonKernel`
import all Kallenberg.Internal.PalmMeasures.MixedPoissonPalmMeasures
import Kallenberg.Internal.VagueConvergence.PoissonTotalVariation
import Kallenberg.Internal.PointProcesses.PoissonLaw
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.Internal.InfinitelyDivisible.LevyIto

/-! # Auxiliary results: Poisson bound for finite sums

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.InvariantScattering`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Kallenberg.Internal.ParticleSystems.SingleArrival

variable {E : Type*} [MeasurableSpace E] [Bornology E] [LocalizedSpace E]

local instance singleArrivalIsMarkovKernelPoissonKernel :
    IsMarkovKernel (poissonKernel E) :=
  (Kallenberg.isPoissonKernel_poissonKernel (S := E)).1.isMarkovKernel

private lemma poissonKernel_zero_count (α : Measure E) [IsFiniteMeasure α] :
    poissonKernel E α {m : Measure E | m Set.univ = 0} =
      ENNReal.ofReal (Real.exp (-α.real Set.univ)) := by
  have hproc : IsPoissonProcess (fun x : Measure E => x) α (poissonKernel E α) :=
    (Kallenberg.isPoissonKernel_poissonKernel (S := E)).1.isPoissonProcess α inferInstance
  have hreal := Kallenberg.Internal.VagueConvergence.measureReal_eq_zero_of_isPoissonProcess
    (P := poissonKernel E α) hproc (B := Set.univ) MeasurableSet.univ (measure_ne_top α Set.univ)
  have hreal' : (poissonKernel E α).real {m : Measure E | m Set.univ = 0} =
      Real.exp (-α.real Set.univ) := by
    simpa using hreal
  rw [← ofReal_measureReal (measure_ne_top (poissonKernel E α) _), hreal']

private lemma poissonKernel_one_count {A : Set (Measure E)} (hA : MeasurableSet A)
    (α : Measure E) [IsFiniteMeasure α] :
    poissonKernel E α (A ∩ {m : Measure E | m Set.univ = 1}) =
      (poissonKernel E α {m : Measure E | m Set.univ = 0}) *
        α {y : E | Measure.dirac y ∈ A} := by
  classical
  let C0 : Set (Measure E) := {m : Measure E | m Set.univ = 0}
  let C1 : Set (Measure E) := {m : Measure E | m Set.univ = 1}
  have hC0 : MeasurableSet C0 := Measure.measurable_coe MeasurableSet.univ (measurableSet_singleton 0)
  have hC1 : MeasurableSet C1 := Measure.measurable_coe MeasurableSet.univ (measurableSet_singleton 1)
  let g : Measure E → ℝ≥0∞ := (A ∩ C1).indicator (fun _ => 1)
  let f : E × Measure E → ℝ≥0∞ := fun p => g p.2
  have hg : Measurable g := measurable_const.indicator (hA.inter hC1)
  have hf : Measurable f := hg.comp measurable_snd
  have hmecke := Kallenberg.Internal.PalmMeasures.mecke_poissonKernel (μ := α) (f := f) inferInstance hf
  have hLHS : ∫⁻ x : Measure E, ∫⁻ s : E, f (s, x) ∂x ∂(poissonKernel E α) =
      poissonKernel E α (A ∩ C1) := by
    have h1 : ∀ x : Measure E, ∫⁻ s : E, f (s, x) ∂x = g x := by
      intro x
      change ∫⁻ s : E, g x ∂x = g x
      rw [lintegral_const, mul_comm]
      by_cases hx : x ∈ A ∩ C1
      · have hx1 : x Set.univ = 1 := by simpa [C1] using hx.2
        simp [g, Set.indicator_of_mem hx, hx1]
      · simp [g, Set.indicator_of_notMem hx]
    simp_rw [h1]
    exact lintegral_indicator_one (hA.inter hC1)
  have hRHS : ∫⁻ s : E, ∫⁻ x : Measure E, f (s, x + Measure.dirac s)
      ∂(poissonKernel E α) ∂α =
      (poissonKernel E α C0) * α {y : E | Measure.dirac y ∈ A} := by
    have hinner : ∀ s : E, ∫⁻ x : Measure E, f (s, x + Measure.dirac s)
        ∂(poissonKernel E α) =
        (if Measure.dirac s ∈ A then 1 else 0) * (poissonKernel E α C0) := by
      intro s
      have hfun : (fun x : Measure E => f (s, x + Measure.dirac s)) =
          C0.indicator (fun _ => if Measure.dirac s ∈ A then 1 else 0) := by
        funext x
        dsimp [f, g]
        by_cases hx : x Set.univ = 0
        · have hx0 : x = 0 := Measure.measure_univ_eq_zero.mp hx
          have hxeq : x + Measure.dirac s = Measure.dirac s := by simp [hx0]
          have hmem : x ∈ C0 := hx
          rw [Set.indicator_of_mem hmem, hxeq]
          have hδ1 : Measure.dirac s ∈ C1 := by
            simp [C1]
          by_cases hA' : Measure.dirac s ∈ A
          · simp [hA', hδ1]
          · simp [hA', hδ1]
        · have hxnot : x ∉ C0 := hx
          rw [Set.indicator_of_notMem hxnot]
          have hcount : (x + Measure.dirac s) Set.univ = x Set.univ + 1 := by
            rw [Measure.add_apply, Measure.dirac_apply' _ MeasurableSet.univ]
            simp
          have hne1 : (x + Measure.dirac s) Set.univ ≠ 1 := by
            rw [hcount]
            intro h
            exact hx ((ENNReal.add_left_inj (a := 1) (b := x Set.univ) (c := 0)
              ENNReal.one_ne_top).mp (by simpa using h))
          have hnot : x + Measure.dirac s ∉ A ∩ C1 := by
            intro h
            exact hne1 (by simpa [C1] using h.2)
          rw [Set.indicator_of_notMem hnot]
      rw [hfun, lintegral_indicator_const hC0, mul_comm]
    simp_rw [hinner]
    have hset : MeasurableSet {y : E | Measure.dirac y ∈ A} :=
      Measure.measurable_dirac hA
    have hfun : (fun s : E =>
        (if Measure.dirac s ∈ A then 1 else 0) * (poissonKernel E α C0)) =
        {y : E | Measure.dirac y ∈ A}.indicator (fun _ => poissonKernel E α C0) := by
      funext s
      by_cases h : Measure.dirac s ∈ A <;> simp [h]
    rw [hfun, lintegral_indicator_const hset]
  rw [← hLHS, hmecke, hRHS]

private lemma one_arrival {B : Set E} (hb : MeasurableSet B)
    (μ : Measure E) [IsProbabilityMeasure μ]
    {A : Set (Measure E)} (ha : MeasurableSet A) :
    μ {y : E | (Measure.dirac y).restrict B ∈ A} ≤
      poissonKernel E (μ.restrict B) A + (μ B) ^ 2 := by
  classical
  let C0 : Set (Measure E) := {m : Measure E | m Set.univ = 0}
  let C1 : Set (Measure E) := {m : Measure E | m Set.univ = 1}
  have hC0 : MeasurableSet C0 := Measure.measurable_coe MeasurableSet.univ (measurableSet_singleton 0)
  have hC1 : MeasurableSet C1 := Measure.measurable_coe MeasurableSet.univ (measurableSet_singleton 1)
  let α : Measure E := μ.restrict B
  let p : ℝ≥0∞ := μ B
  let K : Measure (Measure E) := poissonKernel E α
  have hαuniv : α Set.univ = p := by simp [α, p, Measure.restrict_apply]
  have hαreal : α.real Set.univ = p.toReal := by rw [Measure.real, hαuniv]
  let a : ℝ≥0∞ := α {y : E | Measure.dirac y ∈ A}
  have ha_set : MeasurableSet {y : E | Measure.dirac y ∈ A} := Measure.measurable_dirac ha
  have hleft : μ {y : E | (Measure.dirac y).restrict B ∈ A} =
      a + (1 - p) * (if (0 : Measure E) ∈ A then 1 else 0) := by
    have hsplit : {y : E | (Measure.dirac y).restrict B ∈ A} =
        (B ∩ {y : E | Measure.dirac y ∈ A}) ∪ {y : E | y ∉ B ∧ (0 : Measure E) ∈ A} := by
      ext y
      change (Measure.dirac y).restrict B ∈ A ↔
        (y ∈ B ∧ Measure.dirac y ∈ A) ∨ (y ∉ B ∧ (0 : Measure E) ∈ A)
      rw [restrict_dirac' hb]
      by_cases hyB : y ∈ B <;> simp [hyB]
    have hdisj : Disjoint (B ∩ {y : E | Measure.dirac y ∈ A})
        {y : E | y ∉ B ∧ (0 : Measure E) ∈ A} := by
      rw [Set.disjoint_left]
      rintro y ⟨hyB, _⟩ ⟨hyB', _⟩
      exact hyB' hyB
    have hmeas2 : MeasurableSet {y : E | y ∉ B ∧ (0 : Measure E) ∈ A} := by
      by_cases h0 : (0 : Measure E) ∈ A
      · have hset : {y : E | y ∉ B ∧ (0 : Measure E) ∈ A} = Bᶜ := by
          ext y; constructor
          · intro hy; exact hy.1
          · intro hy; exact ⟨hy, h0⟩
        rw [hset]; exact hb.compl
      · have hset : {y : E | y ∉ B ∧ (0 : Measure E) ∈ A} = ∅ := by
          ext y; simp [h0]
        rw [hset]; exact MeasurableSet.empty
    have hBpart : μ (B ∩ {y : E | Measure.dirac y ∈ A}) = a := by
      rw [Set.inter_comm, ← Measure.restrict_apply ha_set]
    rw [hsplit, measure_union hdisj hmeas2, hBpart]
    have h0part : μ {y : E | y ∉ B ∧ (0 : Measure E) ∈ A} =
        (1 - p) * (if (0 : Measure E) ∈ A then 1 else 0) := by
      by_cases h0 : (0 : Measure E) ∈ A
      · have hset : {y : E | y ∉ B ∧ (0 : Measure E) ∈ A} = Bᶜ := by
          ext y; simp [h0]
        rw [hset]
        have hcompl : μ Bᶜ = 1 - p := by
          rw [measure_compl hb (measure_ne_top μ B), measure_univ]
        rw [hcompl, ite_eq_left h0, mul_one]
      · have hset : {y : E | y ∉ B ∧ (0 : Measure E) ∈ A} = ∅ := by
          ext y; simp [h0]
        rw [hset, measure_empty, ite_eq_right h0, mul_zero]
    exact h0part.symm ▸ rfl
  have hp_le_one : p ≤ 1 := by
    calc p = μ B := rfl
      _ ≤ μ Set.univ := measure_mono (Set.subset_univ B)
      _ = 1 := measure_univ
  have hp_ne_top : p ≠ ⊤ := ne_top_of_le_ne_top (by simp) hp_le_one
  have hK0 : K C0 = ENNReal.ofReal (Real.exp (-p.toReal)) := by
    have h := poissonKernel_zero_count α
    rw [hαreal] at h
    exact h
  have hK0_ge : 1 - p ≤ K C0 := by
    have h1p : 1 - p = ENNReal.ofReal (1 - p.toReal) := by
      rw [ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal hp_ne_top]
    rw [h1p, hK0]
    apply ENNReal.ofReal_le_ofReal
    have hexp := Real.add_one_le_exp (-p.toReal)
    linarith
  have hK0_le_one : K C0 ≤ 1 := by
    calc K C0 ≤ K Set.univ := measure_mono (Set.subset_univ C0)
      _ = 1 := measure_univ
  have hK0_le : 1 - K C0 ≤ p := by
    calc 1 - K C0 ≤ 1 - (1 - p) := tsub_le_tsub_left hK0_ge 1
      _ = p := by rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hp_le_one]
  have ha_le_p : a ≤ p := by
    calc a = α {y : E | Measure.dirac y ∈ A} := rfl
      _ ≤ α Set.univ := measure_mono (Set.subset_univ _)
      _ = p := hαuniv
  have hone_le : a ≤ K C0 * a + p ^ 2 := by
    have hsplit : a = K C0 * a + (1 - K C0) * a := by
      rw [← add_mul, add_tsub_cancel_of_le hK0_le_one, one_mul]
    calc a = K C0 * a + (1 - K C0) * a := hsplit
      _ ≤ K C0 * a + p ^ 2 := by
        gcongr
        calc (1 - K C0) * a ≤ p * p := mul_le_mul' hK0_le ha_le_p
          _ = p ^ 2 := (pow_two p).symm
  have hzero_le : (1 - p) * (if (0 : Measure E) ∈ A then 1 else 0) ≤
      K C0 * (if (0 : Measure E) ∈ A then 1 else 0) := by
    gcongr
  have hK0A : K (A ∩ C0) = K C0 * (if (0 : Measure E) ∈ A then 1 else 0) := by
    have hC0A : A ∩ C0 = if (0 : Measure E) ∈ A then C0 else ∅ := by
      ext m
      by_cases h0 : (0 : Measure E) ∈ A
      · rw [ite_eq_left h0]
        constructor
        · intro hm; exact hm.2
        · intro hm
          have hmeq : m = 0 := Measure.measure_univ_eq_zero.mp (show m Set.univ = 0 from hm)
          exact ⟨hmeq.symm ▸ h0, hm⟩
      · rw [ite_eq_right h0]
        constructor
        · rintro ⟨hmA, hmC0⟩
          have hmeq : m = 0 := Measure.measure_univ_eq_zero.mp (show m Set.univ = 0 from hmC0)
          exact h0 (hmeq ▸ hmA)
        · intro hm; exact hm.elim
    rw [hC0A]
    by_cases h0 : (0 : Measure E) ∈ A <;> simp [h0]
  have hK1A : K (A ∩ C1) = K C0 * a := by
    have h := poissonKernel_one_count (A := A) ha α
    simpa [K, C0, a] using h
  have hdisj : Disjoint (A ∩ C0) (A ∩ C1) := by
    rw [Set.disjoint_left]
    rintro m ⟨_, hm0⟩ ⟨_, hm1⟩
    have h0 : m Set.univ = 0 := hm0
    have h1 : m Set.univ = 1 := hm1
    rw [h0] at h1
    exact zero_ne_one h1
  have hleK : K (A ∩ C0) + K (A ∩ C1) ≤ K A := by
    rw [← measure_union hdisj (ha.inter hC1)]
    exact measure_mono (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
  calc μ {y : E | (Measure.dirac y).restrict B ∈ A}
      = a + (1 - p) * (if (0 : Measure E) ∈ A then 1 else 0) := hleft
    _ ≤ (K C0 * a + p ^ 2) + K C0 * (if (0 : Measure E) ∈ A then 1 else 0) :=
        add_le_add hone_le hzero_le
    _ = K (A ∩ C0) + K (A ∩ C1) + p ^ 2 := by rw [hK0A, hK1A]; ac_rfl
    _ ≤ K A + p ^ 2 := by gcongr

private lemma poissonKernel_prod_add {α β : Measure E} [IsFiniteMeasure α] [IsFiniteMeasure β]
    {A : Set (Measure E)} (hA : MeasurableSet A) :
    (poissonKernel E α).prod (poissonKernel E β) {p : Measure E × Measure E | p.1 + p.2 ∈ A} =
      poissonKernel E (α + β) A := by
  let Q := (poissonKernel E α).prod (poissonKernel E β)
  have hX : IsPoissonProcess (fun p : Measure E × Measure E => p.1) α Q :=
    Kallenberg.Internal.InfinitelyDivisible.IsPoissonProcess.comp_measurePreserving
      (η := fun ρ : Measure E => ρ) (f := Prod.fst) measurePreserving_fst
      ((Kallenberg.isPoissonKernel_poissonKernel (S := E)).1.isPoissonProcess α inferInstance)
  have hY : IsPoissonProcess (fun p : Measure E × Measure E => p.2) β Q :=
    Kallenberg.Internal.InfinitelyDivisible.IsPoissonProcess.comp_measurePreserving
      (η := fun ρ : Measure E => ρ) (f := Prod.snd) measurePreserving_snd
      ((Kallenberg.isPoissonKernel_poissonKernel (S := E)).1.isPoissonProcess β inferInstance)
  have hind : IndepFun (fun p : Measure E × Measure E => p.1) (fun p => p.2) Q :=
    indepFun_prod measurable_id measurable_id
  have hsum : IsPoissonProcess (fun p : Measure E × Measure E => p.1 + p.2) (α + β) Q :=
    Kallenberg.Internal.PointProcesses.isPoissonProcess_add hX hY hind
  have hmap := Kallenberg.Internal.VagueConvergence.map_eq_poissonKernel_of_isPoissonProcess (P := Q)
    (ξ := fun p : Measure E × Measure E => p.1 + p.2) (μ := α + β) hsum
  change Q ((fun p : Measure E × Measure E => p.1 + p.2) ⁻¹' A) = poissonKernel E (α + β) A
  rw [← Measure.map_apply measurable_add hA, hmap]

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {d : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin d)

/-- Poisson bound for a finite sum of independent restricted Dirac masses: the probability
that the sum lies in a measurable set `A` is at most the Poisson-kernel mass of the summed
intensity plus the sum of the squared restricted masses. -/
theorem finite {ι : Type} {X : ι → Ω → D} (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) {B : Set D} (hb : MeasurableSet B)
    (s : Finset ι) {A : Set (Measure D)} (ha : MeasurableSet A) :
    P {ω | (∑ i ∈ s, (Measure.dirac (X i ω)).restrict B) ∈ A} ≤
      poissonKernel D (∑ i ∈ s, (P.map (X i)).restrict B) A +
        ∑ i ∈ s, (P.map (X i) B) ^ 2 := by
  classical
  let q : D → Measure D := fun y => (Measure.dirac y).restrict B
  have hq : Measurable q :=
    (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hb).comp Measure.measurable_dirac
  let Y : ι → Ω → Measure D := fun j => q ∘ X j
  have hYm : ∀ j, Measurable (Y j) := fun j => hq.comp (hm j)
  have hYi : iIndepFun Y P := hi.comp (fun _ => q) (fun _ => hq)
  induction s using Finset.induction_on generalizing A with
  | empty =>
      by_cases h0 : (0 : Measure D) ∈ A
      · have hset : {ω | (∑ i ∈ (∅ : Finset ι), (Measure.dirac (X i ω)).restrict B) ∈ A} = Set.univ := by
          ext ω
          simp [h0]
        rw [hset, measure_univ]
        simp only [Finset.sum_empty]
        have hproc : IsPoissonProcess (fun x : Measure D => x) (0 : Measure D)
            (poissonKernel D (0 : Measure D)) :=
          (Kallenberg.isPoissonKernel_poissonKernel (S := D)).1.isPoissonProcess (0 : Measure D) inferInstance
        have hae : ∀ᵐ ω ∂(poissonKernel D (0 : Measure D)), ω ∈ A :=
          (Kallenberg.Internal.PointProcesses.ae_eq_zero_of_isPoissonProcess_zero hproc).mono
            (fun ω hω => by rw [hω]; exact h0)
        have hK : poissonKernel D (0 : Measure D) A = 1 := by
          simpa using (ae_mem_iff_measure_eq (μ := poissonKernel D (0 : Measure D)) ha.nullMeasurableSet).mp hae
        rw [hK]
        simp
      · have hset : {ω | (∑ i ∈ (∅ : Finset ι), (Measure.dirac (X i ω)).restrict B) ∈ A} = ∅ := by
          ext ω
          simp [h0]
        rw [hset, measure_empty]
        exact zero_le
  | insert i s hi_notin ih =>
      let U : Ω → Measure D := Y i
      let V : Ω → Measure D := fun ω => ∑ j ∈ s, Y j ω
      have hU : Measurable U := hYm i
      have hV : Measurable V := Finset.measurable_sum s (fun j _ => hYm j)
      have hind : IndepFun U V P := by
        dsimp only [U, V]
        have h := (hYi.indepFun_finsetSum_of_notMem hYm hi_notin).symm
        rw [show (fun ω => ∑ j ∈ s, Y j ω) = ∑ j ∈ s, Y j by
          funext ω
          exact (Finset.sum_apply ω s Y).symm]
        exact h
      let νU : Measure (Measure D) := P.map U
      let νV : Measure (Measure D) := P.map V
      let αi : Measure D := (P.map (X i)).restrict B
      let αs : Measure D := ∑ j ∈ s, (P.map (X j)).restrict B
      let Ci : ℝ≥0∞ := (P.map (X i) B) ^ 2
      let Cs : ℝ≥0∞ := ∑ j ∈ s, (P.map (X j) B) ^ 2
      let Ki : Measure (Measure D) := poissonKernel D αi
      let Ks : Measure (Measure D) := poissonKernel D αs
      let I : ℝ≥0∞ := νU.prod νV {p : Measure D × Measure D | p.1 + p.2 ∈ A}
      have hset : MeasurableSet {p : Measure D × Measure D | p.1 + p.2 ∈ A} :=
        measurable_add ha
      have hI_eq : P {ω | U ω + V ω ∈ A} = I := by
        have hUV : Measurable fun ω => (U ω, V ω) := hU.prodMk hV
        have hpre : (fun ω => (U ω, V ω)) ⁻¹' {p : Measure D × Measure D | p.1 + p.2 ∈ A} =
            {ω | U ω + V ω ∈ A} := rfl
        rw [← hpre, ← Measure.map_apply hUV hset,
          hind.map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable]
      have hνV_bound : ∀ x : Measure D, νV {y : Measure D | x + y ∈ A} ≤
          Ks {y : Measure D | x + y ∈ A} + Cs := by
        intro x
        let Sx : Set (Measure D) := {y : Measure D | x + y ∈ A}
        have hSx : MeasurableSet Sx := (measurable_const.add measurable_id) ha
        change (P.map V) Sx ≤ Ks Sx + Cs
        rw [Measure.map_apply hV hSx]
        exact ih (A := Sx) hSx
      have hI_le1 : I ≤ ∫⁻ x, (Ks {y : Measure D | x + y ∈ A} + Cs) ∂νU := by
        have hprod : I = ∫⁻ x, νV {y : Measure D | x + y ∈ A} ∂νU :=
          Measure.prod_apply (μ := νU) (ν := νV) hset
        rw [hprod]
        exact lintegral_mono hνV_bound
      have hswap : ∫⁻ x, Ks {y : Measure D | x + y ∈ A} ∂νU =
          ∫⁻ y, νU {x : Measure D | x + y ∈ A} ∂Ks := by
        have h1 : νU.prod Ks {p : Measure D × Measure D | p.1 + p.2 ∈ A} =
            ∫⁻ x, Ks {y : Measure D | x + y ∈ A} ∂νU :=
          Measure.prod_apply (μ := νU) (ν := Ks) hset
        have h2 : νU.prod Ks {p : Measure D × Measure D | p.1 + p.2 ∈ A} =
            ∫⁻ y, νU {x : Measure D | x + y ∈ A} ∂Ks :=
          Measure.prod_apply_symm (μ := νU) (ν := Ks) hset
        exact h1.symm.trans h2
      have hνU_bound : ∀ y : Measure D, νU {x : Measure D | x + y ∈ A} ≤
          Ki {x : Measure D | x + y ∈ A} + Ci := by
        intro y
        let Cy : Set (Measure D) := {x : Measure D | x + y ∈ A}
        have hCy : MeasurableSet Cy := (measurable_id.add measurable_const) ha
        have h1 : νU Cy = (P.map (X i)) {z : D | q z ∈ Cy} := by
          have hpre : MeasurableSet (q ⁻¹' Cy) := hCy.preimage hq
          change (P.map U) Cy = (P.map (X i)) (q ⁻¹' Cy)
          rw [Measure.map_apply hU hCy, Measure.map_apply (hm i) hpre]
          rfl
        calc νU {x : Measure D | x + y ∈ A} = νU Cy := rfl
          _ = (P.map (X i)) {z : D | q z ∈ Cy} := h1
          _ ≤ poissonKernel D ((P.map (X i)).restrict B) Cy + (P.map (X i) B) ^ 2 :=
              one_arrival hb (P.map (X i)) hCy
          _ = Ki {x : Measure D | x + y ∈ A} + Ci := rfl
      have hKconv : ∫⁻ y, Ki {x : Measure D | x + y ∈ A} ∂Ks =
          poissonKernel D (αi + αs) A := by
        have h1 : (Ki.prod Ks) {p : Measure D × Measure D | p.1 + p.2 ∈ A} =
            ∫⁻ y, Ki {x : Measure D | x + y ∈ A} ∂Ks :=
          Measure.prod_apply_symm (μ := Ki) (ν := Ks) hset
        rw [← h1]
        exact poissonKernel_prod_add ha
      have hI_bound : I ≤ poissonKernel D (αi + αs) A + Ci + Cs := by
        calc I ≤ ∫⁻ x, (Ks {y : Measure D | x + y ∈ A} + Cs) ∂νU := hI_le1
          _ = (∫⁻ x, Ks {y : Measure D | x + y ∈ A} ∂νU) + Cs := by
              rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
          _ = (∫⁻ y, νU {x : Measure D | x + y ∈ A} ∂Ks) + Cs := by rw [hswap]
          _ ≤ (∫⁻ y, (Ki {x : Measure D | x + y ∈ A} + Ci) ∂Ks) + Cs := by
              exact add_le_add_left (lintegral_mono hνU_bound) Cs
          _ = (∫⁻ y, Ki {x : Measure D | x + y ∈ A} ∂Ks) + Ci + Cs := by
              rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
                add_assoc]
          _ = poissonKernel D (αi + αs) A + Ci + Cs := by rw [hKconv]
      have hα_insert : (∑ j ∈ insert i s, (P.map (X j)).restrict B) = αi + αs := by
        simp [αi, αs, Finset.sum_insert hi_notin]
      have hC_insert : (∑ j ∈ insert i s, (P.map (X j) B) ^ 2) = Ci + Cs := by
        simp [Ci, Cs, Finset.sum_insert hi_notin]
      calc P {ω | (∑ j ∈ insert i s, (Measure.dirac (X j ω)).restrict B) ∈ A}
          = P {ω | U ω + V ω ∈ A} := by
            congr 1
            ext ω
            simp [U, V, Y, q, Finset.sum_insert hi_notin]
        _ = I := hI_eq
        _ ≤ poissonKernel D (αi + αs) A + Ci + Cs := hI_bound
        _ = poissonKernel D (∑ j ∈ insert i s, (P.map (X j)).restrict B) A +
              ∑ j ∈ insert i s, (P.map (X j) B) ^ 2 := by
            rw [hα_insert, hC_insert, add_assoc]

end Kallenberg.Internal.ParticleSystems.SingleArrival
