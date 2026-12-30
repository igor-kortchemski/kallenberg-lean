/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.JumpProcess.Definitions
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.MeasurableSpace.NCard
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.ODE.ExistUnique

/-! # Auxiliary results: the law of the genealogical tree ([kallenberg2021] 13.16 (iii))

Lemmas for the proofs of the statements of `Kallenberg.JumpProcess.BinarySplitting`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.JumpProcess

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}

/-- The exponential law with rate `2` is a probability measure. -/
instance isProbabilityMeasure_expMeasure_two : IsProbabilityMeasure (expMeasure 2) :=
  isProbabilityMeasure_expMeasure (by norm_num)

/-! ### Memorylessness of the exponential law -/

/-- The exponential law with rate `2` as a density with respect to Lebesgue measure. -/
lemma expMeasure_two_eq_withDensity :
    expMeasure 2 = volume.withDensity (fun x : ℝ =>
      ENNReal.ofReal (if 0 ≤ x then 2 * Real.exp (-(2 * x)) else 0)) := by
  unfold expMeasure gammaMeasure gammaPDF
  congr 1
  funext x
  unfold gammaPDFReal
  simp [Real.Gamma_one, Real.rpow_one]

/-- The exponential law with rate `2` evaluated on a measurable set. -/
lemma expMeasure_two_apply_eq_lintegral {S : Set ℝ} (hS : MeasurableSet S) :
    expMeasure 2 S = ∫⁻ x in S, ENNReal.ofReal (if 0 ≤ x then 2 * Real.exp (-(2 * x)) else 0) := by
  rw [expMeasure_two_eq_withDensity]
  exact withDensity_apply _ hS

/-- Translation invariance of the Lebesgue integral on `ℝ`. -/
lemma lintegral_add_right_eq {g : ℝ → ℝ≥0∞} (hg : Measurable g) (c : ℝ) :
    ∫⁻ y, g (y + c) ∂volume = ∫⁻ x, g x ∂volume := by
  have hmeas : Measurable (fun y : ℝ => y + c) := measurable_id.add measurable_const
  rw [← lintegral_map hg hmeas, map_add_right_eq_self (volume : Measure ℝ) c]

/-- The exponential law with rate `2` gives mass `0` to `(-∞, 0]`. -/
lemma expMeasure_two_Iic_zero : expMeasure 2 (Set.Iic 0) = 0 := by
  rw [expMeasure_two_apply_eq_lintegral (measurableSet_Iic : MeasurableSet (Set.Iic (0:ℝ)))]
  have hU : Set.Iic (0:ℝ) = Set.Iio 0 ∪ {0} := by
    ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]
    exact ⟨fun h => h.lt_or_eq, fun h => by rcases h with h | rfl <;> linarith⟩
  rw [hU, lintegral_union (measurableSet_singleton (0:ℝ))]
  · have hmIio : MeasurableSet (Set.Iio (0:ℝ)) := measurableSet_Iio
    have h1 : ∫⁻ x in Set.Iio (0:ℝ), ENNReal.ofReal (if 0 ≤ x then 2 * Real.exp (-(2 * x)) else 0) = 0 := by
      have h := setLIntegral_congr_fun (μ := volume) hmIio
        (f := fun x => ENNReal.ofReal (if 0 ≤ x then 2 * Real.exp (-(2 * x)) else 0))
        (g := fun _ => (0 : ℝ≥0∞)) fun x hx => by
        simp only
        rw [ite_eq_right (not_le.mpr hx)]
        simp
      simpa using h
    have h2 : ∫⁻ x in ({0} : Set ℝ), ENNReal.ofReal (if 0 ≤ x then 2 * Real.exp (-(2 * x)) else 0) = 0 := by
      rw [lintegral_singleton]
      simp
    rw [h1, h2, add_zero]
  · simp [Set.disjoint_iff]

/-- Removing `(-∞, 0]` from a set does not change its mass under the exponential law with rate `2`.
-/
lemma expMeasure_two_inter_Ioi_zero {S : Set ℝ} (hS : MeasurableSet S) :
    expMeasure 2 (S ∩ Set.Ioi 0) = expMeasure 2 S := by
  have hdisj : Disjoint (S ∩ Set.Ioi 0) (S ∩ Set.Iic 0) := by
    rw [Set.disjoint_iff]
    rintro x ⟨⟨_, hx1⟩, ⟨_, hx2⟩⟩
    have hx1' : (0:ℝ) < x := by simpa using hx1
    have hx2' : x ≤ (0:ℝ) := by simpa using hx2
    exact absurd (lt_of_lt_of_le hx1' hx2') (lt_irrefl 0)
  have hS_eq : S = (S ∩ Set.Ioi 0) ∪ (S ∩ Set.Iic 0) := by
    ext x
    by_cases hx : 0 < x
    · simp [hx]
    · simp [hx, not_lt.1 hx]
  have h : expMeasure 2 S = expMeasure 2 (S ∩ Set.Ioi 0) := by
    nth_rw 1 [hS_eq]
    rw [measure_union hdisj (hS.inter (measurableSet_Iic : MeasurableSet (Set.Iic (0:ℝ))))]
    have hnull : expMeasure 2 (S ∩ Set.Iic 0) = 0 :=
      measure_mono_null Set.inter_subset_right expMeasure_two_Iic_zero
    rw [hnull, add_zero]
  exact h.symm

/-- Memorylessness of the exponential law with rate `2`. -/
lemma expMeasure_two_mem {c : ℝ} (hc : 0 ≤ c) {S : Set ℝ} (hS : MeasurableSet S) :
    expMeasure 2 {x : ℝ | c < x ∧ x - c ∈ S} =
      ENNReal.ofReal (Real.exp (-2 * c)) * expMeasure 2 S := by
  let g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (2 * Real.exp (-(2 * x)))
  have hg : Measurable g := by
    exact ENNReal.measurable_ofReal.comp
      ((measurable_const : Measurable fun _ : ℝ => (2:ℝ)).mul
        (Real.measurable_exp.comp (by fun_prop : Measurable fun x : ℝ => -(2 * x))))
  let T : Set ℝ := {x : ℝ | c < x ∧ x - c ∈ S}
  have hTmeas : MeasurableSet T := by
    have : T = Set.Ioi c ∩ (fun x : ℝ => x - c) ⁻¹' S := by
      ext x; simp [T, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_preimage]
    rw [this]
    exact (measurableSet_Ioi : MeasurableSet (Set.Ioi c)).inter
      (hS.preimage (measurable_id.sub measurable_const))
  have hTsub : T ⊆ Set.Ioi 0 := by
    intro x hx; exact lt_of_le_of_lt hc hx.1
  have hL : expMeasure 2 T = ∫⁻ x in T, g x := by
    rw [expMeasure_two_apply_eq_lintegral hTmeas]
    refine setLIntegral_congr_fun hTmeas fun x hx => ?_
    rw [ite_eq_left (le_of_lt (hTsub hx))]
  rw [hL]
  have hind : ∫⁻ x in T, g x = ∫⁻ y, (T.indicator g) (y + c) ∂volume := by
    rw [← lintegral_indicator hTmeas]
    exact (lintegral_add_right_eq (hg.indicator hTmeas) c).symm
  rw [hind]
  have hpt : (fun y : ℝ => (T.indicator g) (y + c)) =
      (S ∩ Set.Ioi 0).indicator (fun y => ENNReal.ofReal (Real.exp (-2 * c)) * g y) := by
    funext y
    by_cases hyS : y ∈ S ∩ Set.Ioi 0
    · have hy : 0 < y := hyS.2
      have hys : y ∈ S := hyS.1
      have hyT : y + c ∈ T := by
        refine ⟨by linarith, ?_⟩
        simpa using hys
      rw [Set.indicator_of_mem hyT, Set.indicator_of_mem hyS]
      change ENNReal.ofReal (2 * Real.exp (-(2 * (y + c)))) =
        ENNReal.ofReal (Real.exp (-2 * c)) * ENNReal.ofReal (2 * Real.exp (-(2 * y)))
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      rw [show -(2 * (y + c)) = -2 * c + -(2 * y) by ring, Real.exp_add]
      ring
    · have hnotT : y + c ∉ T := by
        intro h
        have hyS' : y ∈ S := by simpa using h.2
        have hy0 : 0 < y := by linarith [h.1]
        exact hyS ⟨hyS', hy0⟩
      rw [Set.indicator_of_notMem hnotT, Set.indicator_of_notMem hyS]
  rw [hpt, lintegral_indicator (hS.inter measurableSet_Ioi), lintegral_const_mul']
  · have hE : expMeasure 2 (S ∩ Set.Ioi 0) = ∫⁻ y in S ∩ Set.Ioi 0, g y := by
      rw [expMeasure_two_apply_eq_lintegral (hS.inter measurableSet_Ioi)]
      refine setLIntegral_congr_fun (hS.inter measurableSet_Ioi) fun y hy => ?_
      rw [ite_eq_left (le_of_lt hy.2)]
    rw [← expMeasure_two_inter_Ioi_zero hS, ← hE]
  · exact ENNReal.ofReal_ne_top

/-- The tail probability of the exponential law with rate `2`. -/
lemma expMeasure_two_Ioi (c : ℝ) (hc : 0 ≤ c) :
    expMeasure 2 (Set.Ioi c) = ENNReal.ofReal (Real.exp (-2 * c)) := by
  have := expMeasure_two_mem (S := Set.univ) hc MeasurableSet.univ
  simpa [Set.Ioi] using this

/-! ### Box uniqueness for finite products -/

/-- Two finite measures on a finite product that agree on boxes are equal. -/
lemma measure_eq_of_agree_boxes {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {μ ν : Measure (∀ i, X i)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (t : ∀ i, Set (X i)), (∀ i, MeasurableSet (t i)) →
      μ (Set.univ.pi t) = ν (Set.univ.pi t)) : μ = ν := by
  classical
  have h_univ : μ Set.univ = ν Set.univ := by
    have := h (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
    simpa using this
  ext s hs
  refine MeasurableSpace.induction_on_inter (C := fun s _ => μ s = ν s)
    (generateFrom_pi (α := X)).symm
    (IsPiSystem.pi (C := fun _ => {s : Set _ | MeasurableSet s})
      fun _ => MeasurableSpace.isPiSystem_measurableSet) ?_ ?_ ?_ ?_ s hs
  · simp
  · rintro _ ⟨t, ht, rfl⟩
    exact h t (by simpa using ht)
  · intro s hs ih
    rw [measure_compl hs (measure_ne_top μ _), measure_compl hs (measure_ne_top ν _), h_univ, ih]
  · intro f hdisj hf ih
    rw [measure_iUnion hdisj hf, measure_iUnion hdisj hf]
    exact tsum_congr fun i => ih i

/-- Two finite measures on an infinite product that agree on cylinders are equal. -/
lemma measure_eq_of_agree_cylinders {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {μ ν : Measure (∀ i, X i)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (s : Finset ι) {S : Set ((i : s) → X i)}, MeasurableSet S →
      μ (s.restrict ⁻¹' S) = ν (s.restrict ⁻¹' S)) : μ = ν := by
  classical
  have h_univ : μ Set.univ = ν Set.univ := by
    have := h ∅ (S := Set.univ) MeasurableSet.univ
    simpa using this
  ext s hs
  refine MeasurableSpace.induction_on_inter (C := fun s _ => μ s = ν s)
    (generateFrom_measurableCylinders (α := X)).symm
    isPiSystem_measurableCylinders ?_ ?_ ?_ ?_ s hs
  · simp
  · intro s hs
    obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders _).1 hs
    exact h I hS
  · intro s hs ih
    rw [measure_compl hs (measure_ne_top μ _), measure_compl hs (measure_ne_top ν _), h_univ, ih]
  · intro f hdisj hf ih
    rw [measure_iUnion hdisj hf, measure_iUnion hdisj hf]
    exact tsum_congr fun i => ih i

/-! ### Memorylessness in one coordinate of an i.i.d. product -/

/-- Memorylessness in the coordinate `[]` of an arbitrary i.i.d. product on `List Bool`. -/
lemma infinitePi_mem {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {head : X → ℝ} {shift : ℝ → X → X} (hhead : Measurable head) (hshift : ∀ c : ℝ, Measurable (shift c))
    {c : ℝ}
    (hmem : ∀ S, MeasurableSet S →
      μ {x | c < head x ∧ shift c x ∈ S} = ENNReal.ofReal (Real.exp (-2 * c)) * μ S)
    (htail : μ {x | c < head x} = ENNReal.ofReal (Real.exp (-2 * c))) :
    ((Measure.infinitePi (fun _ : List Bool => μ)).restrict {l : List Bool → X | c < head (l [])}).map
      (fun l (w : List Bool) => if w = [] then shift c (l []) else l w) =
    ENNReal.ofReal (Real.exp (-2 * c)) • (Measure.infinitePi (fun _ : List Bool => μ)) := by
  classical
  let μArr : Measure (List Bool → X) := Measure.infinitePi (fun _ : List Bool => μ)
  let sh : (List Bool → X) → (List Bool → X) := fun l w => if w = [] then shift c (l []) else l w
  let ν : Measure (List Bool → X) := (μArr.restrict {l | c < head (l [])}).map sh
  have hsh_meas : Measurable sh := by
    refine measurable_pi_iff.2 fun w => ?_
    change Measurable (fun l : List Bool → X => if w = [] then shift c (l []) else l w)
    by_cases hw : w = []
    · simp [hw]
      exact (hshift c).comp (measurable_pi_apply [])
    · simp [hw]
      exact measurable_pi_apply w
  have hagree : ∀ (s : Finset (List Bool)), ∀ (S : Set ((i : s) → X)), MeasurableSet S →
      ν (s.restrict ⁻¹' S) = (ENNReal.ofReal (Real.exp (-2 * c)) • μArr) (s.restrict ⁻¹' S) := by
    intro s
    let νs : Measure ((i : s) → X) := ν.map s.restrict
    let μs : Measure ((i : s) → X) := (ENNReal.ofReal (Real.exp (-2 * c)) • μArr).map s.restrict
    have hbox : ∀ (t : (i : s) → Set X), (∀ i, MeasurableSet (t i)) →
        νs (Set.univ.pi t) = μs (Set.univ.pi t) := by
      intro t ht
      let t' : List Bool → Set X := fun i => if h : i ∈ s then t ⟨i,h⟩ else Set.univ
      have ht' : ∀ i ∈ s, MeasurableSet (t' i) := fun i hi => by
        have : t' i = t ⟨i,hi⟩ := by simp [t', hi]
        rw [this]; exact ht ⟨i,hi⟩
      have hpi_meas : MeasurableSet (Set.univ.pi t) := MeasurableSet.univ_pi ht
      have hmapv : νs (Set.univ.pi t) = ν (s.restrict ⁻¹' (Set.univ.pi t)) :=
        Measure.map_apply (Finset.measurable_restrict s) hpi_meas
      have hmapm : μs (Set.univ.pi t) = (ENNReal.ofReal (Real.exp (-2 * c)) • μArr)
          (s.restrict ⁻¹' (Set.univ.pi t)) :=
        Measure.map_apply (Finset.measurable_restrict s) hpi_meas
      rw [hmapv, hmapm]
      have hcyl : s.restrict ⁻¹' (Set.univ.pi t) = Set.pi (s : Set (List Bool)) t' := by
        ext l
        simp only [Set.mem_preimage, Set.mem_univ, true_implies, Set.mem_pi, Finset.mem_coe,
          Finset.restrict_def]
        constructor
        · intro h i hi
          have h' := h ⟨i, hi⟩
          simpa [t', hi] using h'
        · intro h i
          have h' := h i.1 i.2
          simpa [t', i.2] using h'
      have hpre : ν (s.restrict ⁻¹' (Set.univ.pi t)) =
          μArr ({l | c < head (l [])} ∩ sh ⁻¹' (s.restrict ⁻¹' (Set.univ.pi t))) := by
        rw [Measure.map_apply hsh_meas (hpi_meas.preimage (Finset.measurable_restrict s)),
          Measure.restrict_apply (s := {l : List Bool → X | c < head (l [])})
            (t := sh ⁻¹' (s.restrict ⁻¹' Set.univ.pi t))
            ((hpi_meas.preimage (Finset.measurable_restrict s)).preimage hsh_meas)]
        exact congrArg μArr (Set.inter_comm _ _)
      rw [hpre, hcyl, Measure.smul_apply, smul_eq_mul]
      change (Measure.infinitePi (fun _ : List Bool => μ))
        ({l | c < head (l [])} ∩ sh ⁻¹' Set.pi (s : Set (List Bool)) t') =
        ENNReal.ofReal (Real.exp (-2 * c)) *
          (Measure.infinitePi (fun _ : List Bool => μ)) (Set.pi (s : Set (List Bool)) t')
      rw [Measure.infinitePi_pi (μ := fun _ : List Bool => μ) (s := s) (t := t') ht']
      by_cases hsin : ([] : List Bool) ∈ s
      · let s0 : Finset (List Bool) := s.erase []
        have hnot0 : ([] : List Bool) ∉ s0 := Finset.notMem_erase [] s
        have hs_eq : s = insert [] s0 := (Finset.insert_erase hsin).symm
        let T' : List Bool → Set X := fun i => if i = [] then {x : X | c < head x ∧ shift c x ∈ t' []} else t' i
        have hE : {l : List Bool → X | c < head (l [])} ∩
            sh ⁻¹' Set.pi ((s : Finset (List Bool)) : Set (List Bool)) t' =
            Set.pi (((insert [] s0 : Finset (List Bool))) : Set (List Bool)) T' := by
          ext l
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Finset.mem_coe,
            Set.mem_ofPred_eq, Finset.mem_insert]
          constructor
          · rintro ⟨hlc, hl⟩ i hi
            rcases hi with rfl | hi
            · simp only [T', ↓reduceIte]
              have h' : sh l [] ∈ t' [] := hl [] hsin
              simp only [sh, ↓reduceIte] at h'
              exact ⟨hlc, h'⟩
            · have hine : i ≠ [] := fun h0 => hnot0 (h0 ▸ hi)
              have hT'i : T' i = t' i := by simp [T', hine]
              rw [hT'i]
              have hi_s : i ∈ s := Finset.mem_of_mem_erase hi
              have h' : sh l i ∈ t' i := hl i hi_s
              simpa [sh, ite_eq_right hine] using h'
          · intro hl
            constructor
            · have h : l [] ∈ T' [] := hl [] (Or.inl rfl)
              have hT'0 : T' [] = {x : X | c < head x ∧ shift c x ∈ t' []} := by simp [T']
              rw [hT'0] at h
              exact h.1
            · intro i hi
              by_cases hi0 : i = []
              · subst hi0
                have h : l [] ∈ T' [] := hl [] (Or.inl rfl)
                have hT'0 : T' [] = {x : X | c < head x ∧ shift c x ∈ t' []} := by simp [T']
                rw [hT'0] at h
                simp only [sh, ↓reduceIte]
                exact h.2
              · have hi0_mem : i ∈ s0 :=
                  (Finset.mem_insert.1 (hs_eq ▸ hi)).resolve_left hi0
                have h : l i ∈ T' i := hl i (Or.inr hi0_mem)
                have hT'i : T' i = t' i := by simp [T', hi0]
                rw [hT'i] at h
                simp only [sh, ite_eq_right hi0]
                exact h
        rw [hE]
        change (Measure.infinitePi (fun _ : List Bool => μ))
          (Set.pi (((insert [] s0 : Finset (List Bool))) : Set (List Bool)) T') =
          ENNReal.ofReal (Real.exp (-2 * c)) * ∏ i ∈ s, μ (t' i)
        rw [Measure.infinitePi_pi (μ := fun _ : List Bool => μ) (s := insert [] s0) (t := T') (by
          intro i hi
          rw [Finset.mem_insert] at hi
          rcases hi with rfl | hi
          · have hT'0 : T' [] = {x : X | c < head x ∧ shift c x ∈ t' []} := by simp [T']
            rw [hT'0]
            exact (hhead measurableSet_Ioi).inter ((ht' [] hsin).preimage (hshift c))
          · have hine : i ≠ [] := fun h0 => hnot0 (h0 ▸ hi)
            have hT'i : T' i = t' i := by simp [T', hine]
            rw [hT'i]
            exact ht' i (Finset.mem_of_mem_erase hi))]
        rw [Finset.prod_insert hnot0]
        have hprod : ∏ i ∈ s0, μ (T' i) = ∏ i ∈ s0, μ (t' i) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hine : i ≠ [] := Finset.ne_of_mem_erase hi
          have hT'i : T' i = t' i := by simp [T', hine]
          rw [hT'i]
        rw [hprod]
        have hT'0 : T' [] = {x : X | c < head x ∧ shift c x ∈ t' []} := by simp [T']
        rw [hT'0, hmem (t' []) (ht' [] hsin)]
        have ht'0 : t' [] = t ⟨[], hsin⟩ := by simp [t', hsin]
        rw [ht'0]
        have hprod_s : ∏ i ∈ s, μ (t' i) = μ (t' []) * ∏ i ∈ s0, μ (t' i) := by
          conv_lhs => rw [hs_eq]
          rw [Finset.prod_insert hnot0]
        rw [hprod_s, ht'0]
        ring
      · let T' : List Bool → Set X := fun i => if i = [] then {x : X | c < head x} else t' i
        have hE : {l : List Bool → X | c < head (l [])} ∩
            sh ⁻¹' Set.pi ((s : Finset (List Bool)) : Set (List Bool)) t' =
            Set.pi ((insert [] s : Finset (List Bool)) : Set (List Bool)) T' := by
          ext l
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Finset.mem_coe,
            Finset.mem_insert, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨hlc, hl⟩ i hi
            rcases hi with rfl | hi
            · rw [show T' [] = {x : X | c < head x} by simp [T']]; exact hlc
            · have hine : i ≠ [] := fun h0 => hsin (h0 ▸ hi)
              have hT'i : T' i = t' i := by simp [T', hine]
              rw [hT'i]
              have h' : sh l i ∈ t' i := hl i hi
              simpa [sh, ite_eq_right hine] using h'
          · intro hl
            constructor
            · have h : l [] ∈ T' [] := hl [] (Or.inl rfl)
              have hT'0 : T' [] = {x : X | c < head x} := by simp [T']
              rw [hT'0] at h
              exact h
            · intro i hi
              have hine : i ≠ [] := fun h0 => hsin (h0 ▸ hi)
              have h : l i ∈ T' i := hl i (Or.inr hi)
              have hT'i : T' i = t' i := by simp [T', hine]
              rw [hT'i] at h
              simp only [sh, ite_eq_right hine]
              exact h
        rw [hE]
        change (Measure.infinitePi (fun _ : List Bool => μ))
          (Set.pi ((insert [] s : Finset (List Bool)) : Set (List Bool)) T') =
          ENNReal.ofReal (Real.exp (-2 * c)) * ∏ i ∈ s, μ (t' i)
        rw [Measure.infinitePi_pi (μ := fun _ : List Bool => μ) (s := insert [] s) (t := T') (by
          intro i hi
          rw [Finset.mem_insert] at hi
          rcases hi with rfl | hi
          · have hT'0 : T' [] = {x : X | c < head x} := by simp [T']
            rw [hT'0]
            exact hhead measurableSet_Ioi
          · have hine : i ≠ [] := fun h0 => hsin (h0 ▸ hi)
            have hT'i : T' i = t' i := by simp [T', hine]
            rw [hT'i]
            exact ht' i hi)]
        rw [Finset.prod_insert hsin]
        have hprod : ∏ i ∈ s, μ (T' i) = ∏ i ∈ s, μ (t' i) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hine : i ≠ [] := fun h0 => hsin (h0 ▸ hi)
          have hT'i : T' i = t' i := by simp [T', hine]
          rw [hT'i]
        rw [hprod]
        have hT'0 : T' [] = {x : X | c < head x} := by simp [T']
        rw [hT'0, htail]
    intro S hS
    have hmapv : ν (s.restrict ⁻¹' S) = νs S :=
      (Measure.map_apply (Finset.measurable_restrict s) hS).symm
    have hmapm : (ENNReal.ofReal (Real.exp (-2 * c)) • μArr) (s.restrict ⁻¹' S) = μs S :=
      (Measure.map_apply (Finset.measurable_restrict s) hS).symm
    rw [hmapv, hmapm]
    have hfinv : IsFiniteMeasure νs := by
      constructor
      rw [Measure.map_apply (Finset.measurable_restrict s) MeasurableSet.univ, Set.preimage_univ]
      have hνuniv : ν Set.univ = μArr {l : List Bool → X | c < head (l [])} := by
        rw [Measure.map_apply hsh_meas (MeasurableSet.univ : MeasurableSet Set.univ), Set.preimage_univ,
          Measure.restrict_apply (s := {l : List Bool → X | c < head (l [])}) (t := Set.univ)
            MeasurableSet.univ, Set.univ_inter]
      rw [hνuniv]
      exact measure_lt_top _ _
    have hfinm : IsFiniteMeasure μs := by
      constructor
      rw [Measure.map_apply (Finset.measurable_restrict s) MeasurableSet.univ, Set.preimage_univ,
        Measure.smul_apply, smul_eq_mul]
      have h1 : μArr Set.univ = 1 := by simp [μArr]
      rw [h1, mul_one]
      exact ENNReal.ofReal_lt_top
    have := hfinv
    have := hfinm
    exact congrArg (fun m : Measure ((i : s) → X) => m S)
      (measure_eq_of_agree_boxes hbox)
  have hfin_ν : IsFiniteMeasure ν := by
    constructor
    rw [Measure.map_apply hsh_meas (MeasurableSet.univ : MeasurableSet Set.univ), Set.preimage_univ,
      Measure.restrict_apply (s := {l : List Bool → X | c < head (l [])}) (t := Set.univ) MeasurableSet.univ,
      Set.univ_inter]
    exact measure_lt_top _ _
  have hfin_scaled : IsFiniteMeasure (ENNReal.ofReal (Real.exp (-2 * c)) • μArr) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  have := hfin_ν
  have := hfin_scaled
  exact measure_eq_of_agree_cylinders hagree

/-! ### The law of a tree -/

/-- The fair coin law on `Bool`. -/
noncomputable def fairCoin : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false

/-- The fair coin law is a probability measure. -/
instance isProbabilityMeasure_fairCoin : IsProbabilityMeasure fairCoin where
  measure_univ := by
    rw [fairCoin, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul, measure_univ, measure_univ]
    simpa using ENNReal.inv_two_add_inv_two

/-- The law at a single vertex of the tree: exponential life of rate `2` and a fair split. -/
noncomputable def pairLaw : Measure (ℝ × Bool) := (expMeasure 2).prod fairCoin

/-- The product law of a tree, indexed by `List Bool`. -/
noncomputable def treeLaw : Measure (List Bool → (ℝ × Bool)) :=
  Measure.infinitePi fun _ : List Bool => pairLaw

/-- The law of `D u` is the fair coin. -/
lemma hasLaw_split {h : IsCriticalSplitting L D P} (u : List Bool) :
    HasLaw (D u) fairCoin P := by
  classical
  refine ⟨(h.measurable_split u).aemeasurable, ?_⟩
  refine Measure.ext_of_singleton fun b => ?_
  cases b
  · simp only [Measure.map_apply (h.measurable_split u) (measurableSet_singleton false)]
    have hnot : P (D u ⁻¹' {false}) = P {ω | D u ω = true}ᶜ := by
      congr 1; ext ω; cases D u ω <;> simp
    have hmeas : MeasurableSet {ω | D u ω = true} :=
      h.measurable_split u (measurableSet_singleton true)
    rw [hnot, measure_compl hmeas (measure_ne_top _ _), measure_univ, h.measure_split u,
      show fairCoin {false} = (2 : ℝ≥0∞)⁻¹ by simp [fairCoin]]
    simp
  · simp only [Measure.map_apply (h.measurable_split u) (measurableSet_singleton true)]
    change P {ω | D u ω = true} = fairCoin {true}
    simp [fairCoin, h.measure_split u]

/-- The joint law of `(L u, D u)` is `pairLaw`. -/
lemma hasLaw_pair {h : IsCriticalSplitting L D P} (u : List Bool) :
    HasLaw (fun ω => (L u ω, D u ω)) pairLaw P := by
  have hind : IndepFun (L u) (D u) P :=
    h.indepFun.comp (measurable_pi_apply u) (measurable_pi_apply u)
  have hL := h.hasLaw_life u
  have hD := hasLaw_split (h := h) u
  exact (indepFun_iff_hasLaw_prodMk_prod hL hD).1 hind

/-- The pair law is a product of two probability measures. -/
instance isProbabilityMeasure_pairLaw : IsProbabilityMeasure pairLaw := by
  unfold pairLaw; infer_instance

/-- The product of two finite products is the finite product of products. -/
lemma map_prodArrow_pi_prod {ι : Type*} [Fintype ι] {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β)
    [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : ι => μ.prod ν).map
      (MeasurableEquiv.arrowProdEquivProdArrow α β ι) =
      (Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => ν) :=
  (measurePreserving_arrowProdEquivProdArrow α β ι (fun _ => μ) (fun _ => ν)).map_eq

/-- On a finite set `S` of words, the pairs `(L u, D u)` have the product law. -/
lemma hasLaw_pairs_finset {h : IsCriticalSplitting L D P} (S : Finset (List Bool)) :
    HasLaw (fun ω (u : S) => (L u.1 ω, D u.1 ω)) (Measure.pi fun _ : S => pairLaw) P := by
  classical
  have hL : HasLaw (fun ω (u : S) => L u.1 ω) (Measure.pi fun _ : S => expMeasure 2) P := by
    have hind : iIndepFun (fun u : S => fun ω => L u.1 ω) P :=
      h.iIndepFun_life.restrict S
    exact hind.hasLaw_pi (fun u : S => h.hasLaw_life u.1)
  have hD : HasLaw (fun ω (u : S) => D u.1 ω) (Measure.pi fun _ : S => fairCoin) P := by
    have hind : iIndepFun (fun u : S => fun ω => D u.1 ω) P :=
      h.iIndepFun_split.restrict S
    exact hind.hasLaw_pi (fun u : S => hasLaw_split (h := h) u.1)
  have hind : IndepFun (fun ω (u : S) => L u.1 ω) (fun ω (u : S) => D u.1 ω) P := by
    exact h.indepFun.comp
      (φ := fun f : List Bool → ℝ => fun u : S => f u.1)
      (ψ := fun f : List Bool → Bool => fun u : S => f u.1)
      (measurable_pi_iff.2 fun u => measurable_pi_apply u.1)
      (measurable_pi_iff.2 fun u => measurable_pi_apply u.1)
  have hpair : HasLaw (fun ω => ((fun u : S => L u.1 ω), (fun u : S => D u.1 ω)))
      ((Measure.pi fun _ : S => expMeasure 2).prod (Measure.pi fun _ : S => fairCoin)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hL hD).1 hind
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ Bool S
  have hQ : (Measure.pi fun _ : S => pairLaw).map e =
      (Measure.pi fun _ : S => expMeasure 2).prod (Measure.pi fun _ : S => fairCoin) :=
    map_prodArrow_pi_prod (expMeasure 2) fairCoin
  have hmL : Measurable fun ω (u : S) => L u.1 ω :=
    measurable_pi_iff.2 fun u => h.measurable_life u.1
  have hmD : Measurable fun ω (u : S) => D u.1 ω :=
    measurable_pi_iff.2 fun u => h.measurable_split u.1
  have hpair_meas : Measurable fun ω => ((fun u : S => L u.1 ω), (fun u : S => D u.1 ω)) :=
    hmL.prodMk hmD
  refine ⟨?_, ?_⟩
  · exact e.symm.measurable.comp_aemeasurable hpair.aemeasurable
  · have hcomp : (fun ω (u : S) => (L u.1 ω, D u.1 ω)) =
        e.symm ∘ (fun ω => ((fun u : S => L u.1 ω), (fun u : S => D u.1 ω))) := by
      funext ω u
      simp [e, MeasurableEquiv.arrowProdEquivProdArrow]
    rw [hcomp, ← Measure.map_map e.symm.measurable hpair_meas, hpair.map_eq]
    exact (MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq e.symm).2 hQ.symm

/-- The pairs `(L u, D u)` form an i.i.d. family. -/
lemma iIndepFun_pairs {h : IsCriticalSplitting L D P} :
    iIndepFun (fun u ω => (L u ω, D u ω)) P := by
  classical
  have hm : ∀ u : List Bool, Measurable fun ω => (L u ω, D u ω) :=
    fun u => (h.measurable_life u).prodMk (h.measurable_split u)
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
  have hfun : (fun u : List Bool => P.map fun ω => (L u ω, D u ω)) = fun _ => pairLaw := by
    funext u; exact (hasLaw_pair (h := h) u).map_eq
  rw [hfun]
  refine Measure.eq_infinitePi (μ := fun _ : List Bool => pairLaw) (ν := P.map fun ω u => (L u ω, D u ω)) ?_
  intro s t ht
  have hlaw := hasLaw_pairs_finset (h := h) s
  have hpre : (fun ω u => (L u ω, D u ω)) ⁻¹' Set.pi (s : Set (List Bool)) t =
      (fun ω (u : s) => (L u.1 ω, D u.1 ω)) ⁻¹'
        (Set.univ.pi fun u : s => t u.1) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_univ, true_implies]
    constructor
    · intro h u; exact h u.1 u.2
    · intro h i hi; exact h ⟨i, hi⟩
  have hpi_meas : MeasurableSet (Set.pi (s : Set (List Bool)) t) :=
    MeasurableSet.pi (Finset.countable_toSet s) (fun i _ => ht i)
  have hpi_s_meas : MeasurableSet (Set.univ.pi fun u : s => t u.1) :=
    MeasurableSet.univ_pi fun u => ht u.1
  rw [Measure.map_apply (measurable_pi_iff.2 hm) hpi_meas, hpre,
    ← Measure.map_apply (measurable_pi_iff.2 fun u : s => hm u.1) hpi_s_meas,
    hlaw.map_eq, Measure.pi_pi]
  exact Finset.prod_coe_sort s (fun u => pairLaw (t u))

/-- The full tree has law `treeLaw`. -/
lemma hasLaw_tree {h : IsCriticalSplitting L D P} :
    HasLaw (fun ω (u : List Bool) => (L u ω, D u ω)) treeLaw P := by
  have hind := iIndepFun_pairs (h := h)
  have hlaw := hind.hasLaw_infinitePi
    (μ := fun _ : List Bool => pairLaw) (fun u => hasLaw_pair (h := h) u)
    (by
      rw [aemeasurable_pi_iff]
      intro u
      exact (hasLaw_pair (h := h) u).aemeasurable)
  exact hlaw

/-- Memorylessness of `pairLaw` in its life coordinate. -/
lemma pairLaw_mem {c : ℝ} (hc : 0 ≤ c) {B : Set (ℝ × Bool)} (hB : MeasurableSet B) :
    pairLaw {p : ℝ × Bool | c < p.1 ∧ (p.1 - c, p.2) ∈ B} =
      ENNReal.ofReal (Real.exp (-2 * c)) * pairLaw B := by
  let sh : ℝ × Bool → ℝ × Bool := fun p => (p.1 - c, p.2)
  have hsh : Measurable sh := (measurable_fst.sub measurable_const).prodMk measurable_snd
  let ν : Measure (ℝ × Bool) := (pairLaw.restrict {p : ℝ × Bool | c < p.1}).map sh
  have hν : ν = ENNReal.ofReal (Real.exp (-2 * c)) • pairLaw := by
    refine Measure.ext_prod fun {A C} hA hC => ?_
    have hpre : sh ⁻¹' (A ×ˢ C) = {x : ℝ | x - c ∈ A} ×ˢ C := by
      ext p; simp [sh, Set.mem_prod, Set.mem_preimage]
    have hset : {p : ℝ × Bool | c < p.1} ∩ sh ⁻¹' (A ×ˢ C) =
        {x : ℝ | c < x ∧ x - c ∈ A} ×ˢ C := by
      ext p; simp [hpre, sh, Set.mem_prod, Set.mem_inter_iff, and_assoc]
    rw [show ν (A ×ˢ C) = pairLaw ({p : ℝ × Bool | c < p.1} ∩ sh ⁻¹' (A ×ˢ C)) by
      rw [Measure.map_apply hsh (hA.prod hC), Measure.restrict_apply ((hA.prod hC).preimage hsh)]
      exact congrArg pairLaw (Set.inter_comm _ _)]
    rw [hset, Measure.smul_apply, smul_eq_mul]
    unfold pairLaw
    rw [Measure.prod_prod, Measure.prod_prod, expMeasure_two_mem hc hA, mul_assoc]
  have hset : {p : ℝ × Bool | c < p.1 ∧ (p.1 - c, p.2) ∈ B} =
      sh ⁻¹' B ∩ {p : ℝ × Bool | c < p.1} := by
    ext p; simp [sh, Set.mem_inter_iff, Set.mem_preimage, and_comm]
  calc pairLaw {p : ℝ × Bool | c < p.1 ∧ (p.1 - c, p.2) ∈ B}
      = pairLaw (sh ⁻¹' B ∩ {p : ℝ × Bool | c < p.1}) := by rw [hset]
    _ = ν B := by
        rw [Measure.map_apply hsh hB, Measure.restrict_apply (hB.preimage hsh)]
    _ = ENNReal.ofReal (Real.exp (-2 * c)) * pairLaw B := by rw [hν, Measure.smul_apply, smul_eq_mul]

/-- The tail probability of `pairLaw`. -/
lemma pairLaw_tail {c : ℝ} (hc : 0 ≤ c) :
    pairLaw {p : ℝ × Bool | c < p.1} = ENNReal.ofReal (Real.exp (-2 * c)) := by
  have h := pairLaw_mem (B := Set.univ) hc MeasurableSet.univ
  have hset : {p : ℝ × Bool | c < p.1 ∧ (p.1 - c, p.2) ∈ Set.univ} =
      {p : ℝ × Bool | c < p.1} := by
    ext p; simp
  rw [hset] at h
  simpa using h

/-- Memorylessness in the coordinate `[]` of `treeLaw`. -/
lemma treeLaw_mem {c : ℝ} (hc : 0 ≤ c) :
    (treeLaw.restrict {l : List Bool → (ℝ × Bool) | c < (l []).1}).map
      (fun l (w : List Bool) => if w = [] then ((l []).1 - c, (l []).2) else l w) =
    ENNReal.ofReal (Real.exp (-2 * c)) • treeLaw := by
  have hhead : Measurable fun p : ℝ × Bool => p.1 := measurable_fst
  have hshift : ∀ c : ℝ, Measurable fun p : ℝ × Bool => (p.1 - c, p.2) :=
    fun c => (measurable_fst.sub measurable_const).prodMk measurable_snd
  have hmem : ∀ S : Set (ℝ × Bool), MeasurableSet S →
      pairLaw {x : ℝ × Bool | c < x.1 ∧ (x.1 - c, x.2) ∈ S} =
        ENNReal.ofReal (Real.exp (-2 * c)) * pairLaw S :=
    fun S hS => pairLaw_mem hc hS
  have htail : pairLaw {x : ℝ × Bool | c < x.1} = ENNReal.ofReal (Real.exp (-2 * c)) :=
    pairLaw_tail hc
  exact infinitePi_mem hhead hshift hmem htail

/-! ### Deterministic facts about the genealogical tree -/

/-- A tree is an array of life lengths and splitting flags, indexed by finite words. -/
abbrev Tree := List Bool → (ℝ × Bool)

/-- The life length of an individual in a tree. -/
def treeLife (t : Tree) (u : List Bool) : ℝ := (t u).1

/-- The splitting flag of an individual in a tree. -/
def treeSplit (t : Tree) (u : List Bool) : Bool := (t u).2

/-- The subtree rooted at `v`. -/
def subtree (v : List Bool) (t : Tree) : Tree := fun w => t (v ++ w)

/-- Shifting the head time of a tree by `c`. -/
def shiftHead (c : ℝ) (t : Tree) : Tree :=
  fun w => if w = [] then ((t []).1 - c, (t []).2) else t w

/-- The tree seen from an individual `v` alive at time `s`. -/
def treeShift (s : ℝ≥0) (v : List Bool) (t : Tree) : Tree :=
  shiftHead (s - birthTime (treeLife t) v) (subtree v t)

/-- The value of `treeShift` at the root. -/
lemma treeShift_nil (s : ℝ≥0) (v : List Bool) (t : Tree) :
    treeShift s v t [] = (birthTime (treeLife t) v + (t v).1 - s, (t v).2) := by
  simp [treeShift, shiftHead, subtree]
  ring

/-- The value of `treeShift` away from the root. -/
lemma treeShift_cons (s : ℝ≥0) (v : List Bool) (t : Tree) (b : Bool) (w : List Bool) :
    treeShift s v t (b :: w) = t (v ++ (b :: w)) := by
  simp [treeShift, shiftHead, subtree]

/-- The birth time of a concatenated word. -/
lemma birthTime_append (l : List Bool → ℝ) (u v : List Bool) :
    birthTime l (u ++ v) =
      birthTime l u + ∑ j ∈ Finset.range v.length, l (u ++ v.take j) := by
  unfold birthTime
  rw [List.length_append, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [List.take_append_of_le_length (le_of_lt (Finset.mem_range.1 hk))]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < v.length := Finset.mem_range.1 hj
    have htake : (u ++ v).take (u.length + j) = u ++ v.take j := by
      rw [List.take_append]
      simp
    rw [htake]

/-- Positive life lengths make birth times strictly increase along strict prefixes. -/
lemma birthTime_lt_of_prefix {l : List Bool → ℝ} (hl : ∀ u, 0 < l u) {u v : List Bool}
    (huv : u <+: v) (hne : u ≠ v) : birthTime l u + l u ≤ birthTime l v := by
  obtain ⟨v, rfl⟩ := huv
  have hvne : v ≠ [] := by
    intro h; apply hne; simp [h]
  have hnonempty : (Finset.range v.length).Nonempty :=
    ⟨0, Finset.mem_range.2 (Nat.pos_of_ne_zero (by simpa using hvne))⟩
  rw [birthTime_append]
  rw [add_le_add_iff_left]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 (Nat.pos_of_ne_zero (by simpa using hvne)))]
  have hterm : l (u ++ v.take 0) = l u := by simp
  rw [hterm]
  have hnonneg : 0 ≤ ∑ j ∈ (Finset.range v.length).erase 0, l (u ++ v.take j) :=
    Finset.sum_nonneg fun j hj => le_of_lt (hl _)
  linarith

/-- The alive set at a fixed time is prefix-free when all lives are positive. -/
lemma aliveAt_prefix_free {l : List Bool → ℝ} {d : List Bool → Bool} (hl : ∀ u, 0 < l u)
    {s : ℝ≥0} {u v : List Bool} (hu : u ∈ aliveAt l d s) (hv : v ∈ aliveAt l d s)
    (huv : u <+: v) : u = v := by
  by_contra hne
  have hle := birthTime_lt_of_prefix hl huv hne
  have h1 : (s : ℝ) < birthTime l u + l u := hu.2.2
  have h2 : birthTime l v ≤ (s : ℝ) := hv.2.1
  linarith

/-- The birth time of the root is `0`. -/
lemma birthTime_nil (l : List Bool → ℝ) : birthTime l [] = 0 := by
  simp [birthTime]

/-- Splitting off the first letter of a word in the birth time. -/
lemma birthTime_cons (l : List Bool → ℝ) (b : Bool) (w : List Bool) :
    birthTime l (b :: w) = l [] + birthTime (fun x => l (b :: x)) w := by
  unfold birthTime
  rw [List.length_cons, Finset.sum_range_succ']
  simp [List.take_succ_cons, add_comm]

end Kallenberg.Internal.JumpProcess
