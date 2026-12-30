/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsSequence
public import Kallenberg.Internal.Exchangeability.UniformFamilyChecks

/-! # Auxiliary results: Two counterexamples on coding functions

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.CodingFunctions`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace Kallenberg.Internal.Exchangeability

/-- The midpoint of the unit interval. -/
private noncomputable def half : I := ⟨(1 : ℝ) / 2, by norm_num⟩

/-- The map `a ↦ |2 a - 1|` on the unit interval. -/
private noncomputable def fold (a : I) : I :=
  ⟨|2 * (a : ℝ) - 1|, by
    constructor
    · exact abs_nonneg _
    · have ha0 : (0 : ℝ) ≤ (a : ℝ) := a.2.1
      have ha1 : (a : ℝ) ≤ 1 := a.2.2
      exact abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma measurable_fold : Measurable fold := by
  unfold fold
  apply Measurable.subtype_mk
  fun_prop

private lemma fold_symm (a : I) : fold (unitInterval.symm a) = fold a := by
  apply Subtype.ext
  simp only [fold, unitInterval.coe_symm_eq, Subtype.coe_mk]
  have h : 2 * (1 - (a : ℝ)) - 1 = -(2 * (a : ℝ) - 1) := by ring
  rw [h, abs_neg]

private lemma measurePreserving_fold : MeasurePreserving fold volume volume := by
  refine ⟨measurable_fold, ?_⟩
  symm
  refine Measure.ext_of_Iic volume (volume.map fold) ?_
  intro c
  rw [Measure.map_apply measurable_fold measurableSet_Iic]
  let lo : I := ⟨(1 - (c : ℝ)) / 2, by constructor <;> linarith [c.2.1, c.2.2]⟩
  let hi : I := ⟨(1 + (c : ℝ)) / 2, by constructor <;> linarith [c.2.1, c.2.2]⟩
  have hset : fold ⁻¹' Set.Iic c = Set.Icc lo hi := by
    ext a
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Icc, fold]
    constructor
    · intro h
      have h' : |2 * (a : ℝ) - 1| ≤ (c : ℝ) := h
      have hle := abs_le.mp h'
      constructor
      · change (1 - (c : ℝ)) / 2 ≤ (a : ℝ)
        linarith
      · change (a : ℝ) ≤ (1 + (c : ℝ)) / 2
        linarith
    · rintro ⟨h1, h2⟩
      change |2 * (a : ℝ) - 1| ≤ (c : ℝ)
      have h1' : (1 - (c : ℝ)) / 2 ≤ (a : ℝ) := h1
      have h2' : (a : ℝ) ≤ (1 + (c : ℝ)) / 2 := h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hset, unitInterval.volume_Icc, unitInterval.volume_Iic]
  congr 1
  dsimp [lo, hi]
  ring

private noncomputable def coordSymm (z : ℕ → I) : ℕ → I := fun i => unitInterval.symm (z i)

private lemma measurable_coordSymm : Measurable coordSymm := by
  rw [measurable_pi_iff]
  intro i
  exact unitInterval.measurable_symm.comp (measurable_pi_apply i)

private lemma map_coordSymm_infinitePi :
    (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)).map coordSymm =
      Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I) := by
  unfold coordSymm
  rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ => (volume : Measure I))
    (f := fun _ (x : I) => unitInterval.symm x)
    (fun _ => unitInterval.measurable_symm)]
  simp only [unitInterval.measurePreserving_symm.map_eq]

private noncomputable def switchTail (p : I × (ℕ → I)) : I × (ℕ → I) :=
  (p.1, if p.1 < half then p.2 else coordSymm p.2)

private lemma measurePreserving_switchTail :
    MeasurePreserving switchTail
      ((volume : Measure I).prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)))
      ((volume : Measure I).prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))) := by
  let ν : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)
  let g : I → (ℕ → I) → (ℕ → I) := fun a z => if a < half then z else coordSymm z
  have hgm : Measurable (Function.uncurry g) := by
    have hm : Measurable (fun p : I × (ℕ → I) =>
        if p.1 < half then p.2 else coordSymm p.2) :=
      Measurable.ite (measurableSet_lt measurable_fst measurable_const)
        measurable_snd (measurable_coordSymm.comp measurable_snd)
    change Measurable (fun p : I × (ℕ → I) =>
      if p.1 < half then p.2 else coordSymm p.2)
    exact hm
  have hg : ∀ᵐ a ∂(volume : Measure I), Measure.map (g a) ν = ν := by
    refine ae_of_all _ ?_
    intro a
    by_cases ha : a < half
    · have hgfun : g a = id := by
        funext z
        simp [g, ha]
      rw [hgfun, Measure.map_id]
    · have hgfun : g a = coordSymm := by
        funext z
        simp [g, ha]
      rw [hgfun]
      exact map_coordSymm_infinitePi
  exact MeasurePreserving.skew_product (μc := ν) (μd := ν)
    (MeasurePreserving.id (volume : Measure I)) hgm hg

private noncomputable def codingId : I × I → I × I := id

private noncomputable def codingSwitch (p : I × I) : I × I :=
  if p.1 < half then p else (p.1, unitInterval.symm p.2)

private lemma measurable_codingId : Measurable codingId := measurable_id

private lemma measurable_codingSwitch : Measurable codingSwitch := by
  unfold codingSwitch
  refine Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_id ?_
  exact measurable_fst.prodMk (unitInterval.measurable_symm.comp measurable_snd)

private noncomputable def codingFold (p : I × I) : I × I := (fold p.1, p.2)

private lemma measurable_codingFold : Measurable codingFold := by
  unfold codingFold
  exact (measurable_fold.comp measurable_fst).prodMk measurable_snd

private noncomputable def foldSecond (p : I × (ℕ → I)) : I × (ℕ → I) := (fold p.1, p.2)

private lemma measurePreserving_foldSecond :
    MeasurePreserving foldSecond
      ((volume : Measure I).prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)))
      ((volume : Measure I).prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))) := by
  have h := MeasurePreserving.prod measurePreserving_fold
    (MeasurePreserving.id (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)))
  have hfun : Prod.map fold id = foldSecond := by
    funext p
    rfl
  rw [hfun] at h
  exact h

private lemma symm_eq_self_iff (a : I) :
    unitInterval.symm a = a ↔ a = half := by
  constructor
  · intro h
    apply Subtype.ext
    have h' : (1 : ℝ) - (a : ℝ) = (a : ℝ) := congrArg Subtype.val h
    have : (a : ℝ) = 1 / 2 := by linarith
    simpa [half] using this
  · intro h
    rw [h]
    apply Subtype.ext
    norm_num [half]

private lemma volume_Ici_half : (volume : Measure I) (Set.Ici half) = (1 / 2 : ℝ≥0∞) := by
  rw [unitInterval.volume_Ici]
  norm_num [half]
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

private lemma volume_Iio_half : (volume : Measure I) (Set.Iio half) = (1 / 2 : ℝ≥0∞) := by
  rw [unitInterval.volume_Iio]
  norm_num [half]
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

private lemma false_of_ae_eq_half (h : ∀ᵐ a ∂(volume : Measure I), a = half) : False := by
  have hcompl_zero : (volume : Measure I) {a : I | a ≠ half} = 0 := by
    rw [ae_iff] at h
    exact h
  have hmeas_ne : MeasurableSet {a : I | a ≠ half} := measurableSet_eq.compl
  have hsingleton_one : (volume : Measure I) ({half} : Set I) = 1 := by
    have hcomplset : ({half} : Set I) = {a : I | a ≠ half}ᶜ := by
      ext a
      simp
    rw [hcomplset, measure_compl hmeas_ne (measure_ne_top volume _)]
    simp [hcompl_zero]
  have hsingleton_zero : (volume : Measure I) ({half} : Set I) = 0 :=
    measure_singleton half
  rw [hsingleton_zero] at hsingleton_one
  norm_num at hsingleton_one

private lemma identDistrib_of_switchTail {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {α : Ω → I} {ξ : ℕ → Ω → I}
    (hU : IsUniformFamily (fun o : Option ℕ ↦ o.elim α ξ) P) :
    IdentDistrib (fun ω i ↦ codingId (α ω, ξ i ω))
      (fun ω i ↦ codingSwitch (α ω, ξ i ω)) P P := by
  classical
  let ν : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)
  let μ : Measure (I × (ℕ → I)) := (volume : Measure I).prod ν
  have hpair : HasLaw (fun ω => (α ω, fun i => ξ i ω)) μ P :=
    hasLaw_prodMk_of_isUniformFamily hU
  let Hf : I × (ℕ → I) → (ℕ → I × I) := fun p i => codingId (p.1, p.2 i)
  let Hg : I × (ℕ → I) → (ℕ → I × I) := fun p i => codingSwitch (p.1, p.2 i)
  have hHf_meas : Measurable Hf := by
    rw [measurable_pi_iff]
    intro i
    exact measurable_codingId.comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hΦ_meas : Measurable switchTail := measurePreserving_switchTail.measurable
  have hHg_eq : Hg = Hf ∘ switchTail := by
    funext p i
    simp only [Hg, Hf, Function.comp_apply, switchTail]
    dsimp [codingId, codingSwitch, coordSymm]
    split_ifs <;> rfl
  have hHg_meas : Measurable Hg := by
    rw [hHg_eq]
    exact hHf_meas.comp hΦ_meas
  have hα_meas : Measurable α := hU.measurable none
  have hξ_meas : ∀ i, Measurable (ξ i) := fun i => hU.measurable (some i)
  have hpair_meas : Measurable (fun ω => (α ω, fun i => ξ i ω)) :=
    hα_meas.prodMk (measurable_pi_iff.mpr hξ_meas)
  have hmapf : Measure.map (fun ω i => codingId (α ω, ξ i ω)) P = μ.map Hf := by
    rw [← hpair.map_eq, Measure.map_map hHf_meas hpair_meas]
    rfl
  have hmapg : Measure.map (fun ω i => codingSwitch (α ω, ξ i ω)) P = μ.map Hf := by
    calc
      Measure.map (fun ω i => codingSwitch (α ω, ξ i ω)) P
          = Measure.map (Hg ∘ (fun ω => (α ω, fun i => ξ i ω))) P := rfl
      _ = (Measure.map (fun ω => (α ω, fun i => ξ i ω)) P).map Hg := by
          rw [Measure.map_map hHg_meas hpair_meas]
      _ = μ.map Hg := by rw [hpair.map_eq]
      _ = μ.map (Hf ∘ switchTail) := by rw [hHg_eq]
      _ = (μ.map switchTail).map Hf := by rw [Measure.map_map hHf_meas hΦ_meas]
      _ = μ.map Hf := by rw [measurePreserving_switchTail.map_eq]
  have hseq_meas_f : Measurable (fun ω i => codingId (α ω, ξ i ω)) := by
    rw [measurable_pi_iff]
    intro i
    exact measurable_codingId.comp (hα_meas.prodMk (hξ_meas i))
  have hseq_meas_g : Measurable (fun ω i => codingSwitch (α ω, ξ i ω)) := by
    rw [measurable_pi_iff]
    intro i
    exact measurable_codingSwitch.comp (hα_meas.prodMk (hξ_meas i))
  exact ⟨hseq_meas_f.aemeasurable, hseq_meas_g.aemeasurable, hmapf.trans hmapg.symm⟩

private lemma identDistrib_of_foldSecond {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {α : Ω → I} {ξ : ℕ → Ω → I}
    (hU : IsUniformFamily (fun o : Option ℕ ↦ o.elim α ξ) P) :
    IdentDistrib (fun ω i ↦ codingId (α ω, ξ i ω))
      (fun ω i ↦ codingFold (α ω, ξ i ω)) P P := by
  classical
  let ν : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)
  let μ : Measure (I × (ℕ → I)) := (volume : Measure I).prod ν
  have hpair : HasLaw (fun ω => (α ω, fun i => ξ i ω)) μ P :=
    hasLaw_prodMk_of_isUniformFamily hU
  let Hf : I × (ℕ → I) → (ℕ → I × I) := fun p i => codingId (p.1, p.2 i)
  let Hg : I × (ℕ → I) → (ℕ → I × I) := fun p i => codingFold (p.1, p.2 i)
  have hHf_meas : Measurable Hf := by
    rw [measurable_pi_iff]
    intro i
    exact measurable_codingId.comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hΦ_meas : Measurable foldSecond := measurePreserving_foldSecond.measurable
  have hHg_eq : Hg = Hf ∘ foldSecond := by
    funext p i
    simp only [Hg, Hf, Function.comp_apply, foldSecond]
    dsimp [codingId, codingFold]
  have hHg_meas : Measurable Hg := by
    rw [hHg_eq]
    exact hHf_meas.comp hΦ_meas
  have hα_meas : Measurable α := hU.measurable none
  have hξ_meas : ∀ i, Measurable (ξ i) := fun i => hU.measurable (some i)
  have hpair_meas : Measurable (fun ω => (α ω, fun i => ξ i ω)) :=
    hα_meas.prodMk (measurable_pi_iff.mpr hξ_meas)
  have hmapf : Measure.map (fun ω i => codingId (α ω, ξ i ω)) P = μ.map Hf := by
    rw [← hpair.map_eq, Measure.map_map hHf_meas hpair_meas]
    rfl
  have hmapg : Measure.map (fun ω i => codingFold (α ω, ξ i ω)) P = μ.map Hf := by
    calc
      Measure.map (fun ω i => codingFold (α ω, ξ i ω)) P
          = Measure.map (Hg ∘ (fun ω => (α ω, fun i => ξ i ω))) P := rfl
      _ = (Measure.map (fun ω => (α ω, fun i => ξ i ω)) P).map Hg := by
          rw [Measure.map_map hHg_meas hpair_meas]
      _ = μ.map Hg := by rw [hpair.map_eq]
      _ = μ.map (Hf ∘ foldSecond) := by rw [hHg_eq]
      _ = (μ.map foldSecond).map Hf := by rw [Measure.map_map hHf_meas hΦ_meas]
      _ = μ.map Hf := by rw [measurePreserving_foldSecond.map_eq]
  have hseq_meas_f : Measurable (fun ω i => codingId (α ω, ξ i ω)) := by
    rw [measurable_pi_iff]
    intro i
    exact measurable_codingId.comp (hα_meas.prodMk (hξ_meas i))
  have hseq_meas_g : Measurable (fun ω i => codingFold (α ω, ξ i ω)) := by
    rw [measurable_pi_iff]
    intro i
    exact measurable_codingFold.comp (hα_meas.prodMk (hξ_meas i))
  exact ⟨hseq_meas_f.aemeasurable, hseq_meas_g.aemeasurable, hmapf.trans hmapg.symm⟩

private lemma not_exists_switchTail {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {α : Ω → I} {ξ : ℕ → Ω → I}
    (hU : IsUniformFamily (fun o : Option ℕ ↦ o.elim α ξ) P) :
    ¬ ∃ T T' U U' : I → I, MeasurePreserving T volume volume ∧ MeasurePreserving T' volume volume ∧
      MeasurePreserving U volume volume ∧ MeasurePreserving U' volume volume ∧
        ∀ i, ∀ᵐ ω ∂P,
          codingId (T (α ω), U (ξ i ω)) = codingSwitch (T' (α ω), U' (ξ i ω)) := by
  rintro ⟨T, T', U, U', hT, hT', hUmp, hU'mp, hEq⟩
  have hα_meas : Measurable α := hU.measurable none
  have hα_law : HasLaw α volume P := hU.hasLaw none
  have hξ0_meas : Measurable (ξ 0) := hU.measurable (some 0)
  have hξ0_law : HasLaw (ξ 0) volume P := hU.hasLaw (some 0)
  have h0 : ∀ᵐ ω ∂P,
      codingId (T (α ω), U (ξ 0 ω)) = codingSwitch (T' (α ω), U' (ξ 0 ω)) := hEq 0
  have hT'α_meas : Measurable (fun ω => T' (α ω)) := hT'.measurable.comp hα_meas
  have hTα_law : HasLaw (fun ω => T' (α ω)) volume P := hT'.fun_comp_hasLaw hα_law
  have hUξ0_meas : Measurable (fun ω => U (ξ 0 ω)) := hUmp.measurable.comp hξ0_meas
  have hU'ξ0_meas : Measurable (fun ω => U' (ξ 0 ω)) := hU'mp.measurable.comp hξ0_meas
  have hpairU_meas : Measurable (fun ω => (U (ξ 0 ω), U' (ξ 0 ω))) :=
    hUξ0_meas.prodMk hU'ξ0_meas
  have hUV_meas : Measurable (fun x : I => (U x, U' x)) :=
    hUmp.measurable.prodMk hU'mp.measurable
  let B : Set Ω := (fun ω => T' (α ω)) ⁻¹' Set.Ici half
  let E_same : Set Ω := (fun ω => (U (ξ 0 ω), U' (ξ 0 ω))) ⁻¹'
    {p : I × I | p.1 = p.2}
  let E_symm : Set Ω := (fun ω => (U (ξ 0 ω), U' (ξ 0 ω))) ⁻¹'
    {p : I × I | p.1 = unitInterval.symm p.2}
  have hSB : MeasurableSet (Set.Ici half : Set I) := measurableSet_Ici
  have hSsame : MeasurableSet ({p : I × I | p.1 = p.2} : Set (I × I)) :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hSsymm : MeasurableSet ({p : I × I | p.1 = unitInterval.symm p.2} : Set (I × I)) :=
    measurableSet_eq_fun measurable_fst (unitInterval.measurable_symm.comp measurable_snd)
  have hα_indep_ξ0 : IndepFun α (ξ 0) P := by
    simpa using hU.iIndepFun.indepFun (i := none) (j := some 0) (by simp)
  have hInd : IndepFun (fun ω => T' (α ω)) (fun ω => (U (ξ 0 ω), U' (ξ 0 ω))) P := by
    simpa [Function.comp_def] using
      hα_indep_ξ0.comp hT'.measurable hUV_meas
  have hBranch_hi : ∀ᵐ ω ∂P, ω ∈ B → ω ∈ E_symm := by
    filter_upwards [h0] with ω hω hB
    have hnot : ¬ T' (α ω) < half := not_lt.mpr hB
    have hsecond := congrArg Prod.snd hω
    simp only [codingId, codingSwitch, hnot, ↓reduceIte, id_eq] at hsecond
    simpa [E_symm] using hsecond
  have hBranch_lo : ∀ᵐ ω ∂P, ω ∉ B → ω ∈ E_same := by
    filter_upwards [h0] with ω hω hB
    have hlt : T' (α ω) < half := not_le.mp (by simpa [B] using hB)
    have hsecond := congrArg Prod.snd hω
    simp only [codingId, codingSwitch, hlt, ↓reduceIte, id_eq] at hsecond
    simpa [E_same] using hsecond
  have hnull_symm : P (B ∩ E_symmᶜ) = 0 := by
    have hae : ∀ᵐ ω ∂P, ω ∉ B ∩ E_symmᶜ := by
      filter_upwards [hBranch_hi] with ω hω hmem
      exact hmem.2 (hω hmem.1)
    rw [show B ∩ E_symmᶜ = {ω | ¬ (ω ∉ B ∩ E_symmᶜ)} by ext ω; simp]
    exact (ae_iff (μ := P) (p := fun ω => ω ∉ B ∩ E_symmᶜ)).mp hae
  have hnull_same : P (Bᶜ ∩ E_sameᶜ) = 0 := by
    have hae : ∀ᵐ ω ∂P, ω ∉ Bᶜ ∩ E_sameᶜ := by
      filter_upwards [hBranch_lo] with ω hω hmem
      exact hmem.2 (hω hmem.1)
    rw [show Bᶜ ∩ E_sameᶜ = {ω | ¬ (ω ∉ Bᶜ ∩ E_sameᶜ)} by ext ω; simp]
    exact (ae_iff (μ := P) (p := fun ω => ω ∉ Bᶜ ∩ E_sameᶜ)).mp hae
  have hB_eq : P B = (1 / 2 : ℝ≥0∞) := by
    have h := hTα_law.measure_eq (p := fun a => half ≤ a) measurableSet_Ici
    change P {ω | half ≤ T' (α ω)} = (1 / 2 : ℝ≥0∞)
    exact h.trans volume_Ici_half
  have hBc_eq : P Bᶜ = (1 / 2 : ℝ≥0∞) := by
    have h := hTα_law.measure_eq (p := fun a => a < half) measurableSet_Iio
    have hBc : Bᶜ = {ω | T' (α ω) < half} := by
      ext ω
      simp [B, not_le]
    rw [hBc]
    exact h.trans volume_Iio_half
  have hB_ne : P B ≠ 0 := by rw [hB_eq]; norm_num
  have hBc_ne : P Bᶜ ≠ 0 := by rw [hBc_eq]; norm_num
  have hsymm_prod : P (B ∩ E_symmᶜ) = P B * P E_symmᶜ := by
    have h := hInd.measure_inter_preimage_eq_mul (Set.Ici half)
      ({p : I × I | p.1 = unitInterval.symm p.2}ᶜ) hSB hSsymm.compl
    rw [Set.preimage_compl] at h
    exact h
  have hsame_prod : P (Bᶜ ∩ E_sameᶜ) = P Bᶜ * P E_sameᶜ := by
    have h := hInd.measure_inter_preimage_eq_mul (Set.Ici half)ᶜ
      ({p : I × I | p.1 = p.2}ᶜ) hSB.compl hSsame.compl
    rw [Set.preimage_compl, Set.preimage_compl] at h
    exact h
  have hE_symm_compl_zero : P E_symmᶜ = 0 := by
    have hprod : P B * P E_symmᶜ = 0 := by rw [← hsymm_prod, hnull_symm]
    rcases mul_eq_zero.mp hprod with hB0 | hE
    · exact absurd hB0 hB_ne
    · exact hE
  have hE_same_compl_zero : P E_sameᶜ = 0 := by
    have hprod : P Bᶜ * P E_sameᶜ = 0 := by rw [← hsame_prod, hnull_same]
    rcases mul_eq_zero.mp hprod with hB0 | hE
    · exact absurd hB0 hBc_ne
    · exact hE
  have hE_symm_ae : ∀ᵐ ω ∂P, U (ξ 0 ω) = unitInterval.symm (U' (ξ 0 ω)) := by
    rw [ae_iff]
    convert hE_symm_compl_zero using 2
    ext ω
    simp [E_symm]
  have hE_same_ae : ∀ᵐ ω ∂P, U (ξ 0 ω) = U' (ξ 0 ω) := by
    rw [ae_iff]
    convert hE_same_compl_zero using 2
    ext ω
    simp [E_same]
  have hU'_half : ∀ᵐ ω ∂P, U' (ξ 0 ω) = half := by
    filter_upwards [hE_same_ae, hE_symm_ae] with ω hsame hsymm
    have hself : unitInterval.symm (U' (ξ 0 ω)) = U' (ξ 0 ω) :=
      (hsame.symm.trans hsymm).symm
    exact (symm_eq_self_iff _).mp hself
  have hU'ξ0_law : HasLaw (fun ω => U' (ξ 0 ω)) volume P := hU'mp.fun_comp_hasLaw hξ0_law
  have hvol_half_ae : ∀ᵐ a ∂(volume : Measure I), a = half :=
    (hU'ξ0_law.ae_iff (p := fun a => a = half)
      (measurableSet_setOfPred.mp measurableSet_eq)).mp hU'_half
  exact false_of_ae_eq_half hvol_half_ae

private lemma not_exists_foldSecond {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {α : Ω → I} {ξ : ℕ → Ω → I}
    (hU : IsUniformFamily (fun o : Option ℕ ↦ o.elim α ξ) P) :
    ¬ ∃ (T : I → I) (U : I × I → I),
      MeasurePreserving T volume volume ∧ IsFiberwiseMeasurePreserving U volume volume ∧
        ∀ i, ∀ᵐ ω ∂P,
          codingId (α ω, ξ i ω) = codingFold (T (α ω), U (α ω, ξ i ω)) := by
  rintro ⟨T, U, hT, _hUf, hEq⟩
  have hα_law : HasLaw α volume P := hU.hasLaw none
  have h0 := hEq 0
  have hα_eq : ∀ᵐ ω ∂P, fold (T (α ω)) = α ω := by
    filter_upwards [h0] with ω hω
    have hfst := congrArg Prod.fst hω
    simpa [codingId, codingFold] using hfst.symm
  have hTα_meas : Measurable (fun a : I => fold (T a)) := measurable_fold.comp hT.measurable
  have hE : ∀ᵐ a ∂(volume : Measure I), fold (T a) = a :=
    (hα_law.ae_iff (p := fun a => fold (T a) = a)
      (measurableSet_setOfPred.mp (measurableSet_eq_fun hTα_meas measurable_id))).mp hα_eq
  let D : Set I := {y : I | T (fold y) = y}
  have hD_meas : MeasurableSet D :=
    measurableSet_eq_fun (hT.measurable.comp measurable_fold) measurable_id
  have hTD : ∀ᵐ a ∂(volume : Measure I), T a ∈ D := by
    filter_upwards [hE] with a ha
    exact congrArg T ha
  have hDae : ∀ᵐ y ∂(volume : Measure I), y ∈ D := by
    have hmap : ∀ᵐ y ∂(volume.map T), y ∈ D :=
      (ae_map_iff hT.measurable.aemeasurable hD_meas).mpr hTD
    simpa [hT.map_eq] using hmap
  have hσDae : ∀ᵐ y ∂(volume : Measure I), unitInterval.symm y ∈ D :=
    unitInterval.measurePreserving_symm.quasiMeasurePreserving.ae hDae
  have hhalf_ae : ∀ᵐ y ∂(volume : Measure I), y = half := by
    filter_upwards [hDae, hσDae] with y hy hyσ
    have hfold : fold (unitInterval.symm y) = fold y := fold_symm y
    have hy_eq_σ : y = unitInterval.symm y := by
      calc
        y = T (fold y) := hy.symm
        _ = T (fold (unitInterval.symm y)) := by rw [hfold]
        _ = unitInterval.symm y := hyσ
    exact (symm_eq_self_iff y).mp hy_eq_σ.symm
  exact false_of_ae_eq_half hhalf_ae

/-- [kallenberg2021], footnote to Proposition 27.4: in (iii) it is not enough to consider
functions `U`, `U'` of the variable `ξ i` alone. -/
theorem exists_identDistrib_not_exists_measurePreserving {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {α : Ω → I} {ξ : ℕ → Ω → I}
    (hU : IsUniformFamily (fun o : Option ℕ ↦ o.elim α ξ) P) :
    ∃ f g : I × I → I × I, Measurable f ∧ Measurable g ∧
      IdentDistrib (fun ω i ↦ f (α ω, ξ i ω)) (fun ω i ↦ g (α ω, ξ i ω)) P P ∧
        ¬ ∃ T T' U U' : I → I, MeasurePreserving T volume volume ∧ MeasurePreserving T' volume volume ∧
          MeasurePreserving U volume volume ∧ MeasurePreserving U' volume volume ∧
            ∀ i, ∀ᵐ ω ∂P, f (T (α ω), U (ξ i ω)) = g (T' (α ω), U' (ξ i ω)) :=
  ⟨codingId, codingSwitch, measurable_codingId, measurable_codingSwitch,
    identDistrib_of_switchTail hU, not_exists_switchTail hU⟩

/-- [kallenberg2021], footnote to Proposition 27.4: (iv) does not follow from (ii) without the
additional variables `α'`, `ξ' i`. -/
theorem exists_identDistrib_not_exists_measurePreserving_isFiberwiseMeasurePreserving
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {α : Ω → I} {ξ : ℕ → Ω → I}
    (hU : IsUniformFamily (fun o : Option ℕ ↦ o.elim α ξ) P) :
    ∃ f g : I × I → I × I, Measurable f ∧ Measurable g ∧
      IdentDistrib (fun ω i ↦ f (α ω, ξ i ω)) (fun ω i ↦ g (α ω, ξ i ω)) P P ∧
        ¬ ∃ (T : I → I) (U : I × I → I), MeasurePreserving T volume volume ∧
          IsFiberwiseMeasurePreserving U volume volume ∧
            ∀ i, ∀ᵐ ω ∂P, f (α ω, ξ i ω) = g (T (α ω), U (α ω, ξ i ω)) :=
  ⟨codingId, codingFold, measurable_codingId, measurable_codingFold,
    identDistrib_of_foldSecond hU, not_exists_foldSecond hU⟩

end Kallenberg.Internal.Exchangeability
