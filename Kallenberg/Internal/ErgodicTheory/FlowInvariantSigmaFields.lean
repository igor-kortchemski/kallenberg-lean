/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.Internal.JumpProcess.Points
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Group.Action

/-! # Auxiliary results: almost and exactly invariant sets of a flow and of a group action

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.InvariantSets`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} [MeasurableSpace S]

/-- Translation invariance of Lebesgue measure on `ℝ≥0`, for preimages of arbitrary sets: for
`t : ℝ≥0` and `B : Set ℝ≥0`, the set `{s | s + t ∈ B}` has the same `lebesgueNNReal`-measure as
`B ∩ Set.Ici t`. -/
theorem lebesgueNNReal_preimage_add (t : ℝ≥0) (B : Set ℝ≥0) :
    lebesgueNNReal {s : ℝ≥0 | s + t ∈ B} = lebesgueNNReal (B ∩ Set.Ici t) := by
  have hme : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  simp only [lebesgueNNReal, hme.comap_apply]
  have himg : ((↑) : ℝ≥0 → ℝ) '' {s : ℝ≥0 | s + t ∈ B} =
      (fun x : ℝ => x + (t : ℝ)) ⁻¹' (((↑) : ℝ≥0 → ℝ) '' (B ∩ Set.Ici t)) := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s + t, ⟨hs, ?_⟩, by simp⟩
      rw [Set.mem_Ici]
      exact le_add_self
    · rintro ⟨y, ⟨hyB, hyt⟩, hyx⟩
      have hx0 : (0 : ℝ) ≤ x := by
        have : (t : ℝ) ≤ (y : ℝ) := NNReal.coe_le_coe.mpr hyt
        linarith
      let s : ℝ≥0 := ⟨x, hx0⟩
      have hst : s + t = y := by
        apply NNReal.coe_injective
        rw [NNReal.coe_add]
        change x + (t : ℝ) = (y : ℝ)
        rw [hyx]
      refine ⟨s, ?_, rfl⟩
      simpa [hst] using hyB
  rw [himg, measure_preimage_add_right]

/-- The tail `[n, ∞)` has infinite `lebesgueNNReal`-measure. -/
private theorem lebesgueNNReal_Ici (n : ℝ≥0) : lebesgueNNReal (Set.Ici n) = ∞ := by
  have hme : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  simp only [lebesgueNNReal, hme.comap_apply]
  have himg : ((↑) : ℝ≥0 → ℝ) '' Set.Ici n = Set.Ici (n : ℝ) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact NNReal.coe_le_coe.mpr hy
    · intro hx
      exact ⟨⟨x, n.coe_nonneg.trans hx⟩, NNReal.coe_le_coe.mp hx, rfl⟩
  rw [himg]
  exact Real.volume_Ici

/-- Check of `MeasurableSpace.jointAEInvariants`, and Lemma 25.4 for flows: for a measurable flow on
`ℝ₊` that preserves `μ`, every almost invariant set is almost everywhere equal to an exactly
invariant one, although the flow has uncountably many maps. -/
theorem jointAEInvariants_eq_completionWithin_of_isMeasurableFlow {T : ℝ≥0 → S → S} (hT : IsMeasurableFlow T) {μ : Measure S} [SFinite μ]
    (hμ : ∀ t, MeasurePreserving (T t) μ μ) :
    MeasurableSpace.jointAEInvariants T μ = μ.completionWithin (MeasurableSpace.jointInvariants T) inf_le_left := by
  have hSigma : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  apply MeasurableSpace.ext
  intro J
  change (MeasurableSet[MeasurableSpace.jointAEInvariants T μ] J ↔
    ∃ I, MeasurableSet[MeasurableSpace.jointInvariants T] I ∧ J =ᵐ[μ] I)
  constructor
  · intro hJ
    rcases hJ with ⟨hJ_null, hJ_ae⟩
    obtain ⟨J', hJJ', hJ'meas, hJ'eq⟩ := hJ_null.exists_measurable_superset_ae_eq
    have hJ'_ae : ∀ t, T t ⁻¹' J' =ᵐ[μ] J' := by
      intro t
      have h1 : T t ⁻¹' J' =ᵐ[μ] T t ⁻¹' J :=
        (hμ t).quasiMeasurePreserving.preimage_ae_eq hJ'eq
      exact h1.trans ((hJ_ae t).trans hJ'eq.symm)
    let A : ℕ → Set (S × ℝ≥0) := fun n => {p | (n : ℝ≥0) ≤ p.2 ∧ T p.2 p.1 ∉ J'}
    have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := by
      intro n
      have h1 : MeasurableSet {p : S × ℝ≥0 | T p.2 p.1 ∈ J'} :=
        hT.measurable_uncurry hJ'meas
      have h2 : MeasurableSet {p : S × ℝ≥0 | (n : ℝ≥0) ≤ p.2} :=
        measurableSet_le measurable_const measurable_snd
      exact h2.inter h1.compl
    let I : Set S :=
      {x : S | ∃ n : ℕ, lebesgueNNReal ((Prod.mk x) ⁻¹' A n) = 0}
    have hImeas : MeasurableSet I := by
      have hIeq : I = ⋃ n : ℕ, {x : S | lebesgueNNReal ((Prod.mk x) ⁻¹' A n) = 0} := by
        ext x
        simp [I]
      rw [hIeq]
      refine MeasurableSet.iUnion fun n => ?_
      exact (measurable_measure_prodMk_left (hA_meas n)) (measurableSet_singleton 0)
    have hIinv : ∀ t, T t ⁻¹' I = I := by
      intro t
      ext x
      change (∃ n : ℕ, lebesgueNNReal {s : ℝ≥0 | (n : ℝ≥0) ≤ s ∧ T s (T t x) ∉ J'} = 0) ↔
        (∃ n : ℕ, lebesgueNNReal {s : ℝ≥0 | (n : ℝ≥0) ≤ s ∧ T s x ∉ J'} = 0)
      constructor
      · rintro ⟨m, hm⟩
        obtain ⟨n, hn_gt⟩ := exists_nat_gt (m + t)
        have hn_ge : m + t ≤ (n : ℝ≥0) := le_of_lt hn_gt
        have hnt : t ≤ (n : ℝ≥0) := le_add_self.trans hn_ge
        refine ⟨n, ?_⟩
        let Bx : Set ℝ≥0 := {s : ℝ≥0 | (n : ℝ≥0) ≤ s ∧ T s x ∉ J'}
        have hBx_sub : Bx ⊆ Set.Ici t := fun s hs => hnt.trans hs.1
        have hsub : {u : ℝ≥0 | u + t ∈ Bx} ⊆
            {v : ℝ≥0 | (m : ℝ≥0) ≤ v ∧ T v (T t x) ∉ J'} := by
          intro u hu
          rcases hu with ⟨hnu, hTu⟩
          refine ⟨?_, ?_⟩
          · have : m + t ≤ u + t := hn_ge.trans hnu
            exact (add_le_add_iff_right t).mp this
          · have hTadd : T u (T t x) = T (u + t) x := by
              change (T u ∘ T t) x = T (u + t) x
              rw [← hT.add u t]
            rwa [hTadd]
        have hpre_null : lebesgueNNReal {u : ℝ≥0 | u + t ∈ Bx} = 0 :=
          measure_mono_null hsub hm
        have htrans := lebesgueNNReal_preimage_add t Bx
        have hIci : {s : ℝ≥0 | (n : ℝ≥0) ≤ s ∧ T s x ∉ J'} ∩ Set.Ici t =
            {s : ℝ≥0 | (n : ℝ≥0) ≤ s ∧ T s x ∉ J'} := Set.inter_eq_left.mpr hBx_sub
        rw [← hIci, ← htrans]
        exact hpre_null
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        let Bx : Set ℝ≥0 := {s : ℝ≥0 | (n : ℝ≥0) ≤ s ∧ T s x ∉ J'}
        have hsub : {v : ℝ≥0 | (n : ℝ≥0) ≤ v ∧ T v (T t x) ∉ J'} ⊆
            {u : ℝ≥0 | u + t ∈ Bx} := by
          intro v hv
          rcases hv with ⟨hnv, hTv⟩
          refine ⟨?_, ?_⟩
          · exact hnv.trans le_self_add
          · have hTadd : T v (T t x) = T (v + t) x := by
              change (T v ∘ T t) x = T (v + t) x
              rw [← hT.add v t]
            rwa [hTadd] at hTv
        have hpre_null : lebesgueNNReal {u : ℝ≥0 | u + t ∈ Bx} = 0 := by
          rw [lebesgueNNReal_preimage_add t Bx]
          exact measure_mono_null Set.inter_subset_left hn
        exact measure_mono_null hsub hpre_null
    have hI_joint : MeasurableSet[MeasurableSpace.jointInvariants T] I := by
      rw [MeasurableSpace.jointInvariants, MeasurableSpace.measurableSet_inf, MeasurableSpace.measurableSet_iInf]
      exact ⟨hImeas, fun t => ⟨hImeas, hIinv t⟩⟩
    have h_all : ∀ᵐ x ∂μ, ∀ᵐ s ∂lebesgueNNReal, (T s x ∈ J' ↔ x ∈ J') := by
      have hp_meas : MeasurableSet {z : S × ℝ≥0 | T z.2 z.1 ∈ J' ↔ z.1 ∈ J'} := by
        have h1 : MeasurableSet {z : S × ℝ≥0 | T z.2 z.1 ∈ J'} :=
          hT.measurable_uncurry hJ'meas
        have h2 : MeasurableSet {z : S × ℝ≥0 | z.1 ∈ J'} :=
          hJ'meas.preimage measurable_fst
        have heq : {z : S × ℝ≥0 | T z.2 z.1 ∈ J' ↔ z.1 ∈ J'} =
            ({z : S × ℝ≥0 | T z.2 z.1 ∈ J'} ∩ {z : S × ℝ≥0 | z.1 ∈ J'}) ∪
              (({z : S × ℝ≥0 | T z.2 z.1 ∈ J'})ᶜ ∩ ({z : S × ℝ≥0 | z.1 ∈ J'})ᶜ) := by
          ext z
          simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
          tauto
        rw [heq]
        exact (h1.inter h2).union (h1.compl.inter h2.compl)
      have h_forall_s : ∀ᵐ s ∂lebesgueNNReal, ∀ᵐ x ∂μ, (T s x ∈ J' ↔ x ∈ J') :=
        Filter.Eventually.of_forall fun s => by
          simpa only [Set.mem_preimage] using EventuallyEqSet.mem_iff (hJ'_ae s)
      exact (MeasureTheory.Measure.ae_ae_comm (μ := μ) (ν := lebesgueNNReal) hp_meas).2 h_forall_s
    have hI_ae_J' : I =ᵐ[μ] J' := by
      rw [eventuallyEqSet_iff]
      refine h_all.mono ?_
      intro x hx
      by_cases hxJ : x ∈ J'
      · have hx_ae : ∀ᵐ s ∂lebesgueNNReal, T s x ∈ J' :=
          hx.mono fun s hs => hs.mpr hxJ
        have hxI : x ∈ I := by
          refine ⟨0, ?_⟩
          have hnull : lebesgueNNReal {s : ℝ≥0 | T s x ∉ J'} = 0 := by
            rw [measure_eq_zero_iff_ae_notMem]
            simpa using hx_ae
          exact measure_mono_null (fun s hs => hs.2) hnull
        exact ⟨fun _ => hxJ, fun _ => hxI⟩
      · have hx_ae : ∀ᵐ s ∂lebesgueNNReal, T s x ∉ J' :=
          hx.mono fun s hs hTs => hxJ (hs.mp hTs)
        have hnull_mem : lebesgueNNReal {s : ℝ≥0 | T s x ∈ J'} = 0 := by
          rw [measure_eq_zero_iff_ae_notMem]
          simpa using hx_ae
        have hxnotI : x ∉ I := by
          intro hxI
          rcases hxI with ⟨n, hn⟩
          have hsub : Set.Ici (n : ℝ≥0) ⊆
              {s : ℝ≥0 | (n : ℝ≥0) ≤ s ∧ T s x ∉ J'} ∪ {s : ℝ≥0 | T s x ∈ J'} := by
            intro s hs
            by_cases h : T s x ∈ J'
            · exact Or.inr h
            · exact Or.inl ⟨hs, h⟩
          have hle : lebesgueNNReal (Set.Ici (n : ℝ≥0)) ≤
              lebesgueNNReal {s : ℝ≥0 | (n : ℝ≥0) ≤ s ∧ T s x ∉ J'} +
                lebesgueNNReal {s : ℝ≥0 | T s x ∈ J'} := by
            calc
              lebesgueNNReal (Set.Ici (n : ℝ≥0)) ≤
                  lebesgueNNReal ({s : ℝ≥0 | (n : ℝ≥0) ≤ s ∧ T s x ∉ J'} ∪
                    {s : ℝ≥0 | T s x ∈ J'}) := measure_mono hsub
              _ ≤ lebesgueNNReal {s : ℝ≥0 | (n : ℝ≥0) ≤ s ∧ T s x ∉ J'} +
                    lebesgueNNReal {s : ℝ≥0 | T s x ∈ J'} := measure_union_le _ _
          change lebesgueNNReal {s : ℝ≥0 | (n : ℝ≥0) ≤ s ∧ T s x ∉ J'} = 0 at hn
          rw [lebesgueNNReal_Ici, hn, hnull_mem, add_zero] at hle
          exact (not_le.mpr ENNReal.coe_lt_top) hle
        exact ⟨fun h => absurd h hxnotI, fun h => absurd h hxJ⟩
    have hJI : J =ᵐ[μ] I := hJ'eq.symm.trans hI_ae_J'.symm
    exact ⟨I, hI_joint, hJI⟩
  · intro hJ
    rcases hJ with ⟨I, hI, hJI⟩
    rw [MeasurableSpace.jointInvariants, MeasurableSpace.measurableSet_inf, MeasurableSpace.measurableSet_iInf] at hI
    have hImeas : MeasurableSet I := hI.1
    have hIinv : ∀ t, T t ⁻¹' I = I := fun t => (hI.2 t).2
    refine ⟨hImeas.nullMeasurableSet.congr hJI.symm, fun t => ?_⟩
    have h1 : T t ⁻¹' J =ᵐ[μ] T t ⁻¹' I :=
      (hμ t).quasiMeasurePreserving.preimage_ae_eq hJI
    refine h1.trans ?_
    rw [hIinv t]
    exact hJI.symm

/-- Right translation preserves almost-everywhere truth for a left-invariant s-finite measure on an
additive group. -/
theorem ae_add_right_iff {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G] {ν : Measure G} [SFinite ν] [ν.IsAddLeftInvariant]
    (g : G) {p : G → Prop} :
    (∀ᵐ h ∂ν, p (h + g)) ↔ ∀ᵐ h ∂ν, p h := by
  have hpos : QuasiMeasurePreserving (fun h : G => h + g) ν ν :=
    quasiMeasurePreserving_add_right ν g
  have hneg : QuasiMeasurePreserving (fun h : G => h + (-g)) ν ν :=
    quasiMeasurePreserving_add_right ν (-g)
  rw [ae_iff, ae_iff]
  change ν ((fun h : G => h + g) ⁻¹' {k : G | ¬ p k}) = 0 ↔ ν {k : G | ¬ p k} = 0
  constructor
  · intro h0
    have hpre : (fun h : G => h + (-g)) ⁻¹' ((fun h : G => h + g) ⁻¹' {k : G | ¬ p k}) =
        {k : G | ¬ p k} := by
      ext h
      simp [add_assoc]
    rw [← hpre]
    exact hneg.preimage_null h0
  · intro h0
    exact hpos.preimage_null h0

/-- Check of `ErgodicFamily`: for a jointly measurable action of a second countable, locally compact
group, such as `ℝ^d`, it is Mathlib's `ErgodicVAdd`, which uses the sets that are almost invariant
under each element of the group. -/
theorem ergodicFamily_vadd_iff {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [AddAction G S] [MeasurableVAdd₂ G S] {μ : Measure S} [SFinite μ] :
    ErgodicFamily (fun (g : G) (x : S) ↦ g +ᵥ x) μ ↔ ErgodicVAdd G S μ := by
  constructor
  · intro hEF
    have hVAdd : VAddInvariantMeasure G S μ :=
      ⟨fun g s hs => (hEF.measurePreserving g).measure_preimage hs.nullMeasurableSet⟩
    have hae : ∀ {s : Set S}, MeasurableSet s →
        (∀ g : G, (fun x : S => g +ᵥ x) ⁻¹' s =ᵐ[μ] s) → EventuallyEmptyOrUniv s (ae μ) := by
      intro s hs hsaeg
      let ν : Measure G := Measure.addHaar
      have hνSigma : SigmaFinite ν := inferInstance
      have hνS : SFinite ν := inferInstance
      have hν_left : ν.IsAddLeftInvariant := inferInstance
      have hν_pos : 0 < ν Set.univ := isOpen_univ.measure_pos ν Set.univ_nonempty
      let A : Set (S × G) := {p | p.2 +ᵥ p.1 ∈ s}
      have hA_meas : MeasurableSet A := by
        have hcomp : Measurable (fun p : S × G => p.2 +ᵥ p.1) :=
          measurable_vadd.comp measurable_swap
        exact hcomp hs
      let I : Set S := {x | ν ((Prod.mk x) ⁻¹' Aᶜ) = 0}
      have hI_meas : MeasurableSet I := by
        have hfn : Measurable fun x : S => ν ((Prod.mk x) ⁻¹' Aᶜ) :=
          measurable_measure_prodMk_left hA_meas.compl
        exact hfn (measurableSet_singleton 0)
      have hI_mem : ∀ x : S, x ∈ I ↔ ∀ᵐ h ∂ν, h +ᵥ x ∈ s := by
        intro x
        change ν {h : G | ¬ (h +ᵥ x ∈ s)} = 0 ↔ ∀ᵐ h ∂ν, h +ᵥ x ∈ s
        exact ae_iff.symm
      have hI_inv : ∀ g : G, (fun x : S => g +ᵥ x) ⁻¹' I = I := by
        intro g
        ext x
        rw [Set.mem_preimage, hI_mem, hI_mem]
        have hshift : (∀ᵐ h ∂ν, h +ᵥ (g +ᵥ x) ∈ s) ↔ ∀ᵐ h ∂ν, (h + g) +ᵥ x ∈ s := by
          have hfun : (fun h : G => h +ᵥ (g +ᵥ x) ∈ s) = fun h : G => (h + g) +ᵥ x ∈ s := by
            funext h
            rw [add_vadd]
          rw [hfun]
        rw [hshift]
        exact ae_add_right_iff (ν := ν) (p := fun k : G => k +ᵥ x ∈ s) g
      have hI_ae_s : I =ᵐ[μ] s := by
        have hp_meas : MeasurableSet {p : S × G | p.2 +ᵥ p.1 ∈ s ↔ p.1 ∈ s} := by
          have h1 : MeasurableSet {p : S × G | p.2 +ᵥ p.1 ∈ s} := hA_meas
          have h2 : MeasurableSet {p : S × G | p.1 ∈ s} := hs.preimage measurable_fst
          have heq : {p : S × G | p.2 +ᵥ p.1 ∈ s ↔ p.1 ∈ s} =
              ({p : S × G | p.2 +ᵥ p.1 ∈ s} ∩ {p : S × G | p.1 ∈ s}) ∪
                (({p : S × G | p.2 +ᵥ p.1 ∈ s})ᶜ ∩ ({p : S × G | p.1 ∈ s})ᶜ) := by
            ext p
            simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
            tauto
          rw [heq]
          exact (h1.inter h2).union (h1.compl.inter h2.compl)
        have h_forall_g : ∀ᵐ g ∂ν, ∀ᵐ x ∂μ, (g +ᵥ x ∈ s ↔ x ∈ s) :=
          Filter.Eventually.of_forall fun g => by
            simpa only [Set.mem_preimage] using EventuallyEqSet.mem_iff (hsaeg g)
        have h_all : ∀ᵐ x ∂μ, ∀ᵐ g ∂ν, (g +ᵥ x ∈ s ↔ x ∈ s) :=
          (MeasureTheory.Measure.ae_ae_comm (μ := μ) (ν := ν) hp_meas).2 h_forall_g
        rw [eventuallyEqSet_iff]
        refine h_all.mono ?_
        intro x hx
        by_cases hxs : x ∈ s
        · have hxI : x ∈ I := by
            rw [hI_mem]
            exact hx.mono fun g hg => hg.mpr hxs
          exact ⟨fun _ => hxs, fun _ => hxI⟩
        · have hxnotI : x ∉ I := by
            rw [hI_mem]
            intro hmem
            have hnotmem : ∀ᵐ g ∂ν, g +ᵥ x ∉ s :=
              hx.mono fun g hg hgs => hxs (hg.mp hgs)
            have hfalse : ∀ᵐ g ∂ν, False := (hmem.and hnotmem).mono fun g hg => hg.2 hg.1
            have hzero : ν Set.univ = 0 := by
              have := (ae_iff (μ := ν) (p := fun _ : G => False)).mp hfalse
              simpa using this
            exact (ne_of_gt hν_pos) hzero
          exact ⟨fun h => absurd h hxnotI, fun h => absurd h hxs⟩
      rcases hEF.measure_eq_zero_or hI_meas hI_inv with h0 | h1
      · have hnotI : ∀ᵐ x ∂μ, x ∉ I := measure_eq_zero_iff_ae_notMem.mp h0
        have hnots : ∀ᵐ x ∂μ, x ∉ s := by
          filter_upwards [eventuallyEqSet_iff.mp hI_ae_s, hnotI] with x hx hnotI
          intro hxs
          exact hnotI (hx.mpr hxs)
        exact eventuallyEmptyOrUniv_iff.mpr (Or.inr hnots)
      · have hnotIcompl : ∀ᵐ x ∂μ, x ∉ Iᶜ := measure_eq_zero_iff_ae_notMem.mp h1
        have hmemI : ∀ᵐ x ∂μ, x ∈ I := by
          filter_upwards [hnotIcompl] with x hx
          by_contra hxi
          exact hx (by simpa using hxi)
        have hmems : ∀ᵐ x ∂μ, x ∈ s := by
          filter_upwards [eventuallyEqSet_iff.mp hI_ae_s, hmemI] with x hx hmemI
          exact hx.mp hmemI
        exact eventuallyEmptyOrUniv_iff.mpr (Or.inl hmems)
    exact { measure_preimage_vadd := hVAdd.measure_preimage_vadd
            aeconst_of_forall_preimage_vadd_ae_eq := hae }
  · intro hEV
    have hVAdd : VAddInvariantMeasure G S μ := hEV.toVAddInvariantMeasure
    refine ⟨?_, ?_⟩
    · intro g
      have hmeas : Measurable (fun x : S => g +ᵥ x) := by
        have hconst : Measurable (fun _ : S => g) := measurable_const
        exact measurable_vadd.comp (hconst.prodMk measurable_id)
      refine ⟨hmeas, Measure.ext fun s hs => ?_⟩
      rw [Measure.map_apply hmeas hs]
      exact hVAdd.measure_preimage_vadd g hs
    · intro I hImeas hIinv
      have hIae : ∀ g : G, (fun x : S => g +ᵥ x) ⁻¹' I =ᵐ[μ] I := by
        intro g
        rw [hIinv g]
      have hconst := hEV.aeconst_of_forall_preimage_vadd_ae_eq hImeas hIae
      rcases eventuallyEmptyOrUniv_iff.mp hconst with hmem | hnot
      · right
        have hcomp : μ Iᶜ = 0 := by
          change μ {a : S | a ∉ I} = 0
          exact (ae_iff (μ := μ) (p := fun x : S => x ∈ I)).mp hmem
        exact hcomp
      · left
        exact measure_eq_zero_iff_ae_notMem.mpr hnot

end Kallenberg.Internal.ErgodicTheory
