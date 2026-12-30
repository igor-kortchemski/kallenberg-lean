/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.ErgodicTheory.CadlagPathShift
public import Kallenberg.Internal.ErgodicTheory.ConservativeFellerPathLaws
public import Kallenberg.Markov.ProcessLaws
public import Kallenberg.Markov.StrongMarkov
public import Kallenberg.Feller.Regularization
public import Kallenberg.LocalTime.MarkovFamilies

/-! # Auxiliary results

The conservative family is a Markov family for the right-continuous filtration.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ConservativeFeller`.

The Markov property is transported from the canonical family on `S ∪ {∞}`, along the map which sends
a path in `S` to the same path in `S ∪ {∞}`. The events of the right-continuous filtration at time
`t` are preimages of events of the same kind. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.ErgodicTheory

section PathMap

variable {S : Type*} [TopologicalSpace S]

/-- A right-continuous path with left limits in `S`, seen in `S ∪ {∞}`, is a path of the canonical
space of Feller processes. -/
private theorem isFellerPath_coe [T2Space (OnePoint S)] (ω : CadlagPath S) : IsFellerPath fun t ↦ (ω.1 t : OnePoint S) := by
  have hleft (t : ℝ≥0) (l : S) (hl : Tendsto ω.1 (𝓝[<] t) (𝓝 l)) :
      Tendsto (fun t ↦ (ω.1 t : OnePoint S)) (𝓝[<] t) (𝓝 (l : OnePoint S)) :=
    (OnePoint.continuous_coe.tendsto l).comp hl
  refine ⟨⟨fun t ↦ ?_, fun t ↦ ?_⟩, fun t ht ↦ ?_⟩
  · exact (OnePoint.continuous_coe.tendsto (ω.1 t)).comp (ω.2.isRightContinuous t)
  · obtain ⟨l, hl⟩ := ω.2.tendsto_nhdsLT t
    exact ⟨l, hleft t l hl⟩
  · exfalso
    rcases ht with ht | ht
    · exact OnePoint.coe_ne_infty _ ht
    rcases eq_or_ne t 0 with rfl | h0
    · rw [leftLim_eq_of_isBot (fun _ ↦ zero_le)] at ht
      exact OnePoint.coe_ne_infty _ ht
    · have h1 : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
      obtain ⟨l, hl⟩ := ω.2.tendsto_nhdsLT t
      rw [leftLim_eq_of_tendsto (hleft t l hl)] at ht
      exact OnePoint.coe_ne_infty _ ht

/-- The map from the paths in `S` to the canonical space of paths in `S ∪ {∞}`. -/
private def toFellerPath [T2Space (OnePoint S)] (ω : CadlagPath S) : FellerPath S := ⟨fun t ↦ (ω.1 t : OnePoint S), isFellerPath_coe ω⟩

/-- The map from the paths in `S` to the canonical space of paths in `S ∪ {∞}` is measurable. -/
private theorem measurable_toFellerPath [T2Space (OnePoint S)] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)]
    [BorelSpace (OnePoint S)] : Measurable (toFellerPath (S := S)) := by
  have h : Measurable fun (ω : CadlagPath S) (t : ℝ≥0) ↦ (ω.1 t : OnePoint S) := Measurable.of_eval fun t ↦
    OnePoint.continuous_coe.measurable.comp ((measurable_pi_apply t).comp measurable_subtype_coe)
  exact h.subtype_mk

/-- The σ-field of `S` is the trace of that of `S ∪ {∞}`. -/
private theorem comap_coe_onePoint [mS : MeasurableSpace S] [BorelSpace S] [mO : MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] :
    MeasurableSpace.comap (OnePoint.some : S → OnePoint S) mO = mS :=
  OnePoint.isOpenEmbedding_coe.measurableEmbedding.comap_eq

/-- The product σ-field of the paths in `S`, over any set of times, is the trace of that of the
paths in `S ∪ {∞}`. -/
private theorem comap_pi_coe_onePoint [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    (ι : Type*) : MeasurableSpace.comap (fun (x : ι → S) i ↦ (x i : OnePoint S)) MeasurableSpace.pi = MeasurableSpace.pi := by
  simp_rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup_congr fun i ↦ ?_
  rw [← comap_coe_onePoint (S := S), MeasurableSpace.comap_comp]
  rfl

/-- An event which depends only on the path in `S` up to time `u` is the preimage of such an event
for the paths in `S ∪ {∞}`. -/
private theorem exists_piLE_preimage_coe [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    (u : ℝ≥0) {B : Set (ℝ≥0 → S)} (hB : MeasurableSet[Filtration.piLE (X := fun _ : ℝ≥0 ↦ S) u] B) :
    ∃ C : Set (ℝ≥0 → OnePoint S), MeasurableSet[Filtration.piLE (X := fun _ : ℝ≥0 ↦ OnePoint S) u] C ∧
      (fun (x : ℝ≥0 → S) t ↦ (x t : OnePoint S)) ⁻¹' C = B := by
  obtain ⟨B', hB', rfl⟩ := hB
  rw [← comap_pi_coe_onePoint (S := S) (Set.Iic u)] at hB'
  obtain ⟨C', hC', rfl⟩ := hB'
  exact ⟨Preorder.restrictLe (π := fun _ : ℝ≥0 ↦ OnePoint S) u ⁻¹' C', ⟨C', hC', rfl⟩, rfl⟩

/-- Every event on the paths in `S` is the preimage of an event on the canonical space of paths in
`S ∪ {∞}`. -/
private theorem exists_preimage_toFellerPath [T2Space (OnePoint S)] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)]
    [BorelSpace (OnePoint S)] {B : Set (CadlagPath S)} (hB : MeasurableSet B) :
    ∃ D : Set (FellerPath S), MeasurableSet D ∧ toFellerPath ⁻¹' D = B := by
  obtain ⟨B', hB', rfl⟩ := hB
  rw [← comap_pi_coe_onePoint (S := S) ℝ≥0] at hB'
  obtain ⟨C, hC, rfl⟩ := hB'
  exact ⟨Subtype.val ⁻¹' C, measurable_subtype_coe hC, rfl⟩

/-- Every event of the right-continuous filtration at time `t`, for the paths in `S`, is the
preimage of an event of the right-continuous filtration at time `t` for the paths in `S ∪ {∞}`. -/
private theorem exists_fellerFiltration_preimage_toFellerPath [T2Space (OnePoint S)] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] (t : ℝ≥0) {A : Set (CadlagPath S)}
    (hA : MeasurableSet[Filtration.pathRightCont (S := S) IsCadlag t] A) :
    ∃ C : Set (FellerPath S), MeasurableSet[fellerFiltration S t] C ∧ toFellerPath ⁻¹' C = A := by
  rw [Filtration.measurableSet_pathRightCont_iff] at hA
  obtain ⟨u, hu_anti, hu_gt, hu_lim⟩ := exists_seq_strictAnti_tendsto t
  have h (n : ℕ) : ∃ C : Set (ℝ≥0 → OnePoint S), MeasurableSet[Filtration.piLE (X := fun _ : ℝ≥0 ↦ OnePoint S) (u n)] C ∧
      ∀ ω : CadlagPath S, (toFellerPath ω).1 ∈ C ↔ ω ∈ A := by
    obtain ⟨B, hB, hAB⟩ := hA (u n) (hu_gt n)
    obtain ⟨C, hC, rfl⟩ := exists_piLE_preimage_coe (u n) hB
    exact ⟨C, hC, fun ω ↦ by rw [hAB]; rfl⟩
  choose C hC hCA using h
  refine ⟨Subtype.val ⁻¹' limsup C atTop, ?_, ?_⟩
  · rw [fellerFiltration, Filtration.measurableSet_pathRightCont_iff]
    intro v hv
    refine ⟨limsup C atTop, ?_, rfl⟩
    obtain ⟨N, hN⟩ := (hu_lim.eventually (gt_mem_nhds hv)).exists
    rw [← limsup_nat_add C N]
    refine @MeasurableSet.measurableSet_limsup _ (Filtration.piLE (X := fun _ : ℝ≥0 ↦ OnePoint S) v) _ fun n ↦ ?_
    exact Filtration.piLE.mono ((hu_anti.antitone (Nat.le_add_left N n)).trans hN.le) _ (hC (n + N))
  · ext ω
    change (toFellerPath ω).1 ∈ limsup C atTop ↔ ω ∈ A
    rw [mem_limsup_iff_frequently_mem]
    simp [hCA]

end PathMap

section MarkovFamily

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
  {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)}

/-- For `x` in `S`, the image of the law `P_x` on the canonical space of paths in `S ∪ {∞}` is the
canonical law. -/
private theorem map_toFellerPath_eq [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    {Q : Kernel (OnePoint S) (FellerPath S)} (hQ : IsFellerFamily T Q) (hP : IsConservativeFellerFamily κ P)
    (hT : ∀ t f x, T t f x = (κ t).transitionOp f x) (x : S) : (P x).map toFellerPath = Q x := by
  refine Kallenberg.Internal.Feller.map_fellerPath_val_injective ?_
  change ((P x).map toFellerPath).map Subtype.val = (Q x).map Subtype.val
  rw [Measure.map_map measurable_subtype_coe measurable_toFellerPath]
  exact map_eq_of_isFellerFamily hQ hP hT x

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [BorelSpace S] in
/-- The laws of a conservative Feller family are probability measures. -/
private theorem isMarkovKernel_of_isConservativeFellerFamily (hP : IsConservativeFellerFamily κ P) : IsMarkovKernel P :=
  ⟨fun x ↦ (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).1 (hP.isPathLaw x).isProbabilityMeasure⟩

/-- The Markov property of a conservative Feller family at a fixed time, for the right-continuous
filtration. -/
private theorem condProb_shift_of_isConservativeFellerFamily (hP : IsConservativeFellerFamily κ P) (x : S) (t : ℝ≥0)
    {B : Set (CadlagPath S)} (hB : MeasurableSet B) :
    (P x)⟦CadlagPath.shift t ⁻¹' B | Filtration.pathRightCont (S := S) IsCadlag t⟧ =ᵐ[P x] fun ω ↦ (P (ω.1 t)).real B := by
  let : MeasurableSpace (OnePoint S) := borel (OnePoint S)
  have : BorelSpace (OnePoint S) := ⟨rfl⟩
  have hPM : IsMarkovKernel P := isMarkovKernel_of_isConservativeFellerFamily hP
  obtain ⟨T, hT, hTκ⟩ := hP.isFellerTransitionSemigroup.exists_isFellerSemigroup
  obtain ⟨Q, hQ, -⟩ := Kallenberg.existsUnique_isFellerFamily hT
  have hM := (Kallenberg.isMarkovFamily_and_isTerminalTime_of_isFellerFamily hQ).1
  have hQM : IsMarkovKernel Q := hM.isMarkovKernel
  have hmap := map_toFellerPath_eq hQ hP hTκ
  have hΦ : Measurable (toFellerPath (S := S)) := measurable_toFellerPath
  obtain ⟨D, hD, rfl⟩ := exists_preimage_toFellerPath hB
  have hPQ (y : S) : (P y).real (toFellerPath ⁻¹' D) = (Q y).real D := by
    rw [← hmap y, map_measureReal_apply hΦ hD]
  have hshift : MeasurableSet (CadlagPath.shift t ⁻¹' (toFellerPath ⁻¹' D)) :=
    (measurable_eval_and_shift_cadlagPath.2.1.comp measurable_prodMk_left) hB
  have hshiftQ : MeasurableSet (FellerPath.shift t ⁻¹' D) := hM.measurable_shift t hD
  have hmeas : Measurable[Filtration.pathRightCont (S := S) IsCadlag t] fun ω : CadlagPath S ↦ (P (ω.1 t)).real (toFellerPath ⁻¹' D) :=
    ((P.measurable_coe hB).comp (adapted_eval_cadlagPath t)).ennreal_toReal
  have hle := (Filtration.pathRightCont (S := S) IsCadlag).le t
  have hint : Integrable (fun ω : CadlagPath S ↦ (P (ω.1 t)).real (toFellerPath ⁻¹' D)) (P x) :=
    Integrable.of_bound (hmeas.mono hle le_rfl).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle ((integrable_const (1 : ℝ)).indicator hshift) (fun _ _ _ ↦ hint.integrableOn)
    (fun A hA _ ↦ ?_) hmeas.stronglyMeasurable.aestronglyMeasurable).symm
  obtain ⟨C, hC, rfl⟩ := exists_fellerFiltration_preimage_toFellerPath t hA
  have hC' : MeasurableSet C := (fellerFiltration S).le t C hC
  have hG : Measurable fun y : FellerPath S ↦ (Q (y.1 t)).real D :=
    ((Q.measurable_coe hD).comp ((measurable_pi_apply t).comp measurable_subtype_coe)).ennreal_toReal
  calc ∫ ω in toFellerPath ⁻¹' C, (P (ω.1 t)).real (toFellerPath ⁻¹' D) ∂P x
      = ∫ ω in toFellerPath ⁻¹' C, (Q ((toFellerPath ω).1 t)).real D ∂P x :=
        integral_congr_ae (ae_of_all _ fun ω ↦ hPQ (ω.1 t))
    _ = ∫ y in C, (Q (y.1 t)).real D ∂Q x := by
        rw [← hmap x, setIntegral_map hC' hG.aestronglyMeasurable hΦ.aemeasurable]
    _ = ∫ y in C, ((Q x)⟦FellerPath.shift t ⁻¹' D | fellerFiltration S t⟧) y ∂Q x :=
        (integral_congr_ae (ae_restrict_of_ae (hM.condProb_shift x t hD))).symm
    _ = ∫ y in C, (FellerPath.shift t ⁻¹' D).indicator (fun _ ↦ (1 : ℝ)) y ∂Q x :=
        setIntegral_condExp ((fellerFiltration S).le t) ((integrable_const (1 : ℝ)).indicator hshiftQ) hC
    _ = ∫ ω in toFellerPath ⁻¹' C, (CadlagPath.shift t ⁻¹' (toFellerPath ⁻¹' D)).indicator (fun _ ↦ (1 : ℝ)) ω ∂P x := by
        rw [← hmap x, setIntegral_map hC' (measurable_const.indicator hshiftQ).aestronglyMeasurable hΦ.aemeasurable]
        rfl

/-- Check of `IsConservativeFellerFamily`: the laws are a Markov family in the sense of Chapter 29,
for the right-continuous filtration, and `κ_t(x, ·)` is the law of `X_t` under `P_x`. -/
theorem isMarkovFamily_of_isConservativeFellerFamily (hP : IsConservativeFellerFamily κ P) :
    IsMarkovFamily (fun t (ω : CadlagPath S) ↦ ω.1 t) (Filtration.pathRightCont IsCadlag) CadlagPath.shift P ∧
      ∀ t, κ t = P.map fun ω ↦ ω.1 t := by
  have hPM : IsMarkovKernel P := isMarkovKernel_of_isConservativeFellerFamily hP
  have heval (t : ℝ≥0) : Measurable fun ω : CadlagPath S ↦ ω.1 t := (measurable_pi_apply t).comp measurable_subtype_coe
  refine ⟨⟨hPM, adapted_eval_cadlagPath, fun t ↦ measurable_eval_and_shift_cadlagPath.2.1.comp measurable_prodMk_left,
    fun s t ω ↦ ?_, fun _ _ _ ↦ rfl, fun x ↦ ?_, fun x t B hB ↦ condProb_shift_of_isConservativeFellerFamily hP x t hB⟩, fun t ↦ ?_⟩
  · refine Subtype.ext (funext fun u ↦ ?_)
    change ω.1 (u + s + t) = ω.1 (u + (s + t))
    rw [add_assoc]
  · have h1 : ∀ᵐ z ∂((P x).map Subtype.val).map (fun w : ℝ≥0 → S ↦ w ⊥), z = x := by
      rw [(hP.isPathLaw x).map_bot]
      exact (ae_dirac_iff (measurableSet_singleton x)).2 rfl
    exact ae_of_ae_map measurable_subtype_coe.aemeasurable (ae_of_ae_map (measurable_pi_apply ⊥).aemeasurable h1)
  · refine Kernel.ext fun x ↦ ?_
    have hlaw := hP.isPathLaw x
    have := hlaw.isProbabilityMeasure
    have h := Kallenberg.map_eq_bind_initial hlaw.hasTransitionKernels t
    have h0 : ((P x).map Subtype.val).map (fun w : ℝ≥0 → S ↦ w 0) = Measure.dirac x := hlaw.map_bot
    rw [h0, Measure.dirac_bind (κ t).measurable, Measure.map_map (measurable_pi_apply t) measurable_subtype_coe] at h
    rw [Kernel.map_apply _ (heval t)]
    exact h.symm

end MarkovFamily

end Kallenberg.Internal.ErgodicTheory
