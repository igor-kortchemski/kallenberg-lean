/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.Internal.StochasticGeometry.LawSelection
public import Kallenberg.Internal.StochasticGeometry.OptionalShift
public import Kallenberg.Internal.Markov.Shift
public import Kallenberg.Internal.Feller.PathMeasurability
public import Kallenberg.Internal.LevyProcesses.CadlagPaths

/-! # Auxiliary results: Strong Markov on original and canonical spaces

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.RateProblemLaws`.

Let a local martingale problem on `S ∪ {∞}`, with admissible paths that are stable under shifts and
absorbed at `∞`, have exactly one solution from every starting point. Then the solutions, seen on
the canonical space of the paths absorbed at `∞`, form a diffusion, and every solution on any
filtered probability space is a diffusion with these laws. The strong Markov property is proved
once, for the restrictions of the probability to the events of the past of an optional time; it is
then transferred to the canonical space, with its raw right-continuous filtration, by the map that
packs a solution into a path absorbed at `∞`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology

universe w

namespace Kallenberg.Internal.StochasticGeometry

open StoppedTests

/-! ### Processes at an optional time -/

section Times

variable {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] {Ω : Type*} {m : MeasurableSpace Ω}
  {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω}

/-- The value at an optional time `τ` of an adapted right-continuous process, taken at time `0`
where `τ = ∞`, is measurable for the σ-field at `τ`. -/
private lemma measurable_eval_ambientSpace {Y : ℝ≥0 → Ω → Z} (hY : Adapted 𝓕 Y) (hr : ∀ ω, IsRightContinuous fun t ↦ Y t ω)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) : Measurable[hτ.ambientSpace] fun ω ↦ Y ((τ ω).untopD 0) ω := by
  let _ : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
  intro B hB
  have hτm : Measurable τ := (Kallenberg.Internal.Martingale.measurable_ambientSpace hτ).mono (fun _ h ↦ h.1) le_rfl
  refine ⟨Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous (fun t ↦ (hY t).mono (𝓕.le t) le_rfl) hr (hτm.untopD 0) hB,
    fun t ↦ ?_⟩
  have h1 (ω : Ω) : IsRightContinuous fun s ↦ Y (min s t) ω := fun s ↦ by
    have h : ContinuousWithinAt (fun s ↦ Y s ω) (Set.Ici (min s t)) (min s t) := continuousWithinAt_Ioi_iff_Ici.1 (hr ω _)
    exact ContinuousWithinAt.comp (g := fun s ↦ Y s ω) (f := fun s ↦ min s t) h
      (continuous_id.min continuous_const).continuousWithinAt fun r hr ↦ min_le_min_right t (Set.mem_Ioi.1 hr).le
  have h2 : Measurable[𝓕 t] fun ω ↦ (min (τ ω) (t : WithTop ℝ≥0)).untopD 0 := by
    refine measurable_of_Iic (mδ := 𝓕 t) fun s ↦ ?_
    have h : (fun ω ↦ (min (τ ω) (t : WithTop ℝ≥0)).untopD 0) ⁻¹' Set.Iic s = {ω | τ ω ≤ s} ∪ {_ω | t ≤ s} := by
      ext ω
      change (min (τ ω) (t : WithTop ℝ≥0)).untopD 0 ≤ s ↔ τ ω ≤ s ∨ t ≤ s
      rcases eq_or_ne (τ ω) ⊤ with hω | hω
      · rw [hω, min_eq_right le_top, WithTop.untopD_coe]
        exact ⟨Or.inr, fun h ↦ h.elim (fun h ↦ absurd (top_le_iff.1 h) WithTop.coe_ne_top) id⟩
      · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hω
        rw [← hr, ← WithTop.coe_min, WithTop.untopD_coe, min_le_iff, WithTop.coe_le_coe]
    rw [h]
    by_cases hts : t ≤ s
    · simp [hts]
    · simpa [hts] using 𝓕.mono (not_le.1 hts).le _ (hτ s)
  have h3 : Measurable[𝓕 t] fun ω ↦ Y (min ((min (τ ω) (t : WithTop ℝ≥0)).untopD 0) t) ω :=
    Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous (m := 𝓕 t) (Y := fun s ω ↦ Y (min s t) ω)
      (fun s ↦ (hY _).mono (𝓕.mono (min_le_right s t)) le_rfl) h1 h2
  have h4 : (fun ω ↦ Y ((τ ω).untopD 0) ω) ⁻¹' B ∩ {ω | τ ω ≤ t} =
      (fun ω ↦ Y (min ((min (τ ω) (t : WithTop ℝ≥0)).untopD 0) t) ω) ⁻¹' B ∩ {ω | τ ω ≤ t} := by
    ext ω
    refine and_congr_left fun hω ↦ ?_
    have hω' : τ ω ≤ (t : WithTop ℝ≥0) := hω
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hω')
    have hrt : r ≤ t := WithTop.coe_le_coe.1 (hr ▸ hω')
    change Y ((τ ω).untopD 0) ω ∈ B ↔ Y (min ((min (τ ω) (t : WithTop ℝ≥0)).untopD 0) t) ω ∈ B
    rw [min_eq_left hω', ← hr, WithTop.untopD_coe, min_eq_left hrt]
  rw [h4]
  exact MeasurableSet.inter (h3 hB) (hτ t)

omit [TopologicalSpace Z] [PolishSpace Z] [BorelSpace Z] in
/-- A process that is almost surely equal, at each time, to an adapted one is adapted to a complete
filtration. -/
private lemma adapted_of_ae_eq (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → Z} (hX : Adapted 𝓕 X) (h : ∀ t, Y t =ᵐ[P] X t) : Adapted 𝓕 Y := by
  intro t B hB
  have h0 : P {ω | Y t ω ≠ X t ω} = 0 := ae_iff.1 (h t)
  have h1 : Y t ⁻¹' B = (X t ⁻¹' B ∩ {ω | Y t ω ≠ X t ω}ᶜ) ∪ (Y t ⁻¹' B ∩ {ω | Y t ω ≠ X t ω}) := by
    ext ω
    by_cases hω : Y t ω = X t ω <;> simp [hω]
  rw [h1]
  exact MeasurableSet.union (MeasurableSet.inter (hX t hB) (h𝓕.measurableSet_of_null t _ h0).compl)
    (h𝓕.measurableSet_of_null t _ (measure_mono_null Set.inter_subset_right h0))

omit [TopologicalSpace Z] [PolishSpace Z] [BorelSpace Z] in
/-- The strong Markov property at `τ` follows from the laws of the shifted process under the
restrictions of the probability to the events of the σ-field `𝓖` on which `τ` is finite. -/
private lemma hasStrongMarkovAt_of_map_restrict {Ω : Type*} {𝓖 m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (h𝓖 : 𝓖 ≤ m) {Y : ℝ≥0 → Ω → Z} {K: Kernel Z (ℝ≥0 → Z)} [IsMarkovKernel K] {τ : Ω → WithTop ℝ≥0} (hT : MeasurableSet[𝓖] {ω | τ ω ≠ ⊤})
    (hη : Measurable fun ω ↦ shiftPath ((τ ω).untopD 0) fun t ↦ Y t ω) (hξ : Measurable[𝓖] fun ω ↦ Y ((τ ω).untopD 0) ω)
    (h : ∀ A, MeasurableSet[𝓖] A → (∀ ω ∈ A, τ ω ≠ ⊤) → (P.restrict A).map (fun ω ↦ shiftPath ((τ ω).untopD 0) fun t ↦ Y t ω) =
      ((P.restrict A).map fun ω ↦ Y ((τ ω).untopD 0) ω).bind K) : HasStrongMarkovAt Y K τ 𝓖 P := by
  intro σ B hB hσ
  have hξm : Measurable fun ω ↦ Y ((τ ω).untopD 0) ω := hξ.mono h𝓖 le_rfl
  have hq : Measurable fun z ↦ (K z).real B := (K.measurable_coe hB).ennreal_toReal
  have hσ' (ω : Ω) (hω : τ ω ≠ ⊤) : σ ω = (τ ω).untopD 0 := by
    rw [hσ ω hω]
    rfl
  have hset : {ω | shiftPath (σ ω) (fun t ↦ Y t ω) ∈ B ∧ τ ω ≠ ⊤} =
      (fun ω ↦ shiftPath ((τ ω).untopD 0) fun t ↦ Y t ω) ⁻¹' B ∩ {ω | τ ω ≠ ⊤} := by
    ext ω
    refine and_congr_left fun hω ↦ ?_
    rw [hσ' ω hω]
    rfl
  have hE : MeasurableSet {ω | shiftPath (σ ω) (fun t ↦ Y t ω) ∈ B ∧ τ ω ≠ ⊤} := by
    rw [hset]
    exact (hη hB).inter (h𝓖 _ hT)
  have hg : Measurable[𝓖] ({ω | τ ω ≠ ⊤}.indicator fun ω ↦ (K (Y ((τ ω).untopD 0) ω)).real B) := (hq.comp hξ).indicator hT
  have hgi : Integrable ({ω | τ ω ≠ ⊤}.indicator fun ω ↦ (K (Y ((τ ω).untopD 0) ω)).real B) P :=
    (Integrable.of_bound (hq.comp hξm).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Function.comp_apply, Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)).indicator (h𝓖 _ hT)
  have key := ae_eq_condExp_of_forall_setIntegral_eq (μ := P) h𝓖
    (f := {ω | shiftPath (σ ω) (fun t ↦ Y t ω) ∈ B ∧ τ ω ≠ ⊤}.indicator fun _ ↦ (1 : ℝ))
    (g := {ω | τ ω ≠ ⊤}.indicator fun ω ↦ (K (Y ((τ ω).untopD 0) ω)).real B)
    ((integrable_const (1 : ℝ)).indicator hE) (fun _ _ _ ↦ hgi.integrableOn) (fun A hA _ ↦ ?_) hg.stronglyMeasurable.aestronglyMeasurable
  · filter_upwards [key] with ω hω hne
    rw [← hω, Set.indicator_of_mem (show ω ∈ {ω | τ ω ≠ ⊤} from hne), hσ' ω hne]
  · have h1 := congrArg (fun ν : Measure (ℝ≥0 → Z) ↦ ν.real B) (h _ (MeasurableSet.inter hA hT) fun ω hω ↦ hω.2)
    have h2 : (fun ω ↦ shiftPath ((τ ω).untopD 0) fun t ↦ Y t ω) ⁻¹' B ∩ (A ∩ {ω | τ ω ≠ ⊤}) =
        {ω | shiftPath (σ ω) (fun t ↦ Y t ω) ∈ B ∧ τ ω ≠ ⊤} ∩ A := by
      rw [hset, Set.inter_assoc, Set.inter_comm A]
    simp only [measureReal_def] at h1
    rw [Measure.map_apply hη hB, Measure.restrict_apply (hη hB), h2, Measure.bind_apply hB K.aemeasurable,
      lintegral_map (K.measurable_coe hB) hξm] at h1
    rw [setIntegral_indicator (h𝓖 _ hT), integral_indicator_const _ hE, measureReal_restrict_apply hE, smul_eq_mul, mul_one,
      measureReal_def, h1]
    exact integral_toReal ((K.measurable_coe hB).comp hξm).aemeasurable (ae_of_all _ fun ω ↦ measure_lt_top _ _)

end Times

/-! ### The shifted solution under the restricted probabilities -/

section Shift

variable {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] {Ω : Type*} {m : MeasurableSpace Ω}
  {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω}

omit [PolishSpace Z] in
/-- The coercion of the continuous paths to functions is measurable for the product σ-field. -/
private lemma measurable_coe_path : Measurable fun (p : C(ℝ≥0, Z)) (t : ℝ≥0) ↦ p t := measurable_pi_iff.2 fun t ↦ measurable_eval t

/-- A measure on the continuous paths is determined by its image on the space of all functions. -/
private lemma eq_of_map_coe_eq {Q R : Measure C(ℝ≥0, Z)}
    (h : Q.map (fun (p : C(ℝ≥0, Z)) (t : ℝ≥0) ↦ p t) = R.map fun (p : C(ℝ≥0, Z)) (t : ℝ≥0) ↦ p t) : Q = R := by
  refine Measure.ext fun A hA ↦ ?_
  have h1 : (inferInstance : MeasurableSpace C(ℝ≥0, Z)) ≤ MeasurableSpace.pi.comap fun (p : C(ℝ≥0, Z)) (t : ℝ≥0) ↦ p t := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    refine iSup_le fun t ↦ ?_
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨(fun p : ℝ≥0 → Z ↦ p t) ⁻¹' B, measurable_pi_apply t hB, rfl⟩
  obtain ⟨B, hB, rfl⟩ := h1 A hA
  rw [← Measure.map_apply measurable_coe_path hB, h, Measure.map_apply measurable_coe_path hB]

/-- On an event `A` of the past of an optional time `τ` on which `τ` is finite, the law of the
solution shifted by `τ` is the mixture of the solutions with deterministic starting points by the
law of the position at `τ`. -/
private lemma map_restrict_shift [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {D : Spec Z}
    (stable : ∀ p ∈ D.good, ∀ t : ℝ≥0, (⟨fun s ↦ p (s + t), by fun_prop⟩ : C(ℝ≥0, Z)) ∈ D.good) {k : Kernel Z C(ℝ≥0, Z)}
    (hk : ∀ μ : Measure Z, IsProbabilityMeasure μ → ∀ Q, (IsLaw D Q ∧ Q.map (fun p ↦ p 0) = μ) ↔ Q = μ.bind k)
    {X : Ω → C(ℝ≥0, Z)} (h : IsRuns D 𝓕 P X) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {A : Set Ω}
    (hA : MeasurableSet[hτ.ambientSpace] A) (hf : ∀ ω ∈ A, τ ω ≠ ⊤) :
    (P.restrict A).map (fun ω ↦ shiftPath ((τ ω).untopD 0) fun t ↦ X ω t) =
      ((P.restrict A).map fun ω ↦ X ω ((τ ω).untopD 0)).bind (k.map fun p t ↦ p t) := by
  let _ : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
  rcases eq_or_ne (P A) 0 with h0 | h0
  · rw [Measure.restrict_eq_zero.2 h0]
    simp
  have hτm : Measurable τ := (Kallenberg.Internal.Martingale.measurable_ambientSpace hτ).mono (fun _ h ↦ h.1) le_rfl
  have hXm (t : ℝ≥0) : Measurable fun ω ↦ X ω t := (h.1 t).mono (𝓕.le t) le_rfl
  have hr (ω : Ω) : IsRightContinuous fun t ↦ X ω t := (X ω).continuous.isRightContinuous
  let Y : Ω → C(ℝ≥0, Z) := fun ω ↦ ⟨fun s ↦ X ω (s + (τ ω).untopD 0), by fun_prop⟩
  have hY : Measurable Y := ContinuousMap.measurable_iff_eval.2 fun s ↦
    Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous hXm hr ((hτm.untopD 0).const_add s)
  have hξ : Measurable fun ω ↦ X ω ((τ ω).untopD 0) :=
    Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous hXm hr (hτm.untopD 0)
  have hQ : IsProbabilityMeasure (ProbabilityTheory.cond P A) := ProbabilityTheory.cond_isProbabilityMeasure h0
  have h1 : ((ProbabilityTheory.cond P A).map Y).map (fun p ↦ p 0) = (ProbabilityTheory.cond P A).map fun ω ↦ X ω ((τ ω).untopD 0) := by
    rw [Measure.map_map (measurable_eval 0) hY]
    congr 1
    funext ω
    exact congrArg (X ω) (zero_add _)
  have h2 := (hk _ ((Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).2 hQ) _).1
    ⟨OptionalShift.shift h𝓕 stable h hτ hA h0 hf, h1⟩
  have h3 : (P.restrict A).map Y = ((P.restrict A).map fun ω ↦ X ω ((τ ω).untopD 0)).bind k := by
    change (ProbabilityTheory.cond P A).map Y = _ at h2
    rw [ProbabilityTheory.cond, Measure.map_smul _ hY.aemeasurable, Measure.map_smul _ hξ.aemeasurable,
      Measure.bind_smul _ _ k.aemeasurable] at h2
    have h4 := congrArg (fun ν : Measure C(ℝ≥0, Z) ↦ P A • ν) h2
    simpa only [smul_smul, ENNReal.mul_inv_cancel h0 (measure_ne_top P A), one_smul] using h4
  calc (P.restrict A).map (fun ω ↦ shiftPath ((τ ω).untopD 0) fun t ↦ X ω t)
      = ((P.restrict A).map Y).map fun p t ↦ p t := by
        rw [Measure.map_map measurable_coe_path hY]
        rfl
    _ = ((P.restrict A).map fun ω ↦ X ω ((τ ω).untopD 0)).bind (k.map fun p t ↦ p t) := by
        rw [h3, Measure.map_bind k.aemeasurable measurable_coe_path.aemeasurable]
        exact Measure.bind_congr_right (ae_of_all _ fun z ↦ (Kernel.map_apply k measurable_coe_path z).symm)

end Shift

/-! ### The paths absorbed at infinity -/

section Pack

variable {S : Type*} [TopologicalSpace S]

/-- The constant path at `∞`. -/
private lemma isFellerPath_infty : IsFellerPath fun _ : ℝ≥0 ↦ (OnePoint.infty : OnePoint S) := ⟨IsCadlag.const, fun _ _ _ _ ↦ rfl⟩

variable [MeasurableSpace (OnePoint S)]

open Classical in
/-- An admissible continuous path as an element of the canonical space; the other paths are sent to
the constant path at `∞`. -/
private noncomputable def pack (D : Spec (OnePoint S)) (absorb : ∀ p ∈ D.good, IsFellerPath p) (p : C(ℝ≥0, OnePoint S)) : FellerPath S :=
  if h : p ∈ D.good then ⟨p, absorb p h⟩ else ⟨_, isFellerPath_infty⟩

variable {D : Spec (OnePoint S)} {absorb : ∀ p ∈ D.good, IsFellerPath p}

/-- An admissible path is not changed by `pack`. -/
private lemma pack_val {p : C(ℝ≥0, OnePoint S)} (h : p ∈ D.good) : (pack D absorb p).1 = fun t ↦ p t := by
  rw [pack, dite_eq_left h]

/-- The map `pack` is measurable. -/
private lemma measurable_pack [BorelSpace (OnePoint S)] : Measurable (pack D absorb) := by
  classical
  have h : Measurable fun p ↦ (pack D absorb p).1 := measurable_pi_iff.2 fun t ↦ by
    have h1 : (fun p ↦ (pack D absorb p).1 t) = fun p ↦ if p ∈ D.good then p t else OnePoint.infty := by
      funext p
      by_cases hp : p ∈ D.good
      · rw [pack_val hp, ite_eq_left hp]
      · rw [pack, dite_eq_right hp, ite_eq_right hp]
    rw [h1]
    exact Measurable.ite D.mg (measurable_eval t) measurable_const
  exact h.subtype_mk (h := fun p ↦ (pack D absorb p).2)

/-- A random element of the canonical space that is adapted to a right-continuous filtration is
measurable from the past at time `t` to the past at time `t` of the canonical filtration. -/
private lemma measurable_fellerFiltration {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {e : Ω → FellerPath S} (he : Adapted 𝓕 fun t ω ↦ (e ω).1 t) (t : ℝ≥0) : Measurable[𝓕 t, fellerFiltration S t] e := by
  intro A hA
  refine Filtration.IsRightContinuous.measurableSet ?_
  rw [Filtration.rightCont_eq]
  refine MeasurableSpace.measurableSet_iInf.2 fun s ↦ MeasurableSpace.measurableSet_iInf.2 fun hs ↦ ?_
  have hA' : MeasurableSet[(fellerFiltration S) t] A := hA
  rw [fellerFiltration, Filtration.pathRightCont, Filtration.rightCont_eq] at hA'
  have h1 := MeasurableSpace.measurableSet_iInf.1 (MeasurableSpace.measurableSet_iInf.1 hA' s) hs
  refine measurable_iff_comap_le.2 ?_ h1
  change (⨆ r ≤ s, MeasurableSpace.comap (fun x : FellerPath S ↦ x.1 r) inferInstance).comap e ≤ 𝓕 s
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  exact iSup₂_le fun r hr ↦ (he r).comap_le.trans (𝓕.mono hr)

variable [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S] [BorelSpace (OnePoint S)]

/-- The set of the continuous paths absorbed at `∞` is measurable in the canonical space. -/
private lemma measurableSet_continuous : MeasurableSet {y : FellerPath S | Continuous y.1} := by
  have hPol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  have hS : StandardBorelSpace C(ℝ≥0, OnePoint S) := Kallenberg.Internal.FunctionalConvergence.standardBorelSpace_continuousMap
  let r : C(ℝ≥0, OnePoint S) → ℚ≥0 → OnePoint S := fun p q ↦ p q
  have hr : Measurable r := measurable_pi_iff.2 fun q ↦ measurable_eval _
  have hi : Function.Injective r := fun p p' h ↦ DFunLike.coe_injective
    (Kallenberg.Internal.LevyProcesses.eq_of_isRightContinuous_of_eq_on_nnrat p.continuous.isRightContinuous p'.continuous.isRightContinuous
      fun q ↦ congrFun h q)
  have h1 : MeasurableSet (Set.range r) := (hr.measurableEmbedding hi).measurableSet_range
  have h2 : Measurable fun (y : FellerPath S) (q : ℚ≥0) ↦ y.1 q :=
    measurable_pi_iff.2 fun q ↦ (measurable_pi_apply _).comp measurable_subtype_coe
  convert h2 h1 using 1
  ext y
  refine ⟨fun hy ↦ ⟨⟨y.1, hy⟩, rfl⟩, ?_⟩
  rintro ⟨p, hp⟩
  have h3 : (p : ℝ≥0 → OnePoint S) = y.1 := Kallenberg.Internal.LevyProcesses.eq_of_isRightContinuous_of_eq_on_nnrat
    p.continuous.isRightContinuous y.2.isCadlag.isRightContinuous fun q ↦ congrFun hp q
  change Continuous y.1
  rw [← h3]
  exact p.continuous

end Pack

/-! ### The diffusion -/

section Family

variable {S : Type*} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace (OnePoint S)]
  [BorelSpace (OnePoint S)] {D : Spec (OnePoint S)} {absorb : ∀ p ∈ D.good, IsFellerPath p} {k : Kernel (OnePoint S) C(ℝ≥0, OnePoint S)}
  {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} {X : Ω → C(ℝ≥0, OnePoint S)}

omit [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- The solutions with deterministic starting points, seen on the space of all functions. -/
private lemma map_pack_map_val (hk : ∀ z, IsLaw D (k z) ∧ (k z).map (fun p ↦ p 0) = Measure.dirac z) :
    (k.map (pack D absorb)).map Subtype.val = k.map fun p t ↦ p t := by
  have hc : Measurable fun (p : C(ℝ≥0, OnePoint S)) (t : ℝ≥0) ↦ p t := measurable_pi_iff.2 fun t ↦ measurable_eval t
  refine Kernel.ext fun z ↦ ?_
  rw [Kernel.map_apply _ measurable_subtype_coe, Kernel.map_apply _ measurable_pack, Kernel.map_apply _ hc,
    Measure.map_map measurable_subtype_coe measurable_pack]
  have h1 : ∀ᵐ p ∂k z, IsOK D p := (hk z).1.2.2.1
  exact Measure.map_congr (h1.mono fun p hp ↦ pack_val hp.1)

/-- Every solution is a diffusion. -/
private lemma isDiffusion_of_runs [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (stable : ∀ p ∈ D.good, ∀ t : ℝ≥0, (⟨fun s ↦ p (s + t), by fun_prop⟩ : C(ℝ≥0, OnePoint S)) ∈ D.good)
    (absorb : ∀ p ∈ D.good, IsFellerPath p) [IsMarkovKernel k]
    (hk : ∀ z, IsLaw D (k z) ∧ (k z).map (fun p ↦ p 0) = Measure.dirac z)
    (hk' : ∀ μ : Measure (OnePoint S), IsProbabilityMeasure μ → ∀ Q, (IsLaw D Q ∧ Q.map (fun p ↦ p 0) = μ) ↔ Q = μ.bind k)
    (h : IsRuns D 𝓕 P X) : IsDiffusion (k.map (pack D absorb)) 𝓕 P fun t ω ↦ X ω t := by
  have hPol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  let _ : MetricSpace (OnePoint S) := TopologicalSpace.metrizableSpaceMetric (OnePoint S)
  refine ⟨h.1, .of_forall fun ω ↦ (X ω).continuous, h.2.1.mono fun ω hω ↦ absorb _ hω.1, fun τ hτ ↦ ?_⟩
  have hτm : Measurable τ := (Kallenberg.Internal.Martingale.measurable_ambientSpace hτ).mono (fun _ h ↦ h.1) le_rfl
  have hr (ω : Ω) : IsRightContinuous fun t ↦ X ω t := (X ω).continuous.isRightContinuous
  have hc : Measurable fun (p : C(ℝ≥0, OnePoint S)) (t : ℝ≥0) ↦ p t := measurable_coe_path
  rw [map_pack_map_val hk]
  have hK : IsMarkovKernel (k.map fun (p : C(ℝ≥0, OnePoint S)) (t : ℝ≥0) ↦ p t) := Kernel.IsMarkovKernel.map k hc
  exact hasStrongMarkovAt_of_map_restrict (𝓖 := hτ.ambientSpace) (fun _ h ↦ h.1)
    (Kallenberg.Internal.Martingale.measurable_ambientSpace hτ (measurableSet_singleton ⊤).compl)
    (measurable_pi_iff.2 fun s ↦ Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous
      (fun t ↦ (h.1 t).mono (𝓕.le t) le_rfl) hr ((hτm.untopD 0).const_add s))
    (measurable_eval_ambientSpace h.1 hr hτ) fun A hA hf ↦ map_restrict_shift h𝓕 stable hk' h hτ hA hf

/-- The canonical process is a diffusion under the law of every solution, for the right-continuous
filtration of the canonical space, which is not completed. -/
private lemma isDiffusion_canonical [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (stable : ∀ p ∈ D.good, ∀ t : ℝ≥0, (⟨fun s ↦ p (s + t), by fun_prop⟩ : C(ℝ≥0, OnePoint S)) ∈ D.good)
    (absorb : ∀ p ∈ D.good, IsFellerPath p) [IsMarkovKernel k]
    (hk : ∀ z, IsLaw D (k z) ∧ (k z).map (fun p ↦ p 0) = Measure.dirac z)
    (hk' : ∀ μ : Measure (OnePoint S), IsProbabilityMeasure μ → ∀ Q, (IsLaw D Q ∧ Q.map (fun p ↦ p 0) = μ) ↔ Q = μ.bind k)
    (h : IsRuns D 𝓕 P X) :
    IsDiffusion (k.map (pack D absorb)) (fellerFiltration S) (P.map fun ω ↦ pack D absorb (X ω)) fun t y ↦ y.1 t := by
  have hPol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  let _ : MetricSpace (OnePoint S) := TopologicalSpace.metrizableSpaceMetric (OnePoint S)
  let e : Ω → FellerPath S := fun ω ↦ pack D absorb (X ω)
  have hX : Measurable X := ContinuousMap.measurable_iff_eval.2 fun t ↦ (h.1 t).mono (𝓕.le t) le_rfl
  have he : Measurable e := measurable_pack.comp hX
  have hae : ∀ᵐ ω ∂P, (e ω).1 = fun t ↦ X ω t := h.2.1.mono fun ω hω ↦ pack_val hω.1
  have hea : Adapted 𝓕 fun t ω ↦ (e ω).1 t := adapted_of_ae_eq h𝓕 h.1 fun t ↦ hae.mono fun ω hω ↦ congrFun hω t
  have hem := measurable_fellerFiltration hea
  have hP : IsProbabilityMeasure (P.map e) := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance
  have hr (y : FellerPath S) : IsRightContinuous fun t ↦ y.1 t := y.2.isCadlag.isRightContinuous
  refine ⟨Kallenberg.Internal.Feller.adapted_eval, (ae_map_iff he.aemeasurable measurableSet_continuous).2 (hae.mono fun ω hω ↦ ?_),
    .of_forall fun y ↦ y.2, fun τ hτ ↦ ?_⟩
  · rw [hω]
    exact (X ω).continuous
  have hτm : Measurable τ := (Kallenberg.Internal.Martingale.measurable_ambientSpace hτ).mono (fun _ h ↦ h.1) le_rfl
  have hη : Measurable fun y : FellerPath S ↦ shiftPath ((τ y).untopD 0) fun t ↦ y.1 t :=
    measurable_pi_iff.2 fun s ↦ Kallenberg.Internal.Feller.measurable_fellerPath_eval_comp ((hτm.untopD 0).const_add s)
  have hξ : Measurable fun y : FellerPath S ↦ y.1 ((τ y).untopD 0) := Kallenberg.Internal.Feller.measurable_fellerPath_eval_comp (hτm.untopD 0)
  have hρ : IsStoppingTime 𝓕 fun ω ↦ τ (e ω) := fun t ↦ hem t (hτ t)
  have hc : Measurable fun (p : C(ℝ≥0, OnePoint S)) (t : ℝ≥0) ↦ p t := measurable_coe_path
  rw [map_pack_map_val hk]
  have hK : IsMarkovKernel (k.map fun (p : C(ℝ≥0, OnePoint S)) (t : ℝ≥0) ↦ p t) := Kernel.IsMarkovKernel.map k hc
  refine hasStrongMarkovAt_of_map_restrict (𝓖 := hτ.ambientSpace) (fun _ h ↦ h.1)
    (Kallenberg.Internal.Martingale.measurable_ambientSpace hτ (measurableSet_singleton ⊤).compl) hη
    (measurable_eval_ambientSpace Kallenberg.Internal.Feller.adapted_eval hr hτ) fun A hA hf ↦ ?_
  have hB : MeasurableSet[hρ.ambientSpace] (e ⁻¹' A) := ⟨he hA.1, fun t ↦ hem t (hA.2 t)⟩
  have h1 := map_restrict_shift h𝓕 stable hk' h hρ hB fun ω hω ↦ hf _ hω
  rw [Measure.restrict_map he hA.1, Measure.map_map hη he, Measure.map_map hξ he]
  have h2 : (P.restrict (e ⁻¹' A)).map ((fun y : FellerPath S ↦ shiftPath ((τ y).untopD 0) fun t ↦ y.1 t) ∘ e) =
      (P.restrict (e ⁻¹' A)).map fun ω ↦ shiftPath ((τ (e ω)).untopD 0) fun t ↦ X ω t :=
    Measure.map_congr ((ae_restrict_of_ae hae).mono fun ω hω ↦ by simp only [Function.comp_apply, hω])
  have h3 : (P.restrict (e ⁻¹' A)).map ((fun y : FellerPath S ↦ y.1 ((τ y).untopD 0)) ∘ e) =
      (P.restrict (e ⁻¹' A)).map fun ω ↦ X ω ((τ (e ω)).untopD 0) :=
    Measure.map_congr ((ae_restrict_of_ae hae).mono fun ω hω ↦ by simp only [Function.comp_apply, hω])
  rw [h2, h3]
  exact h1

/-- Let the local martingale problem `D` on `S ∪ {∞}` have exactly one solution from every starting
point, and let its admissible paths be stable under shifts and absorbed at `∞`. Then the solutions,
on the canonical space, are the laws `κ x` of a diffusion. For every initial law `μ` the solution
with this initial law is the mixture of the laws `κ x` by `μ`, and every solution on any filtered
probability space that satisfies the usual conditions is a diffusion with these laws. -/
theorem MarkovTransfer.family (D : Spec (OnePoint S))
    (stable : ∀ p ∈ D.good, ∀ t : ℝ≥0, (⟨fun s ↦ p (s + t), by fun_prop⟩ : C(ℝ≥0, OnePoint S)) ∈ D.good)
    (absorb : ∀ p ∈ D.good, IsFellerPath p) (h : ∀ z, ∃! Q, IsLaw D Q ∧ Q.map (fun p ↦ p 0) = Measure.dirac z) :
    ∃ κ : Kernel (OnePoint S) (FellerPath S), IsDiffusionFamily κ ∧
      (∀ μ : Measure (OnePoint S), IsProbabilityMeasure μ → ∀ Q, (IsLaw D Q ∧ Q.map (fun p ↦ p 0) = μ) ↔
        IsProbabilityMeasure Q ∧ Q.map (fun p t ↦ p t) = (μ.bind κ).map Subtype.val) ∧
      ∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous],
        𝓕.IsCompleteFor P → ∀ X, IsRuns D 𝓕 P X → IsDiffusion κ 𝓕 P (fun t ω ↦ X ω t) := by
  have hPol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  obtain ⟨k, hkm, hk, hk'⟩ := LawSelection.select D h
  have hc : Measurable fun (p : C(ℝ≥0, OnePoint S)) (t : ℝ≥0) ↦ p t := measurable_coe_path
  have hp : Measurable (pack D absorb) := measurable_pack
  have hbind (μ : Measure (OnePoint S)) : μ.bind (k.map (pack D absorb)) = (μ.bind k).map (pack D absorb) := by
    rw [Measure.map_bind k.aemeasurable hp.aemeasurable]
    exact Measure.bind_congr_right (ae_of_all _ fun z ↦ Kernel.map_apply k hp z)
  have hval (μ : Measure (OnePoint S)) :
      (μ.bind (k.map (pack D absorb))).map Subtype.val = (μ.bind k).map fun (p : C(ℝ≥0, OnePoint S)) (t : ℝ≥0) ↦ p t := by
    rw [Measure.map_bind (Kernel.aemeasurable _) measurable_subtype_coe.aemeasurable, Measure.map_bind k.aemeasurable hc.aemeasurable]
    refine Measure.bind_congr_right (ae_of_all _ fun z ↦ ?_)
    change ((k.map (pack D absorb)) z).map Subtype.val = (k z).map fun (p : C(ℝ≥0, OnePoint S)) (t : ℝ≥0) ↦ p t
    rw [← Kernel.map_apply _ measurable_subtype_coe, map_pack_map_val hk, Kernel.map_apply _ hc]
  refine ⟨k.map (pack D absorb), ⟨Kernel.IsMarkovKernel.map k hp, fun z ↦ ?_, fun ν hν ↦ ?_⟩, fun μ hμ Q ↦ ?_,
    fun Ω m P _ 𝓕 _ h𝓕 X hX ↦ isDiffusion_of_runs h𝓕 stable absorb hk hk' hX⟩
  · rw [Kernel.map_apply k hp]
    have h0 : Measurable fun y : FellerPath S ↦ y.1 0 := (measurable_pi_apply 0).comp measurable_subtype_coe
    refine (ae_map_iff hp.aemeasurable (h0 (measurableSet_singleton z))).2 ?_
    have h1 : ∀ᵐ p ∂k z, IsOK D p := (hk z).1.2.2.1
    have h2 : ∀ᵐ p ∂k z, p 0 = z := by
      have h3 : ∀ᵐ y ∂(k z).map fun p ↦ p 0, y = z := by
        rw [(hk z).2]
        exact (ae_dirac_iff (measurableSet_singleton z)).2 rfl
      exact ae_of_ae_map (measurable_eval 0).aemeasurable h3
    filter_upwards [h1, h2] with p hp1 hp2
    rw [pack_val hp1.1]
    exact hp2
  · obtain ⟨hL, -⟩ := (hk' ν hν (ν.bind k)).2 rfl
    have hQ : IsProbabilityMeasure (ν.bind k) := hL.1
    have hQ' : IsProbabilityMeasure (ν.bind k).completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion _
    obtain ⟨⟨h1, h2, -⟩, -⟩ := Kallenberg.augmentation_isLeast (evalFiltration (OnePoint S)) (ν.bind k)
    have h3 := isDiffusion_canonical h2 stable absorb hk hk' hL.2
    have h4 := Kallenberg.Internal.BrownianCalculus.map_completion_eq (ν.bind k) hp.aemeasurable
    rw [hbind, ← h4]
    exact h3
  · rw [hk' μ hμ, hval]
    refine ⟨?_, fun hQ ↦ eq_of_map_coe_eq hQ.2⟩
    rintro rfl
    exact ⟨((hk' μ hμ _).2 rfl).1.1, rfl⟩

end Family

end Kallenberg.Internal.StochasticGeometry
