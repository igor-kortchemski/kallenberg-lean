/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Compensator.RandomMeasureDefinitions
public import Kallenberg.Martingale.HittingTimes
public import Kallenberg.Martingale.ContinuousTime

/-! # Auxiliary results: conditional expectation processes and the induced filtration

Lemmas for the proofs of the statements of `Kallenberg.Compensator.PredictableCriteria`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Compensator

section CondExpProcess

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

omit [IsProbabilityMeasure P] in
/-- To show strong measurability with respect to a complete filtration, one may replace a
function by an almost surely equal one. -/
private theorem stronglyMeasurable_of_ae_eq (h𝓕 : 𝓕.IsCompleteFor P)
    {f g : Ω → ℝ} {t : ℝ≥0} (hf : StronglyMeasurable[𝓕 t] f) (h : f =ᵐ[P] g) :
    StronglyMeasurable[𝓕 t] g := by
  refine Measurable.stronglyMeasurable fun B hB ↦ ?_
  have h1 : MeasurableSet[𝓕 t] {ω | f ω ≠ g ω} := h𝓕.measurableSet_of_null t _ (ae_iff.1 h)
  have h2 : MeasurableSet[𝓕 t] (g ⁻¹' B ∩ {ω | f ω ≠ g ω}) :=
    h𝓕.measurableSet_of_null t _ (measure_mono_null Set.inter_subset_right (ae_iff.1 h))
  have h3 : g ⁻¹' B = (f ⁻¹' B \ {ω | f ω ≠ g ω}) ∪ (g ⁻¹' B ∩ {ω | f ω ≠ g ω}) := by
    ext ω
    by_cases hω : f ω = g ω
    · simp [hω]
    · simp [hω]
  rw [h3]
  exact ((hf.measurable hB).diff h1).union h2

/-- Between two nonnegative reals there is a nonnegative rational. -/
private lemma exists_nnrat_between {a b : ℝ≥0} (h : a < b) :
    ∃ q : ℚ≥0, a < (q : ℝ≥0) ∧ (q : ℝ≥0) < b := by
  obtain ⟨q, hq0, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn a b).1 h
  lift q to ℚ≥0 using hq0
  have hq : Real.toNNReal ((q : ℚ) : ℝ) = (q : ℝ≥0) := by
    ext
    have h3 : ((q : ℝ≥0) : ℝ) = (q : ℝ) := map_nnratCast NNReal.toRealHom q
    rw [Real.coe_toNNReal _ (Rat.cast_nonneg.2 q.coe_nonneg), h3]
    simp
  rw [hq] at h1 h2
  exact ⟨q, h1, h2⟩

/-- There is a sequence of nonnegative rationals above `t` tending to `t`. -/
private lemma exists_antitone_nnrat_gt (t : ℝ≥0) :
    ∃ u : ℕ → ℚ≥0, (∀ n, t < (u n : ℝ≥0)) ∧
      Tendsto (fun n ↦ (u n : ℝ≥0)) atTop (𝓝 t) := by
  have hd : DenseRange fun q : ℚ≥0 ↦ (q : ℝ≥0) :=
    dense_of_exists_between fun a b hab ↦ by
      obtain ⟨q, h1, h2⟩ := exists_nnrat_between hab
      exact ⟨(q : ℝ≥0), ⟨q, rfl⟩, h1, h2⟩
  obtain ⟨u, -, htu, hut⟩ := hd.exists_seq_strictAnti_tendsto NNRat.cast_mono t
  exact ⟨u, fun n ↦ htu n, by simpa [Function.comp_def] using hut⟩

/-- Two right-continuous real functions agreeing at the nonnegative rational times agree
everywhere. -/
private lemma eq_of_isRightContinuous_eq_on_rationals {f g : ℝ≥0 → ℝ}
    (hf : IsRightContinuous f) (hg : IsRightContinuous g)
    (h : ∀ q : ℚ≥0, f (q : ℝ≥0) = g (q : ℝ≥0)) : f = g := by
  funext t
  obtain ⟨u, hgt, hlim⟩ := exists_antitone_nnrat_gt t
  have hu : Tendsto (fun n ↦ (u n : ℝ≥0)) atTop (𝓝[>] t) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall hgt⟩
  have hf_t : Tendsto (fun n ↦ f (u n : ℝ≥0)) atTop (𝓝 (f t)) :=
    (show Tendsto f (𝓝[>] t) (𝓝 (f t)) from hf t).comp hu
  have hg_t : Tendsto (fun n ↦ g (u n : ℝ≥0)) atTop (𝓝 (g t)) :=
    (show Tendsto g (𝓝[>] t) (𝓝 (g t)) from hg t).comp hu
  have heq : (fun n ↦ f (u n : ℝ≥0)) = fun n ↦ g (u n : ℝ≥0) := by
    funext n
    exact h (u n)
  rw [heq] at hf_t
  exact tendsto_nhds_unique hf_t hg_t

/-- An `IsRightContinuousCondExpProcess` is a martingale for the filtration. -/
private theorem martingale_of_isRightContinuousCondExpProcess (h𝓕 : 𝓕.IsCompleteFor P) {f : Ω → ℝ}
    {M : ℝ≥0 → Ω → ℝ} (hM : IsRightContinuousCondExpProcess 𝓕 P f M) : Martingale M 𝓕 P := by
  have hadapted : StronglyAdapted 𝓕 M := fun t ↦
    stronglyMeasurable_of_ae_eq h𝓕 stronglyMeasurable_condExp (hM.version t).symm
  exact (martingale_condExp f 𝓕 P).congr hadapted fun t ↦ (hM.version t).symm

omit [IsProbabilityMeasure P] in
/-- Two `IsRightContinuousCondExpProcess` versions of the same integrable function are
indistinguishable. -/
private theorem indistinguishable_of_isRightContinuousCondExpProcess {f : Ω → ℝ}
    {M M' : ℝ≥0 → Ω → ℝ} (hM : IsRightContinuousCondExpProcess 𝓕 P f M)
    (hM' : IsRightContinuousCondExpProcess 𝓕 P f M') : Indistinguishable P M M' := by
  have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, M (q : ℝ≥0) ω = M' (q : ℝ≥0) ω :=
    ae_all_iff.2 fun q ↦ (hM.version (q : ℝ≥0)).trans (hM'.version (q : ℝ≥0)).symm
  filter_upwards [hM.isRightContinuous, hM'.isRightContinuous, hrat] with ω hMrc hM'rc hq
  have hfun : (fun t : ℝ≥0 ↦ M t ω) = fun t : ℝ≥0 ↦ M' t ω :=
    eq_of_isRightContinuous_eq_on_rationals hMrc hM'rc fun q ↦ hq q
  exact fun t ↦ congrFun hfun t

/-- Check of `IsRightContinuousCondExpProcess`: for a right-continuous and complete filtration and
an integrable `f`, such a version exists, is a martingale, and is unique up to indistinguishability.
-/
theorem exists_isRightContinuousCondExpProcess_and_unique [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {f : Ω → ℝ} (hf : Integrable f P) :
    (∃ M : ℝ≥0 → Ω → ℝ, IsRightContinuousCondExpProcess 𝓕 P f M) ∧
      ∀ M M' : ℝ≥0 → Ω → ℝ, IsRightContinuousCondExpProcess 𝓕 P f M → IsRightContinuousCondExpProcess 𝓕 P f M' →
        Martingale M 𝓕 P ∧ Indistinguishable P M M' := by
  have _ := hf
  have hX : Martingale (fun t ↦ P[f | 𝓕 t]) 𝓕 P := martingale_condExp f 𝓕 P
  obtain ⟨Z, -, hZcad, hZver, -⟩ := Kallenberg.martingale_exists_isCadlag_version hX
  refine ⟨⟨Z, ?_, ?_⟩, fun M M' hM hM' ↦ ?_⟩
  · intro t
    exact (hZver t).symm
  · filter_upwards with ω
    exact (hZcad ω).isRightContinuous
  · exact ⟨martingale_of_isRightContinuousCondExpProcess h𝓕 hM,
      indistinguishable_of_isRightContinuousCondExpProcess hM hM'⟩

end CondExpProcess

section Augmentation

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S]

omit [IsProbabilityMeasure P] in
/-- The generator variables of `Filtration.ofRandomMeasure` are measurable for any filtration for
which `ξ` is adapted, after extending from bounded sets to all measurable sets. -/
private lemma measurable_ofRandomMeasure_generator
    [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure (ℝ≥0 × S)} (hξ : IsMarkedRandomMeasure ξ)
    {𝓗 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P))}
    (hadapt : IsAdaptedMeasure (Ω := NullMeasurableSpace Ω P) 𝓗 ξ)
    (s : ℝ≥0) :
    Measurable[𝓗 s]
      (fun ω (B : {B : Set S // MeasurableSet B}) ↦ ξ ω (Set.Ioc 0 s ×ˢ B.1)) := by
  change @Measurable (NullMeasurableSpace Ω P) ({B : Set S // MeasurableSet B} → ℝ≥0∞)
    (𝓗 s) inferInstance
    (fun (ω : NullMeasurableSpace Ω P) (B : {B : Set S // MeasurableSet B}) =>
      ξ ω (Set.Ioc 0 s ×ˢ B.1))
  rw [@measurable_pi_iff _ _ _ (𝓗 s) _]
  intro B
  let K : ℕ → Set S := fun n ↦ B.1 ∩ LocalizedSpace.seq S n
  have hKmeas (n : ℕ) : MeasurableSet (K n) :=
    B.2.inter (LocalizedSpace.measurableSet_seq n)
  have hKbdd (n : ℕ) : Bornology.IsBounded (K n) :=
    (LocalizedSpace.isBounded_seq n).subset Set.inter_subset_right
  have hUnionK : B.1 = ⋃ n, K n := by
    ext x
    simp only [K, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hx
      have hx' : x ∈ ⋃ n, LocalizedSpace.seq S n := by
        rw [LocalizedSpace.iUnion_seq]
        trivial
      rcases Set.mem_iUnion.1 hx' with ⟨n, hn⟩
      exact ⟨n, hx, hn⟩
    · rintro ⟨_, hx, -⟩
      exact hx
  have hUnionA : (⋃ n, Set.Ioc 0 s ×ˢ K n) = Set.Ioc 0 s ×ˢ B.1 := by
    conv_rhs => rw [hUnionK]
    rw [Set.prod_iUnion]
  have hmonoK : Monotone K := fun m n hmn ↦
    Set.inter_subset_inter le_rfl (LocalizedSpace.monotone_seq hmn)
  have hmonoA : Monotone fun n ↦ Set.Ioc 0 s ×ˢ K n :=
    fun m n hmn ↦ Set.prod_mono le_rfl (hmonoK hmn)
  have hsum (ω : NullMeasurableSpace Ω P) :
      ξ ω (Set.Ioc 0 s ×ˢ B.1) =
        ⨆ n, ENNReal.ofReal (markProcess ξ (K n) s ω) := by
    rw [← hUnionA, hmonoA.measure_iUnion]
    refine iSup_congr fun n ↦ ?_
    have hbddA : Bornology.IsBounded (Set.Ioc 0 s ×ˢ K n) :=
      (Metric.isBounded_Ioc (0 : ℝ≥0) s).prod (hKbdd n)
    have hlt : ξ ω (Set.Ioc 0 s ×ˢ K n) < ∞ :=
      (hξ.isBoundedlyFinite ω).measure_lt_top_of_isBounded hbddA
    exact (ENNReal.ofReal_toReal (ne_top_of_lt hlt)).symm
  have hfun : (fun (ω : NullMeasurableSpace Ω P) ↦ ξ ω (Set.Ioc 0 s ×ˢ B.1)) =
      fun (ω : NullMeasurableSpace Ω P) ↦
        ⨆ n, ENNReal.ofReal (markProcess ξ (K n) s ω) := funext hsum
  rw [hfun]
  refine Measurable.iSup (mδ := 𝓗 s)
    (f := fun n (ω : NullMeasurableSpace Ω P) ↦
      ENNReal.ofReal (markProcess ξ (K n) s ω)) ?_
  intro n
  exact ENNReal.measurable_ofReal.comp ((hadapt (K n) (hKmeas n) (hKbdd n)) s)

/-- The mass process `ξ_t B` for measurable `B` is adapted to the raw filtration generated by `ξ`.
-/
private lemma adapted_markProcess_ofRandomMeasure [Bornology S]
    {ξ : Ω → Measure (ℝ≥0 × S)} (hξ : IsMarkedRandomMeasure ξ)
    {B : Set S} (hB : MeasurableSet B) :
    Adapted (Filtration.ofRandomMeasure ξ hξ.measurable) (markProcess ξ B) := by
  intro t
  let X : ℝ≥0 → Ω → ({B : Set S // MeasurableSet B} → ℝ≥0∞) :=
    fun s ω B ↦ ξ ω (Set.Ioc 0 s ×ˢ B.1)
  have hle : MeasurableSpace.comap (X t) inferInstance ≤
      Filtration.ofRandomMeasure ξ hξ.measurable t := by
    change MeasurableSpace.comap (X t) inferInstance ≤
      ⨆ s ≤ t, MeasurableSpace.comap (X s) inferInstance
    exact le_iSup₂ (f := fun (s : ℝ≥0) (_ : s ≤ t) =>
      MeasurableSpace.comap (X s) inferInstance) t le_rfl
  have hXt : Measurable[Filtration.ofRandomMeasure ξ hξ.measurable t] (X t) :=
    (comap_measurable (X t)).mono hle le_rfl
  have hEval : Measurable[Filtration.ofRandomMeasure ξ hξ.measurable t]
      (fun ω ↦ ξ ω (Set.Ioc 0 t ×ˢ B)) :=
    (@measurable_pi_iff _ _ _ (Filtration.ofRandomMeasure ξ hξ.measurable t) _).1 hXt ⟨B, hB⟩
  exact Measurable.ennreal_toReal hEval

/-- Check of `Filtration.ofRandomMeasure`: its usual augmentation makes `ξ` adapted, and is the
smallest right-continuous and complete filtration, on the completed space, with this property. -/
theorem isLeast_augmentation_ofRandomMeasure [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure (ℝ≥0 × S)} (hξ : IsMarkedRandomMeasure ξ) :
    (((Filtration.ofRandomMeasure ξ hξ.measurable).augmentation P).IsRightContinuous ∧
      ((Filtration.ofRandomMeasure ξ hξ.measurable).augmentation P).IsCompleteFor P.completion ∧
        IsAdaptedMeasure (Ω := NullMeasurableSpace Ω P) ((Filtration.ofRandomMeasure ξ hξ.measurable).augmentation P) ξ) ∧
      ∀ 𝓗 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)),
        𝓗.IsRightContinuous → 𝓗.IsCompleteFor P.completion → IsAdaptedMeasure (Ω := NullMeasurableSpace Ω P) 𝓗 ξ →
          (Filtration.ofRandomMeasure ξ hξ.measurable).augmentation P ≤ 𝓗 := by
  set 𝓕0 := Filtration.ofRandomMeasure ξ hξ.measurable
  have haug := Kallenberg.augmentation_isLeast 𝓕0 P
  refine ⟨⟨haug.1.1, haug.1.2.1, ?_⟩, ?_⟩
  · intro B hB _
    exact fun t => (adapted_markProcess_ofRandomMeasure hξ hB t).mono
      (haug.1.2.2 t) le_rfl
  · intro 𝓗 h𝓗rc h𝓗comp h𝓗ad
    refine haug.2 𝓗 h𝓗rc h𝓗comp ?_
    intro t A hA
    have hle : 𝓕0 t ≤ 𝓗 t := by
      change (⨆ s ≤ t, MeasurableSpace.comap
        (fun (ω : Ω) (B : {B : Set S // MeasurableSet B}) ↦
          ξ ω (Set.Ioc 0 s ×ˢ B.1)) inferInstance) ≤ 𝓗 t
      refine iSup₂_le fun s hs ↦ ?_
      have hmeas := measurable_ofRandomMeasure_generator hξ h𝓗ad s
      exact (hmeas.mono (𝓗.mono hs) le_rfl).comap_le
    exact hle A hA

end Augmentation

end Kallenberg.Internal.Compensator
