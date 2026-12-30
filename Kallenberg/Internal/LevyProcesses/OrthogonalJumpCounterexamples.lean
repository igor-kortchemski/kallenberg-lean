/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.PointProcesses.MarkedPoisson
public import Kallenberg.Internal.LevyProcesses.PoissonProcesses

/-! # Two counterexamples with one jump at a fixed time

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.IndependentIncrements`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

private noncomputable def unitStep {E : Type*} [Zero E] (v : E) : ℝ≥0 → E :=
  fun t ↦ if 1 ≤ t then v else 0

private lemma isCadlag_unitStep {E : Type*} [NormedAddCommGroup E] (v : E) :
    IsCadlag (unitStep v) := by
  constructor
  · intro t
    by_cases h : 1 ≤ t
    · have heq : unitStep v =ᶠ[𝓝[>] t] (fun _ ↦ v) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [unitStep, h.trans hs.le]
      unfold ContinuousWithinAt
      simpa [unitStep, h] using tendsto_const_nhds.congr' heq.symm
    · have hlt : t < 1 := lt_of_not_ge h
      have heq : unitStep v =ᶠ[𝓝[>] t] (fun _ ↦ 0) := by
        filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
        simp [unitStep, not_le.mpr hs.2]
      unfold ContinuousWithinAt
      simpa [unitStep, h] using tendsto_const_nhds.congr' heq.symm
  · intro t
    by_cases h : t ≤ 1
    · have heq : unitStep v =ᶠ[𝓝[<] t] (fun _ ↦ 0) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        change (if 1 ≤ s then v else 0) = 0
        exact ite_eq_right (not_le.mpr (lt_of_lt_of_le hs h))
      exact ⟨0, tendsto_const_nhds.congr' heq.symm⟩
    · have hlt : 1 < t := lt_of_not_ge h
      have heq : unitStep v =ᶠ[𝓝[<] t] (fun _ ↦ v) := by
        filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
        simp [unitStep, hs.1.le]
      exact ⟨v, tendsto_const_nhds.congr' heq.symm⟩

private lemma isPureJumpPath_unitStep {E : Type*} [Zero E] (v : E) :
    IsPureJumpPath (unitStep v) := by
  constructor
  · intro t
    by_cases h : 1 ≤ t
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp [unitStep, h, h.trans hs.le]
    · have hlt : t < 1 := lt_of_not_ge h
      filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
      simp [unitStep, h, not_le.mpr hs.2]
  · intro t
    by_cases h : t ≤ 1
    · refine ⟨0, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      change (if 1 ≤ s then v else 0) = 0
      exact ite_eq_right (not_le.mpr (lt_of_lt_of_le hs h))
    · have hlt : 1 < t := lt_of_not_ge h
      refine ⟨v, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
      simp [unitStep, hs.1.le]

private lemma leftLim_eq_of_eventuallyEq {α β : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [TopologicalSpace β] [T2Space β] {f g : α → β} {a : α}
    (hne : (𝓝[<] a).NeBot) (hfg : f =ᶠ[𝓝[<] a] g) {l : β}
    (hg : Tendsto g (𝓝[<] a) (𝓝 l)) : Function.leftLim f a = l := by
  exact leftLim_eq_of_tendsto (h := hne) (Tendsto.congr' hfg.symm hg)

private lemma pathJump_unitStep {E : Type*} [NormedAddCommGroup E] (v : E) (s : ℝ≥0) :
    pathJump (unitStep v) s = if s = 1 then v else 0 := by
  unfold pathJump
  change (if 1 ≤ s then v else 0) - Function.leftLim (unitStep v) s = if s = 1 then v else 0
  by_cases hs0 : s = 0
  · subst s
    have hleft : Function.leftLim (unitStep v) 0 = 0 := by
      rw [leftLim_eq_of_isBot isBot_zero]
      simp [unitStep]
    simp [hleft]
  · have hpos : 0 < s := bot_lt_iff_ne_bot.mpr hs0
    have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
    rcases lt_trichotomy s 1 with hs1 | hs1 | hs1
    · have hleft : Function.leftLim (unitStep v) s = 0 := by
        refine leftLim_eq_of_eventuallyEq hne ?_ tendsto_const_nhds
        filter_upwards [self_mem_nhdsWithin] with r hr
        change (if 1 ≤ r then v else 0) = 0
        exact ite_eq_right (not_le.mpr (hr.trans hs1))
      simp [hleft, not_le.mpr hs1, hs1.ne]
    · subst s
      have hleft : Function.leftLim (unitStep v) 1 = 0 := by
        refine leftLim_eq_of_eventuallyEq hne ?_ tendsto_const_nhds
        filter_upwards [self_mem_nhdsWithin] with r hr
        change (if 1 ≤ r then v else 0) = 0
        exact ite_eq_right (not_le.mpr hr)
      simp [hleft]
    · have hleft : Function.leftLim (unitStep v) s = v := by
        refine leftLim_eq_of_eventuallyEq hne ?_ tendsto_const_nhds
        filter_upwards [Ioo_mem_nhdsLT hs1] with r hr
        simp [unitStep, hr.1.le]
      simp [hleft, hs1.le, hs1.ne']

private lemma iIndepFun_of_forall_ne_const {Ω ι β : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace β] {f : ι → Ω → β}
    (hf : ∀ i j, i ≠ j → (∃ c, f i = fun _ ↦ c) ∨ ∃ c, f j = fun _ ↦ c) : iIndepFun f P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s A _
  have htriv : ∀ i, (∃ c, f i = fun _ ↦ c) → f i ⁻¹' A i = ∅ ∨ f i ⁻¹' A i = Set.univ := by
    rintro i ⟨c, hc⟩
    by_cases hcA : c ∈ A i
    · exact Or.inr (by rw [hc, Set.preimage_const_of_mem hcA])
    · exact Or.inl (by rw [hc, Set.preimage_const_of_notMem hcA])
  by_cases he : ∃ i ∈ s, f i ⁻¹' A i = ∅
  · obtain ⟨i, hi, hiA⟩ := he
    rw [Finset.prod_eq_zero hi (by rw [hiA, measure_empty])]
    exact measure_mono_null (Set.biInter_subset_of_mem hi) (by rw [hiA, measure_empty])
  · by_cases hu : ∀ i ∈ s, f i ⁻¹' A i = Set.univ
    · rw [Set.iInter₂_congr hu, Finset.prod_congr rfl fun i hi ↦ by rw [hu i hi]]
      simp
    · push Not at hu
      obtain ⟨i, hi, hiA⟩ := hu
      have hother : ∀ j ∈ s, j ≠ i → f j ⁻¹' A j = Set.univ := by
        intro j hj hji
        rcases hf i j hji.symm with h1 | h1
        · rcases htriv i h1 with h2 | h2
          · exact absurd ⟨i, hi, h2⟩ he
          · exact absurd h2 hiA
        · rcases htriv j h1 with h2 | h2
          · exact absurd ⟨j, hj, h2⟩ he
          · exact h2
      rw [Finset.prod_eq_single_of_mem i hi fun j hj hji ↦ by rw [hother j hj hji, measure_univ]]
      congr 1
      refine Set.Subset.antisymm (Set.biInter_subset_of_mem hi) (Set.subset_iInter₂ fun j hj ↦ ?_)
      by_cases hji : j = i
      · rw [hji]
      · rw [hother j hj hji]
        exact Set.subset_univ _

private lemma isExtendedPoissonProcess_zero {Ω S T : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [Bornology S]
    [MeasurableSpace T] [Bornology T] :
    IsExtendedPoissonProcess (fun _ : Ω ↦ (0 : Measure (S × T))) P := by
  have hPoint : IsPointProcess (fun _ : Ω ↦ (0 : Measure (S × T))) P :=
    { measurable := measurable_const
      ae_isBoundedlyFinite := .of_forall fun _ ↦ inferInstance
      ae_isPointMeasure := .of_forall fun _ ↦ by
        intro B _ _
        exact ⟨0, by simp⟩ }
  have hMarked : IsMarkedPointProcess (fun _ : Ω ↦ (0 : Measure (S × T))) P :=
    { toIsPointProcess := hPoint
      ae_le_one := .of_forall fun _ _ ↦ by simp }
  refine ⟨hMarked, ?_, ?_⟩
  · simpa using (isPoissonProcess_zero (Ω := Ω) (S := S × T) (P := P))
  · simpa using (iIndepFun_of_const (P := P)
      (g := fun _ : Option (P.bind (fun _ : Ω ↦ (0 : Measure (S × T)))).fixedSites ↦
        (0 : Measure (S × T))))

private noncomputable def fairBoolMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

private instance fairBoolMeasureIsProbabilityMeasure : IsProbabilityMeasure fairBoolMeasure := by
  constructor
  simpa [fairBoolMeasure] using ENNReal.inv_two_add_inv_two

@[local simp]
private lemma fairBoolMeasure_singleton (b : Bool) : fairBoolMeasure {b} = 2⁻¹ := by
  cases b <;> simp [fairBoolMeasure]

/-- [kallenberg2021], Theorem 16.3 (ii): the representation is not unique if one does not ask that
`η` is the jump point process of `X`. For `X_t = 1 {t ≥ 1}`, one can take `a = 0` and
`η = δ_{(1, 1)}`, or `a = X` and `η = 0`. -/
theorem exists_isMonotoneRepresentation_ne_and_not_ae_eq :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1))
      (a a' : ℝ≥0 → EuclideanSpace ℝ (Fin 1)) (η η' : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))),
      IsProbabilityMeasure P ∧ IsMonotoneRepresentation X a η P ∧ IsMonotoneRepresentation X a' η' P ∧ a ≠ a' ∧
        ¬ ∀ᵐ ω ∂P, η ω = η' ω := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he0 : e ≠ 0 := by
    intro he
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) he
    simp [e] at h
  let j : JumpVector (EuclideanSpace ℝ (Fin 1)) := ⟨e, he0⟩
  let P : Measure Unit := Measure.dirac ()
  let unitProbability : IsProbabilityMeasure P := by
    dsimp [P]
    infer_instance
  let X : ℝ≥0 → Unit → EuclideanSpace ℝ (Fin 1) := fun t _ ↦ unitStep e t
  let η : Unit → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1))) :=
    fun _ ↦ Measure.dirac ((1 : ℝ≥0), j)
  let η' : Unit → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1))) := fun _ ↦ 0
  have hbind : P.bind η = Measure.dirac ((1 : ℝ≥0), j) := by
    simp [P, η, Measure.bind_const]
  have hdirac : IsMonotoneRepresentation X 0 η P := by
    refine
      { isCadlag_drift := IsCadlag.const
        monotone_drift := ?_
        drift_zero := rfl
        isExtendedPoissonProcess := (Kallenberg.isExtendedPoissonProcess_dirac (P := P) 1 j).1
        measure_zero := ?_
        measure_compl_orthant := ?_
        lintegral_lt_top := ?_
        integrable := ?_
        ae_eq := ?_ }
    · intro s t _
      simp [nonnegOrthant]
    · rw [hbind, Measure.dirac_apply]
      simp
    · rw [hbind, Measure.dirac_apply]
      simp [j, JumpVector.val, e, nonnegOrthant]
    · intro t
      rw [hbind, setLIntegral_dirac]
      split_ifs <;> simp [j]
    · exact .of_forall fun _ _ ↦ (integrable_dirac (by simp)).integrableOn
    · refine .of_forall fun _ t ↦ ?_
      change unitStep e t = 0 + ∫ p in Set.Ioc 0 t ×ˢ Set.univ, p.2.val ∂Measure.dirac ((1 : ℝ≥0), j)
      rw [zero_add, setIntegral_dirac]
      by_cases ht : 1 ≤ t
      · have hm : ((1 : ℝ≥0), j) ∈ Set.Ioc 0 t ×ˢ Set.univ :=
          ⟨⟨zero_lt_one, ht⟩, Set.mem_univ _⟩
        simp [unitStep, ht, hm, j, JumpVector.val]
      · have hm : ((1 : ℝ≥0), j) ∉ Set.Ioc 0 t ×ˢ Set.univ := by simp [ht]
        simp [unitStep, ht, hm]
  have hzero : IsMonotoneRepresentation X (unitStep e) η' P := by
    refine
      { isCadlag_drift := isCadlag_unitStep e
        monotone_drift := ?_
        drift_zero := by simp [unitStep]
        isExtendedPoissonProcess := isExtendedPoissonProcess_zero
        measure_zero := by simp [η']
        measure_compl_orthant := by simp [η']
        lintegral_lt_top := by simp [η']
        integrable := .of_forall fun _ _ ↦ by
          simp only [η']
          exact integrable_zero_measure.integrableOn
        ae_eq := .of_forall fun _ _ ↦ by simp [X, η'] }
    intro s t hst
    by_cases hs : 1 ≤ s
    · have ht : 1 ≤ t := hs.trans hst
      simp [unitStep, hs, ht, nonnegOrthant]
    · by_cases ht : 1 ≤ t <;>
        simp [unitStep, hs, ht, nonnegOrthant, e]
  refine ⟨Unit, inferInstance, P, X, 0, unitStep e, η, η', unitProbability, hdirac, hzero, ?_, ?_⟩
  · intro h
    apply he0
    have h1 := congrFun h 1
    simpa [unitStep] using h1.symm
  · intro h
    have heq : η () = η' () := by
      simpa [P] using h
    have hm := congrArg (fun μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1))) ↦ μ Set.univ) heq
    simp [η, η'] at hm

/-- [kallenberg2021], Lemma 16.8, the reading without a condition at the fixed times does not hold:
two processes with jointly independent increments, of pure jump type, that never jump together, need
not be independent. For `H` with `P(H = 0) = P(H = 1) = 1/2`, take `X_t = H 1 {t ≥ 1}` and
`Y_t = (1 - H) 1 {t ≥ 1}`. -/
theorem exists_pathJump_eq_zero_or_and_not_indepFun :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)), IsProbabilityMeasure P ∧
      (∀ t, Measurable (X t)) ∧ (∀ t, Measurable (Y t)) ∧ HasIndepIncrements (fun t ω ↦ (X t ω, Y t ω)) P ∧
        (∀ ω, IsCadlag fun t ↦ X t ω) ∧ (∀ ω, IsPureJumpPath fun t ↦ Y t ω) ∧ (∀ ω, X 0 ω = 0) ∧ (∀ ω, Y 0 ω = 0) ∧
          (∀ ω t, pathJump (fun s ↦ X s ω) t = 0 ∨ pathJump (fun s ↦ Y s ω) t = 0) ∧
            ¬ IndepFun (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he0 : e ≠ 0 := by
    intro he
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) he
    simp [e] at h
  let X : ℝ≥0 → Bool → EuclideanSpace ℝ (Fin 1) :=
    fun t ω ↦ unitStep (if ω then e else 0) t
  let Y : ℝ≥0 → Bool → EuclideanSpace ℝ (Fin 1) :=
    fun t ω ↦ unitStep (if ω then 0 else e) t
  have hindep : HasIndepIncrements (fun t ω ↦ (X t ω, Y t ω)) fairBoolMeasure := by
    apply HasIndepIncrements.of_nat
    intro t ht _
    apply iIndepFun_of_forall_ne_const
    intro i j hij
    have hconst : ∀ k, ¬ (t k < 1 ∧ 1 ≤ t (k + 1)) →
        (fun ω ↦ (X (t (k + 1)) ω, Y (t (k + 1)) ω) - (X (t k) ω, Y (t k) ω)) =
          fun _ ↦ 0 := by
      intro k hk
      funext ω
      by_cases hk1 : 1 ≤ t k
      · have hk2 : 1 ≤ t (k + 1) := hk1.trans (ht (Nat.le_succ k))
        simp [X, Y, unitStep, hk1, hk2]
      · have hkt : t k < 1 := lt_of_not_ge hk1
        have hk2 : ¬ 1 ≤ t (k + 1) := fun h ↦ hk ⟨hkt, h⟩
        simp [X, Y, unitStep, hk1, hk2]
    by_cases hi : t i < 1 ∧ 1 ≤ t (i + 1)
    · refine Or.inr ⟨0, hconst j ?_⟩
      rintro ⟨hj0, hj1⟩
      rcases lt_or_gt_of_ne hij with hij' | hij'
      · have hle : 1 ≤ t j := hi.2.trans (ht hij')
        exact (not_lt_of_ge hle) hj0
      · have hle : t (j + 1) ≤ t i := ht (Nat.succ_le_of_lt hij')
        have hlt : t (j + 1) < 1 := hle.trans_lt hi.1
        exact (not_lt_of_ge hj1) hlt
    · exact Or.inl ⟨0, hconst i hi⟩
  have hnot : ¬ IndepFun (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) fairBoolMeasure := by
    intro h
    have heval : IndepFun (X 1) (Y 1) fairBoolMeasure := by
      simpa only [Function.comp_def] using
        h.comp (measurable_pi_apply (1 : ℝ≥0)) (measurable_pi_apply (1 : ℝ≥0))
    have hmul := heval.measure_inter_preimage_eq_mul ({0} : Set (EuclideanSpace ℝ (Fin 1)))
      ({0} : Set (EuclideanSpace ℝ (Fin 1))) (measurableSet_singleton 0) (measurableSet_singleton 0)
    have hleft : X 1 ⁻¹' {0} ∩ Y 1 ⁻¹' {0} = (∅ : Set Bool) := by
      ext ω
      cases ω <;> simp [X, Y, unitStep, he0]
    have hx : X 1 ⁻¹' {0} = {false} := by
      ext ω
      cases ω <;> simp [X, unitStep, he0]
    have hy : Y 1 ⁻¹' {0} = {true} := by
      ext ω
      cases ω <;> simp [Y, unitStep, he0]
    rw [hleft, hx, hy, measure_empty, fairBoolMeasure_singleton, fairBoolMeasure_singleton] at hmul
    norm_num at hmul
  refine ⟨Bool, ⊤, fairBoolMeasure, X, Y, inferInstance, ?_, ?_, hindep, ?_, ?_, ?_, ?_, ?_, hnot⟩
  · intro t
    exact measurable_of_countable _
  · intro t
    exact measurable_of_countable _
  · intro ω
    exact isCadlag_unitStep _
  · intro ω
    exact isPureJumpPath_unitStep _
  · intro ω
    simp [X, unitStep]
  · intro ω
    simp [Y, unitStep]
  · intro ω t
    change pathJump (unitStep (if ω then e else 0)) t = 0 ∨
      pathJump (unitStep (if ω then 0 else e)) t = 0
    cases ω <;> by_cases ht : t = 1 <;> simp [pathJump_unitStep, ht]

end Kallenberg.Internal.LevyProcesses
