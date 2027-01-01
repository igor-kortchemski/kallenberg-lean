/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.Internal.Conditioning.Extension
public import Kallenberg.Internal.JumpProcess.Paths
public import Kallenberg.JumpProcess.MeasurableDiagonal
public import Mathlib.Tactic.DeriveCountable

/-! # Proofs for `Kallenberg.JumpProcess.SemigroupDifferentiability`

The statements are in `Kallenberg.JumpProcess.SemigroupDifferentiability`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v w

namespace Kallenberg.Internal.PureJump.SemigroupDifferentiability

/-! ### 13.9: a quotient of the state space with a measurable diagonal -/

section Differentiability

variable {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}

/-- Names for the sets of a countable class that contains given sets and is stable under
intersections and under the kernels at rational times. -/
private inductive Code : Type
  | base (n : ℕ)
  | inter (a b : Code)
  | level (q r : ℚ) (a : Code)
  deriving Countable

private def Code.eval (μ : ℝ≥0 → Kernel S S) (C : ℕ → Set S) : Code → Set S
  | base n => C n
  | inter a b => a.eval μ C ∩ b.eval μ C
  | level q r a => {y | μ (q : ℝ).toNNReal y (a.eval μ C) < ((r : ℝ).toNNReal : ℝ≥0∞)}

private lemma Code.measurableSet_eval {C : ℕ → Set S} (hC : ∀ n, MeasurableSet (C n)) : ∀ c : Code, MeasurableSet (c.eval μ C)
  | base n => hC n
  | inter a b => (a.measurableSet_eval hC).inter (b.measurableSet_eval hC)
  | level _ _ a => measurableSet_lt ((μ _).measurable_coe (a.measurableSet_eval hC)) measurable_const

private lemma exists_rat_seq (t : ℝ≥0) : ∃ q : ℕ → ℚ, Tendsto (fun n ↦ ((q n : ℚ) : ℝ).toNNReal) atTop (𝓝[>] t) := by
  have h : ∀ n : ℕ, ∃ q : ℚ, (t : ℝ) < q ∧ (q : ℝ) < t + 1 / ((n : ℝ) + 1) := fun n ↦
    exists_rat_btwn (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)
  choose q h1 h2 using h
  refine ⟨q, tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ ?_⟩⟩
  · have h3 : Tendsto (fun n ↦ ((q n : ℚ) : ℝ)) atTop (𝓝 (t : ℝ)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n ↦ (h1 n).le) (fun n ↦ (h2 n).le)
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h4 := (continuous_real_toNNReal.tendsto (t : ℝ)).comp h3
    rwa [Real.toNNReal_coe] at h4
  · exact Real.lt_toNNReal_iff_coe_lt.2 (h1 n)

private lemma eq_of_forall_rat_lt_iff {a b : ℝ≥0∞} (h : ∀ r : ℚ, a < ((r : ℝ).toNNReal : ℝ≥0∞) ↔ b < ((r : ℝ).toNNReal : ℝ≥0∞)) : a = b := by
  refine le_antisymm (le_of_not_gt fun hlt ↦ ?_) (le_of_not_gt fun hlt ↦ ?_)
  · obtain ⟨r, -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hlt
    exact absurd ((h r).2 h1) (not_lt.2 h2.le)
  · obtain ⟨r, -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hlt
    exact absurd ((h r).1 h1) (not_lt.2 h2.le)

private lemma transition_eq_map (hQ : IsPureJumpFamily μ Q) (t : ℝ≥0) (x : S) : μ t x = (Q x).map fun y ↦ y.1 t := by
  have hXm := Kallenberg.Internal.JumpProcess.measurable_pureJumpPath_apply (S := S)
  have hprob := (hQ.isPathLaw x).isProbabilityMeasure
  have h := Kallenberg.Internal.Markov.map_eq_bind_initial (hQ.isPathLaw x).hasTransitionKernels t
  have h0 := (hQ.isPathLaw x).map_bot
  have hb : (⊥ : ℝ≥0) = 0 := rfl
  rw [hb] at h0
  rw [h0, Measure.dirac_bind (μ t).measurable, Measure.map_map (measurable_pi_apply t) measurable_subtype_coe] at h
  exact h.symm

private lemma tendsto_transition_right (hQ : IsPureJumpFamily μ Q) (x : S) (t : ℝ≥0) {B : Set S} (hB : MeasurableSet B) :
    Tendsto (fun s ↦ μ s x B) (𝓝[>] t) (𝓝 (μ t x B)) := by
  have hXm := Kallenberg.Internal.JumpProcess.measurable_pureJumpPath_apply (S := S)
  have : IsMarkovKernel Q := Kallenberg.Internal.JumpProcess.isMarkovKernel_of_isPureJumpFamily hQ
  simp only [transition_eq_map hQ, Measure.map_apply (hXm _) hB]
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ (hXm t hB) (fun s ↦ hXm s hB) (ae_of_all _ fun y ↦ ?_)
  filter_upwards [y.2.eventually_right t] with s hs
  simp [hs]

/-- The quotient by a countable class of sets that contains the sets `C n`: it has a measurable
diagonal, and it carries the image of the process. -/
private lemma exists_quotient_nat (hQ : IsPureJumpFamily μ Q) {C : ℕ → Set S} (hC : ∀ n, MeasurableSet (C n)) :
    ∃ (S' : Type) (_ : MeasurableSpace S') (_ : MeasurableEq S') (g : S → S') (μ' : ℝ≥0 → Kernel S' S') (Q' : Kernel S' (PureJumpPath S')),
      Measurable g ∧ Function.Surjective g ∧ (∀ n, ∃ B, MeasurableSet B ∧ g ⁻¹' B = C n) ∧ IsPureJumpFamily μ' Q' ∧
        ∀ t x, μ' t (g x) = (μ t x).map g := by
  have hμm : ∀ t, IsMarkovKernel (μ t) := hQ.isTransitionSemigroup.isMarkovKernel
  let S' : Type := Set.range fun (x : S) (c : Code) ↦ x ∈ c.eval μ C
  let g : S → S' := fun x ↦ ⟨fun c ↦ x ∈ c.eval μ C, x, rfl⟩
  let A : Code → Set S' := fun c ↦ {y | y.1 c}
  let mS' : MeasurableSpace S' := MeasurableSpace.generateFrom (Set.range A)
  have hsurj : Function.Surjective g := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  have hA : ∀ c, MeasurableSet (A c) := fun c ↦ MeasurableSpace.measurableSet_generateFrom ⟨c, rfl⟩
  have hgA : ∀ c, g ⁻¹' A c = c.eval μ C := fun c ↦ rfl
  have hg : Measurable g := by
    refine measurable_generateFrom ?_
    rintro _ ⟨c, rfl⟩
    exact Code.measurableSet_eval hC c
  have hpi : IsPiSystem (Set.range A) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -
    refine ⟨a.inter b, ?_⟩
    ext y
    obtain ⟨x, rfl⟩ := hsurj y
    rfl
  have hEq : MeasurableEq S' := by
    refine ⟨?_⟩
    have : Set.diagonal S' = ⋂ c, ((A c ×ˢ A c) ∪ ((A c)ᶜ ×ˢ (A c)ᶜ)) := by
      ext ⟨y, z⟩
      simp only [Set.mem_diagonal_iff, Set.mem_iInter, Set.mem_union, Set.mem_prod, Set.mem_compl_iff]
      constructor
      · rintro rfl c
        exact (em (y ∈ A c)).imp (fun h ↦ ⟨h, h⟩) fun h ↦ ⟨h, h⟩
      · intro h
        refine Subtype.ext (funext fun c ↦ propext ?_)
        rcases h c with h | h
        · exact ⟨fun _ ↦ h.2, fun _ ↦ h.1⟩
        · exact ⟨fun h' ↦ absurd h' h.1, fun h' ↦ absurd h' h.2⟩
    rw [this]
    exact .iInter fun c ↦ ((hA c).prod (hA c)).union ((hA c).compl.prod (hA c).compl)
  let sec : S' → S := Function.surjInv hsurj
  have hsec : ∀ y, g (sec y) = y := Function.surjInv_eq hsurj
  have hlevel : ∀ x x' : S, g x = g x' → ∀ t, (μ t x).map g = (μ t x').map g := by
    intro x x' hxx' t
    have hprob : ∀ z, IsProbabilityMeasure ((μ t z).map g) := fun z ↦ (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
    refine ext_of_generate_finite (Set.range A) rfl hpi ?_ (by simp)
    rintro _ ⟨c, rfl⟩
    rw [Measure.map_apply hg (hA c), Measure.map_apply hg (hA c), hgA]
    obtain ⟨q, hq⟩ := exists_rat_seq t
    have hcm := Code.measurableSet_eval (μ := μ) hC c
    have h1 := (tendsto_transition_right hQ x t hcm).comp hq
    have h2 := (tendsto_transition_right hQ x' t hcm).comp hq
    refine tendsto_nhds_unique (h1.congr fun n ↦ ?_) h2
    refine eq_of_forall_rat_lt_iff fun r ↦ ?_
    have h3 : (x ∈ (Code.level (q n) r c).eval μ C) = (x' ∈ (Code.level (q n) r c).eval μ C) :=
      congrFun (congrArg Subtype.val hxx') (Code.level (q n) r c)
    exact iff_of_eq h3
  have hmeas : ∀ t, Measurable fun y ↦ (μ t (sec y)).map g := by
    intro t
    have hprob : ∀ y, IsProbabilityMeasure ((μ t (sec y)).map g) := fun y ↦
      (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (S := Set.range A) rfl hpi ?_
    rintro _ ⟨c, rfl⟩
    have hcm := Code.measurableSet_eval (μ := μ) hC c
    simp only [Measure.map_apply hg (hA c), hgA]
    have hrat : ∀ q : ℚ, Measurable fun y ↦ μ (q : ℝ).toNNReal (sec y) (c.eval μ C) := by
      intro q
      refine measurable_of_Iio fun r ↦ ?_
      have : (fun y ↦ μ (q : ℝ).toNNReal (sec y) (c.eval μ C)) ⁻¹' Set.Iio r =
          ⋃ r' : {r' : ℚ // ((r' : ℝ).toNNReal : ℝ≥0∞) < r}, A (Code.level q r' c) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion]
        have hy : ∀ r' : ℚ, y ∈ A (Code.level q r' c) ↔ μ (q : ℝ).toNNReal (sec y) (c.eval μ C) < ((r' : ℝ).toNNReal : ℝ≥0∞) := by
          intro r'
          have h1 : g (sec y) ∈ A (Code.level q r' c) ↔ μ (q : ℝ).toNNReal (sec y) (c.eval μ C) < ((r' : ℝ).toNNReal : ℝ≥0∞) := Iff.rfl
          rwa [hsec] at h1
        constructor
        · intro h
          obtain ⟨r', -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 h
          exact ⟨⟨r', h2⟩, (hy r').2 h1⟩
        · rintro ⟨⟨r', h2⟩, h1⟩
          exact ((hy r').1 h1).trans h2
      rw [this]
      exact .iUnion fun _ ↦ hA _
    obtain ⟨q, hq⟩ := exists_rat_seq t
    exact measurable_of_tendsto_metrizable (fun n ↦ hrat (q n))
      (tendsto_pi_nhds.2 fun y ↦ (tendsto_transition_right hQ (sec y) t hcm).comp hq)
  let μ' : ℝ≥0 → Kernel S' S' := fun t ↦ ⟨fun y ↦ (μ t (sec y)).map g, hmeas t⟩
  have hμ' : ∀ t x, μ' t (g x) = (μ t x).map g := fun t x ↦ hlevel _ _ (hsec (g x)) t
  have hsemi : Kernel.IsTransitionSemigroup μ' := by
    refine ⟨fun t ↦ ⟨fun y ↦ (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance⟩, ?_, fun s t ↦ ?_⟩
    · ext1 y
      obtain ⟨x, rfl⟩ := hsurj y
      rw [hμ', hQ.isTransitionSemigroup.zero, Kernel.id_apply, Kernel.id_apply, Measure.map_dirac' hg]
    · ext y B hB
      obtain ⟨x, rfl⟩ := hsurj y
      rw [hμ', hQ.isTransitionSemigroup.add, Measure.map_apply hg hB, Kernel.comp_apply' _ _ _ (hg hB), Kernel.comp_apply' _ _ _ hB, hμ',
        lintegral_map ((μ' t).measurable_coe hB) hg]
      refine lintegral_congr fun z ↦ ?_
      rw [hμ', Measure.map_apply hg hB]
  have hXm := Kallenberg.Internal.JumpProcess.measurable_pureJumpPath_apply (S := S)
  have hmk : IsMarkovKernel Q := Kallenberg.Internal.JumpProcess.isMarkovKernel_of_isPureJumpFamily hQ
  obtain ⟨Q', hQ'⟩ := Kallenberg.Internal.JumpProcess.exists_isPureJumpFamily (μ := μ') hsemi (Ω := fun _ ↦ PureJumpPath S) (P := fun y ↦ Q (sec y))
    (𝓕 := fun _ ↦ Filtration.induced (fun (t : ℝ≥0) (y : PureJumpPath S) ↦ y.1 t) hXm) (X := fun _ t y ↦ g (y.1 t))
    (by
      intro y
      have h1 : HasTransitionKernels (fun (t : ℝ≥0) (y : PureJumpPath S) ↦ y.1 t)
          (Filtration.induced (fun (t : ℝ≥0) (y : PureJumpPath S) ↦ y.1 t) hXm) (fun s t ↦ μ (t - s)) (Q (sec y)) := by
        refine Kallenberg.Internal.Markov.hasTransitionKernels_induced_of_map
          (X := fun (t : ℝ≥0) (y : PureJumpPath S) ↦ y.1 t) (μ := fun s t ↦ μ (t - s)) hXm ?_
        simpa using (hQ.isPathLaw (sec y)).hasTransitionKernels
      refine ⟨fun t ↦ hg.comp (h1.adapted t), fun s t _ ↦ hsemi.isMarkovKernel _, fun s t hst B hB ↦ ?_⟩
      refine (h1.condProb hst (hg hB)).trans (ae_of_all _ fun ω ↦ ?_)
      simp only [hμ', measureReal_def, Measure.map_apply hg hB])
    (by
      intro y
      have h1 := Kallenberg.Internal.JumpProcess.map_apply_zero_of_isPureJumpFamily hQ (sec y)
      have h2 := congrArg (Measure.map g) h1
      rw [Measure.map_map hg (hXm 0), Measure.map_dirac' hg, hsec] at h2
      exact h2)
    (by
      intro y
      refine ae_of_all _ fun ω ↦ ⟨fun t ↦ (ω.2.eventually_right t).mono fun s hs ↦ congrArg g hs, fun t ↦ ?_⟩
      obtain ⟨a, ha⟩ := ω.2.eventually_left t
      exact ⟨g a, ha.mono fun s hs ↦ congrArg g hs⟩)
  exact ⟨S', mS', hEq, g, μ', Q', hg, hsurj, fun n ↦ ⟨A (.base n), hA _, rfl⟩, hQ', hμ'⟩

/-- The measure `ν` gives the derivative at `x`. -/
private def IsRateAt (μ : ℝ≥0 → Kernel S S) (x : S) (ν : Measure S) : Prop :=
  ∀ f : S → ℝ, Measurable f → (∃ C, ∀ y, |f y| ≤ C) →
    (∀ t : ℝ≥0, HasDerivWithinAt (fun s : ℝ ↦ ∫ z, f z ∂μ s.toNNReal x)
      (∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂ν) (Set.Ici 0) t) ∧
    Continuous fun t : ℝ≥0 ↦ ∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂ν

/-- The derivative at `0` of `t ↦ μ_t(x, B)`. -/
private noncomputable def rate (μ : ℝ≥0 → Kernel S S) (x : S) (B : Set S) : ℝ :=
  derivWithin (fun s : ℝ ↦ (μ s.toNNReal x).real B) (Set.Ici 0) 0

private lemma IsRateAt.rate_eq {x : S} {ν : Measure S} (h : IsRateAt μ x ν) (h0 : μ 0 = Kernel.id) {B : Set S} (hB : MeasurableSet B) (hx : x ∉ B) :
    rate μ x B = ν.real B := by
  have h1 := (h (B.indicator 1) (measurable_one.indicator hB) ⟨1, fun y ↦ by by_cases hy : y ∈ B <;> simp [hy]⟩).1 0
  simp only [integral_indicator_one hB, h0, Kernel.id_apply, NNReal.coe_zero] at h1
  have h2 : ∀ y, (Measure.dirac y).real B = B.indicator (1 : S → ℝ) y := fun y ↦ by
    by_cases hy : y ∈ B <;> simp [measureReal_def, Measure.dirac_apply' _ hB, hy]
  simp only [h2, Set.indicator_of_notMem hx, sub_zero, integral_indicator_one hB] at h1
  exact h1.derivWithin (uniqueDiffOn_Ici (0 : ℝ) 0 Set.self_mem_Ici)

/-- The quotient, with the rate measure at the image of `x`. -/
private lemma exists_quotient (hQ : IsPureJumpFamily μ Q) (x : S) {ι : Type*} [Countable ι] [Nonempty ι] {C : ι → Set S}
    (hC : ∀ i, MeasurableSet (C i)) :
    ∃ (S' : Type) (_ : MeasurableSpace S') (_ : MeasurableSingletonClass S') (g : S → S') (μ' : ℝ≥0 → Kernel S' S') (β : Measure S'),
      Measurable g ∧ Function.Surjective g ∧ (∀ i, ∃ B, MeasurableSet B ∧ g ⁻¹' B = C i) ∧ (∀ t x, μ' t (g x) = (μ t x).map g) ∧
        IsFiniteMeasure β ∧ β {g x} = 0 ∧ IsRateAt μ' (g x) β ∧
          ∀ B, MeasurableSet B → g x ∉ B → rate μ x (g ⁻¹' B) = β.real B := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  obtain ⟨S', mS', hEq, g, μ', Q', hg, hsurj, hCg, hQ', hμ'⟩ := exists_quotient_nat hQ fun n ↦ hC (e n)
  obtain ⟨α, ⟨hα, hfin, hdiag⟩, -⟩ := Kallenberg.existsUnique_hasRateKernel_of_measurableEq hQ'
  have hr : IsRateAt μ' (g x) (α (g x)) := fun f hf hb ↦
    Kallenberg.hasDerivWithinAt_semigroup_of_hasOptionalRateKernel (Kallenberg.hasOptionalRateKernel_of_hasRateKernel_of_measurableEq hα) hf hb (g x)
  refine ⟨S', mS', inferInstance, g, μ', α (g x), hg, hsurj, fun i ↦ ?_, hμ', ⟨hfin (g x)⟩, hdiag (g x), hr, fun B hB hx ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := he i
    exact hCg n
  · rw [← hr.rate_eq hQ'.isTransitionSemigroup.zero hB hx]
    simp only [rate, hμ', measureReal_def, Measure.map_apply hg hB]

private lemma exists_isRateAt (hQ : IsPureJumpFamily μ Q) (x : S) :
    ∃ ν : Measure S, IsFiniteMeasure ν ∧ (∃ N, MeasurableSet N ∧ x ∈ N ∧ ν N = 0) ∧ IsRateAt μ x ν := by
  -- the rates are bounded
  have hbdd : ∃ M, ∀ B, MeasurableSet B → x ∉ B → rate μ x B ≤ M := by
    by_contra! hcon
    choose B hB hx hlt using fun n : ℕ ↦ hcon n
    obtain ⟨S', _, _, g, μ', β, hg, hsurj, hC, hμ', hfin, -, -, hrate⟩ := exists_quotient hQ x hB
    obtain ⟨n, hn⟩ := exists_nat_gt (β.real Set.univ)
    obtain ⟨B', hB', hBn⟩ := hC n
    have h1 := hlt n
    rw [← hBn, hrate B' hB' (fun h ↦ hx n (hBn ▸ h))] at h1
    exact absurd (h1.trans_le (measureReal_mono (Set.subset_univ _))) (not_lt.2 hn.le)
  -- a set of largest rate
  have hW : ∃ W, MeasurableSet W ∧ x ∉ W ∧ ∀ B, MeasurableSet B → x ∉ B → rate μ x B ≤ rate μ x W := by
    obtain ⟨M, hM⟩ := hbdd
    let R : Set ℝ := {r | ∃ B, MeasurableSet B ∧ x ∉ B ∧ rate μ x B = r}
    have hR : R.Nonempty := ⟨_, ∅, .empty, Set.notMem_empty _, rfl⟩
    have hRb : BddAbove R := ⟨M, by rintro _ ⟨B, hB, hx, rfl⟩; exact hM B hB hx⟩
    obtain ⟨u, -, hu, huR⟩ := exists_seq_tendsto_sSup hR hRb
    choose B hB hx hBu using huR
    have hU : MeasurableSet (⋃ n, B n) := .iUnion hB
    have hxU : x ∉ ⋃ n, B n := by simpa using hx
    refine ⟨⋃ n, B n, hU, hxU, fun D hD hxD ↦ ?_⟩
    have h1 : sSup R ≤ rate μ x (⋃ n, B n) := by
      refine le_of_tendsto' hu fun n ↦ ?_
      obtain ⟨S', _, _, g, μ', β, hg, hsurj, hC, hμ', hfin, -, -, hrate⟩ :=
        exists_quotient hQ x (C := fun b : Bool ↦ if b then B n else ⋃ n, B n) (by rintro (_ | _) <;> simp [hB n, hU])
      obtain ⟨B₁, hB₁, h₁⟩ := hC true
      obtain ⟨B₂, hB₂, h₂⟩ := hC false
      simp only [ite_true, Bool.false_eq_true, ite_false] at h₁ h₂
      have hsub : B₁ ⊆ B₂ := by
        rw [← hsurj.preimage_subset_preimage_iff, h₁, h₂]
        exact Set.subset_iUnion B n
      rw [← hBu n, ← h₁, ← h₂, hrate _ hB₁ fun h ↦ hx n (h₁ ▸ h), hrate _ hB₂ fun h ↦ hxU (h₂ ▸ h)]
      exact measureReal_mono hsub
    exact (le_csSup hRb ⟨D, hD, hxD, rfl⟩).trans h1
  obtain ⟨W, hWm, hxW, hmax⟩ := hW
  have hxi : ∀ B : Set S, x ∉ B ∩ W := fun B h ↦ hxW h.2
  have hempty : rate μ x ∅ = 0 := by simp [rate]
  let ν : Measure S := Measure.ofMeasurable (fun B _ ↦ ENNReal.ofReal (rate μ x (B ∩ W))) (by simp [hempty]) (by
    intro f hf hd
    obtain ⟨S', _, _, g, μ', β, hg, hsurj, hC, hμ', hfin, -, -, hrate⟩ := exists_quotient hQ x fun i ↦ (hf i).inter hWm
    choose F hF hFf using hC
    have hr : ∀ i, ENNReal.ofReal (rate μ x (f i ∩ W)) = β (F i) := fun i ↦ by
      rw [← hFf i, hrate _ (hF i) fun h ↦ hxi (f i) (hFf i ▸ h), ofReal_measureReal]
    have hUn : (⋃ i, f i) ∩ W = g ⁻¹' ⋃ i, F i := by
      rw [Set.iUnion_inter, Set.preimage_iUnion]
      exact Set.iUnion_congr fun i ↦ (hFf i).symm
    have hdF : Pairwise (Function.onFun Disjoint F) := fun i j hij ↦ by
      have h1 : Disjoint (g ⁻¹' F i) (g ⁻¹' F j) := by
        rw [hFf, hFf]
        exact (hd hij).mono Set.inter_subset_left Set.inter_subset_left
      exact Disjoint.of_preimage hsurj h1
    simp only [hr]
    rw [hUn, hrate _ (.iUnion hF) fun h ↦ hxi (⋃ i, f i) (hUn ▸ h), ofReal_measureReal, measure_iUnion hdF hF])
  have hν : ∀ B, MeasurableSet B → ν B = ENNReal.ofReal (rate μ x (B ∩ W)) := fun B hB ↦ Measure.ofMeasurable_apply B hB
  have hνfin : IsFiniteMeasure ν := ⟨by rw [hν _ .univ]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨ν, hνfin, ⟨Wᶜ, hWm.compl, hxW, by rw [hν _ hWm.compl]; simp [hempty]⟩, fun f hf hb ↦ ?_⟩
  obtain ⟨S', _, _, g, μ', β, hg, hsurj, hC, hμ', hfin, hβx, hβ, hrate⟩ :=
    exists_quotient hQ x (C := fun o : Option ℚ ↦ o.elim W fun q ↦ f ⁻¹' Set.Iio (q : ℝ)) (by
      rintro (_ | q)
      · exact hWm
      · exact hf measurableSet_Iio)
  obtain ⟨W', hW', hWW'⟩ := hC none
  simp only [Option.elim_none] at hWW'
  have hgW : g x ∉ W' := fun h ↦ hxW (hWW' ▸ h)
  -- the image of `ν` is the rate measure of the quotient
  have hzero : β W'ᶜ = 0 := by
    have hD : MeasurableSet (W'ᶜ \ {g x}) := hW'.compl.diff (measurableSet_singleton _)
    have h1 := hmax (g ⁻¹' ((W'ᶜ \ {g x}) ∪ W')) (hg (hD.union hW')) (by
      simp only [Set.mem_preimage, Set.mem_union, not_or]
      exact ⟨fun h ↦ h.2 rfl, hgW⟩)
    rw [hrate _ (hD.union hW') (by
      simp only [Set.mem_union, not_or]
      exact ⟨fun h ↦ h.2 rfl, hgW⟩), ← hWW', hrate _ hW' hgW,
      measureReal_union (Set.disjoint_left.2 fun _ h h' ↦ h.1 h') hW'] at h1
    have h2 : β.real (W'ᶜ \ {g x}) = 0 := le_antisymm (by linarith) measureReal_nonneg
    rw [measureReal_eq_zero_iff] at h2
    refine measure_mono_null (t := (W'ᶜ \ {g x}) ∪ {g x}) ?_ (measure_union_null h2 hβx)
    intro y hy
    by_cases hyx : y = g x
    · exact Or.inr hyx
    · exact Or.inl ⟨hy, hyx⟩
  have hmap : ν.map g = β := by
    ext B hB
    rw [Measure.map_apply hg hB, hν _ (hg hB), ← hWW', ← Set.preimage_inter, hrate _ (hB.inter hW') fun h ↦ hgW h.2, ofReal_measureReal]
    refine le_antisymm (measure_mono Set.inter_subset_left) ?_
    calc β B ≤ β ((B ∩ W') ∪ W'ᶜ) := measure_mono fun y hy ↦ (em (y ∈ W')).imp (fun h ↦ ⟨hy, h⟩) id
      _ ≤ β (B ∩ W') + β W'ᶜ := measure_union_le _ _
      _ = β (B ∩ W') := by rw [hzero, add_zero]
  -- `f` is a function on the quotient
  let f' : S' → ℝ := fun y ↦ f (Function.surjInv hsurj y)
  have hlt : ∀ q : ℚ, ∃ B, MeasurableSet B ∧ g ⁻¹' B = f ⁻¹' Set.Iio (q : ℝ) := fun q ↦ hC (some q)
  have hff : ∀ y, f' (g y) = f y := by
    intro y
    have h1 : g (Function.surjInv hsurj (g y)) = g y := Function.surjInv_eq hsurj _
    have h2 : ∀ q : ℚ, f' (g y) < q ↔ f y < q := by
      intro q
      obtain ⟨B, -, hBq⟩ := hlt q
      have h3 : ∀ z, f z < q ↔ g z ∈ B := fun z ↦ by
        change z ∈ f ⁻¹' Set.Iio (q : ℝ) ↔ z ∈ g ⁻¹' B
        rw [hBq]
      rw [h3, h3, h1]
    refine le_antisymm (le_of_not_gt fun h ↦ ?_) (le_of_not_gt fun h ↦ ?_)
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
      exact absurd ((h2 q).2 hq1) (not_lt.2 hq2.le)
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
      exact absurd ((h2 q).1 hq1) (not_lt.2 hq2.le)
  have hf' : Measurable f' := by
    refine measurable_of_Iio fun r ↦ ?_
    choose B hB hBq using hlt
    have : f' ⁻¹' Set.Iio r = ⋃ q : {q : ℚ // (q : ℝ) < r}, B q := by
      ext y
      obtain ⟨z, rfl⟩ := hsurj y
      have h3 : ∀ q : ℚ, g z ∈ B q ↔ f z < q := fun q ↦ by
        change z ∈ g ⁻¹' B q ↔ z ∈ f ⁻¹' Set.Iio (q : ℝ)
        rw [hBq]
      simp only [Set.mem_preimage, Set.mem_Iio, hff, Set.mem_iUnion, h3]
      constructor
      · intro h
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
        exact ⟨⟨q, hq2⟩, hq1⟩
      · rintro ⟨⟨q, hq2⟩, hq1⟩
        exact hq1.trans hq2
    rw [this]
    exact .iUnion fun q ↦ hB q
  have hint : ∀ t y, ∫ z, f' z ∂μ' t (g y) = ∫ z, f z ∂μ t y := by
    intro t y
    rw [hμ', integral_map hg.aemeasurable hf'.aestronglyMeasurable]
    simp only [hff]
  have hint' : ∀ t, ∫ y, ((∫ z, f' z ∂μ' t y) - ∫ z, f' z ∂μ' t (g x)) ∂β = ∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂ν := by
    intro t
    have hm : StronglyMeasurable fun y ↦ (∫ z, f' z ∂μ' t y) - ∫ z, f' z ∂μ' t (g x) :=
      (hf'.stronglyMeasurable.integral_kernel).sub stronglyMeasurable_const
    rw [← hmap, integral_map hg.aemeasurable hm.aestronglyMeasurable]
    simp only [hint]
  obtain ⟨M, hM⟩ := hb
  have h := hβ f' hf' ⟨M, fun y ↦ hM _⟩
  simp only [hint'] at h
  simp only [hint] at h
  exact h

theorem existsUnique_isFiniteMeasure_hasDerivWithinAt_semigroup {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hQ : IsPureJumpFamily μ Q) (x : S) :
    ∃! ν : Measure S, IsFiniteMeasure ν ∧ (∃ N, MeasurableSet N ∧ x ∈ N ∧ ν N = 0) ∧
      ∀ f : S → ℝ, Measurable f → (∃ C, ∀ y, |f y| ≤ C) →
        (∀ t : ℝ≥0, HasDerivWithinAt (fun s : ℝ ↦ ∫ z, f z ∂μ s.toNNReal x)
          (∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂ν) (Set.Ici 0) t) ∧
        Continuous fun t : ℝ≥0 ↦ ∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂ν := by
  obtain ⟨ν, hν, ⟨N, hN, hxN, hνN⟩, hr⟩ := exists_isRateAt hQ x
  refine ⟨ν, ⟨hν, ⟨N, hN, hxN, hνN⟩, hr⟩, ?_⟩
  rintro ν₁ ⟨hν₁, ⟨N₁, hN₁, hxN₁, hνN₁⟩, hr₁⟩
  have hr₁' : IsRateAt μ x ν₁ := hr₁
  have h0 := hQ.isTransitionSemigroup.zero
  ext B hB
  have hM : MeasurableSet (N ∩ N₁) := hN.inter hN₁
  have hx : x ∉ B \ (N ∩ N₁) := fun h ↦ h.2 ⟨hxN, hxN₁⟩
  have hdiff : ∀ η : Measure S, η (N ∩ N₁) = 0 → η B = η (B \ (N ∩ N₁)) := fun η hη ↦ (measure_sdiff_null hη).symm
  rw [hdiff ν₁ (measure_mono_null Set.inter_subset_right hνN₁), hdiff ν (measure_mono_null Set.inter_subset_left hνN),
    ← ofReal_measureReal, ← ofReal_measureReal, ← hr₁'.rate_eq h0 (hB.diff hM) hx, ← hr.rate_eq h0 (hB.diff hM) hx]

end Differentiability

end Kallenberg.Internal.PureJump.SemigroupDifferentiability
