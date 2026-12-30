/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.Internal.FunctionalConvergence.CadlagPathSpaceChecks
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Kallenberg.Internal.FunctionalConvergence.PathMeasurability

/-! # Auxiliary results

Convergence in distribution for the locally uniform topology and test functionals.

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.PathSpaceChecks`.

The filter is arbitrary, so no almost sure representation is used. A bounded functional that is
continuous at the continuous paths is, on these paths, the supremum of countably many test
functionals that are below it everywhere. This gives a lower bound of the expectations, and the same
bound for the opposite functional gives the convergence. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.FunctionalConvergence

/-! ### The uniform distance on a compact set -/

section Tent

variable {T S : Type*} [TopologicalSpace T] [Preorder T] [PseudoMetricSpace S]

/-- The uniform distance of two càdlàg paths on a set `K`, with values in `[0, ∞]`. -/
private noncomputable def edistOn (K : Set T) (x z : CadlagMap T S) : ℝ≥0∞ := ⨆ t ∈ K, edist (x t) (z t)

private lemma edistOn_triangle (K : Set T) (x y z : CadlagMap T S) : edistOn K x z ≤ edistOn K x y + edistOn K y z :=
  iSup₂_le fun t ht ↦ (edist_triangle _ (y t) _).trans
    (add_le_add (le_iSup₂ (f := fun t _ ↦ edist (x t) (y t)) t ht) (le_iSup₂ (f := fun t _ ↦ edist (y t) (z t)) t ht))

private lemma edistOn_comm (K : Set T) (x y : CadlagMap T S) : edistOn K x y = edistOn K y x := by
  simp only [edistOn, edist_comm]

/-- The uniform distance to a path on a compact set is continuous for the locally uniform topology.
-/
private lemma continuous_edistOn {K : Set T} (hK : IsCompact K) (z : CadlagMap T S) :
    Continuous[CadlagMap.locallyUniformTopology T S, inferInstance] fun x ↦ edistOn K x z := by
  let _ : TopologicalSpace (CadlagMap T S) := CadlagMap.locallyUniformTopology T S
  have h1 : Continuous fun x : CadlagMap T S ↦ UniformOnFun.ofFun {K : Set T | IsCompact K} x := continuous_induced_dom
  have h2 := (UniformOnFun.uniformContinuous_restrict T S {K : Set T | IsCompact K} (s := K) hK).continuous.comp h1
  have h3 := h2.edist (continuous_const (y := UniformFun.ofFun (K.domRestrict z)))
  refine h3.congr fun x ↦ ?_
  rw [UniformFun.edist_def, edistOn, iSup_subtype']
  rfl

/-- A weight equal to `1` at distance `0` and to `0` at distance at least `1 / N`. -/
private noncomputable def tent (N : ℕ) (r : ℝ≥0∞) : ℝ := 1 - (min 1 ((N : ℝ≥0∞) * r)).toReal

private lemma min_one_ne_top (a : ℝ≥0∞) : min 1 a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)

private lemma tent_nonneg (N : ℕ) (r : ℝ≥0∞) : 0 ≤ tent N r := by
  have := ENNReal.toReal_mono ENNReal.one_ne_top (min_le_left 1 ((N : ℝ≥0∞) * r))
  simp only [ENNReal.toReal_one] at this
  simpa [tent] using this

private lemma tent_le_one (N : ℕ) (r : ℝ≥0∞) : tent N r ≤ 1 := by
  simp [tent]

private lemma tent_eq_zero {N : ℕ} {r : ℝ≥0∞} (h : 1 ≤ (N : ℝ≥0∞) * r) : tent N r = 0 := by
  simp [tent, min_eq_left h]

private lemma lt_tent {N : ℕ} {r : ℝ≥0∞} {η : ℝ} (h : (N : ℝ≥0∞) * r < ENNReal.ofReal η) : 1 - η < tent N r := by
  have h1 : (min 1 ((N : ℝ≥0∞) * r)).toReal < η :=
    (ENNReal.lt_ofReal_iff_toReal_lt (min_one_ne_top _)).1 ((min_le_right _ _).trans_lt h)
  simp only [tent]
  linarith

private lemma continuous_tent (N : ℕ) : Continuous (tent N) := by
  have h : Continuous fun r : ℝ≥0∞ ↦ min 1 ((N : ℝ≥0∞) * r) :=
    continuous_const.min (ENNReal.continuous_const_mul (ENNReal.natCast_ne_top N))
  exact continuous_const.sub (continuous_iff_continuousAt.2 fun r ↦
    (ENNReal.tendsto_toReal (min_one_ne_top _)).comp h.continuousAt)

end Tent

/-! ### Approximation from below by test functionals -/

section Approximation

variable {T S Y : Type*} [TopologicalSpace T] [Preorder T] [MetricSpace S] [MeasurableSpace S]

/-- A bounded functional `F` of paths is bounded below by a sequence of test functionals, whose
supremum is `F` at each continuous path where `F` is continuous for the uniform distance on some set
`K n`. -/
private lemma exists_seq_testFunctional [TopologicalSpace.SeparableSpace C(T, S)] {K : ℕ → Set T} (hK : ∀ n, IsCompact (K n))
    (hmeas : ∀ n (z : CadlagMap T S), Measurable fun x ↦ edistOn (K n) x z) (j : Y → CadlagMap T S) {F : Y → ℝ} {C : ℝ}
    (hF : ∀ y, |F y| ≤ C) (hC : 0 ≤ C) :
    ∃ ψ : ℕ → CadlagMap T S → ℝ, (∀ n, Measurable (ψ n)) ∧
      (∀ n, Continuous[CadlagMap.locallyUniformTopology T S, inferInstance] (ψ n)) ∧ (∀ n x, |ψ n x| ≤ C) ∧ (∀ n y, ψ n (j y) ≤ F y) ∧
      ∀ y, Continuous (j y) → (∀ ε > 0, ∃ n, ∃ δ > 0, ∀ y', edistOn (K n) (j y') (j y) < δ → F y - ε ≤ F y') →
        ∀ ε > 0, ∃ n, F y - ε < ψ n (j y) := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense C(T, S)
  have : Countable D := hDc.to_subtype
  let B : D × ℕ × ℕ → Set Y := fun p ↦ {y | (p.2.2 : ℝ≥0∞) * edistOn (K p.2.1) (j y) p.1.1.toCadlagMap < 1}
  let a : D × ℕ × ℕ → ℝ := fun p ↦ ⨅ y : B p, F y
  let φ : Option (D × ℕ × ℕ) → CadlagMap T S → ℝ := fun o x ↦ o.elim (-C)
    fun p ↦ -C + (a p + C) * tent p.2.2 (edistOn (K p.2.1) x p.1.1.toCadlagMap)
  have hbdd : ∀ p, BddBelow (Set.range fun y : B p ↦ F y) := fun p ↦
    ⟨-C, by rintro _ ⟨y, rfl⟩; exact (abs_le.1 (hF y)).1⟩
  have ha1 : ∀ p, -C ≤ a p := by
    intro p
    rcases isEmpty_or_nonempty (B p) with h | h
    · simp only [a, Real.iInf_of_isEmpty]; linarith
    · exact le_ciInf fun y ↦ (abs_le.1 (hF y)).1
  have ha2 : ∀ p, a p ≤ C := by
    intro p
    rcases isEmpty_or_nonempty (B p) with h | ⟨⟨y⟩⟩
    · simpa only [a, Real.iInf_of_isEmpty] using hC
    · exact (ciInf_le (hbdd p) y).trans (abs_le.1 (hF y)).2
  obtain ⟨e, he⟩ := exists_surjective_nat (Option (D × ℕ × ℕ))
  refine ⟨fun n ↦ φ (e n), fun n ↦ ?_, fun n ↦ ?_, fun n x ↦ ?_, fun n y ↦ ?_, fun y hy hcont ε hε ↦ ?_⟩
  · change Measurable (φ (e n))
    rcases e n with _ | p
    · exact measurable_const
    · exact (((continuous_tent p.2.2).measurable.comp (hmeas p.2.1 p.1.1.toCadlagMap)).const_mul (a p + C)).const_add (-C)
  · let _ : TopologicalSpace (CadlagMap T S) := CadlagMap.locallyUniformTopology T S
    change Continuous (φ (e n))
    rcases e n with _ | p
    · exact continuous_const
    · exact continuous_const.add (continuous_const.mul
        ((continuous_tent p.2.2).comp (continuous_edistOn (hK p.2.1) p.1.1.toCadlagMap)))
  · change |φ (e n) x| ≤ C
    rcases e n with _ | p
    · simp [φ, abs_of_nonneg hC]
    · have h0 := tent_nonneg p.2.2 (edistOn (K p.2.1) x p.1.1.toCadlagMap)
      have h1 := tent_le_one p.2.2 (edistOn (K p.2.1) x p.1.1.toCadlagMap)
      have := ha1 p
      have := ha2 p
      simp only [φ, Option.elim_some]
      rw [abs_le]
      constructor <;> nlinarith
  · change φ (e n) (j y) ≤ F y
    rcases e n with _ | p
    · exact (abs_le.1 (hF y)).1
    · have h0 := tent_nonneg p.2.2 (edistOn (K p.2.1) (j y) p.1.1.toCadlagMap)
      have h1 := tent_le_one p.2.2 (edistOn (K p.2.1) (j y) p.1.1.toCadlagMap)
      have h2 := ha1 p
      simp only [φ, Option.elim_some]
      by_cases hyB : y ∈ B p
      · have h3 : a p ≤ F y := ciInf_le (hbdd p) ⟨y, hyB⟩
        nlinarith
      · rw [tent_eq_zero (not_lt.1 hyB)]
        have := (abs_le.1 (hF y)).1
        linarith
  · obtain ⟨n, δ, hδ, hn⟩ := hcont (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hδ.ne' (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    have hN0 : (N : ℝ≥0∞) ≠ 0 := by
      rintro h
      simp [h] at hN
    obtain ⟨η, hη, hη1, hηC⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 2 * C * η < ε / 2 := by
      refine ⟨min 1 (ε / (4 * (C + 1)) / 2), by positivity, min_le_left _ _, ?_⟩
      have h1 : min 1 (ε / (4 * (C + 1)) / 2) ≤ ε / (4 * (C + 1)) / 2 := min_le_right _ _
      have h2 : ε / (4 * (C + 1)) * (4 * (C + 1)) = ε := div_mul_cancel₀ _ (by positivity)
      have h3 : 0 < ε / (4 * (C + 1)) := by positivity
      nlinarith
    let y₀ : C(T, S) := ⟨j y, hy⟩
    -- a path of the dense set close to `y`
    obtain ⟨z, hzD, hz⟩ : ∃ z ∈ D, (N : ℝ≥0∞) * edistOn (K n) (j y) z.toCadlagMap < ENNReal.ofReal η := by
      have hκ : 0 < ENNReal.ofReal η / N / 2 :=
        ENNReal.div_pos (ENNReal.div_pos (by simpa using hη) (ENNReal.natCast_ne_top N)).ne' (by norm_num)
      have hU : {z : C(T, S) | ∀ t ∈ K n, edist (y₀ t) (z t) < ENNReal.ofReal η / N / 2} ∈ 𝓝 y₀ :=
        (nhds_basis_uniformity' uniformity_basis_edist.compactConvergenceUniformity).mem_of_mem
          (i := (K n, ENNReal.ofReal η / N / 2)) ⟨hK n, hκ⟩
      obtain ⟨z, hzD, hz⟩ := hD.inter_nhds_nonempty hU
      refine ⟨z, hzD, ?_⟩
      have h1 : edistOn (K n) (j y) z.toCadlagMap ≤ ENNReal.ofReal η / N / 2 := iSup₂_le fun t ht ↦ (hz t ht).le
      have hne : ENNReal.ofReal η / N ≠ 0 := (ENNReal.div_pos (by simpa using hη) (ENNReal.natCast_ne_top N)).ne'
      have hne' : ENNReal.ofReal η / N ≠ ∞ := ENNReal.div_ne_top ENNReal.ofReal_ne_top hN0
      have h2 := h1.trans_lt (ENNReal.half_lt_self hne hne')
      rw [mul_comm]
      exact (ENNReal.lt_div_iff_mul_lt (Or.inl hN0) (Or.inl (ENNReal.natCast_ne_top N))).1 h2
    let p : D × ℕ × ℕ := (⟨z, hzD⟩, n, N)
    have hη1' : ENNReal.ofReal η ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hη1
    have hyB : y ∈ B p := hz.trans_le hη1'
    have : Nonempty (B p) := ⟨⟨y, hyB⟩⟩
    have hap : F y - ε / 2 ≤ a p := by
      refine le_ciInf fun ⟨y', hy'⟩ ↦ hn y' ?_
      have h1 : (N : ℝ≥0∞) * edistOn (K n) (j y') (j y) < N * δ := by
        refine lt_of_le_of_lt ?_ hN
        calc (N : ℝ≥0∞) * edistOn (K n) (j y') (j y)
            ≤ N * (edistOn (K n) (j y') z.toCadlagMap + edistOn (K n) z.toCadlagMap (j y)) := by
              gcongr; exact edistOn_triangle _ _ _ _
          _ = N * edistOn (K n) (j y') z.toCadlagMap + N * edistOn (K n) (j y) z.toCadlagMap := by
              rw [mul_add, edistOn_comm _ z.toCadlagMap]
          _ ≤ 1 + 1 := add_le_add (le_of_lt hy') (hz.le.trans hη1')
          _ = 2 := one_add_one_eq_two
      exact lt_of_mul_lt_mul_left' h1
    obtain ⟨k, hk⟩ := he (some p)
    refine ⟨k, ?_⟩
    have h0 := lt_tent hz
    have h1 := tent_le_one N (edistOn (K n) (j y) z.toCadlagMap)
    have h2 := ha1 p
    have h3 := ha2 p
    simp only [hk, φ, Option.elim_some]
    change F y - ε < -C + (a p + C) * tent N (edistOn (K n) (j y) z.toCadlagMap)
    nlinarith

end Approximation

section Convergence

variable {ι : Type*} {Ω : ι → Type*} {Ω' S : Type*} {m : ∀ i, MeasurableSpace (Ω i)} {m' : MeasurableSpace Ω'}
  {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {P' : Measure Ω'} [IsProbabilityMeasure P'] {l : Filter ι}

/-- A lower bound for expectations: if `G` is the supremum of the test functionals `ψ n` at `Z`, and
`F i` is above the `ψ n` at `X i`, then eventually `E (F i)` is at least `E G - ε`. The filter is
arbitrary. -/
private lemma eventually_sub_le_integral {E : Type*} [MeasurableSpace E] (τ : TopologicalSpace E) {X : ∀ i, Ω i → E} {Z : Ω' → E}
    (hX : ∀ i, AEMeasurable (X i) (P i)) (hZ : AEMeasurable Z P')
    (h : ∀ f : E → ℝ, Measurable f → Continuous[τ, inferInstance] f → (∃ C, ∀ x, |f x| ≤ C) →
      Tendsto (fun i ↦ ∫ ω, f (X i ω) ∂P i) l (𝓝 (∫ ω, f (Z ω) ∂P')))
    {ψ : ℕ → E → ℝ} {C : ℝ} (hψm : ∀ n, Measurable (ψ n)) (hψc : ∀ n, Continuous[τ, inferInstance] (ψ n)) (hψb : ∀ n x, |ψ n x| ≤ C)
    {F : ∀ i, Ω i → ℝ} {G : Ω' → ℝ} (hF : ∀ i, Integrable (F i) (P i)) (hFψ : ∀ i n ω, ψ n (X i ω) ≤ F i ω)
    (hGψ : ∀ n ω, ψ n (Z ω) ≤ G ω) (hG : ∀ᵐ ω ∂P', ∀ ε > 0, ∃ n, G ω - ε < ψ n (Z ω)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∫ ω, G ω ∂P' - ε ≤ ∫ ω, F i ω ∂P i := by
  let Ψ : ℕ → E → ℝ := fun N x ↦ partialSups (fun n ↦ ψ n x) N
  have hΨm : ∀ N, Measurable (Ψ N) := by
    intro N
    induction N with
    | zero => simpa only [Ψ, partialSups_zero] using hψm 0
    | succ N ih =>
      simp only [Ψ, partialSups_add_one]
      exact ih.sup (hψm (N + 1))
  have hΨc : ∀ N, Continuous[τ, inferInstance] (Ψ N) := by
    intro N
    induction N with
    | zero => simpa only [Ψ, partialSups_zero] using hψc 0
    | succ N ih => simpa only [Ψ, partialSups_add_one] using ih.sup (hψc (N + 1))
  have hΨle : ∀ N x (c : ℝ), (∀ n, ψ n x ≤ c) → Ψ N x ≤ c := fun N x c hc ↦ partialSups_le _ _ _ fun n _ ↦ hc n
  have hleΨ : ∀ {n N : ℕ} (x : E), n ≤ N → ψ n x ≤ Ψ N x := fun x hn ↦ le_partialSups_of_le (fun n ↦ ψ n x) hn
  have hΨb : ∀ N x, |Ψ N x| ≤ C := fun N x ↦
    abs_le.2 ⟨(abs_le.1 (hψb 0 x)).1.trans (hleΨ x (Nat.zero_le N)), hΨle N x C fun n ↦ (abs_le.1 (hψb n x)).2⟩
  have hlim : Tendsto (fun N ↦ ∫ ω, Ψ N (Z ω) ∂P') atTop (𝓝 (∫ ω, G ω ∂P')) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun N ↦ ((hΨm N).comp_aemeasurable hZ).aestronglyMeasurable) (integrable_const C)
      (fun N ↦ Eventually.of_forall fun ω ↦ hΨb N (Z ω)) ?_
    filter_upwards [hG] with ω hω
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨n, hn⟩ := hω δ hδ
    refine ⟨n, fun N hN ↦ ?_⟩
    have h1 := hleΨ (Z ω) hN
    have h2 := hΨle N (Z ω) (G ω) fun k ↦ hGψ k ω
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  obtain ⟨N, hN⟩ := (hlim.eventually (lt_mem_nhds (sub_lt_self _ hε))).exists
  filter_upwards [(h (Ψ N) (hΨm N) (hΨc N) ⟨C, hΨb N⟩).eventually (lt_mem_nhds hN)] with i hi
  refine hi.le.trans (integral_mono ?_ (hF i) fun ω ↦ hΨle N _ _ fun n ↦ hFψ i n ω)
  exact Integrable.of_bound ((hΨm N).comp_aemeasurable (hX i)).aestronglyMeasurable C (Eventually.of_forall fun ω ↦ hΨb N (X i ω))

/-- Convergence of the expectations of a bounded functional `F` of paths that is almost surely
continuous at a limit with almost surely continuous paths. The paths are given by a map `j`. -/
private lemma tendsto_integral_of_ae_continuous {T Y : Type*} [TopologicalSpace T] [Preorder T] [MetricSpace S] [MeasurableSpace S]
    [TopologicalSpace.SeparableSpace C(T, S)] {K : ℕ → Set T} (hK : ∀ n, IsCompact (K n))
    (hmeas : ∀ n (z : CadlagMap T S), Measurable fun x ↦ edistOn (K n) x z) (j : Y → CadlagMap T S)
    {X : ∀ i, Ω i → Y} {Z : Ω' → Y}
    (h : TendstoLocallyUniformlyInDistribution (fun i ω ↦ j (X i ω)) l (fun ω ↦ j (Z ω)) P P')
    {F : Y → ℝ} {C : ℝ} (hF : ∀ y, |F y| ≤ C) (hFX : ∀ i, AEMeasurable (fun ω ↦ F (X i ω)) (P i))
    (hZc : ∀ᵐ ω ∂P', Continuous (j (Z ω)))
    (hFc : ∀ᵐ ω ∂P', ∀ ε > 0, ∃ n, ∃ δ > 0, ∀ y', edistOn (K n) (j y') (j (Z ω)) < δ → |F y' - F (Z ω)| ≤ ε) :
    Tendsto (fun i ↦ ∫ ω, F (X i ω) ∂P i) l (𝓝 (∫ ω, F (Z ω) ∂P')) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P'
  have hC : 0 ≤ C := (abs_nonneg _).trans (hF (Z ω₀))
  have key : ∀ F' : Y → ℝ, (∀ y, |F' y| ≤ C) → (∀ i, AEMeasurable (fun ω ↦ F' (X i ω)) (P i)) →
      (∀ᵐ ω ∂P', ∀ ε > 0, ∃ n, ∃ δ > 0, ∀ y', edistOn (K n) (j y') (j (Z ω)) < δ → F' (Z ω) - ε ≤ F' y') →
      ∀ ε > 0, ∀ᶠ i in l, ∫ ω, F' (Z ω) ∂P' - ε ≤ ∫ ω, F' (X i ω) ∂P i := by
    intro F' hF' hFX' hFc' ε hε
    obtain ⟨ψ, hψm, hψc, hψb, hψF, hψ⟩ := exists_seq_testFunctional hK hmeas j hF' hC
    refine eventually_sub_le_integral (CadlagMap.locallyUniformTopology T S) h.forall_aemeasurable h.aemeasurable_limit h.tendsto
      hψm hψc hψb (fun i ↦ Integrable.of_bound (hFX' i).aestronglyMeasurable C (Eventually.of_forall fun ω ↦ hF' _))
      (fun i n ω ↦ hψF n _) (fun n ω ↦ hψF n _) ?_ hε
    filter_upwards [hZc, hFc'] with ω h1 h2 using hψ (Z ω) h1 h2
  have h1 := key F hF hFX (by
    filter_upwards [hFc] with ω hω ε hε
    obtain ⟨n, δ, hδ, hn⟩ := hω ε hε
    exact ⟨n, δ, hδ, fun y' hy' ↦ by have := (abs_le.1 (hn y' hy')).1; linarith⟩)
  have h2 := key (fun y ↦ -F y) (fun y ↦ by simpa using hF y) (fun i ↦ (hFX i).neg) (by
    filter_upwards [hFc] with ω hω ε hε
    obtain ⟨n, δ, hδ, hn⟩ := hω ε hε
    exact ⟨n, δ, hδ, fun y' hy' ↦ by have := (abs_le.1 (hn y' hy')).2; linarith⟩)
  simp only [integral_neg] at h2
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h1 (ε / 2) (by positivity), h2 (ε / 2) (by positivity)] with i hi1 hi2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### Measurability -/

/-- On `[0, n]`, the uniform distance of two càdlàg paths is measurable for the evaluations. -/
private lemma measurable_edistOn_Iic [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] (n : ℕ)
    (z : CadlagMap ℝ≥0 S) : Measurable fun x ↦ edistOn (Set.Iic (n : ℝ≥0)) x z := by
  have heq : ∀ x : CadlagMap ℝ≥0 S, edistOn (Set.Iic (n : ℝ≥0)) x z =
      ⨆ q : ℚ≥0, edist (x (min (q : ℝ≥0) n)) (z (min (q : ℝ≥0) n)) := by
    intro x
    refine le_antisymm (iSup₂_le fun t ht ↦ ?_) (iSup_le fun q ↦
      le_iSup₂ (f := fun t (_ : t ∈ Set.Iic (n : ℝ≥0)) ↦ edist (x t) (z t)) _ (min_le_right _ _))
    rcases eq_or_lt_of_le (Set.mem_Iic.1 ht) with rfl | hlt
    · refine le_iSup_of_le (n : ℚ≥0) ?_
      simp
    · refine le_of_forall_lt fun c hc ↦ ?_
      have hx : Tendsto x (𝓝[>] t) (𝓝 (x t)) := x.isCadlag.isRightContinuous t
      have hz : Tendsto z (𝓝[>] t) (𝓝 (z t)) := z.isCadlag.isRightContinuous t
      have hev : ∀ᶠ s in 𝓝[>] t, c < edist (x s) (z s) := (hx.edist hz).eventually (lt_mem_nhds hc)
      obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hlt).1 hev
      obtain ⟨_, ⟨q, rfl⟩, hq1, hq2⟩ := denseRange_nnratCast.exists_between (lt_min hu hlt)
      refine lt_of_lt_of_le ?_ (le_iSup (fun q : ℚ≥0 ↦ edist (x (min (q : ℝ≥0) n)) (z (min (q : ℝ≥0) n))) q)
      rw [min_eq_left (hq2.le.trans (min_le_right _ _))]
      exact hsub ⟨hq1, hq2.trans_le (min_le_left _ _)⟩
  simp only [heq]
  exact Measurable.iSup fun q ↦ (measurable_cadlagMap_iff.1 measurable_id _).edist measurable_const

/-- The inclusion of the continuous paths in the càdlàg paths is measurable. -/
theorem measurable_toCadlagMap {T E : Type*} [TopologicalSpace T] [Preorder T] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] :
    Measurable (ContinuousMap.toCadlagMap : C(T, E) → CadlagMap T E) :=
  measurable_cadlagMap_iff.2 fun t ↦ ContinuousMap.measurable_eval t

/-- The inclusion of the continuous paths in the càdlàg paths is continuous for the locally uniform
topology. -/
theorem continuous_toCadlagMap {T E : Type*} [TopologicalSpace T] [Preorder T] [UniformSpace E] :
    Continuous[inferInstance, CadlagMap.locallyUniformTopology T E] (ContinuousMap.toCadlagMap : C(T, E) → CadlagMap T E) :=
  continuous_induced_rng.2 ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.uniformContinuous.continuous

/-- A random continuous path is almost everywhere measurable if it is so as a random càdlàg path. -/
theorem aemeasurable_of_toCadlagMap {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [MetricSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] {X : Ω → C(ℝ≥0, S)} (h : AEMeasurable (fun ω ↦ (X ω).toCadlagMap) μ) : AEMeasurable X μ :=
  aemeasurable_continuousMap_of_eval fun t ↦ (measurable_cadlagMap_iff.1 measurable_id t).comp_aemeasurable h

/-! ### The two equivalences -/

/-- Check of `TendstoLocallyUniformlyInDistribution`: for processes with continuous paths it is the
convergence in distribution in `C(ℝ≥0, S)` ([kallenberg2021], before Theorem 23.9). -/
theorem tendstoLocallyUniformlyInDistribution_toCadlagMap_iff [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S]
    [BorelSpace S] {X : ∀ i, Ω i → C(ℝ≥0, S)} {Z : Ω' → C(ℝ≥0, S)} :
    TendstoLocallyUniformlyInDistribution (fun i ω ↦ (X i ω).toCadlagMap) l (fun ω ↦ (Z ω).toCadlagMap) P P' ↔
      TendstoInDistribution X l Z P P' := by
  constructor
  · intro h
    have hX : ∀ i, AEMeasurable (X i) (P i) := fun i ↦ aemeasurable_of_toCadlagMap (h.forall_aemeasurable i)
    have hZ : AEMeasurable Z P' := aemeasurable_of_toCadlagMap h.aemeasurable_limit
    refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX hZ).2 fun f ↦ ?_
    refine tendsto_integral_of_ae_continuous (K := fun n : ℕ ↦ Set.Iic (n : ℝ≥0)) (fun n ↦ ?_) measurable_edistOn_Iic
      ContinuousMap.toCadlagMap h (F := f) (C := ‖f‖) (fun y ↦ f.norm_coe_le_norm y)
      (fun i ↦ f.continuous.measurable.comp_aemeasurable (hX i)) (Eventually.of_forall fun ω ↦ (Z ω).continuous)
      (Eventually.of_forall fun ω ε hε ↦ ?_)
    · rw [← Set.Icc_bot]
      exact isCompact_Icc
    · have hU : {y | |f y - f (Z ω)| < ε} ∈ 𝓝 (Z ω) := f.continuous.continuousAt (Metric.ball_mem_nhds _ hε)
      obtain ⟨⟨K, δ⟩, ⟨hK, hδ⟩, hsub⟩ :=
        (nhds_basis_uniformity' uniformity_basis_edist.compactConvergenceUniformity).mem_iff.1 hU
      obtain ⟨b, hb⟩ := hK.bddAbove
      obtain ⟨n, hn⟩ := exists_nat_ge b
      refine ⟨n, δ, hδ, fun y' hy' ↦ (hsub ?_ : |f y' - f (Z ω)| < ε).le⟩
      intro t ht
      have h1 : edist (y' t) (Z ω t) ≤ edistOn (Set.Iic (n : ℝ≥0)) y'.toCadlagMap (Z ω).toCadlagMap :=
        le_iSup₂ (f := fun t (_ : t ∈ Set.Iic (n : ℝ≥0)) ↦ edist (y' t) (Z ω t)) t ((hb ht).trans hn)
      have h2 := h1.trans_lt hy'
      rwa [edist_comm] at h2
  · intro h
    refine ⟨fun i ↦ measurable_toCadlagMap.comp_aemeasurable (h.forall_aemeasurable i),
      measurable_toCadlagMap.comp_aemeasurable h.aemeasurable_limit, fun f _ hf hfb ↦ ?_⟩
    obtain ⟨C, hC⟩ := hfb
    have hc : Continuous fun x : C(ℝ≥0, S) ↦ f x.toCadlagMap :=
      @Continuous.comp _ _ _ _ (CadlagMap.locallyUniformTopology ℝ≥0 S) _ _ _ hf continuous_toCadlagMap
    exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ h.forall_aemeasurable h.aemeasurable_limit).1 h
      (BoundedContinuousFunction.ofNormedAddCommGroup _ hc C fun x ↦ hC _)

/-- Check of `TendstoLocallyUniformlyInDistribution` on `[0, 1]`, for a limit with almost surely
continuous paths: it is equivalent to the convergence in distribution of `f (X i)` to `f Z`, for
every measurable functional `f` that is almost surely continuous at `Z` for the uniform norm. This
is the form of [kallenberg2021], Theorem 22.9. -/
theorem tendstoLocallyUniformlyInDistribution_iff_forall_comp [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S]
    [BorelSpace S] {X : ∀ i, Ω i → CadlagMap I S} {Z : Ω' → CadlagMap I S} (hX : ∀ i, AEMeasurable (X i) (P i))
    (hZ : AEMeasurable Z P') (hcont : ∀ᵐ ω ∂P', Continuous (Z ω)) :
    TendstoLocallyUniformlyInDistribution X l Z P P' ↔
      ∀ f : CadlagMap I S → ℝ, Measurable f →
        (∀ᵐ ω ∂P', @ContinuousAt _ _ (CadlagMap.locallyUniformTopology I S) _ f (Z ω)) →
          TendstoInDistribution (fun i ω ↦ f (X i ω)) l (fun ω ↦ f (Z ω)) P P' := by
  constructor
  · intro h f hfm hfc
    refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ (fun i ↦ hfm.comp_aemeasurable (hX i))
      (hfm.comp_aemeasurable hZ)).2 fun g ↦ ?_
    refine tendsto_integral_of_ae_continuous (K := fun _ : ℕ ↦ (Set.univ : Set I)) (fun _ ↦ isCompact_univ) (fun _ z ↦ ?_)
      id h (F := fun x ↦ g (f x)) (C := ‖g‖) (fun y ↦ g.norm_coe_le_norm _)
      (fun i ↦ (g.continuous.measurable.comp hfm).comp_aemeasurable (hX i)) hcont ?_
    · simp only [edistOn, Set.mem_univ, iSup_pos]
      exact measurable_iSup_edist_and_measurableSet_iSup_edist_lt.1.comp (measurable_id.prodMk measurable_const)
    · filter_upwards [hfc] with ω hω ε hε
      have h1 : @ContinuousAt _ _ (CadlagMap.locallyUniformTopology I S) _ (fun x ↦ g (f x)) (Z ω) :=
        Tendsto.comp g.continuous.continuousAt hω
      obtain ⟨δ, hδ, hsub⟩ := continuousAt_iff_iSup_edist.1 h1 ε hε
      refine ⟨0, δ, hδ, fun y' hy' ↦ (hsub y' ?_).le⟩
      simpa only [edistOn, Set.mem_univ, iSup_pos, id] using hy'
  · intro h
    refine ⟨hX, hZ, fun f hfm hf hfb ↦ ?_⟩
    obtain ⟨C, hC⟩ := hfb
    obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P'
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Z ω₀))
    have h1 := h f hfm (Eventually.of_forall fun ω ↦ @Continuous.continuousAt _ _ (CadlagMap.locallyUniformTopology I S) _ _ _ hf)
    have hg : Continuous fun r : ℝ ↦ max (-C) (min C r) := by fun_prop
    have hgb : ∀ r : ℝ, ‖max (-C) (min C r)‖ ≤ C := fun r ↦
      abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hgf : ∀ x, max (-C) (min C (f x)) = f x := fun x ↦ by
      rw [min_eq_right (abs_le.1 (hC x)).2, max_eq_right (abs_le.1 (hC x)).1]
    have h2 := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ h1.forall_aemeasurable h1.aemeasurable_limit).1 h1
      (BoundedContinuousFunction.ofNormedAddCommGroup _ hg C hgb)
    simpa only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, hgf] using h2

end Convergence

end Kallenberg.Internal.FunctionalConvergence
