/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Appendix.DefinitionsReflexive
public import Kallenberg.Conditioning.Definitions
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Probability.ProductMeasure

/-! # Auxiliary results: Separable Hilbert spaces and square integrable functions

Lemmas for the proofs of the statements of `Kallenberg.Appendix.HilbertOperators`. -/

@[expose] public section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

universe u v

namespace Kallenberg.Internal.Analysis

section HilbertBasis

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A Hilbert space with a countable Hilbert basis is separable. -/
private theorem separableSpace_of_hilbertBasis [Countable ι] (b : HilbertBasis ι ℝ H) :
    SeparableSpace H := by
  have h := ((countable_range b).isSeparable.span (R := ℝ)).closure
  rw [(Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span).closure_eq] at h
  exact isSeparable_univ_iff.1 h

/-- An orthonormal family in a separable inner product space is countable. -/
private theorem countable_of_orthonormal [SeparableSpace H] {v : ι → H} (hv : Orthonormal ℝ v) :
    Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (v i) (1 / 2))
    (fun i j hij ↦ ?_) (fun _ ↦ Metric.isOpen_ball) fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩
  refine Metric.ball_disjoint_ball ?_
  have h := norm_sub_sq_real (v i) (v j)
  rw [hv.1 i, hv.1 j, hv.2 hij] at h
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (v i - v j)]

/-- A Hilbert basis of an infinite-dimensional space is infinite. -/
private theorem infinite_of_hilbertBasis (hH : ¬ FiniteDimensional ℝ H) (b : HilbertBasis ι ℝ H) :
    Infinite ι := by
  by_contra h
  have : Finite ι := not_infinite_iff_finite.1 h
  have := Fintype.ofFinite ι
  exact hH (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)

/-- A separable infinite-dimensional Hilbert space has a Hilbert basis indexed by `ℕ`. -/
private theorem nonempty_hilbertBasis_nat [CompleteSpace H] [SeparableSpace H]
    (hH : ¬ FiniteDimensional ℝ H) : Nonempty (HilbertBasis ℕ ℝ H) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  have := countable_of_orthonormal b.orthonormal
  have := infinite_of_hilbertBasis hH b
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := w)
  refine ⟨HilbertBasis.mk (v := b ∘ e) (b.orthonormal.comp e e.injective) ?_⟩
  rw [e.surjective.range_comp, b.dense_span]

end HilbertBasis

section Transport

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Linear isometric equivalences preserve separability. -/
private theorem separableSpace_of_linearIsometryEquiv [SeparableSpace K] (e : H ≃ₗᵢ[ℝ] K) :
    SeparableSpace H :=
  e.symm.surjective.denseRange.separableSpace e.symm.continuous

/-- Linear isometric equivalences preserve infinite dimension. -/
private theorem not_finiteDimensional_of_linearIsometryEquiv (hK : ¬ FiniteDimensional ℝ K)
    (e : H ≃ₗᵢ[ℝ] K) : ¬ FiniteDimensional ℝ H :=
  fun _ ↦ hK (LinearEquiv.finiteDimensional e.toLinearEquiv)

/-- Two separable infinite-dimensional real Hilbert spaces are isometrically isomorphic. -/
private theorem nonempty_linearIsometryEquiv [CompleteSpace H] [CompleteSpace K] [SeparableSpace H]
    [SeparableSpace K] (hH : ¬ FiniteDimensional ℝ H) (hK : ¬ FiniteDimensional ℝ K) :
    Nonempty (H ≃ₗᵢ[ℝ] K) := by
  obtain ⟨b⟩ := nonempty_hilbertBasis_nat hH
  obtain ⟨c⟩ := nonempty_hilbertBasis_nat hK
  exact ⟨b.repr.trans c.repr.symm⟩

end Transport

/-- [kallenberg2021], Lemma A3.8, the equivalence of (i) and (iv) for one given measure. If
`L²(μ)` is separable and has infinite dimension, a real Hilbert space `H` is isomorphic to
`L²(μ)` iff it is separable and has infinite dimension. -/
theorem nonempty_linearIsometryEquiv_Lp_two_iff (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : Type*} [MeasurableSpace S] (μ : Measure S) [SeparableSpace (Lp ℝ 2 μ)]
    (hμ : ¬ FiniteDimensional ℝ (Lp ℝ 2 μ)) :
    Nonempty (H ≃ₗᵢ[ℝ] Lp ℝ 2 μ) ↔ SeparableSpace H ∧ ¬ FiniteDimensional ℝ H :=
  ⟨fun ⟨e⟩ ↦ ⟨separableSpace_of_linearIsometryEquiv e,
      not_finiteDimensional_of_linearIsometryEquiv hμ e⟩,
    fun ⟨_, h⟩ ↦ nonempty_linearIsometryEquiv h hμ⟩

section FiniteSupport

variable {S : Type*} [MeasurableSpace S] (μ : Measure S)

/-- The set `A` contains `n` disjoint measurable sets of positive measure. -/
private def HasParts (n : ℕ) (A : Set S) : Prop :=
  ∃ B : Fin n → Set S,
    (∀ i, MeasurableSet (B i) ∧ B i ⊆ A ∧ μ (B i) ≠ 0) ∧
      Pairwise fun i j ↦ Disjoint (B i) (B j)

variable {μ}

/-- If `A₁` contains `n` disjoint parts of positive measure, then so does any superset of `A₁`
adjoining a further disjoint part of positive measure. -/
private theorem HasParts.succ {n : ℕ} {A A₁ A₂ : Set S} (h : HasParts μ n A₁) (h1 : A₁ ⊆ A)
    (h2 : A₂ ⊆ A) (h12 : Disjoint A₂ A₁) (hm : MeasurableSet A₂) (h0 : μ A₂ ≠ 0) :
    HasParts μ (n + 1) A := by
  obtain ⟨B, hB, hd⟩ := h
  refine ⟨Fin.cons A₂ B, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · refine Fin.cases ?_ (fun i ↦ ?_) i
    · exact ⟨hm, h2, h0⟩
    · exact ⟨(hB i).1, (hB i).2.1.trans h1, (hB i).2.2⟩
  · induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => exact h12.mono_right (hB j).2.1
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (h12.mono_right (hB i).2.1).symm
      | succ j => exact hd fun h ↦ hij (congrArg Fin.succ h)

/-- The number of disjoint sets of positive measure contained in `A` is at most the dimension
of `L²(μ)`. -/
private theorem HasParts.le_finrank [SigmaFinite μ] [FiniteDimensional ℝ (Lp ℝ 2 μ)] {n : ℕ}
    {A : Set S} (h : HasParts μ n A) : n ≤ Module.finrank ℝ (Lp ℝ 2 μ) := by
  obtain ⟨B, hB, hd⟩ := h
  choose C hCm hCB hC0 hCt using fun i ↦
    Measure.exists_subset_measure_lt_top (hB i).1 (pos_iff_ne_zero.2 (hB i).2.2)
  let v : Fin n → Lp ℝ 2 μ := fun i ↦ indicatorConstLp 2 (hCm i) (hCt i).ne (1 : ℝ)
  have hin : ∀ i j, ⟪v i, v j⟫_ℝ = μ.real (C i ∩ C j) := fun i j ↦
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (hCm i) (hCm j) (hCt i).ne (hCt j).ne
  have hli : LinearIndependent ℝ v := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ) (fun i h0 ↦ ?_)
      fun i j hij ↦ ?_
    · have h1 := hin i i
      rw [h0, inner_zero_left, inter_self] at h1
      exact (ENNReal.toReal_pos (hC0 i).ne' (hCt i).ne).ne h1
    · change ⟪v i, v j⟫_ℝ = 0
      rw [hin, ((hd hij).mono (hCB i) (hCB j)).inter_eq, measureReal_empty]
  simpa using hli.fintype_card_le_finrank

/-- In a countably separated space, a set without `n + 1` disjoint parts of positive measure is
carried by a finite set. -/
private theorem exists_finite_of_not_hasParts [MeasurableSpace.CountablySeparated S] (n : ℕ) :
    ∀ A : Set S, MeasurableSet A → ¬ HasParts μ (n + 1) A →
      ∃ F : Set S, F.Finite ∧ μ (A \ F) = 0 := by
  induction n with
  | zero =>
    intro A hA h
    refine ⟨∅, finite_empty, ?_⟩
    by_contra h0
    rw [sdiff_empty] at h0
    exact h ⟨fun _ ↦ A, fun _ ↦ ⟨hA, subset_rfl, h0⟩,
      fun i j hij ↦ absurd (Fin.ext (by omega)) hij⟩
  | succ n ih =>
    intro A hA h
    by_cases hE : ∃ E, MeasurableSet E ∧ μ (A ∩ E) ≠ 0 ∧ μ (A \ E) ≠ 0
    · obtain ⟨E, hEm, h1, h2⟩ := hE
      have hd : Disjoint (A ∩ E) (A \ E) := disjoint_sdiff_right.mono_left inter_subset_right
      obtain ⟨F₁, hF₁, h3⟩ := ih (A ∩ E) (hA.inter hEm)
        fun hp ↦ h (hp.succ inter_subset_left sdiff_subset hd.symm (hA.diff hEm) h2)
      obtain ⟨F₂, hF₂, h4⟩ := ih (A \ E) (hA.diff hEm)
        fun hp ↦ h (hp.succ sdiff_subset inter_subset_left hd (hA.inter hEm) h1)
      refine ⟨F₁ ∪ F₂, hF₁.union hF₂, measure_mono_null ?_ (measure_union_null h3 h4)⟩
      intro x hx
      by_cases hxE : x ∈ E
      · exact Or.inl ⟨⟨hx.1, hxE⟩, fun h ↦ hx.2 (Or.inl h)⟩
      · exact Or.inr ⟨⟨hx.1, hxE⟩, fun h ↦ hx.2 (Or.inr h)⟩
    · by_cases h0 : μ A = 0
      · exact ⟨∅, finite_empty, by rwa [sdiff_empty]⟩
      have hatom : ∀ E, MeasurableSet E → μ (A \ E) = 0 ∨ μ (A \ Eᶜ) = 0 := by
        intro E hEm
        by_contra! hcon
        refine hE ⟨E, hEm, ?_, hcon.1⟩
        rw [← Set.sdiff_compl]
        exact hcon.2
      obtain ⟨f, hf, hfi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated S
      have hc : ∀ n, ∃ c : Bool, μ (A \ (fun x ↦ f x n) ⁻¹' {c}) = 0 := by
        intro n
        have hm : MeasurableSet ((fun x ↦ f x n) ⁻¹' {true}) :=
          (measurable_pi_iff.1 hf n) (measurableSet_singleton _)
        rcases hatom _ hm with h1 | h1
        · exact ⟨true, h1⟩
        · refine ⟨false, ?_⟩
          convert h1 using 3
          ext x
          simp
      choose c hc using hc
      have hnull : μ (A \ f ⁻¹' {c}) = 0 := by
        refine measure_mono_null ?_ (measure_iUnion_null hc)
        intro x hx
        obtain ⟨n, hn⟩ := Function.ne_iff.1 fun h' ↦ hx.2 h'
        exact mem_iUnion.2 ⟨n, hx.1, hn⟩
      exact ⟨f ⁻¹' {c}, (finite_singleton c).preimage hfi.injOn, hnull⟩

end FiniteSupport

/-- A measure-theoretic interpretation of infinite support in
[kallenberg2021], Lemma A3.8 (iv). For a σ-finite measure on a countably
separated measurable space, for instance a standard Borel space, `L²(μ)`
has finite dimension iff `μ` is carried by a finite set. This can fail on
other spaces. A probability measure on an infinite set with the trivial
σ-field has one-dimensional `L²` and no finite measurable set of full measure. -/
theorem finiteDimensional_Lp_two_iff_exists_finite {S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablySeparated S] (μ : Measure S) [SigmaFinite μ] :
    FiniteDimensional ℝ (Lp ℝ 2 μ) ↔ ∃ F : Set S, F.Finite ∧ μ Fᶜ = 0 := by
  constructor
  · intro h
    obtain ⟨F, hF, h1⟩ := exists_finite_of_not_hasParts (μ := μ) (Module.finrank ℝ (Lp ℝ 2 μ))
      univ MeasurableSet.univ fun hp ↦ absurd hp.le_finrank (by omega)
    exact ⟨F, hF, by rwa [compl_eq_univ_sdiff]⟩
  · rintro ⟨F, hF, h0⟩
    obtain ⟨f, hf, hfi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated S
    have : MeasurableSingletonClass S := ⟨fun x ↦ by
      have : ({x} : Set S) = f ⁻¹' {f x} := by
        ext y
        simp [hfi.eq_iff]
      rw [this]
      exact hf (measurableSet_singleton _)⟩
    have hfin : ∀ x : S, μ {x} ≠ ⊤ := fun x ↦ by
      obtain ⟨n, hn⟩ := mem_iUnion.1 ((iUnion_spanningSets μ).symm ▸ mem_univ x)
      exact ((measure_mono (singleton_subset_iff.2 hn)).trans_lt
        (measure_spanningSets_lt_top μ n)).ne
    have := hF.to_subtype
    let Φ : Lp ℝ 2 μ →ₗ[ℝ] (F → ℝ) := LinearMap.pi fun x ↦
      (innerSL ℝ (indicatorConstLp 2 (measurableSet_singleton x.1) (hfin x.1) (1 : ℝ))).toLinearMap
    refine FiniteDimensional.of_injective Φ ((injective_iff_map_eq_zero Φ).2 fun g hg ↦ ?_)
    have hg' : ∀ x ∈ F, g x ≠ 0 → μ {x} = 0 := by
      intro x hx hgx
      have h1 : ⟪indicatorConstLp 2 (measurableSet_singleton x) (hfin x) (1 : ℝ), g⟫_ℝ = 0 :=
        congrFun hg ⟨x, hx⟩
      rw [L2.inner_indicatorConstLp_one, integral_singleton, smul_eq_mul, mul_eq_zero] at h1
      exact (measureReal_eq_zero_iff (hfin x)).1 (h1.resolve_right hgx)
    rw [Lp.eq_zero_iff_ae_eq_zero]
    refine measure_mono_null (t := Fᶜ ∪ ⋃ x ∈ {x ∈ F | g x ≠ 0}, {x}) ?_
      (measure_union_null h0 ?_)
    · intro x hx
      by_cases hxF : x ∈ F
      · exact Or.inr (mem_biUnion (show x ∈ {x ∈ F | g x ≠ 0} from ⟨hxF, hx⟩) rfl)
      · exact Or.inl hxF
    · exact (measure_biUnion_null_iff (hF.subset (sep_subset _ _)).countable).2
        fun x hx ↦ hg' x hx.1 hx.2

/-- For [kallenberg2021], Lemma A3.8, let `H` be an infinite-dimensional real Hilbert space. The
following conditions are equivalent. * The first condition, (i), is that `H` is separable. * The
second and third conditions correspond to (ii). Some ONB of `H` is countably infinite. Every ONB of
`H` is countably infinite. The index types are in the universe of `H`, which suffices to index every
ONB by its set of vectors. * The fourth condition, (iii), is that `H` is linearly isometric to `l²`
by a surjective map. * The last two conditions correspond to (iv). For every measure `μ` such that
`L²(μ)` is separable and infinite-dimensional, there is a surjective linear isometry from `H` to
`L²(μ)`. The same holds for every σ-finite measure `μ` that is not carried by a finite set on a
space `S` with a countably generated σ-field containing all singletons, for instance a standard
Borel space. For an infinite-dimensional `L²(μ)` that is nonseparable even though `μ` is a
probability measure and is not carried by a finite set, see
`Kallenberg.exists_isProbabilityMeasure_isEmpty_l2_linearIsometryEquiv_Lp`. -/
theorem separableSpace_hilbert_tfae (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (hH : ¬ FiniteDimensional ℝ H) :
    List.TFAE [
      SeparableSpace H,
      ∃ (ι : Type u) (_ : HilbertBasis ι ℝ H), Countable ι ∧ Infinite ι,
      ∀ (ι : Type u) (_ : HilbertBasis ι ℝ H), Countable ι ∧ Infinite ι,
      Nonempty (H ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2),
      ∀ (S : Type v) [MeasurableSpace S] (μ : Measure S), SeparableSpace (Lp ℝ 2 μ) →
        ¬ FiniteDimensional ℝ (Lp ℝ 2 μ) → Nonempty (H ≃ₗᵢ[ℝ] Lp ℝ 2 μ),
      ∀ (S : Type v) [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S]
        [MeasurableSingletonClass S] (μ : Measure S) [SigmaFinite μ],
        (∀ F : Set S, F.Finite → μ Fᶜ ≠ 0) → Nonempty (H ≃ₗᵢ[ℝ] Lp ℝ 2 μ)] := by
  tfae_have 1 → 3 := fun h ι b ↦
    ⟨countable_of_orthonormal b.orthonormal, infinite_of_hilbertBasis hH b⟩
  tfae_have 3 → 2 := by
    intro h
    obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
    exact ⟨w, b, h w b⟩
  tfae_have 2 → 1 := by
    rintro ⟨ι, b, h, -⟩
    exact separableSpace_of_hilbertBasis b
  tfae_have 1 → 4 := by
    intro h
    obtain ⟨b⟩ := nonempty_hilbertBasis_nat hH
    exact ⟨b.repr⟩
  tfae_have 4 → 1 := fun ⟨e⟩ ↦ separableSpace_of_hilbertBasis (HilbertBasis.ofRepr e)
  tfae_have 1 → 5 := fun h S _ μ hS hμ ↦ nonempty_linearIsometryEquiv hH hμ
  tfae_have 5 → 6 := by
    intro h S _ _ _ μ _ hμ
    let separableHilbertFact_two_ne_top : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
    refine h S μ inferInstance fun hfd ↦ ?_
    obtain ⟨F, hF, h0⟩ := (finiteDimensional_Lp_two_iff_exists_finite μ).1 hfd
    exact hμ F hF h0
  tfae_have 6 → 1 := by
    intro h
    let separableHilbertFact_two_ne_top : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
    let separableHilbertMeasurableSpaceULift : MeasurableSpace (ULift.{v} ℕ) := ⊤
    have separableHilbertDiscreteMeasurableSpace : DiscreteMeasurableSpace (ULift.{v} ℕ) :=
      ⟨fun _ ↦ trivial⟩
    obtain ⟨e⟩ := h (ULift.{v} ℕ) Measure.count fun F hF h0 ↦ by
      rw [Measure.count_eq_zero_iff, compl_empty_iff] at h0
      exact infinite_univ (h0 ▸ hF)
    exact separableSpace_of_linearIsometryEquiv e
  tfae_finish

/-! The counterexample: independent fair coins indexed by `ℝ`. -/

/-- The law of a fair coin. -/
private noncomputable def coin : Measure Bool :=
  (2⁻¹ : ENNReal) • Measure.dirac true + (2⁻¹ : ENNReal) • Measure.dirac false

private instance instIsProbabilityMeasureCoin : IsProbabilityMeasure coin :=
  ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

private theorem coin_singleton (b : Bool) : coin {b} = 2⁻¹ := by
  cases b <;> simp [coin]

/-- The law of independent fair coins indexed by `ℝ`. -/
private noncomputable def coins : Measure (ℝ → Bool) := Measure.infinitePi fun _ ↦ coin

private instance instIsProbabilityMeasureCoins : IsProbabilityMeasure coins := by
  unfold coins
  infer_instance

private theorem coins_pi (s : Finset ℝ) (ω : ℝ → Bool) :
    coins (Set.pi s fun i ↦ {ω i}) = 2⁻¹ ^ s.card := by
  rw [coins, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _]
  simp [coin_singleton]

private theorem coins_singleton (ω : ℝ → Bool) : coins {ω} = 0 := by
  have h : ∀ n : ℕ, coins {ω} ≤ 2⁻¹ ^ n := by
    intro n
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ℝ n
    rw [← hs, ← coins_pi s ω]
    refine measure_mono ?_
    rintro _ rfl
    exact fun i _ ↦ rfl
  exact le_antisymm
    (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) h) bot_le

private theorem coins_compl_ne_zero (F : Set (ℝ → Bool)) (hF : F.Finite) : coins Fᶜ ≠ 0 := by
  intro h
  have h1 : coins F = 0 := by
    rw [← biUnion_of_singleton F]
    exact (measure_biUnion_null_iff hF.countable).2 fun ω _ ↦ coins_singleton ω
  have h2 : coins univ = 0 := by
    rw [← union_compl_self F]
    exact measure_union_null h1 h
  simp at h2

private theorem not_separableSpace_coins : ¬ SeparableSpace (Lp ℝ 2 coins) := by
  intro h
  let A : ℝ → Set (ℝ → Bool) := fun t ↦ {ω | ω t = true}
  have hA : ∀ t, MeasurableSet (A t) := fun t ↦
    measurableSet_eq_fun (measurable_pi_apply t) measurable_const
  let v : ℝ → Lp ℝ 2 coins := fun t ↦ indicatorConstLp 2 (hA t) (measure_ne_top _ _) (1 : ℝ)
  have hin : ∀ s t, ⟪v s, v t⟫_ℝ = coins.real (A s ∩ A t) := fun s t ↦
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (hA s) (hA t)
  have h1 : ∀ s, coins.real (A s ∩ A s) = 1 / 2 := by
    intro s
    have : A s ∩ A s = Set.pi (({s} : Finset ℝ) : Set ℝ) fun _ ↦ {true} := by
      ext ω
      simp [A]
    rw [this, measureReal_def, coins_pi {s} fun _ ↦ true]
    simp
  have h2 : ∀ s t, s ≠ t → coins.real (A s ∩ A t) = 1 / 4 := by
    intro s t hst
    have : A s ∩ A t = Set.pi (({s, t} : Finset ℝ) : Set ℝ) fun _ ↦ {true} := by
      ext ω
      simp [A]
    rw [this, measureReal_def, coins_pi {s, t} fun _ ↦ true, Finset.card_pair hst]
    norm_num
  have hcount : Countable ℝ := by
    refine Pairwise.countable_of_isOpen_disjoint (s := fun t ↦ Metric.ball (v t) (1 / 4))
      (fun s t hst ↦ ?_) (fun _ ↦ Metric.isOpen_ball)
      fun t ↦ ⟨v t, Metric.mem_ball_self (by norm_num)⟩
    refine Metric.ball_disjoint_ball ?_
    have h3 := norm_sub_sq_real (v s) (v t)
    rw [← real_inner_self_eq_norm_sq (v s), ← real_inner_self_eq_norm_sq (v t),
      hin, hin, hin, h1, h1, h2 s t hst] at h3
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (v s - v t)]
  exact Cardinal.not_countable_real (countable_univ_iff.2 hcount)

/-- A counterexample for the reading of [kallenberg2021], Lemma A3.8 (iv), in which an
infinite-dimensional `L²(μ)` may be used without a separability condition. The law `μ` of
independent fair coins indexed by `ℝ` is a probability measure that is not carried by a finite set.
Its real `L²(μ)` is infinite-dimensional and admits no surjective linear isometry from `l²`. -/
theorem exists_isProbabilityMeasure_isEmpty_l2_linearIsometryEquiv_Lp :
    ∃ (S : Type) (_ : MeasurableSpace S) (μ : Measure S), IsProbabilityMeasure μ ∧
      (∀ F : Set S, F.Finite → μ Fᶜ ≠ 0) ∧
      ¬ FiniteDimensional ℝ (Lp ℝ 2 μ) ∧
      IsEmpty (lp (fun _ : ℕ ↦ ℝ) 2 ≃ₗᵢ[ℝ] Lp ℝ 2 μ) := by
  refine ⟨ℝ → Bool, inferInstance, coins, inferInstance, coins_compl_ne_zero, fun h ↦ ?_, ⟨fun e ↦ ?_⟩⟩
  · have := FiniteDimensional.proper_real (Lp ℝ 2 coins)
    exact not_separableSpace_coins inferInstance
  · have : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
      separableSpace_of_hilbertBasis (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _))
    exact not_separableSpace_coins (separableSpace_of_linearIsometryEquiv e.symm)

end Kallenberg.Internal.Analysis
