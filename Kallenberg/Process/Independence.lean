/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Process.Basic
public import Kallenberg.Internal.Process.Independence
public import Kallenberg.Internal.Process.FiniteDimensionalLaws
public import Kallenberg.Internal.Process.TailEvents
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Order.Setoid.Partition
public import Mathlib.Tactic.TFAE

/-! # Laws, independence and trivial σ-fields

[kallenberg2021], 4.2, 4.5, 4.7 to 4.11, 4.14, 4.16.

Conventions: a random variable is a measurable map into `ℝ`; independence is Mathlib's; sequences
that the book indexes from 1 are indexed from 0 (`ξ k` is the book's `ξ_{k+1}`). -/

@[expose] public section

open Filter MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal symmDiff Topology

namespace Kallenberg

/-- [kallenberg2021], Proposition 4.2. Two processes with paths in `U`, on possibly different
probability spaces, have the same law on `U` (trace σ-field) iff for every `n ≥ 1` and all
`t_1, …, t_n ∈ T` (repetitions and order allowed) the vectors `(X_{t_1}, …, X_{t_n})` and
`(Y_{t_1}, …, Y_{t_n})` have the same law. -/
theorem process_map_eq_iff_forall_tuple_map_eq {Ω Ω' S T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace S] {U : Set (T → S)}
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    {X : Ω → U} {Y : Ω' → U} (hX : Measurable X) (hY : Measurable Y) :
    P.map X = P'.map Y ↔ ∀ n : ℕ, 0 < n → ∀ t : Fin n → T,
      P.map (fun ω (k : Fin n) ↦ (X ω).1 (t k)) =
        P'.map (fun ω (k : Fin n) ↦ (Y ω).1 (t k)) := by
  classical
  constructor
  · intro h n _ t
    have hm : Measurable (fun x : U ↦ fun k : Fin n ↦ x.1 (t k)) :=
      Measurable.of_eval fun k ↦ (measurable_pi_apply (t k)).comp measurable_subtype_coe
    have he := congrArg (Measure.map (fun x : U ↦ fun k : Fin n ↦ x.1 (t k))) h
    simpa only [Measure.map_map hm hX, Measure.map_map hm hY, Function.comp_def] using he
  · intro h
    have hfin (I : Finset T) :
        P.map (fun ω ↦ I.restrict (X ω).1) = P'.map (fun ω ↦ I.restrict (Y ω).1) := by
      by_cases hI : I.Nonempty
      · let e := I.equivFin
        have he := h I.card (Finset.card_pos.mpr hI) (fun k ↦ (e.symm k).1)
        have hm : Measurable (fun z : Fin I.card → S ↦ fun i : I ↦ z (e i)) :=
          Measurable.of_eval fun i ↦ measurable_pi_apply (e i)
        have hXm : Measurable (fun ω ↦ fun k : Fin I.card ↦ (X ω).1 (e.symm k).1) :=
          Measurable.of_eval fun k ↦ (measurable_pi_apply _).comp hX.subtype_coe
        have hYm : Measurable (fun ω ↦ fun k : Fin I.card ↦ (Y ω).1 (e.symm k).1) :=
          Measurable.of_eval fun k ↦ (measurable_pi_apply _).comp hY.subtype_coe
        have he' := congrArg (Measure.map (fun z : Fin I.card → S ↦ fun i : I ↦ z (e i))) he
        simpa only [Measure.map_map hm hXm, Measure.map_map hm hYm, Function.comp_def,
          Equiv.symm_apply_apply, Finset.restrict_def] using he'
      · have hI0 : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
        subst I
        ext s _
        exact Subsingleton.set_cases (by simp) (by simp) s
    have hlimX := ProbabilityTheory.isProjectiveLimit_map (P := P) hX.subtype_coe.aemeasurable
    have hlimY := ProbabilityTheory.isProjectiveLimit_map (P := P') hY.subtype_coe.aemeasurable
    simp_rw [hfin] at hlimX
    have ha := hlimX.unique hlimY
    ext A hA
    rcases hA with ⟨B, hB, rfl⟩
    calc
      P.map X (Subtype.val ⁻¹' B) = P.map (fun ω ↦ (X ω).1) B := by
        rw [Measure.map_apply hX.subtype_coe hB,
          Measure.map_apply hX (measurable_subtype_coe hB)]
        rfl
      _ = P'.map (fun ω ↦ (Y ω).1) B := congrArg (fun ν : Measure (T → S) ↦ ν B) ha
      _ = P'.map Y (Subtype.val ⁻¹' B) := by
        rw [Measure.map_apply hY.subtype_coe hB,
          Measure.map_apply hY (measurable_subtype_coe hB)]
        rfl

/-- [kallenberg2021], Lemma 4.5 (Jensen), branch where `f ∘ ξ` is integrable. A random vector in
`ℝ^d` is a measurable `ξ : Ω → (Fin d → ℝ)` with integrable components, and `E ξ` is the vector of
the component expectations. The measurability of `ξ` (the book's "random vector") is kept;
integrability of the components already gives what the proof uses. -/
theorem jensen_of_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {ξ : Ω → (Fin d → ℝ)} (_hξm : Measurable ξ)
    (hξ : ∀ k, Integrable (fun ω ↦ ξ ω k) P) {f : (Fin d → ℝ) → ℝ} (hf : ConvexOn ℝ univ f)
    (hfξ : Integrable (fun ω ↦ f (ξ ω)) P) :
    f (fun k ↦ ∫ ω, ξ ω k ∂P) ≤ ∫ ω, f (ξ ω) ∂P := by
  have hE : (fun k ↦ ∫ ω, ξ ω k ∂P) = ∫ ω, ξ ω ∂P := funext fun k ↦ (eval_integral hξ k).symm
  rw [hE]
  exact hf.map_integral_le (hf.continuousOn isOpen_univ) isClosed_univ
    (Eventually.of_forall fun _ ↦ mem_univ _) (integrable_pi_iff.2 hξ) hfξ

/-- [kallenberg2021], Lemma 4.5 (Jensen), branch where `f ∘ ξ` is not integrable: the negative part
of `f ∘ ξ` is integrable and the integral of its positive part is `∞`, so `E f(ξ) = ∞` and the
printed inequality holds in `(-∞, ∞]`. -/
theorem jensen_of_not_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {ξ : Ω → (Fin d → ℝ)} (hξm : Measurable ξ)
    (hξ : ∀ k, Integrable (fun ω ↦ ξ ω k) P) {f : (Fin d → ℝ) → ℝ} (hf : ConvexOn ℝ univ f)
    (hfξ : ¬ Integrable (fun ω ↦ f (ξ ω)) P) :
    Integrable (fun ω ↦ max (-f (ξ ω)) 0) P ∧ ∫⁻ ω, ENNReal.ofReal (f (ξ ω)) ∂P = ∞ := by
  have hfc : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have hn := hf.integrable_neg_part_comp (integrable_pi_iff.mpr hξ) hfc
  exact ⟨hn, lintegral_ofReal_eq_top_of_not_integrable
    (hfc.measurable.comp hξm).aestronglyMeasurable hn hfξ⟩

/-- [kallenberg2021], Corollary 4.7. For independent sub-σ-fields `F_t`, `t ∈ T`, and a
partition `𝒯` of `T` (Mathlib's `Setoid.IsPartition`: nonempty blocks, each index in exactly one
block), the σ-fields `F_S = ⋁_{t ∈ S} F_t`, `S ∈ 𝒯`, are independent. -/
theorem iIndep_iSup_of_isPartition {Ω T : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {m : T → MeasurableSpace Ω} (hle : ∀ t, m t ≤ mΩ)
    (hm : iIndep m P) {𝒯 : Set (Set T)} (h𝒯 : Setoid.IsPartition 𝒯) :
    iIndep (fun S : 𝒯 ↦ ⨆ t ∈ (S : Set T), m t) P := by
  exact hm.biSup_of_pairwiseDisjoint hle (fun S : 𝒯 ↦ (S : Set T))
    (fun S R hSR ↦ h𝒯.pairwiseDisjoint S.property R.property
      (fun heq ↦ hSR (Subtype.ext heq)))

/-- [kallenberg2021], Lemma 4.8 (i), the converse ("if") direction: if
`σ(F_1, …, F_n) ⊥⊥ F_{n+1}` for every `n ≥ 1`, the `F_n` are independent (0-based indices). -/
theorem iIndep_of_forall_indep_iSup_Iic {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω} (hle : ∀ n, m n ≤ mΩ)
    (h : ∀ n, Indep (⨆ k ∈ Iic n, m k) (m (n + 1)) P) : iIndep m P := by
  have _ := hle
  exact ProbabilityTheory.iIndep_of_indep_initialSegments h

/-- [kallenberg2021], Lemma 4.8 (i). The "only if" direction is Mathlib's
`ProbabilityTheory.indep_iSup_of_disjoint`. -/
theorem iIndep_iff_forall_indep_iSup_Iic {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω} (hle : ∀ n, m n ≤ mΩ) :
    iIndep m P ↔ ∀ n, Indep (⨆ k ∈ Iic n, m k) (m (n + 1)) P := by
  refine ⟨fun h n ↦ ?_, iIndep_of_forall_indep_iSup_Iic P hle⟩
  have h' := indep_iSup_of_disjoint hle h (S := Iic n) (T := {n + 1}) (by simp)
  rwa [iSup_singleton] at h'

/-- [kallenberg2021], Lemma 4.8 (ii), the converse ("if") direction: for a separating class
`𝒯 ⊆ 2^T` (any two distinct indices are split by some `S ∈ 𝒯`), if `F_S ⊥⊥ F_{Sᶜ}` for every
`S ∈ 𝒯`, then the `F_t` are independent. -/
theorem iIndep_of_forall_indep_compl {Ω T : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {m : T → MeasurableSpace Ω} (hle : ∀ t, m t ≤ mΩ)
    {𝒯 : Set (Set T)} (h𝒯 : ∀ s t, s ≠ t → ∃ S ∈ 𝒯, Xor (s ∈ S) (t ∈ S))
    (h : ∀ S ∈ 𝒯, Indep (⨆ t ∈ S, m t) (⨆ t ∈ Sᶜ, m t) P) : iIndep m P := by
  have _ := hle
  exact ProbabilityTheory.iIndep_of_separating_cuts h𝒯 h

/-- [kallenberg2021], Lemma 4.8 (ii). The "only if" direction is Mathlib's
`ProbabilityTheory.indep_iSup_of_disjoint`. -/
theorem iIndep_iff_forall_indep_compl {Ω T : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {m : T → MeasurableSpace Ω} (hle : ∀ t, m t ≤ mΩ)
    {𝒯 : Set (Set T)} (h𝒯 : ∀ s t, s ≠ t → ∃ S ∈ 𝒯, Xor (s ∈ S) (t ∈ S)) :
    iIndep m P ↔ ∀ S ∈ 𝒯, Indep (⨆ t ∈ S, m t) (⨆ t ∈ Sᶜ, m t) P :=
  ⟨fun h _ _ ↦ indep_iSup_of_disjoint hle h disjoint_compl_right,
    iIndep_of_forall_indep_compl P hle h𝒯⟩

/-- [kallenberg2021], Lemma 4.9 (i) ↔ (iii): a sub-σ-field is `P`-trivial iff every random variable
measurable for it is a.s. constant. Random variables are real-valued. -/
theorem trivial_iff_forall_ae_eq_const {Ω : Type*} {m m0 : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (hm : m ≤ m0) :
    (∀ {s : Set Ω}, MeasurableSet[m] s → P s = 0 ∨ P s = 1) ↔
      ∀ ξ : Ω → ℝ, Measurable[m] ξ → ∃ c : ℝ, ξ =ᵐ[P] fun _ ↦ c := by
  classical
  constructor
  · intro h ξ hξ
    have hξ0 : Measurable ξ := hξ.mono hm le_rfl
    let : IsZeroOneMeasure (P.map ξ) := ⟨fun s hs ↦ by
      rw [Measure.map_apply hξ0 hs]
      exact h (hξ hs)⟩
    obtain ⟨c, hc⟩ := IsZeroOneMeasure.exists_eq_dirac (μ := P.map ξ)
    refine ⟨c, ae_of_ae_map (μ := P) (p := fun x : ℝ ↦ x = c) hξ0.aemeasurable ?_⟩
    rw [hc]
    simp
  · intro h s hs
    obtain ⟨c, hc⟩ := h (s.indicator (fun _ ↦ (1 : ℝ)))
      (measurable_const.indicator hs)
    by_cases hc0 : c = 0
    · left
      subst c
      have he : s =ᵐ[P] (∅ : Set Ω) := by
        filter_upwards [hc] with ω hω
        apply propext
        simp only [mem_empty_iff_false, iff_false]
        intro hωs
        simp [Set.indicator_of_mem hωs] at hω
      simpa using measure_congr he
    · right
      have he : s =ᵐ[P] (univ : Set Ω) := by
        filter_upwards [hc] with ω hω
        apply propext
        simp only [mem_univ, iff_true]
        by_contra hωs
        apply hc0
        simpa [Set.indicator_of_notMem hωs] using hω.symm
      simpa using measure_congr he

/-- [kallenberg2021], Lemma 4.9: (i) `P`-trivial, (ii) `F ⊥⊥ F`, (iii) every `F`-measurable random
variable is a.s. constant, are equivalent. -/
theorem trivial_tfae {Ω : Type*} {m m0 : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (hm : m ≤ m0) :
    List.TFAE [∀ {s : Set Ω}, MeasurableSet[m] s → P s = 0 ∨ P s = 1, Indep m m P,
      ∀ ξ : Ω → ℝ, Measurable[m] ξ → ∃ c : ℝ, ξ =ᵐ[P] fun _ ↦ c] := by
  tfae_have 1 ↔ 2 := trivial_iff_indep_self P hm
  tfae_have 1 ↔ 3 := trivial_iff_forall_ae_eq_const P hm
  tfae_finish

/-- [kallenberg2021], Lemma 4.10, product-measure bridge: the book's `μ_1 ⊗ ⋯ ⊗ μ_n` on
`S_1 × ⋯ × S_n` is the measure on the product σ-field with value `∏ μ_k B_k` on every measurable
rectangle (unique by Theorem 1.1), which is Mathlib's `Measure.pi`. -/
theorem eq_pi_iff_forall_pi_univ {n : ℕ} {S : Fin n → Type*} [∀ k, MeasurableSpace (S k)]
    (μ : ∀ k, Measure (S k)) [∀ k, IsProbabilityMeasure (μ k)] (ν : Measure (∀ k, S k)) :
    ν = Measure.pi μ ↔ ∀ B : ∀ k, Set (S k), (∀ k, MeasurableSet (B k)) →
      ν (univ.pi B) = ∏ k, μ k (B k) := by
  refine ⟨?_, fun h ↦ (Measure.pi_eq h).symm⟩
  rintro rfl B -
  exact Measure.pi_pi μ B

/-- [kallenberg2021], Lemma 4.10. Random elements `ξ_1, …, ξ_n` with laws `μ_1, …, μ_n` are
independent iff `(ξ_1, …, ξ_n)` has law `μ_1 ⊗ ⋯ ⊗ μ_n` (`Measure.pi`, see
`eq_pi_iff_forall_pi_univ`). -/
theorem iIndepFun_iff_map_eq_pi {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} {S : Fin n → Type*} [∀ k, MeasurableSpace (S k)]
    {ξ : ∀ k, Ω → S k} (hξ : ∀ k, Measurable (ξ k)) {μ : ∀ k, Measure (S k)}
    (hμ : ∀ k, P.map (ξ k) = μ k) :
    iIndepFun ξ P ↔ P.map (fun ω k ↦ ξ k ω) = Measure.pi μ := by
  obtain rfl : μ = fun k ↦ P.map (ξ k) := funext fun k ↦ (hμ k).symm
  exact iIndepFun_iff_map_fun_eq_pi_map fun k ↦ (hξ k).aemeasurable

/-- [kallenberg2021], Lemma 4.11 with the book's hypothesis `E{E|f(s, η)|}_{s = ξ} < ∞` and the
book's right-hand side `E{E f(s, η)}_{s = ξ}`, both written on `Ω`. -/
theorem iterated_expectation_of_indepFun_of_lintegral_lt_top
    {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → S} {η : Ω → T}
    (hξ : Measurable ξ) (hη : Measurable η) (hξη : IndepFun ξ η P)
    {f : S × T → ℝ} (hf : Measurable f)
    (hfin : ∫⁻ ω, (∫⁻ ω', ‖f (ξ ω, η ω')‖ₑ ∂P) ∂P < ∞) :
    ∫ ω, f (ξ ω, η ω) ∂P = ∫ ω, (∫ ω', f (ξ ω, η ω') ∂P) ∂P := by
  have hg : Measurable fun s ↦ ∫⁻ t, ‖f (s, t)‖ₑ ∂(P.map η) := hf.enorm.lintegral_prod_right'
  have hin (s : S) : ∫⁻ ω', ‖f (s, η ω')‖ₑ ∂P = ∫⁻ t, ‖f (s, t)‖ₑ ∂(P.map η) :=
    (lintegral_map (hf.comp measurable_prodMk_left).enorm hη).symm
  have hint : Integrable f ((P.map ξ).prod (P.map η)) := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hf.enorm.aemeasurable,
      lintegral_map hg hξ]
    simpa only [hin] using hfin
  rw [iterated_expectation_of_indepFun hξ hη hξη hf hint, integral_map hξ.aemeasurable
    (hf.stronglyMeasurable.integral_prod_right' (ν := P.map η)).aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  exact integral_map hη.aemeasurable (hf.comp measurable_prodMk_left).aestronglyMeasurable

/-- [kallenberg2021], Corollary 4.14, tail bridge (i): the event where the partial sums
`S_n = ξ_1 + ⋯ + ξ_n` converge in `ℝ` is measurable for the tail σ-field
`⋂_n ⋁_{k ≥ n} σ(ξ_k)` (Mathlib's `limsup`). -/
theorem measurableSet_tail_setOf_exists_tendsto_sum {Ω : Type*} (ξ : ℕ → Ω → ℝ) :
    MeasurableSet[limsup (fun n ↦ MeasurableSpace.comap (ξ n) inferInstance) atTop]
      {ω | ∃ l, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ξ k ω) atTop (𝓝 l)} := by
  exact Internal.Process.measurableSet_tail_sum ξ

/-- [kallenberg2021], Corollary 4.14, tail bridge (ii): the event where the averages `S_n / n`
converge in `ℝ` is tail measurable. -/
theorem measurableSet_tail_setOf_exists_tendsto_avg {Ω : Type*} (ξ : ℕ → Ω → ℝ) :
    MeasurableSet[limsup (fun n ↦ MeasurableSpace.comap (ξ n) inferInstance) atTop]
      {ω | ∃ l, Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, ξ k ω) / n) atTop (𝓝 l)} := by
  exact Internal.Process.measurableSet_tail_avg ξ

/-- [kallenberg2021], Corollary 4.14, tail bridge (iii): the limit of the averages, where it
exists, is given by a tail-measurable function. -/
theorem exists_tail_measurable_limit_avg {Ω : Type*} (ξ : ℕ → Ω → ℝ) :
    ∃ L : Ω → ℝ,
      Measurable[limsup (fun n ↦ MeasurableSpace.comap (ξ n) inferInstance) atTop] L ∧
      ∀ ω, (∃ l, Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, ξ k ω) / n) atTop (𝓝 l)) →
        Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, ξ k ω) / n) atTop (𝓝 (L ω)) := by
  exact ⟨fun ω ↦ limUnder atTop (fun n : ℕ ↦ (∑ k ∈ Finset.range n, ξ k ω) / n),
    Internal.Process.measurable_tail_limUnder_avg ξ,
    fun _ h ↦ tendsto_nhds_limUnder h⟩

/-- [kallenberg2021], Corollary 4.14. For independent random variables, (i) the partial sums
converge a.s. or diverge a.s., (ii) the same holds for the averages `S_n / n`, and their possible
limit is a.s. a constant. -/
theorem sums_and_averages {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n))
    (hind : iIndepFun ξ P) :
    (P {ω | ∃ l, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ξ k ω) atTop (𝓝 l)} = 0 ∨
      P {ω | ∃ l, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ξ k ω) atTop (𝓝 l)} = 1) ∧
    ((P {ω | ∃ l, Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, ξ k ω) / n) atTop (𝓝 l)} = 0 ∨
      P {ω | ∃ l, Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, ξ k ω) / n) atTop (𝓝 l)} = 1) ∧
      ∃ c : ℝ, ∀ᵐ ω ∂P, ∀ l,
        Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, ξ k ω) / n) atTop (𝓝 l) → l = c) := by
  have hle : ∀ n, MeasurableSpace.comap (ξ n) inferInstance ≤ ‹MeasurableSpace Ω› :=
    fun n ↦ (hξ n).comap_le
  have hi := (iIndepFun_iff_iIndep (fun _ ↦ inferInstance) ξ P).mp hind
  have hzero : ∀ {s : Set Ω},
      MeasurableSet[limsup (fun n ↦ MeasurableSpace.comap (ξ n) inferInstance) atTop] s →
      P s = 0 ∨ P s = 1 :=
    fun hs ↦ measure_zero_or_one_of_measurableSet_limsup_atTop hle hi hs
  refine ⟨hzero (measurableSet_tail_setOf_exists_tendsto_sum ξ),
    hzero (measurableSet_tail_setOf_exists_tendsto_avg ξ), ?_⟩
  obtain ⟨L, hL, hlim⟩ := exists_tail_measurable_limit_avg ξ
  obtain ⟨c, hc⟩ := exists_ae_eq_const_of_trivial P
    (limsup_le_iSup.trans (iSup_le hle)) hzero hL
  refine ⟨c, ?_⟩
  filter_upwards [hc] with ω hω
  intro l hl
  exact (tendsto_nhds_unique hl (hlim ω ⟨l, hl⟩)).trans hω

/-- [kallenberg2021], Lemma 4.16 with `P` on the ambient σ-field: for sub-σ-fields
`F_1 ⊆ F_2 ⊆ ⋯` and `A ∈ ⋁_n F_n` there are `A_n ∈ ⋃_n F_n` with `P(A ∆ A_n) → 0`. Obtained
from `filtration_approximation` applied to `P.trim`. -/
theorem filtration_approximation_of_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {F : ℕ → MeasurableSpace Ω} (hF : Monotone F) (hle : ∀ n, F n ≤ m0) (P : Measure Ω)
    [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet[⨆ n, F n] A) :
    ∃ a : ℕ → Set Ω, (∀ n, ∃ k, MeasurableSet[F k] (a n)) ∧
      Tendsto (fun n ↦ P (A ∆ a n)) atTop (𝓝 0) := by
  have hle' : (⨆ n, F n) ≤ m0 := iSup_le hle
  have : @IsProbabilityMeasure Ω (⨆ n, F n) (P.trim hle') :=
    ⟨by rw [trim_measurableSet_eq hle' MeasurableSet.univ, measure_univ]⟩
  obtain ⟨a, ha, hlim⟩ := filtration_approximation hF (P.trim hle') hA
  refine ⟨a, ha, (tendsto_congr fun n ↦ ?_).1 hlim⟩
  obtain ⟨k, hk⟩ := ha n
  exact trim_measurableSet_eq hle' (hA.symmDiff (le_iSup F k _ hk))

end Kallenberg
