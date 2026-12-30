/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.Internal.LimitTheorems.WeakConvergence
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Topology.ContinuousMap.Compact

/-! # Auxiliary results: Finite vectors by backward conditioning

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.FellerProcessLimits`.

For processes in a compact metric space, the finite-dimensional distributions converge as soon as
the initial laws converge and the conditional expectations of continuous functions of one later
value are uniformly close to the same continuous function of the present value. The proof integrates
products of continuous functions of the coordinates, and removes the last time first. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence.CompactProducts

/-- In an integral against a bounded function `H` that is measurable for a smaller σ-field, a factor
can be replaced by any function `B` that is uniformly close to its conditional expectation. -/
private theorem abs_integral_mul_sub_le {Ω : Type*} {m m0 : MeasurableSpace Ω} (hm : m ≤ m0) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H φ B : Ω → ℝ} (hH : StronglyMeasurable[m] H) {M ε : ℝ} (hM : ∀ ω, |H ω| ≤ M) (hφ : Integrable φ μ) (hB : Integrable B μ)
    (h : ∀ᵐ ω ∂μ, |μ[φ | m] ω - B ω| ≤ ε) :
    |∫ ω, H ω * φ ω ∂μ - ∫ ω, H ω * B ω ∂μ| ≤ M * ε := by
  have hH' : AEStronglyMeasurable H μ := (hH.mono hm).aestronglyMeasurable
  have hbd : ∀ᵐ ω ∂μ, ‖H ω‖ ≤ M := ae_of_all _ hM
  have hcond : ∫ ω, H ω * φ ω ∂μ = ∫ ω, H ω * μ[φ | m] ω ∂μ := by
    rw [← integral_condExp hm (f := fun ω ↦ H ω * φ ω)]
    exact integral_congr_ae (condExp_stronglyMeasurable_mul_of_bound hm hH hφ M hbd)
  rw [hcond, ← integral_sub (integrable_condExp.bdd_mul hH' hbd) (hB.bdd_mul hH' hbd)]
  have hle : ∀ᵐ ω ∂μ, ‖H ω * μ[φ | m] ω - H ω * B ω‖ ≤ M * ε := by
    filter_upwards [h] with ω hω
    rw [← mul_sub, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hM ω) hω (abs_nonneg _) ((abs_nonneg _).trans (hM ω))
  simpa using norm_integral_le_of_norm_le_const hle

/-- A continuous function of a random element of a compact space is integrable. -/
private theorem integrable_continuous_comp {E Ω : Type*} [TopologicalSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
    {m : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ] (g : C(E, ℝ)) {Y : Ω → E} (hY : Measurable Y) :
    Integrable (fun ω ↦ g (Y ω)) μ :=
  Integrable.of_bound (g.continuous.measurable.comp hY).aestronglyMeasurable ‖g‖ (ae_of_all _ fun _ ↦ g.norm_coe_le_norm _)

section Products

variable {E : Type*} [TopologicalSpace E] {k : ℕ}

/-- A product of continuous functions of the values at time zero and at the times `t i`, for `i` in
`s`. -/
private noncomputable def prodTest (t : Fin k → ℝ≥0) (s : Finset (Fin k)) (c : C(E, ℝ)) (f : Fin k → C(E, ℝ)) (x : ℝ≥0 → E) : ℝ :=
  c (x 0) * ∏ i ∈ s, f i (x (t i))

/-- A continuous factor at the largest time of the product can be absorbed in the product. -/
private theorem exists_prodTest_mul (t : Fin k → ℝ≥0) (s : Finset (Fin k)) (c : C(E, ℝ)) (f : Fin k → C(E, ℝ)) (b : C(E, ℝ)) :
    ∃ (c' : C(E, ℝ)) (f' : Fin k → C(E, ℝ)), ∀ x : ℝ≥0 → E, prodTest t s c f x * b (x (s.sup t)) = prodTest t s c' f' x := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨c * b, f, fun x ↦ by simp [prodTest]⟩
  · obtain ⟨j, hj, hjt⟩ := Finset.exists_mem_eq_sup s hs t
    refine ⟨c, Function.update f j (f j * b), fun x ↦ ?_⟩
    have hrest : ∏ i ∈ s.erase j, Function.update f j (f j * b) i (x (t i)) = ∏ i ∈ s.erase j, f i (x (t i)) :=
      Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    simp only [prodTest]
    rw [← Finset.mul_prod_erase s _ hj, ← Finset.mul_prod_erase s _ hj, hrest, hjt, Function.update_self, ContinuousMap.mul_apply]
    ring

/-- On a compact space, a product of continuous functions of the coordinates is bounded. -/
private theorem abs_prodTest_le [CompactSpace E] (t : Fin k → ℝ≥0) (s : Finset (Fin k)) (c : C(E, ℝ)) (f : Fin k → C(E, ℝ)) (x : ℝ≥0 → E) :
    |prodTest t s c f x| ≤ ‖c‖ * ∏ i ∈ s, ‖f i‖ := by
  rw [prodTest, abs_mul, Finset.abs_prod]
  exact mul_le_mul (c.norm_coe_le_norm _) (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ (f i).norm_coe_le_norm _)
    (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg _)

/-- A product of continuous functions of the coordinates of an adapted process is measurable at the
largest time of the product. -/
private theorem stronglyMeasurable_prodTest [MeasurableSpace E] [BorelSpace E] {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → E} (hX : Adapted F X) (t : Fin k → ℝ≥0) (s : Finset (Fin k)) (c : C(E, ℝ)) (f : Fin k → C(E, ℝ)) :
    StronglyMeasurable[F (s.sup t)] fun ω ↦ prodTest t s c f fun r ↦ X r ω := by
  refine Measurable.stronglyMeasurable ?_
  refine (c.continuous.measurable.comp (hX.measurable_le zero_le)).mul (Finset.measurable_fun_prod s fun i hi ↦ ?_)
  exact (f i).continuous.measurable.comp (hX.measurable_le (Finset.le_sup hi))

end Products

/-- Convergence of the integrals of products of continuous functions of the coordinates, by
induction on the number of times. -/
private theorem tendsto_integral_prodTest {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E]
    [BorelSpace E] {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, ℝ≥0 → Ω n → E} {F : ∀ n, Filtration ℝ≥0 (m n)} (hX : ∀ n, Adapted (F n) (X n)) {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : ℝ≥0 → Ω' → E} {G : Filtration ℝ≥0 m'} (hZ : Adapted G Z)
    (h0 : TendstoInDistribution (fun n ↦ X n 0) atTop (Z 0) P P')
    (h : ∀ s t : ℝ≥0, s ≤ t → ∀ g : C(E, ℝ), ∀ ε : ℝ, 0 < ε → ∃ b : C(E, ℝ), (∀ᵐ ω ∂P', |P'[g ∘ Z t | G s] ω - b (Z s ω)| ≤ ε) ∧
      ∀ᶠ n in atTop, ∀ᵐ ω ∂P n, |(P n)[g ∘ X n t | F n s] ω - b (X n s ω)| ≤ ε)
    {k : ℕ} (t : Fin k → ℝ≥0) (N : ℕ) :
    ∀ (s : Finset (Fin k)), s.card = N → ∀ (c : C(E, ℝ)) (f : Fin k → C(E, ℝ)),
      Tendsto (fun n ↦ ∫ ω, prodTest t s c f (fun r ↦ X n r ω) ∂P n) atTop (𝓝 (∫ ω, prodTest t s c f (fun r ↦ Z r ω) ∂P')) := by
  classical
  induction N with
  | zero =>
    intro s hs c f
    obtain rfl := Finset.card_eq_zero.mp hs
    have H := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ h0.forall_aemeasurable h0.aemeasurable_limit).mp h0
      (BoundedContinuousFunction.mkOfCompact c)
    simpa [prodTest] using H
  | succ N ih =>
    intro s hs c f
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j, hj, hmax⟩ := s.exists_max_image t hne
    have hcard : (s.erase j).card = N := by rw [Finset.card_erase_of_mem hj, hs, Nat.add_sub_cancel]
    have hle : (s.erase j).sup t ≤ t j := Finset.sup_le fun i hi ↦ hmax i (Finset.mem_of_mem_erase hi)
    have hsplit (x : ℝ≥0 → E) : prodTest t s c f x = prodTest t (s.erase j) c f x * (f j ∘ x) (t j) := by
      simp only [prodTest, Function.comp_apply]
      rw [← Finset.mul_prod_erase s _ hj]
      ring
    set M : ℝ := ‖c‖ * ∏ i ∈ s.erase j, ‖f i‖ with hMdef
    have hM : 0 ≤ M := by positivity
    simp only [hsplit]
    rw [Metric.tendsto_atTop']
    intro δ hδ
    have hε : 0 < δ / (3 * (M + 1)) := by positivity
    have hMε : M * (δ / (3 * (M + 1))) < δ / 3 := by
      rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    obtain ⟨b, hbZ, hbX⟩ := h _ _ hle (f j) _ hε
    obtain ⟨c', f', hcf⟩ := exists_prodTest_mul t (s.erase j) c f b
    have hlim := ih _ hcard c' f'
    simp only [← hcf] at hlim
    have hev := hbX.and (hlim.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < δ / 3)))
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
    refine ⟨n₀, fun n hn ↦ ?_⟩
    obtain ⟨hbn, hdn⟩ := hn₀ n hn.le
    have e1 := abs_integral_mul_sub_le ((F n).le _) (stronglyMeasurable_prodTest (hX n) t (s.erase j) c f)
      (fun ω ↦ abs_prodTest_le t _ c f _) (integrable_continuous_comp (P n) (f j) (hX n).measurable)
      (integrable_continuous_comp (P n) b (hX n).measurable) hbn
    have e2 := abs_integral_mul_sub_le (G.le _) (stronglyMeasurable_prodTest hZ t (s.erase j) c f)
      (fun ω ↦ abs_prodTest_le t _ c f _) (integrable_continuous_comp P' (f j) hZ.measurable)
      (integrable_continuous_comp P' b hZ.measurable) hbZ
    rw [← hMdef] at e1 e2
    rw [Real.dist_eq] at hdn
    rw [Real.dist_eq]
    simp only [Function.comp_apply]
    rw [abs_lt] at hdn ⊢
    rw [abs_le] at e1 e2
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, hdn.1, hdn.2]

/-- Convergence of the finite-dimensional distributions of adapted processes in a compact metric
space. It is enough that the initial laws converge, and that for all times `s ≤ t` and every
continuous function `g`, the conditional expectations of `g` at time `t` given the past at time `s`
are uniformly close to one continuous function `b` of the value at time `s`, for the limit and for
all late processes of the sequence. The processes may live on different probability spaces, and no
Markov property is assumed. -/
theorem tendstoInFiniteDimDistribution_of_condExp {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, ℝ≥0 → Ω n → E} {F : ∀ n, Filtration ℝ≥0 (m n)} (hX : ∀ n, Adapted (F n) (X n)) {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : ℝ≥0 → Ω' → E} {G : Filtration ℝ≥0 m'} (hZ : Adapted G Z)
    (h0 : TendstoInDistribution (fun n ↦ X n 0) atTop (Z 0) P P')
    (h : ∀ s t : ℝ≥0, s ≤ t → ∀ g : C(E, ℝ), ∀ ε : ℝ, 0 < ε → ∃ b : C(E, ℝ), (∀ᵐ ω ∂P', |P'[g ∘ Z t | G s] ω - b (Z s ω)| ≤ ε) ∧
      ∀ᶠ n in atTop, ∀ᵐ ω ∂P n, |(P n)[g ∘ X n t | F n s] ω - b (X n s ω)| ≤ ε) :
    TendstoInFiniteDimDistribution X atTop Z Set.univ P P' := by
  intro k t _
  have hXm (n : ℕ) : Measurable fun ω j ↦ X n (t j) ω := Measurable.of_eval fun j ↦ (hX n).measurable
  have hZm : Measurable fun ω j ↦ Z (t j) ω := Measurable.of_eval fun j ↦ hZ.measurable
  refine ⟨fun n ↦ (hXm n).aemeasurable, hZm.aemeasurable, ?_⟩
  apply Kallenberg.Internal.LimitTheorems.tendsto_of_tensorTests_compact (S := fun _ : Fin k ↦ E)
  intro f
  have hfm : StronglyMeasurable fun x : Fin k → E ↦ ∏ i, f i (x i) := by fun_prop
  have H := tendsto_integral_prodTest hX hZ h0 h t _ Finset.univ rfl 1 fun i ↦ (f i).toContinuousMap
  simp only [ProbabilityMeasure.coe_mk, integral_map (hXm _).aemeasurable hfm.aestronglyMeasurable,
    integral_map hZm.aemeasurable hfm.aestronglyMeasurable]
  simpa [prodTest] using H

end Kallenberg.Internal.FunctionalConvergence.CompactProducts
