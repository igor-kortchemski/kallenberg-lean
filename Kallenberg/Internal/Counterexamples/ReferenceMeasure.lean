/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Measure.Definitions
public import Kallenberg.Process.LawsAndPaths
public import Kallenberg.LimitTheorems.StrongLaws
public import Kallenberg.Internal.Exchangeability.CountableCocountable

/-! # Proofs of the counterexamples on measures, kernels and limits in probability

The statements are in `Kallenberg.Counterexamples.ReferenceMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open Kallenberg Kallenberg.Internal.Exchangeability.CountableCocountable
open scoped Cardinal ENNReal Pointwise Topology

namespace Kallenberg.Internal.Counterexamples.ReferenceMeasure

/-! ### 4.25 -/

theorem not_exists_tendsto_neg_one_pow_mul_boxIncrement_nonneg {d : ℕ} (hd : Odd d) :
    ¬ ∃ F : (Fin d → ℝ) → ℝ, (∀ x, F x ∈ Icc 0 1) ∧
      (∀ x, ContinuousWithinAt F (Ici x) x) ∧
      (Tendsto F atTop (𝓝 1) ∧ ∀ k, Tendsto F (comap (fun x : Fin d → ℝ ↦ x k) atBot) (𝓝 0)) ∧
      ∀ x y : Fin d → ℝ, (∀ k, x k < y k) → 0 ≤ (-1) ^ d * boxIncrement F x y := by
  rintro ⟨F, -, -, ⟨htop, hbot⟩, hinc⟩
  have key : Tendsto (fun n : ℕ ↦ boxIncrement F (fun _ ↦ -(n : ℝ)) (fun _ ↦ (n : ℝ))) atTop (𝓝 1) := by
    have h1 : (1 : ℝ) = ∑ s : Finset (Fin d), if s = ∅ then (1 : ℝ) else 0 := by simp
    rw [h1]
    unfold boxIncrement
    refine tendsto_finsetSum _ fun s _ ↦ ?_
    by_cases hs : s = ∅
    · subst hs
      simp only [Finset.card_empty, pow_zero, one_mul, Finset.notMem_empty, ite_false, ite_true]
      refine htop.comp (tendsto_atTop.2 fun b ↦ ?_)
      exact eventually_all.2 fun k ↦ tendsto_natCast_atTop_atTop.eventually_ge_atTop (b k)
    · obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.2 hs
      have h0 : Tendsto (fun n : ℕ ↦ F fun j ↦ if j ∈ s then -(n : ℝ) else (n : ℝ)) atTop (𝓝 0) := by
        refine (hbot k).comp (tendsto_comap_iff.2 ?_)
        have : ((fun x : Fin d → ℝ ↦ x k) ∘ fun (n : ℕ) j ↦ if j ∈ s then -(n : ℝ) else (n : ℝ)) = fun n : ℕ ↦ -(n : ℝ) := by
          funext n
          simp [hk]
        rw [this]
        exact tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
      simpa [hs] using h0.const_mul ((-1 : ℝ) ^ s.card)
  have hlim := key.const_mul ((-1 : ℝ) ^ d)
  have hge : (0 : ℝ) ≤ (-1) ^ d * 1 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact hinc _ _ fun _ ↦ by linarith
  rw [hd.neg_one_pow] at hge
  norm_num at hge

/-! ### 5.32 and 5.33 -/

/-- The sections of a measurable set of a product space depend on a sequence of bits only. -/
lemma exists_forall_mem_iff_of_measurableSet {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] {E : Set (S × T)} (hE : MeasurableSet E) :
    ∃ φ : S → ℕ → Bool, ∀ x x', φ x = φ x' → ∀ y, (x, y) ∈ E ↔ (x', y) ∈ E := by
  classical
  refine MeasurableSpace.induction_on_inter
    (C := fun E _ ↦ ∃ φ : S → ℕ → Bool, ∀ x x', φ x = φ x' → ∀ y, (x, y) ∈ E ↔ (x', y) ∈ E)
    generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_ E hE
  · exact ⟨fun _ _ ↦ false, by simp⟩
  · rintro t ⟨A, -, D, -, rfl⟩
    refine ⟨fun x _ ↦ decide (x ∈ A), fun x x' h y ↦ ?_⟩
    have h0 : (x ∈ A) ↔ (x' ∈ A) := by simpa using congrFun h 0
    simp [h0]
  · rintro t - ⟨φ, hφ⟩
    exact ⟨φ, fun x x' h y ↦ not_congr (hφ x x' h y)⟩
  · intro f _ _ h
    choose φ hφ using h
    refine ⟨fun x n ↦ φ n.unpair.1 x n.unpair.2, fun x x' h y ↦ ?_⟩
    simp only [mem_iUnion]
    refine exists_congr fun i ↦ hφ i x x' ?_ y
    funext j
    simpa using congrFun h (Nat.pair i j)

theorem not_measurableSet_diagonal_of_continuum_lt {S : Type*} [MeasurableSpace S] (hS : 𝔠 < #S) : ¬ MeasurableSet (diagonal S) := by
  intro h
  obtain ⟨φ, hφ⟩ := exists_forall_mem_iff_of_measurableSet h
  have hinj : Function.Injective φ := fun x x' hx ↦ ((hφ x x' hx x').2 rfl : (x, x') ∈ diagonal S)
  have hle := Cardinal.mk_le_of_injective (Equiv.ulift.{_, 0}.symm.injective.comp hinj)
  refine absurd hS (not_lt.2 (hle.trans ?_))
  simp

/-- There is a discrete complete metric space with more points than the continuum. -/
lemma exists_discrete_metricSpace_continuum_lt :
    ∃ (S : Type) (_ : MetricSpace S) (_ : MeasurableSpace S),
      BorelSpace S ∧ CompleteSpace S ∧ (∀ x y : S, x ≠ y → dist x y = 1) ∧ 𝔠 < #S := by
  classical
  let M : MetricSpace (Set (ℕ → Bool)) :=
    { dist := fun x y ↦ if x = y then 0 else 1
      dist_self := fun x ↦ by simp
      dist_comm := fun x y ↦ by simp only [eq_comm]
      dist_triangle := fun x y z ↦ by
        by_cases h1 : x = y
        · subst h1; simp
        · by_cases h2 : y = z
          · subst h2; simp
          · simp only [h1, h2, ite_false]
            split_ifs <;> norm_num
      eq_of_dist_eq_zero := fun {x y} h ↦ by
        by_contra hne
        simp [hne] at h }
  have hd : ∀ x y : Set (ℕ → Bool), x ≠ y → dist x y = 1 := fun x y h ↦ ite_eq_right h
  let m : MeasurableSpace (Set (ℕ → Bool)) := borel (Set (ℕ → Bool))
  have hB : BorelSpace (Set (ℕ → Bool)) := ⟨rfl⟩
  refine ⟨Set (ℕ → Bool), M, m, hB, ?_, hd, ?_⟩
  · refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hu 1 one_pos
    refine ⟨u N, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    by_contra hne
    have := hN n hn
    rw [hd _ _ (Ne.symm hne)] at this
    exact lt_irrefl _ this
  · rw [Cardinal.mk_set]
    have : #(ℕ → Bool) = 𝔠 := by simp
    rw [this]
    exact Cardinal.cantor _

/-- Two constants taken alternately converge in probability only if they are equal. -/
lemma exists_tendstoInMeasure_alternating_iff {Ω S : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MetricSpace S]
    [MeasurableSpace S] (x y : S) :
    (∃ η : Ω → S, Measurable η ∧ TendstoInMeasure P (fun (n : ℕ) _ ↦ if Even n then x else y) atTop η) ↔ x = y := by
  constructor
  · rintro ⟨η, -, h⟩
    by_contra hne
    have hpos : 0 < edist x y / 2 := ENNReal.half_pos (edist_pos.2 hne).ne'
    have h0 := h _ hpos
    have hev := h0.comp (tendsto_atTop_mono (fun n : ℕ ↦ (by omega : n ≤ 2 * n)) tendsto_id)
    have hodd := h0.comp (tendsto_atTop_mono (fun n : ℕ ↦ (by omega : n ≤ 2 * n + 1)) tendsto_id)
    have hn1 : ∀ n : ℕ, ¬ Even (2 * n + 1) := fun n ↦ by rw [Nat.even_iff]; omega
    have hsum := hev.add hodd
    have hle : (1 : ℝ≥0∞) ≤ 0 + 0 := by
      refine ge_of_tendsto' hsum fun n ↦ ?_
      simp only [Function.comp_apply, even_two_mul, ite_true, hn1, ite_false]
      rw [← measure_univ (μ := P)]
      refine (measure_mono fun ω _ ↦ ?_).trans (measure_union_le _ _)
      by_contra hω
      simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hω
      have h2 := ENNReal.add_lt_add hω.1 hω.2
      rw [ENNReal.add_halves] at h2
      exact absurd (edist_triangle_right x y (η ω)) (not_le.2 h2)
    simp at hle
  · rintro rfl
    refine ⟨fun _ ↦ x, measurable_const, fun ε hε ↦ ?_⟩
    simp [not_le.2 hε]

universe w

theorem exists_completeSpace_not_representationOfLimits :
    ∃ (S : Type) (_ : MetricSpace S) (_ : MeasurableSpace S) (_ : BorelSpace S) (_ : CompleteSpace S)
      (f : ℕ → (S × S) × ProbabilityMeasure (S × S) → S) (hf : ∀ n, Measurable (f n)),
      (∀ x y : S, x ≠ y → dist x y = 1) ∧ 𝔠 < #S ∧
      (∀ n x y μ, f n ((x, y), μ) = if Even n then x else y) ∧
      ¬ RepresentationOfLimitsForArbitraryTarget.{0, 0, w} f hf := by
  obtain ⟨S, _, _, hB, hC, hd, hS⟩ := exists_discrete_metricSpace_continuum_lt
  refine ⟨S, inferInstance, inferInstance, hB, hC, fun n p ↦ if Even n then p.1.1 else p.1.2, fun n ↦ ?_, hd, hS, fun _ _ _ _ ↦ rfl, ?_⟩
  · by_cases hn : Even n
    · simp only [hn, ite_true]
      fun_prop
    · simp only [hn, ite_false]
      fun_prop
  · rintro ⟨A, hA, g, hg⟩
    refine not_measurableSet_diagonal_of_continuum_lt hS ?_
    have hm : Measurable fun p : S × S ↦ (⟨Measure.dirac p, inferInstance⟩ : ProbabilityMeasure (S × S)) :=
      Measure.measurable_dirac.subtype_mk
    convert hm hA using 1
    ext ⟨x, y⟩
    have h := (hg PUnit.{w + 1} (Measure.dirac PUnit.unit) (fun _ ↦ (x, y)) measurable_const ⟨Measure.dirac (x, y), inferInstance⟩
      (by rw [Measure.map_const]; simp)).1
    exact (exists_tendstoInMeasure_alternating_iff x y).symm.trans h

theorem exists_completeSpace_not_strickerYor {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    ∃ (S : Type) (_ : MetricSpace S) (_ : MeasurableSpace S) (_ : BorelSpace S) (_ : CompleteSpace S)
      (X : ℕ → (S × S) × Ω → S) (hX : ∀ n, Measurable (X n)),
      (∀ x y : S, x ≠ y → dist x y = 1) ∧ 𝔠 < #S ∧
      (∀ n x y ω, X n ((x, y), ω) = if Even n then x else y) ∧
      ¬ StrickerYorForArbitraryTarget (P := P) X hX := by
  obtain ⟨S, _, _, hB, hC, hd, hS⟩ := exists_discrete_metricSpace_continuum_lt
  refine ⟨S, inferInstance, inferInstance, hB, hC, fun n p ↦ if Even n then p.1.1 else p.1.2, fun n ↦ ?_, hd, hS, fun _ _ _ _ ↦ rfl, ?_⟩
  · by_cases hn : Even n
    · simp only [hn, ite_true]
      fun_prop
    · simp only [hn, ite_false]
      fun_prop
  · rintro ⟨A, hA, Y, -, hAY, -⟩
    refine not_measurableSet_diagonal_of_continuum_lt hS ?_
    convert hA using 1
    ext ⟨x, y⟩
    exact (exists_tendstoInMeasure_alternating_iff (P := P) x y).symm.trans (hAY (x, y))

/-! ### 3.2 -/

/-- The translation by `c`. -/
def cocountableAdd (c : ℝ) : Cocountable ℝ → Cocountable ℝ := fun x : ℝ ↦ Cocountable.of ℝ (x + c)

/-- The translations are measurable for the σ-field of the countable sets and their complements. -/
lemma measurable_cocountableAdd (c : ℝ) : Measurable (cocountableAdd c) := by
  have hinj : Function.Injective (cocountableAdd c) := fun s t h ↦ add_right_cancel (G := ℝ) (b := c) h
  intro A hA
  rcases measurableSet_iff.1 hA with h | h
  · exact Or.inl (h.preimage hinj)
  · exact Or.inr (by rw [← preimage_compl]; exact h.preimage hinj)

theorem exists_sum_mutuallySingular_not_isJointlySigmaFinite :
    ∃ κs : ℕ → Kernel (Cocountable ℝ) (Cocountable ℝ),
      (∀ n (x : ℝ), κs n (Cocountable.of ℝ x) = Measure.dirac (Cocountable.of ℝ (x + n))) ∧
      (∀ n, (κs n).IsPointwiseFinite) ∧ (∀ s m n, m ≠ n → κs m s ⟂ₘ κs n s) ∧
      IsSFiniteKernel (Kernel.sum κs) ∧ ¬ (Kernel.sum κs).IsJointlySigmaFinite := by
  let κs : ℕ → Kernel (Cocountable ℝ) (Cocountable ℝ) := fun n ↦ Kernel.deterministic _ (measurable_cocountableAdd n)
  have hκ : ∀ n (x : ℝ), κs n (Cocountable.of ℝ x) = Measure.dirac (Cocountable.of ℝ (x + n)) := fun n x ↦ Kernel.deterministic_apply _ _
  refine ⟨κs, hκ, fun n ↦ Kernel.isPointwiseFinite_of_isFiniteKernel _, fun s m n hmn ↦ ?_, inferInstance, ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ x : ℝ, Cocountable.of ℝ x = s := ⟨s, rfl⟩
    refine ⟨{Cocountable.of ℝ (x + n)}, measurableSet_singleton _, ?_, ?_⟩
    · rw [hκ, Measure.dirac_apply' _ (measurableSet_singleton _), indicator_of_notMem]
      intro h
      have h' : x + m = x + n := h
      exact hmn (by exact_mod_cast add_left_cancel h')
    · rw [hκ, Measure.dirac_apply' _ (measurableSet_singleton _).compl, indicator_of_notMem]
      simp
  · rintro ⟨f, hf, hpos, hfin⟩
    have he : Measurable ENNReal.orderIsoUnitIntervalBirational := ENNReal.orderIsoUnitIntervalBirational.continuous.measurable
    obtain ⟨C, hC, hCeq⟩ := exists_countable_forall_eq (X := ℝ) (B := Cocountable ℝ) (he.comp (hf.comp measurable_swap))
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x ∉ ⋃ n : ℕ, (fun x : ℝ ↦ Cocountable.of ℝ (x + n)) ⁻¹' C := by
      by_contra! h
      refine Cardinal.not_countable_real ((countable_iUnion fun n : ℕ ↦ hC.preimage fun s t h ↦ ?_).mono fun x _ ↦ h x)
      exact add_right_cancel (b := (n : ℝ)) h
    simp only [mem_iUnion, not_exists, mem_preimage] at hx
    have hconst : ∀ n : ℕ, f (Cocountable.of ℝ x, Cocountable.of ℝ (x + n)) = f (Cocountable.of ℝ x, Cocountable.of ℝ (x + (0 : ℕ))) := fun n ↦
      ENNReal.orderIsoUnitIntervalBirational.injective (hCeq _ _ (hx n) (hx 0) (Cocountable.of ℝ x))
    have h := hfin (Cocountable.of ℝ x)
    rw [Kernel.sum_apply, lintegral_sum_measure] at h
    simp_rw [hκ] at h
    have hfx : Measurable fun t ↦ f (Cocountable.of ℝ x, t) := hf.comp measurable_prodMk_left
    simp_rw [lintegral_dirac' _ hfx, hconst] at h
    rw [ENNReal.tsum_const_eq_top_of_ne_zero (hpos _).ne'] at h
    exact lt_irrefl _ h

/-! ### 2.20 -/

/-- The second factorial measure of `2 δ_a + δ_b`. -/
lemma factorialOfAtoms_two {S : Type*} [MeasurableSpace S] (a b : S) :
    Measure.factorialOfAtoms ![a, a, b] 2 =
      (2 : ℝ≥0∞) • Measure.dirac ![a, a] + (2 : ℝ≥0∞) • Measure.dirac ![a, b] + (2 : ℝ≥0∞) • Measure.dirac ![b, a] := by
  classical
  have hσ : ∀ i : Fin 2 → Fin 3, (fun k ↦ (![a, a, b] : Fin 3 → S) (i k)) = ![(![a, a, b] : Fin 3 → S) (i 0), (![a, a, b] : Fin 3 → S) (i 1)] := by
    intro i
    funext k
    fin_cases k <;> rfl
  have hinj : ∀ i : Fin 2 → Fin 3, Function.Injective i ↔ i 0 ≠ i 1 := by decide
  have hsum : ∀ g : Fin 3 → Fin 3 → ℝ≥0∞, ∑' i : {i : Fin 2 → Fin 3 // Function.Injective i}, g (i.1 0) (i.1 1) =
      ∑ j, ∑ k, if j ≠ k then g j k else 0 := by
    intro g
    rw [tsum_fintype, ← Finset.sum_subtype (Finset.univ.filter fun i : Fin 2 → Fin 3 ↦ Function.Injective i) (by simp)
      (fun i ↦ g (i 0) (i 1)), Finset.sum_filter, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (finTwoArrowEquiv (Fin 3)) _ _ fun i ↦ by simp [hinj, finTwoArrowEquiv]
  ext A hA
  rw [Measure.factorialOfAtoms, Measure.sum_apply _ hA]
  simp_rw [hσ]
  rw [hsum fun j k ↦ Measure.dirac ![(![a, a, b] : Fin 3 → S) j, (![a, a, b] : Fin 3 → S) k] A]
  simp [Fin.sum_univ_three]
  ring

theorem exists_generating_identity_not_eq_factorialOfAtoms {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] {a b : S} (hab : a ≠ b) :
    ∃ (σ : Fin 3 → S) (ν : ∀ n : ℕ, Measure (Fin n → S)), σ = ![a, a, b] ∧
      (∀ n, n ≠ 2 → ν n = Measure.factorialOfAtoms σ n) ∧
      ν 2 = (2 : ℝ≥0∞) • Measure.dirac ![a, a] + (4 : ℝ≥0∞) • Measure.dirac ![a, b] ∧
      (∀ f : Measure S → ℝ≥0∞, Measurable f →
        ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ * ∫⁻ x, f (∑ i, Measure.dirac (x i)) ∂(ν n) =
          ∑' J : Finset (Fin 3), f (∑ i ∈ J, Measure.dirac (σ i))) ∧
      ν 2 ≠ Measure.factorialOfAtoms σ 2 := by
  refine ⟨![a, a, b], Function.update (fun n ↦ Measure.factorialOfAtoms ![a, a, b] n) 2
    ((2 : ℝ≥0∞) • Measure.dirac ![a, a] + (4 : ℝ≥0∞) • Measure.dirac ![a, b]), rfl, fun n hn ↦ Function.update_of_ne hn _ _,
    Function.update_self _ _ _, fun f hf ↦ ?_, ?_⟩
  · rw [← Measure.factorialOfAtoms_generating_identity _ f hf]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : n = 2
    · subst hn
      congr 1
      rw [Function.update_self, factorialOfAtoms_two]
      have hba : f (∑ i, Measure.dirac (![b, a] i)) = f (∑ i, Measure.dirac (![a, b] i)) := by
        simp [Fin.sum_univ_two, add_comm]
      simp only [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, hba, smul_eq_mul]
      ring
    · rw [Function.update_of_ne hn]
  · rw [Function.update_self, factorialOfAtoms_two]
    intro h
    have h' := congrArg (fun m : Measure (Fin 2 → S) ↦ m {![b, a]}) h
    have h1 : ![a, a] ≠ ![b, a] := fun h ↦ hab (congrFun h 0)
    have h2 : ![a, b] ≠ ![b, a] := fun h ↦ hab (congrFun h 0)
    simp [h1, h2] at h'

/-! ### 1.30 -/

theorem exists_isAddLeftInvariant_lintegral_sub_mul_ne_lintegral_mul_sub :
    ∃ (C : Set (ℝ × ℝ)) (lam : Measure (ℝ × ℝ)) (f g : ℝ × ℝ → ℝ≥0∞), C = (fun x : ℝ ↦ (x, x ^ 2)) '' Icc 0 1 ∧
      lam = Measure.sum (fun v : ℝ × ℝ ↦ (volume.restrict (Icc (0 : ℝ) 1)).map fun x ↦ v + (x, x ^ 2)) ∧
      f = (-C).indicator 1 ∧ g = C.indicator 1 ∧ lam.IsAddLeftInvariant ∧ Measurable f ∧ Measurable g ∧
      lam.withDensity f = 0 ∧ IsProbabilityMeasure (lam.withDensity g) ∧
      ∫⁻ t, f (0 - t) * g t ∂lam = 1 ∧ ∫⁻ t, f t * g (0 - t) ∂lam = 0 := by
  obtain ⟨C, hC⟩ : ∃ C : Set (ℝ × ℝ), C = (fun x : ℝ ↦ (x, x ^ 2)) '' Icc 0 1 := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : Measure (ℝ × ℝ),
    lam = Measure.sum (fun v : ℝ × ℝ ↦ (volume.restrict (Icc (0 : ℝ) 1)).map fun x ↦ v + (x, x ^ 2)) := ⟨_, rfl⟩
  have hCm : MeasurableSet C := by
    rw [hC]
    exact (isCompact_Icc.image (by fun_prop)).isClosed.measurableSet
  have hmem : ∀ p : ℝ × ℝ, p ∈ C ↔ p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 = p.1 ^ 2 := by
    rintro ⟨p, q⟩
    rw [hC]
    constructor
    · rintro ⟨x, hx, h⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hx, rfl⟩
    · rintro ⟨h1, h2⟩
      exact ⟨p, h1, Prod.ext rfl h2.symm⟩
  have hmeas : ∀ v : ℝ × ℝ, Measurable fun x : ℝ ↦ v + (x, x ^ 2) := fun v ↦ by fun_prop
  have hval : ∀ E, MeasurableSet E → lam E = ∑' v : ℝ × ℝ, volume ((fun x : ℝ ↦ v + (x, x ^ 2)) ⁻¹' E ∩ Icc 0 1) := by
    intro E hE
    rw [hlam, Measure.sum_apply _ hE]
    refine tsum_congr fun v ↦ ?_
    rw [Measure.map_apply (hmeas v) hE, Measure.restrict_apply (hmeas v hE)]
  have hlamC : lam C = 1 := by
    rw [hval C hCm, tsum_eq_single 0]
    · have : (fun x : ℝ ↦ (0 : ℝ × ℝ) + (x, x ^ 2)) ⁻¹' C ∩ Icc 0 1 = Icc 0 1 := by
        refine inter_eq_right.2 fun x hx ↦ ?_
        rw [mem_preimage, zero_add, hmem]
        exact ⟨hx, rfl⟩
      rw [this]
      simp
    · rintro ⟨a, b⟩ hv
      refine Set.Subsingleton.measure_zero ?_ _
      rintro x ⟨hx, -⟩ y ⟨hy, -⟩
      rw [mem_preimage, hmem] at hx hy
      have hx2 : b + x ^ 2 = (a + x) ^ 2 := hx.2
      have hy2 : b + y ^ 2 = (a + y) ^ 2 := hy.2
      have ha : a ≠ 0 := by
        rintro rfl
        refine hv (Prod.ext rfl ?_)
        show b = 0
        linarith [hx2, zero_add x]
      have : a * (x - y) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h ha
      · linarith
  have hlamC' : lam (-C) = 0 := by
    rw [hval _ hCm.neg, ENNReal.tsum_eq_zero]
    rintro ⟨a, b⟩
    refine measure_mono_null (t := {(√(-a ^ 2 - 2 * b) - a) / 2, (-√(-a ^ 2 - 2 * b) - a) / 2}) ?_ (Set.Finite.measure_zero (by simp) _)
    rintro x ⟨hx, -⟩
    rw [mem_preimage, Set.mem_neg, hmem] at hx
    have hx2 : -(b + x ^ 2) = (-(a + x)) ^ 2 := hx.2
    have hsq : (2 * x + a) ^ 2 = -a ^ 2 - 2 * b := by linarith
    have habs : |2 * x + a| = √(-a ^ 2 - 2 * b) := by rw [← hsq, Real.sqrt_sq_eq_abs]
    rcases (abs_eq (Real.sqrt_nonneg _)).1 habs with h | h
    · left; linarith
    · right; rw [mem_singleton_iff]; linarith
  have hinv : lam.IsAddLeftInvariant := by
    refine ⟨fun c ↦ ?_⟩
    rw [hlam, Measure.map_sum (measurable_const_add c).aemeasurable]
    have key : ∀ v : ℝ × ℝ, ((volume.restrict (Icc (0 : ℝ) 1)).map fun x ↦ v + (x, x ^ 2)).map (c + ·) =
        (volume.restrict (Icc (0 : ℝ) 1)).map fun x ↦ (c + v) + (x, x ^ 2) := by
      intro v
      rw [Measure.map_map (measurable_const_add c) (hmeas v)]
      congr 1
      funext x
      simp only [Function.comp_apply, add_assoc]
    simp_rw [key]
    exact Measure.sum_comp_equiv (Equiv.addLeft c) fun v ↦ (volume.restrict (Icc (0 : ℝ) 1)).map fun x ↦ v + (x, x ^ 2)
  refine ⟨C, lam, (-C).indicator 1, C.indicator 1, hC, hlam, rfl, rfl, hinv, measurable_one.indicator hCm.neg, measurable_one.indicator hCm, ?_, ?_, ?_, ?_⟩
  · rw [withDensity_indicator_one hCm.neg, Measure.restrict_eq_zero]
    exact hlamC'
  · rw [withDensity_indicator_one hCm]
    exact ⟨by rw [Measure.restrict_apply_univ, hlamC]⟩
  · rw [← hlamC, ← lintegral_indicator_one hCm]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ C <;> simp [ht]
  · rw [← hlamC', ← lintegral_indicator_one hCm.neg]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : -t ∈ C <;> simp [ht]

end Kallenberg.Internal.Counterexamples.ReferenceMeasure
