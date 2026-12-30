/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Markov.Definitions
public import Kallenberg.Markov.ChainDefinitions
public import Kallenberg.Internal.Markov.MarkovProperty
public import Kallenberg.Internal.Markov.PathKernel
public import Kallenberg.Internal.Markov.PathLaws
public import Kallenberg.Internal.Markov.Period
public import Kallenberg.Internal.Markov.Recurrence

/-! # Auxiliary results ([kallenberg2021], 11.23, 11.24)

Lemmas for the proofs of the statements of `Kallenberg.Markov.Ergodic`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.Conditioning
open scoped ENNReal Topology

namespace Kallenberg.Internal.Markov

/-! ### Products of kernels -/

section Products

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- The powers of a product kernel are the products of the powers. -/
theorem parallelComp_pow (κ : Kernel S S) [IsMarkovKernel κ] (η : Kernel T T) [IsMarkovKernel η]
    (n : ℕ) : (κ ∥ₖ η) ^ n = (κ ^ n) ∥ₖ (η ^ n) := by
  have hκ := (isTransitionSemigroup_pow κ).isMarkovKernel
  have hη := (isTransitionSemigroup_pow η).isMarkovKernel
  induction n with
  | zero =>
    ext p : 1
    rw [Kernel.parallelComp_apply]
    change Kernel.id p = (Kernel.id p.1).prod (Kernel.id p.2)
    rw [Kernel.id_apply, Kernel.id_apply, Kernel.id_apply, Measure.dirac_prod_dirac]
  | succ n ih =>
    have := hκ n
    have := hη n
    rw [Kernel.pow_add, Kernel.pow_add, Kernel.pow_add, pow_one, pow_one, pow_one, ih,
      Kernel.parallelComp_comp_parallelComp]

/-- The transition matrix of a product kernel is `p_{ii'} q_{jj'}`. -/
theorem parallelComp_apply_singleton (κ : Kernel S S) [IsMarkovKernel κ] (η : Kernel T T)
    [IsMarkovKernel η] (i i' : S) (j j' : T) :
    (κ ∥ₖ η) (i, j) {(i', j')} = κ i {i'} * η j {j'} := by
  rw [← Set.singleton_prod_singleton, Kernel.parallelComp_apply, Measure.prod_prod]

/-- The image of a product measure by a product kernel is the product of the images. -/
theorem prod_bind_parallelComp (κ : Kernel S S) [IsMarkovKernel κ] (η : Kernel T T)
    [IsMarkovKernel η] (μ : Measure S) [IsProbabilityMeasure μ] (ν : Measure T)
    [IsProbabilityMeasure ν] :
    (μ.prod ν).bind (κ ∥ₖ η) = (μ.bind κ).prod (ν.bind η) := by
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.bind_apply (hs.prod ht) (Kernel.aemeasurable _),
    Measure.bind_apply hs κ.aemeasurable, Measure.bind_apply ht η.aemeasurable,
    ← lintegral_prod_mul (κ.measurable_coe hs).aemeasurable (η.measurable_coe ht).aemeasurable]
  simp only [Kernel.parallelComp_apply, Measure.prod_prod]

/-- The product of two joint laws `μ ⊗ κ` and `ν ⊗ η` is, up to the order of the coordinates, the
joint law of `μ × ν` and the product kernel. -/
private theorem map_compProd_parallelComp {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) [IsProbabilityMeasure μ] (ν : Measure V) [IsProbabilityMeasure ν]
    (κ : Kernel U S) [IsMarkovKernel κ] (η : Kernel V T) [IsMarkovKernel η] :
    ((μ ⊗ₘ κ).prod (ν ⊗ₘ η)).map (fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))) =
      μ.prod ν ⊗ₘ (κ ∥ₖ η) := by
  have he : Measurable fun q : (U × V) × (S × T) ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2)) := by fun_prop
  have he' : Measurable fun q : (U × S) × (V × T) ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2)) := by fun_prop
  have h : (μ ⊗ₘ κ).prod (ν ⊗ₘ η) =
      (μ.prod ν ⊗ₘ (κ ∥ₖ η)).map (fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))) := by
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [Measure.map_apply he (hs.prod ht), Measure.compProd_apply (he (hs.prod ht)),
      Measure.compProd_apply hs, Measure.compProd_apply ht,
      ← lintegral_prod_mul (Kernel.measurable_kernel_prodMk_left hs).aemeasurable
        (Kernel.measurable_kernel_prodMk_left ht).aemeasurable]
    refine lintegral_congr fun p ↦ ?_
    rw [Kernel.parallelComp_apply, ← Measure.prod_prod]
    rfl
  rw [h, Measure.map_map he' he]
  exact Measure.map_id

end Products

/-! ### 11.23 -/

section Coupling

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] {κ : Kernel S S} [IsMarkovKernel κ]
  {η : Kernel T T} [IsMarkovKernel η]

/-- The path up to time `n` and the state at time `n + 1` depend measurably on the path. -/
private theorem measurable_historyNext (n : ℕ) :
    Measurable fun w : ℕ → S ↦ ((fun i : Finset.Iic n ↦ w i), w (n + 1)) :=
  (Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk (measurable_pi_apply _)

/-- For a chain, the joint law of the path up to time `n` and of the state at time `n + 1`. -/
private theorem map_history_next {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → S} (hX : ∀ n, Measurable (X n))
    (hXκ : HasTransitionKernels X (Filtration.induced X hX) (fun s t ↦ κ ^ (t - s)) P) (n : ℕ) :
    P.map (fun ω ↦ ((fun i : Finset.Iic n ↦ X i ω), X (n + 1) ω)) =
      P.map (fun ω (i : Finset.Iic n) ↦ X i ω) ⊗ₘ κ.comap
        (fun x : Finset.Iic n → S ↦ x ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _) := by
  obtain ⟨hadapted, hstep⟩ := (hasTransitionKernels_pow_iff κ).1 hXκ
  have hξ : Measurable[Filtration.induced X hX n] fun ω (i : Finset.Iic n) ↦ X i ω :=
    @Measurable.of_eval _ _ _ (_) _ _ fun i ↦
      (hadapted i).mono ((Filtration.induced X hX).mono (Finset.mem_Iic.1 i.2)) le_rfl
  have h := map_prodMk_restrict_eq_compProd (P := P) ((Filtration.induced X hX).le n) hξ (hX (n + 1))
    (κ.comap (fun x : Finset.Iic n → S ↦ x ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _))
    ((condProb_ae_eq_iff_map_restrict ((Filtration.induced X hX).le n) hξ (hX (n + 1)) _).1
      fun B hB ↦ hstep n B hB) MeasurableSet.univ
  simpa only [Measure.restrict_univ] using h

/-- [kallenberg2021], Lemma 11.23 (i), on arbitrary measurable spaces: if `X` and `Y` are
independent time-homogeneous Markov processes on `ℕ` with one-step kernels `κ` and `η`, then
`(X, Y)` is one with one-step kernel `κ ∥ₖ η`, for its induced filtration. -/
theorem hasTransitionKernels_prodMk_parallelComp {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → S} {Y : ℕ → Ω → T} (hX : ∀ n, Measurable (X n))
    (hY : ∀ n, Measurable (Y n))
    (hXκ : HasTransitionKernels X (Filtration.induced X hX) (fun s t ↦ κ ^ (t - s)) P)
    (hYη : HasTransitionKernels Y (Filtration.induced Y hY) (fun s t ↦ η ^ (t - s)) P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P) :
    HasTransitionKernels (fun n ω ↦ (X n ω, Y n ω))
        (Filtration.induced (fun n ω ↦ (X n ω, Y n ω)) fun n ↦ (hX n).prodMk (hY n))
        (fun s t ↦ (κ ∥ₖ η) ^ (t - s)) P := by
  have hZ (n : ℕ) : Measurable fun ω ↦ (X n ω, Y n ω) := (hX n).prodMk (hY n)
  have hadapted := (Filtration_induced_le_iff hZ).1 le_rfl
  refine (hasTransitionKernels_pow_iff (κ ∥ₖ η)).2 ⟨hadapted, fun n B hB ↦ ?_⟩
  have hn : n ∈ Finset.Iic n := Finset.mem_Iic.2 le_rfl
  -- the pair of the two histories up to time `n`
  let x : Ω → Finset.Iic n → S := fun ω i ↦ X i ω
  let y : Ω → Finset.Iic n → T := fun ω i ↦ Y i ω
  have hx : Measurable x := Measurable.of_eval fun i ↦ hX i
  have hy : Measurable y := Measurable.of_eval fun i ↦ hY i
  have hx' : Measurable fun ω ↦ (x ω, X (n + 1) ω) := hx.prodMk (hX (n + 1))
  have hy' : Measurable fun ω ↦ (y ω, Y (n + 1) ω) := hy.prodMk (hY (n + 1))
  let κ' := κ.comap (fun x : Finset.Iic n → S ↦ x ⟨n, hn⟩) (measurable_pi_apply _)
  let η' := η.comap (fun y : Finset.Iic n → T ↦ y ⟨n, hn⟩) (measurable_pi_apply _)
  have hind : P.map (fun ω ↦ ((x ω, X (n + 1) ω), (y ω, Y (n + 1) ω))) =
      (P.map x ⊗ₘ κ').prod (P.map y ⊗ₘ η') := by
    have h1 : IndepFun (fun ω ↦ (x ω, X (n + 1) ω)) (fun ω ↦ (y ω, Y (n + 1) ω)) P :=
      hXY.comp (measurable_historyNext n) (measurable_historyNext n)
    rw [h1.map_prod_eq_prod_map_map hx'.aemeasurable hy'.aemeasurable]
    exact congrArg₂ Measure.prod (map_history_next hX hXκ n) (map_history_next hY hYη n)
  have hind0 : P.map (fun ω ↦ (x ω, y ω)) = (P.map x).prod (P.map y) := by
    have h1 : IndepFun x y P := hXY.comp (measurable_fst.comp (measurable_historyNext n))
      (measurable_fst.comp (measurable_historyNext n))
    exact h1.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable
  have hdis : P.map (fun ω ↦ ((x ω, y ω), (X (n + 1) ω, Y (n + 1) ω))) =
      P.map (fun ω ↦ (x ω, y ω)) ⊗ₘ (κ' ∥ₖ η') := by
    rw [hind0, ← map_compProd_parallelComp, ← hind, Measure.map_map (by fun_prop) (hx'.prodMk hy')]
    rfl
  have h := condExp_indicator_ae_eq_of_disintegration (hx.prodMk hy) (hZ (n + 1)) hdis hB
  have hker (ω : Ω) : (κ' ∥ₖ η') (x ω, y ω) = (κ ∥ₖ η) (X n ω, Y n ω) := by
    rw [Kernel.parallelComp_apply, Kernel.parallelComp_apply]
    rfl
  simp only [hker] at h
  refine condExp_ae_eq_of_le ?_ (hx.prodMk hy).comap_le ?_ h
  · refine iSup₂_le fun s hs ↦ Measurable.comap_le ?_
    have hs' : s ∈ Finset.Iic n := Finset.mem_Iic.2 hs
    have hg : Measurable fun p : (Finset.Iic n → S) × (Finset.Iic n → T) ↦
        (p.1 ⟨s, hs'⟩, p.2 ⟨s, hs'⟩) := by fun_prop
    exact hg.comp (comap_measurable fun ω ↦ (x ω, y ω))
  · exact (((κ ∥ₖ η).measurable_coe hB).ennreal_toReal.comp (hadapted n)).stronglyMeasurable

/-- For an irreducible and aperiodic chain, `p^n_{ij} > 0` for all large `n`. -/
theorem eventually_pow_pos [MeasurableSingletonClass S] (hκ : κ.IsIrreducibleChain)
    (hκa : ∀ i, κ.IsAperiodicState i) (i j : S) : ∀ᶠ n in atTop, 0 < (κ ^ n) i {j} := by
  obtain ⟨a, -, ha⟩ := (hitProb_pos_iff κ i (measurableSet_singleton j)).1 (hκ i j)
  have h1 : κ.period i = (1 : ℕ) := (hκa i).trans Nat.cast_one.symm
  have h := eventually_pow_mul_period_pos (measurableSet_singleton i) h1
  simp only [mul_one] at h
  filter_upwards [(tendsto_sub_atTop_nat a).eventually h, eventually_ge_atTop a] with n hn han
  have := pow_add_pos (measurableSet_singleton j) hn ha
  rwa [Nat.sub_add_cancel han] at this

omit [IsMarkovKernel κ] in
/-- If `p^n_{ii} > 0` for all large `n`, then the state `i` is aperiodic. -/
theorem isAperiodicState_of_eventually {i : S} (h : ∀ᶠ n in atTop, 0 < (κ ^ n) i {i}) :
    κ.IsAperiodicState i := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine (((period_eq_iff κ i).1 1).2 ⟨⟨N + 1, by omega, hN _ (by omega)⟩, fun m ↦
    ⟨fun hm n _ _ ↦ hm.trans (one_dvd n), fun hm ↦ ?_⟩⟩).trans Nat.cast_one
  exact (Nat.dvd_add_right (hm (N + 1) (by omega) (hN _ (by omega)))).1
    (hm (N + 1 + 1) (by omega) (hN _ (by omega)))

end Coupling

section CouplingCountable

variable {S T : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  [MeasurableSpace T] [Countable T] [MeasurableSingletonClass T] {κ : Kernel S S} [IsMarkovKernel κ]
  {η : Kernel T T} [IsMarkovKernel η]

set_option linter.unusedSectionVars false in -- the main statement assumes countable discrete spaces
/-- [kallenberg2021], Lemma 11.23 (i): let `X` and `Y` be independent chains in `S` and `T`, with
transition matrices `p` and `q`. Then `(X, Y)` is a chain in `S × T`, for its induced filtration,
with the transition matrix `p_{ii'} q_{jj'}`. The initial distributions are arbitrary. -/
theorem hasTransitionKernels_prodMk {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → S} {Y : ℕ → Ω → T} (hX : ∀ n, Measurable (X n))
    (hY : ∀ n, Measurable (Y n))
    (hXκ : HasTransitionKernels X (Filtration.induced X hX) (fun s t ↦ κ ^ (t - s)) P)
    (hYη : HasTransitionKernels Y (Filtration.induced Y hY) (fun s t ↦ η ^ (t - s)) P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P) :
    HasTransitionKernels (fun n ω ↦ (X n ω, Y n ω))
        (Filtration.induced (fun n ω ↦ (X n ω, Y n ω)) fun n ↦ (hX n).prodMk (hY n))
        (fun s t ↦ (κ ∥ₖ η) ^ (t - s)) P ∧
      ∀ i j i' j', (κ ∥ₖ η) (i, j) {(i', j')} = κ i {i'} * η j {j'} :=
  ⟨hasTransitionKernels_prodMk_parallelComp hX hY hXκ hYη hXY,
    fun i j i' j' ↦ parallelComp_apply_singleton κ η i i' j j'⟩

set_option linter.unusedSectionVars false in -- the main statement assumes `[Countable S] [Countable T]`
/-- [kallenberg2021], Lemma 11.23 (ii): if the chains with transition matrices `p` and `q` are
irreducible and aperiodic, then so is the chain in `S × T` with transition matrix `p_{ii'} q_{jj'}`.
-/
theorem isIrreducibleChain_parallelComp (hκ : κ.IsIrreducibleChain)
    (hκa : ∀ i, κ.IsAperiodicState i) (hη : η.IsIrreducibleChain) (hηa : ∀ j, η.IsAperiodicState j) :
    (κ ∥ₖ η).IsIrreducibleChain ∧ ∀ p, (κ ∥ₖ η).IsAperiodicState p := by
  have h (p q : S × T) : ∀ᶠ n in atTop, 0 < ((κ ∥ₖ η) ^ n) p {q} := by
    filter_upwards [eventually_pow_pos hκ hκa p.1 q.1, eventually_pow_pos hη hηa p.2 q.2] with n h1 h2
    have := (isTransitionSemigroup_pow κ).isMarkovKernel n
    have := (isTransitionSemigroup_pow η).isMarkovKernel n
    rw [parallelComp_pow]
    exact (ENNReal.mul_pos h1.ne' h2.ne').trans_eq
      (parallelComp_apply_singleton (κ ^ n) (η ^ n) p.1 q.1 p.2 q.2).symm
  refine ⟨fun p q ↦ ?_, fun p ↦ isAperiodicState_of_eventually (h p p)⟩
  obtain ⟨n, hn, h1⟩ := ((h p q).and (eventually_ge_atTop 1)).exists
  exact (hitProb_pos_iff _ p (measurableSet_singleton q)).2 ⟨n, h1, hn⟩

/-- [kallenberg2021], Lemma 11.23 (iii): if moreover the two chains have invariant distributions `μ`
and `ν`, then all states of the chain in `S × T` are recurrent. -/
theorem isRecurrentState_parallelComp (hκ : κ.IsIrreducibleChain)
    (hκa : ∀ i, κ.IsAperiodicState i) (hη : η.IsIrreducibleChain) (hηa : ∀ j, η.IsAperiodicState j)
    {μ : Measure S} {ν : Measure T} (hμ : κ.IsInvariantDistribution μ)
    (hν : η.IsInvariantDistribution ν) (p : S × T) : (κ ∥ₖ η).IsRecurrentState p := by
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  have hinv : (κ ∥ₖ η).Invariant (μ.prod ν) := by
    rw [Kernel.Invariant, prod_bind_parallelComp, hμ.invariant, hν.invariant]
  exact isRecurrentState_of_invariant ⟨inferInstance, hinv⟩ (measurableSet_singleton p)
    (invariant_singleton_pos (isIrreducibleChain_parallelComp hκ hκa hη hηa).1 hinv p)

end CouplingCountable

/-! ### 11.24 -/

section TotalVariation

/-- If `P A ≤ Q A + δ` for every event `A`, then the total variation distance is at most `2 δ`. -/
theorem etvDist_le_two_mul {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {δ : ℝ≥0∞}
    (h : ∀ A, MeasurableSet A → P A ≤ Q A + δ) : etvDist P Q ≤ 2 * δ := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition P Q
  have h1 : Q s ≤ P s + δ := by
    refine (ENNReal.add_le_add_iff_right (measure_ne_top Q sᶜ)).1 ?_
    calc Q s + Q sᶜ = P s + P sᶜ := by
          rw [prob_add_prob_compl hs.measurableSet, prob_add_prob_compl hs.measurableSet]
      _ ≤ P s + (Q sᶜ + δ) := by gcongr; exact h _ hs.measurableSet.compl
      _ = P s + δ + Q sᶜ := by rw [add_comm (Q sᶜ), add_assoc]
  rw [hs.etvDist_eq, two_mul]
  exact add_le_add (tsub_le_iff_left.2 h1) (tsub_le_iff_left.2 (h _ hs.measurableSet.compl))

end TotalVariation

section Doeblin

variable {S : Type*} [MeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ]

/-- Under `P_x` the path starts from `x`. -/
theorem ae_pathKernel_zero {x : S} (hx : MeasurableSet {x}) : ∀ᵐ w ∂κ.pathKernel x, w 0 = x := by
  have h := map_eval_pathKernel κ 0 x
  have h0 : (κ ^ 0) x = Measure.dirac x := Kernel.id_apply x
  have h1 : κ.pathKernel x ((fun w ↦ w 0) ⁻¹' {x}ᶜ) = 0 := by
    rw [← Measure.map_apply (measurable_pi_apply 0) hx.compl, h, h0, Measure.dirac_apply' _ hx.compl]
    simp
  exact h1

/-- A bound between the values at two points, integrated for a product measure. -/
private theorem lintegral_le_add_lintegral_prod (μ ν : Measure S) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a : S → ℝ≥0∞} {u : S × S → ℝ≥0∞} (ha : Measurable a)
    (h : ∀ x y, a x ≤ a y + u (x, y)) :
    ∫⁻ x, a x ∂μ ≤ ∫⁻ y, a y ∂ν + ∫⁻ p, u p ∂μ.prod ν := by
  calc ∫⁻ x, a x ∂μ = ∫⁻ p, a p.1 ∂μ.prod ν := (measurePreserving_fst.lintegral_comp ha).symm
    _ ≤ ∫⁻ p, a p.2 + u p ∂μ.prod ν := lintegral_mono fun p ↦ h p.1 p.2
    _ = ∫⁻ y, a y ∂ν + ∫⁻ p, u p ∂μ.prod ν := by
      have ha2 : Measurable fun p : S × S ↦ a p.2 := ha.comp measurable_snd
      rw [lintegral_add_left ha2, measurePreserving_snd.lintegral_comp ha]

/-- The event that a path in `S × S` stays off the diagonal up to time `n`: the two components have
not met. -/
private def notMet (n : ℕ) : Set (ℕ → S × S) := {w | ∀ k ≤ n, (w k).1 ≠ (w k).2}

end Doeblin

section DoeblinCountable

variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ]

/-- The event of no meeting up to time `n` is measurable. -/
private theorem measurableSet_notMet (n : ℕ) : MeasurableSet (notMet n : Set (ℕ → S × S)) := by
  have h : (notMet n : Set (ℕ → S × S)) = ⋂ k ∈ {k | k ≤ n}, (fun w ↦ w k) ⁻¹' {p | p.1 ≠ p.2} := by
    ext w
    simp [notMet]
  rw [h]
  exact MeasurableSet.biInter (Set.to_countable _) fun k _ ↦
    measurable_pi_apply k (Set.to_countable _).measurableSet

/-- [kallenberg2021], in the proof of Lemma 11.24, Doeblin's coupling: the laws of the shifted path
`θ_n X` under `P_x` and `P_y` differ on every event by at most the probability that the two
components of the product chain, started from `(x, y)`, have not met up to time `n`. The proof is by
induction on `n`, with the Markov property at time `1`. -/
private theorem pathKernel_shiftPath_le (n : ℕ) {A : Set (ℕ → S)} (hA : MeasurableSet A) (x y : S) :
    κ.pathKernel x (shiftPath n ⁻¹' A) ≤
      κ.pathKernel y (shiftPath n ⁻¹' A) + (κ ∥ₖ κ).pathKernel (x, y) (notMet n) := by
  have hs (n : ℕ) : Measurable (shiftPath n : (ℕ → S) → ℕ → S) :=
    Measurable.of_eval fun s ↦ measurable_pi_apply (s + n)
  induction n generalizing x y with
  | zero =>
    by_cases hxy : x = y
    · subst hxy
      exact le_self_add
    have h1 : (κ ∥ₖ κ).pathKernel (x, y) (notMet 0) = 1 := by
      refine (measure_congr ?_).trans measure_univ
      filter_upwards [ae_pathKernel_zero (κ := κ ∥ₖ κ) (measurableSet_singleton (x, y))] with w hw
      refine propext (iff_of_true (fun k hk ↦ ?_) trivial)
      rw [Nat.le_zero.1 hk, hw]
      exact hxy
    rw [h1]
    exact prob_le_one.trans le_add_self
  | succ n ih =>
    by_cases hxy : x = y
    · subst hxy
      exact le_self_add
    have hstep (z : S) : κ.pathKernel z (shiftPath (n + 1) ⁻¹' A) =
        ∫⁻ z', κ.pathKernel z' (shiftPath n ⁻¹' A) ∂κ z := by
      have h := pathKernel_shiftPath_preimage (κ := κ) z 1 (hs n hA)
      rw [pow_one] at h
      exact h
    have hu : ∫⁻ p, (κ ∥ₖ κ).pathKernel p (notMet n) ∂(κ x).prod (κ y) ≤
        (κ ∥ₖ κ).pathKernel (x, y) (notMet (n + 1)) := by
      have h := pathKernel_shiftPath_preimage (κ := κ ∥ₖ κ) (x, y) 1 (measurableSet_notMet (S := S) n)
      rw [pow_one, Kernel.parallelComp_apply] at h
      rw [← h]
      refine measure_mono_ae ?_
      filter_upwards [ae_pathKernel_zero (κ := κ ∥ₖ κ) (measurableSet_singleton (x, y))] with w hw hwn
      intro k hk
      cases k with
      | zero =>
        rw [hw]
        exact hxy
      | succ k => exact hwn k (by omega)
    rw [hstep, hstep]
    exact (lintegral_le_add_lintegral_prod (κ x) (κ y) (κ.pathKernel.measurable_coe (hs n hA)) ih).trans
      (by gcongr)

/-- If the product chain is irreducible and recurrent, its components meet almost surely. -/
private theorem pathKernel_iInter_notMet (hκ : (κ ∥ₖ κ).IsIrreducibleChain)
    (hrec : ∀ p, (κ ∥ₖ κ).IsRecurrentState p) (p : S × S) :
    (κ ∥ₖ κ).pathKernel p (⋂ n, notMet n) = 0 := by
  have hm : MeasurableSet (⋂ n, notMet n : Set (ℕ → S × S)) :=
    MeasurableSet.iInter measurableSet_notMet
  have h1 : (κ ∥ₖ κ).hitProb p (p.1, p.1) = 1 :=
    hitProb_eq_one_of_isRecurrentState (hrec p) (hκ p p) (hκ p (p.1, p.1))
  refine (prob_compl_eq_one_iff hm).1 (le_antisymm prob_le_one ?_)
  rw [← h1]
  refine measure_mono fun w hw hnot ↦ ?_
  obtain ⟨n, -, hn⟩ := (hitTime_lt_top_iff _ w).1 hw
  refine Set.mem_iInter.1 hnot n n le_rfl ?_
  rw [hn]

/-- [kallenberg2021], Lemma 11.24: let `κ` have transition matrix `p_{ii'}`, and suppose that the
chain in `S × S` with transition matrix `p_{ii'} p_{jj'}` is irreducible and recurrent. Then the
laws of the shifted paths of the chain in `S`, for any two initial distributions `μ` and `ν`, become
close in total variation on the path space: `‖P_μ ∘ θ_n⁻¹ - P_ν ∘ θ_n⁻¹‖ → 0`. -/
theorem tendsto_etvDist_shift_of_recurrent_prod (hκ : (κ ∥ₖ κ).IsIrreducibleChain)
    (hrec : ∀ p, (κ ∥ₖ κ).IsRecurrentState p) (μ ν : Measure S) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    Tendsto (fun n ↦ etvDist ((μ.bind κ.pathKernel).map (shiftPath n))
      ((ν.bind κ.pathKernel).map (shiftPath n))) atTop (𝓝 0) := by
  have hs (n : ℕ) : Measurable (shiftPath n : (ℕ → S) → ℕ → S) :=
    Measurable.of_eval fun s ↦ measurable_pi_apply (s + n)
  -- the law of the product chain with independent initial states
  let Q : Measure (ℕ → S × S) := (μ.prod ν).bind (κ ∥ₖ κ).pathKernel
  have hQ : Tendsto (fun n ↦ Q (notMet n)) atTop (𝓝 0) := by
    have h0 : Q (⋂ n, notMet n) = 0 := by
      rw [Measure.bind_apply (MeasurableSet.iInter measurableSet_notMet) (Kernel.aemeasurable _)]
      simp only [pathKernel_iInter_notMet hκ hrec, lintegral_zero]
    rw [← h0]
    exact tendsto_measure_iInter_atTop (fun n ↦ (measurableSet_notMet n).nullMeasurableSet)
      (fun m n hmn w hw k hk ↦ hw k (hk.trans hmn)) ⟨0, measure_ne_top _ _⟩
  have hbound (n : ℕ) : etvDist ((μ.bind κ.pathKernel).map (shiftPath n))
      ((ν.bind κ.pathKernel).map (shiftPath n)) ≤ 2 * Q (notMet n) := by
    refine etvDist_le_two_mul fun A hA ↦ ?_
    rw [Measure.map_apply (hs n) hA, Measure.map_apply (hs n) hA,
      Measure.bind_apply (hs n hA) (Kernel.aemeasurable _),
      Measure.bind_apply (hs n hA) (Kernel.aemeasurable _),
      Measure.bind_apply (measurableSet_notMet n) (Kernel.aemeasurable _)]
    exact lintegral_le_add_lintegral_prod μ ν (κ.pathKernel.measurable_coe (hs n hA))
      (pathKernel_shiftPath_le n hA)
  have hlim : Tendsto (fun n ↦ 2 * Q (notMet n)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := 2) hQ (.inr ENNReal.ofNat_ne_top)
    rwa [mul_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) hbound

end DoeblinCountable

end Kallenberg.Internal.Markov
