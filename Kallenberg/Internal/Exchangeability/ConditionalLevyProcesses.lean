/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Internal.Exchangeability.MixedLevyChecks
public import Kallenberg.LevyProcesses.LevyItoRepresentation
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Kernel.CondDistrib

/-! # Conditionally Lévy processes and their increments

A process in `ℝᵈ` that is continuous in probability and starts at `0` is conditionally a Lévy
process iff its increments are conditionally stationary and independent. The conditional law is
first built at the rational times, and then extended to all times. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Exchangeability

/-! ### Laws on rational paths, seen on the grids of mesh `1 / N` -/

section Grid

variable {d : ℕ}

/-- The increments of a rational path over the first `n` intervals of the grid of mesh `1 / N`. -/
private def gridIncr (d N n : ℕ) (x : ℚ≥0 → EuclideanSpace ℝ (Fin d)) (k : Fin n) : EuclideanSpace ℝ (Fin d) :=
  x (((k : ℕ) + 1 : ℕ) / N) - x ((k : ℕ) / N)

/-- The first increment of a rational path on the grid of mesh `1 / N`. -/
private def firstIncr (d N : ℕ) (x : ℚ≥0 → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := x (1 / N) - x 0

private lemma measurable_gridIncr (N n : ℕ) : Measurable (gridIncr d N n) :=
  measurable_pi_iff.2 fun _ ↦ (measurable_pi_apply _).sub (measurable_pi_apply _)

private lemma measurable_firstIncr (N : ℕ) : Measurable (firstIncr d N) :=
  (measurable_pi_apply _).sub (measurable_pi_apply _)

/-- A law on rational paths which start at `0` and have i.i.d. increments on every grid of mesh
`1 / N`. -/
private def IsGridIID (K : Measure (ℚ≥0 → EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ᵐ x ∂K, x 0 = 0) ∧ ∀ N n : ℕ, N ≠ 0 → K.map (gridIncr d N n) = Measure.pi fun _ : Fin n ↦ K.map (firstIncr d N)

private lemma sum_fin_ite_sub (n k : ℕ) (hk : k ≤ n) (a : ℕ → EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin n, (if (j : ℕ) < k then a (j + 1) - a j else 0) = a k - a 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j < k then a (j + 1) - a j else 0) n, ← Finset.sum_filter]
  have h : (Finset.range n).filter (fun j ↦ j < k) = Finset.range k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h, Finset.sum_range_sub]

private lemma exists_grid (I : Finset ℚ≥0) : ∃ (N : ℕ) (k : ℚ≥0 → ℕ), N ≠ 0 ∧ ∀ q ∈ I, q = (k q : ℚ≥0) / N := by
  refine ⟨∏ q ∈ I, q.den, fun q ↦ q.num * ((∏ q ∈ I, q.den) / q.den), ?_, fun q hq ↦ ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun q _ ↦ q.den_ne_zero
  · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun q : ℚ≥0 ↦ q.den) hq
    have hne : (∏ q ∈ I, q.den) ≠ 0 := Finset.prod_ne_zero_iff.2 fun q _ ↦ q.den_ne_zero
    have hd : q.den ≠ 0 := q.den_ne_zero
    beta_reduce
    rw [hc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)]
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hc)
    have hd' : (q.den : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.2 hd
    have hc' : (c : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.2 hc0
    push_cast
    rw [mul_div_mul_right _ _ hc']
    exact (NNRat.num_div_den q).symm

/-- A law on rational paths with i.i.d. increments on the grids is determined by the laws of the
first increments. -/
private theorem IsGridIID.ext {K L : Measure (ℚ≥0 → EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure K]
    [IsProbabilityMeasure L] (hK : IsGridIID K) (hL : IsGridIID L)
    (h : ∀ N : ℕ, N ≠ 0 → K.map (firstIncr d N) = L.map (firstIncr d N)) : K = L := by
  have hproj : ∀ I : Finset ℚ≥0, K.map I.restrict = L.map I.restrict := by
    intro I
    obtain ⟨N, k, hN, hk⟩ := exists_grid I
    let n := I.sup k
    let S : (Fin n → EuclideanSpace ℝ (Fin d)) → (I → EuclideanSpace ℝ (Fin d)) :=
      fun z i ↦ ∑ j : Fin n, if (j : ℕ) < k i then z j else 0
    have hS : Measurable S := by
      refine measurable_pi_iff.2 fun i ↦ Finset.measurable_sum _ fun j _ ↦ ?_
      split_ifs
      · exact measurable_pi_apply j
      · exact measurable_const
    have key (M : Measure (ℚ≥0 → EuclideanSpace ℝ (Fin d))) (h0 : ∀ᵐ x ∂M, x 0 = 0) :
        M.map I.restrict = (M.map (gridIncr d N n)).map S := by
      rw [Measure.map_map hS (measurable_gridIncr N n)]
      refine Measure.map_congr ?_
      filter_upwards [h0] with x hx
      funext i
      have h1 := sum_fin_ite_sub n (k i) (Finset.le_sup (f := k) i.2) fun j ↦ x ((j : ℚ≥0) / N)
      change x i = ∑ j : Fin n, if (j : ℕ) < k i then gridIncr d N n x j else 0
      simp only [gridIncr]
      rw [h1, ← hk i i.2]
      simp [hx]
    rw [key K hK.1, key L hL.1, hK.2 N n hN, hL.2 N n hN, h N hN]
  have : ∀ I : Finset ℚ≥0, IsFiniteMeasure (L.map I.restrict) := fun _ ↦ inferInstance
  exact IsProjectiveLimit.unique (P := fun I : Finset ℚ≥0 ↦ L.map I.restrict) hproj fun _ ↦ rfl

/-- Two laws with the same convolution power are equal, if the characteristic function of one of
them has no zeros. -/
private theorem eq_of_charFun_pow_eq {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {N : ℕ} (hN : N ≠ 0) (hν : ∀ u, charFun ν u ≠ 0)
    (h : ∀ u, charFun μ u ^ N = charFun ν u ^ N) : μ = ν := by
  have hc : Continuous fun u ↦ charFun μ u / charFun ν u := continuous_charFun.div continuous_charFun hν
  have hfin : {z : ℂ | z ^ N = 1}.Finite := by
    refine (Polynomial.nthRootsFinset N (1 : ℂ)).finite_toSet.subset fun z hz ↦ ?_
    exact (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hN) 1).2 hz
  have hmaps : Set.MapsTo (fun u ↦ charFun μ u / charFun ν u) Set.univ {z : ℂ | z ^ N = 1} := by
    intro u _
    change (charFun μ u / charFun ν u) ^ N = 1
    rw [div_pow, h u, div_self (pow_ne_zero _ (hν u))]
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  have h1 := isPreconnected_univ.constant_of_mapsTo hfin.isDiscrete hc.continuousOn hmaps (Set.mem_univ u)
    (Set.mem_univ 0)
  simp only [charFun_zero, probReal_univ, Complex.ofReal_one, div_one] at h1
  exact (div_eq_one_iff_eq (hν u)).1 h1

/-- For a law with i.i.d. increments on the grids, the law at time `1` is a convolution power of the
law at time `1 / N`. -/
private lemma IsGridIID.convPower_eq {K : Measure (ℚ≥0 → EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure K]
    (hK : IsGridIID K) {N : ℕ} (hN : N ≠ 0) :
    (K.map (firstIncr d N)).convPower N = K.map fun x ↦ x 1 := by
  have hfin := Kallenberg.Internal.InfinitelyDivisible.isFiniteMeasure_convPower (K.map (firstIncr d N)) N
  have h1 : K.map (fun x ↦ x 1) =
      (Measure.pi fun _ : Fin N ↦ K.map (firstIncr d N)).map fun z ↦ ∑ j, z j := by
    rw [← hK.2 N N hN, Measure.map_map (by fun_prop) (measurable_gridIncr N N)]
    refine Measure.map_congr ?_
    filter_upwards [hK.1] with x hx
    have h1 := sum_fin_ite_sub N N le_rfl fun j ↦ x ((j : ℚ≥0) / N)
    have hN' : (N : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.2 hN
    simp only [Fin.is_lt, ite_true, div_self hN', Nat.cast_zero, zero_div, hx, sub_zero] at h1
    exact h1.symm
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [Kallenberg.Internal.InfinitelyDivisible.charFun_convPower, h1, charFun_map_sum_pi_eq_prod]
  simp

/-- The rational restriction of a Lévy process has i.i.d. increments on the grids. -/
private theorem isGridIID_of_isLevyProcess {ν : Measure (ℝ≥0 → EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hν : IsLevyProcess (fun (t : ℝ≥0) (y : ℝ≥0 → EuclideanSpace ℝ (Fin d)) ↦ y t) ν) :
    IsGridIID (ν.map fun y (q : ℚ≥0) ↦ y (q : ℝ≥0)) := by
  have hr : Measurable fun (y : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (q : ℚ≥0) ↦ y (q : ℝ≥0) :=
    measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  refine ⟨?_, fun N n hN ↦ ?_⟩
  · rw [ae_map_iff hr.aemeasurable (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)]
    simpa using hν.zero
  · rw [Measure.map_map (measurable_gridIncr N n) hr, Measure.map_map (measurable_firstIncr N) hr]
    let t : Fin (n + 1) → ℝ≥0 := fun k ↦ ((k : ℕ) : ℝ≥0) / N
    have ht : Monotone t := fun i j hij ↦ by
      have : ((i : ℕ) : ℝ≥0) ≤ ((j : ℕ) : ℝ≥0) := Nat.cast_le.2 hij
      exact div_le_div_of_nonneg_right this zero_le
    have hind := hν.hasIndepIncrements n t ht
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun i : Fin n ↦
      ((measurable_pi_apply (t i.succ)).sub (measurable_pi_apply (t i.castSucc))).aemeasurable).1 hind
    have h2 : gridIncr d N n ∘ (fun (y : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (q : ℚ≥0) ↦ y (q : ℝ≥0)) =
        fun y i ↦ y (t i.succ) - y (t i.castSucc) := by
      funext y i
      simp [gridIncr, t]
    rw [h2]
    refine h1.trans ?_
    congr 1
    funext i
    have h3 := (hν.hasStationaryIncrements ((i : ℕ) / N) 0 (1 / N)).map_eq
    have h4 : firstIncr d N ∘ (fun (y : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (q : ℚ≥0) ↦ y (q : ℝ≥0)) =
        fun y ↦ y (0 + 1 / N) - y 0 := by
      funext y
      simp [firstIncr]
    rw [h4, ← h3]
    congr 1
    funext y
    simp [t, add_div]

/-- A law on rational paths which start at `0` and have i.i.d. increments on every grid is the
restriction of the law of a Lévy process. -/
private theorem IsGridIID.exists_isLevyProcess {K : Measure (ℚ≥0 → EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure K]
    (hK : IsGridIID K) :
    ∃ ν : Measure (ℝ≥0 → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure ν ∧
      IsLevyProcess (fun (t : ℝ≥0) (y : ℝ≥0 → EuclideanSpace ℝ (Fin d)) ↦ y t) ν ∧
        (ν.map fun y (q : ℚ≥0) ↦ y (q : ℝ≥0)) = K := by
  have hdiv : (K.map fun x ↦ x 1).IsInfinitelyDivisible := fun N hN ↦ ⟨_, inferInstance, hK.convPower_eq hN⟩
  obtain ⟨Ω', m', P', Y, hP', hYm, hY, hid⟩ := ((Kallenberg.isInfinitelyDivisible_tfae
    (P := K) (ξ := fun x ↦ x 1) (measurable_pi_apply _).aemeasurable).out 1 3).1 hdiv
  have hp : Measurable fun ω t ↦ Y t ω := measurable_pi_iff.2 hYm
  have hr : Measurable fun (y : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (q : ℚ≥0) ↦ y (q : ℝ≥0) :=
    measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  have hν := (isLevyProcess_coordinate_iff hYm).1 hY
  refine ⟨P'.map fun ω t ↦ Y t ω, inferInstance, hν, ?_⟩
  have hL := isGridIID_of_isLevyProcess hν
  refine hL.ext hK fun N hN ↦ (eq_of_charFun_pow_eq hN ?_ ?_).symm
  all_goals
    have h1 : ((P'.map fun ω t ↦ Y t ω).map fun y (q : ℚ≥0) ↦ y (q : ℝ≥0)).map (fun x ↦ x 1) = P'.map (Y 1) := by
      rw [Measure.map_map (measurable_pi_apply _) hr, Measure.map_map ((measurable_pi_apply _).comp hr) hp]
      congr 1
      funext ω
      simp
    have h2 := (hL.convPower_eq hN).trans h1
    intro u
  · obtain ⟨T, hT, -⟩ := Kallenberg.Internal.Feller.IsLevyProcess_existsUnique_hasCharacteristics hY
    intro h0
    have h3 := Kallenberg.Internal.InfinitelyDivisible.charFun_convPower
      (((P'.map fun ω t ↦ Y t ω).map fun y (q : ℚ≥0) ↦ y (q : ℝ≥0)).map (firstIncr d N)) N u
    rw [h2, h0, zero_pow hN, Kallenberg.Internal.Feller.IsLevyProcess.charFun_eq hY hT 1 u] at h3
    exact Complex.exp_ne_zero _ h3
  · rw [← Kallenberg.Internal.InfinitelyDivisible.charFun_convPower, ← Kallenberg.Internal.InfinitelyDivisible.charFun_convPower, h2,
      hK.convPower_eq hN, hid.map_eq]

end Grid

/-! ### Passing from rational to real times -/

section Limit

variable {d : ℕ}

/-- Every time is the limit of a sequence of rational times. -/
private lemma exists_nnrat_seq_tendsto (t : ℝ≥0) :
    ∃ r : ℕ → ℚ≥0, Tendsto (fun k ↦ (r k : ℝ≥0)) atTop (𝓝 t) := by
  obtain ⟨x, hx, hxt⟩ := mem_closure_iff_seq_limit.1 (Kallenberg.Internal.LevyProcesses.denseRange_nnratCast t)
  choose r hr using hx
  exact ⟨r, by simpa only [hr] using hxt⟩

/-- For a process that is continuous in probability, the integrals of a bounded continuous function
of the values at finitely many times are continuous in the times. -/
private theorem tendsto_integral_eval {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hYm : ∀ t, Measurable (Y t))
    (hY : ∀ t, TendstoInMeasure μ Y (𝓝 t) (Y t)) (I : Finset ℝ≥0) {r : ℕ → I → ℝ≥0}
    (hr : ∀ i, Tendsto (fun k ↦ r k i) atTop (𝓝 (i : ℝ≥0)))
    (f : BoundedContinuousFunction (I → EuclideanSpace ℝ (Fin d)) ℝ) :
    Tendsto (fun k ↦ ∫ ω, f (fun i ↦ Y (r k i) ω) ∂μ) atTop (𝓝 (∫ ω, f (fun i : I ↦ Y i ω) ∂μ)) := by
  have hv : TendstoInMeasure μ (fun k ω (i : I) ↦ Y (r k i) ω) atTop fun ω i ↦ Y i ω := by
    intro ε hε
    have h0 : Tendsto (fun k ↦ ∑ i : I, μ {ω | ε ≤ edist (Y (r k i) ω) (Y i ω)}) atTop (𝓝 0) := by
      have h := tendsto_finsetSum (Finset.univ : Finset I) fun i _ ↦ (hY i ε hε).comp (hr i)
      simpa [Function.comp_def] using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le) fun k ↦ ?_
    refine (measure_mono fun ω hω ↦ ?_).trans (measure_iUnion_fintype_le μ _)
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hcon
    have hω' : ε ≤ edist (fun i : I ↦ Y (r k i) ω) fun i ↦ Y i ω := hω
    rw [edist_pi_def] at hω'
    exact absurd hω' (not_le.2 ((Finset.sup_lt_iff hε).2 fun i _ ↦ hcon i))
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, -, hms⟩ := TendstoInMeasure.exists_seq_tendsto_ae (hv.comp hns)
  refine ⟨ms, tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖) (fun k ↦ ?_) (integrable_const _)
    (fun k ↦ ae_of_all _ fun ω ↦ f.norm_coe_le_norm _) ?_⟩
  · exact (f.continuous.measurable.comp (measurable_pi_iff.2 fun i ↦ hYm _)).aestronglyMeasurable
  · filter_upwards [hms] with ω hω
    exact (f.continuous.tendsto _).comp hω

/-- A family of probability measures is measurable if the integrals of the bounded continuous
functions are. -/
private theorem measurable_of_forall_integral {S F : Type*} [MeasurableSpace S] [PseudoEMetricSpace F] [MeasurableSpace F]
    [BorelSpace F] {μ : S → Measure F} [∀ s, IsProbabilityMeasure (μ s)]
    (h : ∀ f : BoundedContinuousFunction F ℝ, Measurable fun s ↦ ∫ x, f x ∂μ s) : Measurable μ := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    ((BorelSpace.measurable_eq (α := F)).trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed fun A hA ↦ ?_
  have hreal : Measurable fun s ↦ (μ s).real A := by
    refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) s ↦
      ∫ x, (thickenedIndicator (δ := 1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat A x : ℝ) ∂μ s) (fun n ↦ ?_)
      (tendsto_pi_nhds.2 fun s ↦ tendsto_integral_thickenedIndicator_of_isClosed (μ s) hA
        (fun _ ↦ Nat.one_div_pos_of_nat) tendsto_one_div_add_atTop_nhds_zero_nat)
    let g := thickenedIndicator (δ := 1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat A
    exact h ⟨⟨fun x ↦ (g x : ℝ), NNReal.continuous_coe.comp g.continuous⟩, g.map_bounded'⟩
  have h2 : (fun s ↦ μ s A) = fun s ↦ ENNReal.ofReal ((μ s).real A) := by
    funext s
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [h2]
  exact hreal.ennreal_ofReal

/-- Laws of Lévy processes that depend measurably on a parameter at the rational times depend
measurably on it. -/
private theorem measurable_of_isLevyProcess {S : Type*} [MeasurableSpace S]
    (K : Kernel S (ℚ≥0 → EuclideanSpace ℝ (Fin d))) [IsMarkovKernel K]
    {κ : S → Measure (ℝ≥0 → EuclideanSpace ℝ (Fin d))} (hp : ∀ s, IsProbabilityMeasure (κ s))
    (hL : ∀ s, IsLevyProcess (fun (t : ℝ≥0) (y : ℝ≥0 → EuclideanSpace ℝ (Fin d)) ↦ y t) (κ s))
    (hκ : ∀ s, ((κ s).map fun y (q : ℚ≥0) ↦ y (q : ℝ≥0)) = K s) : Measurable κ := by
  have hr : Measurable fun (y : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (q : ℚ≥0) ↦ y (q : ℝ≥0) :=
    measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  choose r hrt using exists_nnrat_seq_tendsto
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders fun A hA ↦ ?_
  obtain ⟨I, B, hB, rfl⟩ := (mem_measurableCylinders _).1 hA
  have hI : Measurable fun s ↦ (κ s).map I.restrict := by
    refine measurable_of_forall_integral fun f ↦ ?_
    refine measurable_of_tendsto_metrizable
      (f := fun (k : ℕ) s ↦ ∫ x, f (fun i : I ↦ x (r i k)) ∂K s) (fun k ↦ ?_) (tendsto_pi_nhds.2 fun s ↦ ?_)
    · have hm : Measurable fun x : ℚ≥0 → EuclideanSpace ℝ (Fin d) ↦ f fun i : I ↦ x (r i k) :=
        f.continuous.measurable.comp (measurable_pi_iff.2 fun i ↦ measurable_pi_apply _)
      exact (StronglyMeasurable.integral_kernel hm.stronglyMeasurable).measurable
    · have h1 := tendsto_integral_eval (μ := κ s) (fun t ↦ measurable_pi_apply t) (hL s).tendstoInMeasure I
        (r := fun k i ↦ (r i k : ℝ≥0)) (fun i ↦ hrt i) f
      rw [integral_map (Finset.measurable_restrict I).aemeasurable f.continuous.measurable.aestronglyMeasurable]
      refine h1.congr fun k ↦ ?_
      have hm : Measurable fun x : ℚ≥0 → EuclideanSpace ℝ (Fin d) ↦ f fun i : I ↦ x (r i k) :=
        f.continuous.measurable.comp (measurable_pi_iff.2 fun i ↦ measurable_pi_apply _)
      rw [← hκ s, integral_map hr.aemeasurable hm.aestronglyMeasurable]
  have h2 : (fun s ↦ κ s (cylinder I B)) = fun s ↦ (κ s).map I.restrict B := by
    funext s
    rw [Measure.map_apply (Finset.measurable_restrict I) hB]
    rfl
  rw [h2]
  exact (Measure.measurable_coe hB).comp hI

end Limit

/-! ### The conditional law at the rational times -/

section Conditional

variable {d : ℕ}

/-- The finite intersections of the sets of a countable generating sequence. -/
private def interGen (E : Type*) [MeasurableSpace E] [MeasurableSpace.CountablyGenerated E] (F : Finset ℕ) : Set E :=
  ⋂ i ∈ F, MeasurableSpace.natGeneratingSequence E i

private lemma measurableSet_interGen {E : Type*} [MeasurableSpace E] [MeasurableSpace.CountablyGenerated E]
    (F : Finset ℕ) : MeasurableSet (interGen E F) :=
  Finset.measurableSet_biInter F fun i _ ↦ MeasurableSpace.measurableSet_natGeneratingSequence i

private lemma isPiSystem_range_interGen {E : Type*} [MeasurableSpace E] [MeasurableSpace.CountablyGenerated E] :
    IsPiSystem (Set.range (interGen E)) := by
  rintro _ ⟨F, rfl⟩ _ ⟨G, rfl⟩ -
  refine ⟨F ∪ G, ?_⟩
  ext x
  simp only [interGen, Set.mem_iInter, Finset.mem_union, Set.mem_inter_iff, or_imp, forall_and]

private lemma generateFrom_range_interGen {E : Type*} [mE : MeasurableSpace E] [MeasurableSpace.CountablyGenerated E] :
    MeasurableSpace.generateFrom (Set.range (interGen E)) = mE := by
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
  · rintro _ ⟨F, rfl⟩
    exact measurableSet_interGen F
  · conv_lhs => rw [← MeasurableSpace.generateFrom_natGeneratingSequence E]
    refine MeasurableSpace.generateFrom_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨{i}, by simp [interGen]⟩

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [mS : MeasurableSpace S]
  {T : Ω → S} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- The values of a process at the rational times. -/
private def ratPath (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) (q : ℚ≥0) : EuclideanSpace ℝ (Fin d) := X q ω

omit [IsProbabilityMeasure P] in
private lemma measurable_ratPath (hX : ∀ t, Measurable (X t)) : Measurable (ratPath X) :=
  measurable_pi_iff.2 fun q ↦ hX q

/-- One product formula for the increments on a grid under the conditional law at the rational
times. -/
private lemma ae_real_gridIncr_eq (hT : Measurable T) (hX : ∀ t, Measurable (X t))
    (h : HasCondStationaryIndepIncrements (mS.comap T) X P) (N n : ℕ)
    {B : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hB : ∀ k, MeasurableSet (B k)) :
    ∀ᵐ s ∂P.map T, (condDistrib (ratPath X) T P s).real (gridIncr d N n ⁻¹' Set.univ.pi B) =
      ∏ k, (condDistrib (ratPath X) T P s).real (firstIncr d N ⁻¹' B k) := by
  have hR := measurable_ratPath hX
  have hg : MeasurableSet (gridIncr d N n ⁻¹' Set.univ.pi B) :=
    measurable_gridIncr N n (MeasurableSet.univ_pi hB)
  have hf (k : Fin n) : MeasurableSet (firstIncr d N ⁻¹' B k) := measurable_firstIncr N (hB k)
  have hset : MeasurableSet {s | (condDistrib (ratPath X) T P s).real (gridIncr d N n ⁻¹' Set.univ.pi B) =
      ∏ k, (condDistrib (ratPath X) T P s).real (firstIncr d N ⁻¹' B k)} :=
    measurableSet_eq_fun ((Kernel.measurable_coe _ hg).ennreal_toReal)
      (Finset.measurable_prod _ fun k _ ↦ (Kernel.measurable_coe _ (hf k)).ennreal_toReal)
  refine (ae_map_iff hT.aemeasurable hset).2 ?_
  let t : Fin (n + 1) → ℝ≥0 := fun k ↦ ((k : ℕ) : ℝ≥0) / N
  have ht : Monotone t := fun i j hij ↦ by
    have : ((i : ℕ) : ℝ≥0) ≤ ((j : ℕ) : ℝ≥0) := Nat.cast_le.2 hij
    exact div_le_div_of_nonneg_right this zero_le
  have hts (k : Fin n) : t k.succ = t k.castSucc + 1 / N := by simp [t, add_div]
  have hind := h.iCondIndepField n t ht Finset.univ
    (fun k ↦ (fun ω ↦ X (t k.succ) ω - X (t k.castSucc) ω) ⁻¹' B k) fun k _ ↦ ⟨B k, hB k, rfl⟩
  have hstat : ∀ᵐ ω ∂P, ∀ k : Fin n, (P⟦(fun ω ↦ X (t k.succ) ω - X (t k.castSucc) ω) ⁻¹' B k | mS.comap T⟧) ω =
      (P⟦(fun ω ↦ X (1 / N) ω - X 0 ω) ⁻¹' B k | mS.comap T⟧) ω := by
    refine ae_all_iff.2 fun k ↦ ?_
    rw [hts k]
    exact h.stationary (t k.castSucc) (1 / N) (B k) (hB k)
  have h1 := condDistrib_ae_eq_condExp (μ := P) hT hR hg
  have h2 : ∀ᵐ ω ∂P, ∀ k, (condDistrib (ratPath X) T P (T ω)).real (firstIncr d N ⁻¹' B k) =
      (P⟦ratPath X ⁻¹' (firstIncr d N ⁻¹' B k) | mS.comap T⟧) ω :=
    ae_all_iff.2 fun k ↦ condDistrib_ae_eq_condExp (μ := P) hT hR (hf k)
  have e1 : ratPath X ⁻¹' (gridIncr d N n ⁻¹' Set.univ.pi B) =
      ⋂ k ∈ Finset.univ, (fun ω ↦ X (t k.succ) ω - X (t k.castSucc) ω) ⁻¹' B k := by
    ext ω
    simp [gridIncr, ratPath, t]
  have e2 (k : Fin n) : ratPath X ⁻¹' (firstIncr d N ⁻¹' B k) = (fun ω ↦ X (1 / N) ω - X 0 ω) ⁻¹' B k := by
    ext ω
    simp [firstIncr, ratPath]
  rw [e1] at h1
  filter_upwards [h1, h2, hind, hstat] with ω w1 w2 w3 w4
  rw [w1, w3, Finset.prod_apply]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [w4 k, w2 k, e2 k]

/-- Almost every conditional law at the rational times starts at `0` and has i.i.d. increments on
all the grids. -/
private theorem ae_isGridIID (hT : Measurable T) (hX : ∀ t, Measurable (X t)) (h0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (h : HasCondStationaryIndepIncrements (mS.comap T) X P) :
    ∀ᵐ s ∂P.map T, IsGridIID (condDistrib (ratPath X) T P s) := by
  have hR := measurable_ratPath hX
  refine Filter.Eventually.and ?_ ?_
  · have h1 : ∀ᵐ p ∂(P.map T ⊗ₘ condDistrib (ratPath X) T P), p.2 0 = 0 := by
      have hset : MeasurableSet {p : S × (ℚ≥0 → EuclideanSpace ℝ (Fin d)) | p.2 0 = 0} :=
        measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_snd) measurable_const
      rw [compProd_map_condDistrib hT.aemeasurable hR.aemeasurable]
      refine (ae_map_iff (hT.prodMk hR).aemeasurable hset).2 ?_
      simpa [ratPath] using h0
    exact Measure.ae_ae_of_ae_compProd h1
  · refine ae_all_iff.2 fun N ↦ ae_all_iff.2 fun n ↦ ?_
    have h1 : ∀ᵐ s ∂P.map T, ∀ F : Fin n → Finset ℕ,
        (condDistrib (ratPath X) T P s).real (gridIncr d N n ⁻¹' Set.univ.pi fun k ↦ interGen _ (F k)) =
          ∏ k, (condDistrib (ratPath X) T P s).real (firstIncr d N ⁻¹' interGen _ (F k)) :=
      ae_all_iff.2 fun F ↦ ae_real_gridIncr_eq hT hX h N n fun k ↦ measurableSet_interGen (F k)
    filter_upwards [h1] with s hs _
    let K := condDistrib (ratPath X) T P s
    refine (Measure.pi_eq_generateFrom (C := fun _ ↦ Set.range (interGen (EuclideanSpace ℝ (Fin d))))
      (fun _ ↦ generateFrom_range_interGen) (fun _ ↦ isPiSystem_range_interGen)
      (fun _ ↦ ⟨fun _ ↦ Set.univ, fun _ ↦ ⟨∅, by simp [interGen]⟩, fun _ ↦ measure_lt_top _ _,
        Set.iUnion_const _⟩) fun B hB ↦ ?_).symm
    choose F hF using hB
    obtain rfl : (fun k ↦ interGen _ (F k)) = B := funext hF
    rw [Measure.map_apply (measurable_gridIncr N n) (MeasurableSet.univ_pi fun k ↦ measurableSet_interGen (F k))]
    have h2 (k : Fin n) : (condDistrib (ratPath X) T P s).map (firstIncr d N) (interGen _ (F k)) =
        condDistrib (ratPath X) T P s (firstIncr d N ⁻¹' interGen _ (F k)) :=
      Measure.map_apply (measurable_firstIncr N) (measurableSet_interGen (F k))
    simp only [h2]
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.prod_ne_top fun k _ ↦ measure_ne_top _ _)).1 ?_
    rw [ENNReal.toReal_prod]
    exact hs F

/-- A version of the conditional law at the rational times which always starts at `0` and has i.i.d.
increments on all the grids. -/
private theorem exists_kernel_isGridIID (hT : Measurable T) (hX : ∀ t, Measurable (X t)) (h0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (h : HasCondStationaryIndepIncrements (mS.comap T) X P) :
    ∃ K : Kernel S (ℚ≥0 → EuclideanSpace ℝ (Fin d)), IsMarkovKernel K ∧ (∀ s, IsGridIID (K s)) ∧
      P.map T ⊗ₘ K = P.map fun ω ↦ (T ω, ratPath X ω) := by
  classical
  have hae := ae_isGridIID hT hX h0 h
  obtain ⟨G, hG, hGm, hGp⟩ := hae.exists_measurable_mem
  obtain ⟨s₀, hs₀⟩ := hae.exists
  refine ⟨Kernel.piecewise hGm (condDistrib (ratPath X) T P) (Kernel.const S (condDistrib (ratPath X) T P s₀)),
    inferInstance, fun s ↦ ?_, ?_⟩
  · rw [Kernel.piecewise_apply]
    split_ifs with hs
    · exact hGp s hs
    · rw [Kernel.const_apply]
      exact hs₀
  · rw [← compProd_map_condDistrib hT.aemeasurable (measurable_ratPath hX).aemeasurable]
    refine Measure.compProd_congr ?_
    filter_upwards [hG] with s hs
    rw [Kernel.piecewise_apply, ite_eq_left hs]

/-- The integral of a bounded function for the second marginal of `μ ⊗ₘ K`. -/
theorem integral_snd_compProd {F : Type*} [MeasurableSpace F] {μ : Measure S} [IsFiniteMeasure μ] (K : Kernel S F)
    [IsMarkovKernel K] {g : F → ℝ} (hg : Measurable g) {c : ℝ} (hc : ∀ y, ‖g y‖ ≤ c) :
    ∫ y, g y ∂(μ ⊗ₘ K).snd = ∫ s, ∫ y, g y ∂K s ∂μ := by
  rw [Measure.snd, integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable]
  exact Measure.integral_compProd
    (.of_bound (hg.comp measurable_snd).aestronglyMeasurable c (ae_of_all _ fun p ↦ hc p.2))

private lemma snd_restrict_compProd_apply {F : Type*} [MeasurableSpace F] {μ : Measure S} [IsFiniteMeasure μ]
    (K : Kernel S F) [IsMarkovKernel K] (C : Set S) {B : Set F} (hB : MeasurableSet B) :
    (μ.restrict C ⊗ₘ K).snd B = ∫⁻ s in C, K s B ∂μ := by
  rw [Measure.snd_apply hB, ← Set.univ_prod, Measure.compProd_apply_prod .univ hB, Measure.restrict_univ]

/-- A process that is continuous in probability, starts at `0` and has conditionally stationary and
independent increments, has a conditional law which is always the law of a Lévy process. Here the
σ-field is generated by a map `T`. -/
private theorem exists_levy_law (hT : Measurable T) (hX : ∀ t, Measurable (X t)) (h0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hc : IsContinuousInProbability X P) (h : HasCondStationaryIndepIncrements (mS.comap T) X P) :
    ∃ κ : S → Measure (ℝ≥0 → EuclideanSpace ℝ (Fin d)), Measurable κ ∧
      (∀ s, IsLevyProcess (fun (t : ℝ≥0) (y : ℝ≥0 → EuclideanSpace ℝ (Fin d)) ↦ y t) (κ s)) ∧
        ∀ C B, MeasurableSet C → MeasurableSet B →
          ∫⁻ ω in T ⁻¹' C, κ (T ω) B ∂P = P ((fun ω t ↦ X t ω) ⁻¹' B ∩ T ⁻¹' C) := by
  obtain ⟨K, hKm, hK, hKeq⟩ := exists_kernel_isGridIID hT hX h0 h
  have hR := measurable_ratPath hX
  have hXp : Measurable fun ω t ↦ X t ω := measurable_pi_iff.2 hX
  choose κ hp hL hκ using fun s ↦ (hK s).exists_isLevyProcess
  have hκm : Measurable κ := measurable_of_isLevyProcess K hp hL hκ
  refine ⟨κ, hκm, hL, fun C B hC hB ↦ ?_⟩
  let k : Kernel S (ℝ≥0 → EuclideanSpace ℝ (Fin d)) := ⟨κ, hκm⟩
  have hkM : IsMarkovKernel k := ⟨hp⟩
  have hr : Measurable fun (y : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (q : ℚ≥0) ↦ y (q : ℝ≥0) :=
    measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  choose r hrt using exists_nnrat_seq_tendsto
  have hrat : ((P.map T).restrict C ⊗ₘ K).snd = (P.restrict (T ⁻¹' C)).map (ratPath X) := by
    ext A hA
    rw [snd_restrict_compProd_apply K C hA, ← Measure.compProd_apply_prod hC hA, hKeq,
      Measure.map_apply (hT.prodMk hR) (hC.prod hA), Measure.map_apply hR hA, Measure.restrict_apply (hR hA),
      Set.inter_comm]
    rfl
  have hmain : ((P.map T).restrict C ⊗ₘ k).snd = (P.restrict (T ⁻¹' C)).map fun ω t ↦ X t ω := by
    refine IsProjectiveLimit.unique
      (P := fun I : Finset ℝ≥0 ↦ ((P.restrict (T ⁻¹' C)).map fun ω t ↦ X t ω).map I.restrict) (fun I ↦ ?_) fun _ ↦ rfl
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    have hfI : Measurable fun y : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ f (I.restrict y) :=
      f.continuous.measurable.comp (Finset.measurable_restrict I)
    have hfq (n : ℕ) : Measurable fun x : ℚ≥0 → EuclideanSpace ℝ (Fin d) ↦ f fun i : I ↦ x (r i n) :=
      f.continuous.measurable.comp (measurable_pi_iff.2 fun i ↦ measurable_pi_apply _)
    rw [integral_map (Finset.measurable_restrict I).aemeasurable f.continuous.measurable.aestronglyMeasurable,
      integral_map (Finset.measurable_restrict I).aemeasurable f.continuous.measurable.aestronglyMeasurable,
      integral_map hXp.aemeasurable hfI.aestronglyMeasurable,
      integral_snd_compProd k hfI fun y ↦ f.norm_coe_le_norm _]
    have hc' (t : ℝ≥0) : TendstoInMeasure (P.restrict (T ⁻¹' C)) X (𝓝 t) (X t) := fun ε hε ↦
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc t ε hε) (fun _ ↦ zero_le) fun _ ↦
        Measure.restrict_apply_le _ _
    have h1 := tendsto_integral_eval hX hc' I (r := fun n i ↦ (r i n : ℝ≥0)) (fun i ↦ hrt i) f
    have h2 : Tendsto (fun n ↦ ∫ s in C, ∫ x, f (fun i : I ↦ x (r i n)) ∂K s ∂P.map T) atTop
        (𝓝 (∫ s in C, ∫ y, f (I.restrict y) ∂k s ∂P.map T)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖) (fun n ↦ ?_) (integrable_const _) (fun n ↦ ?_) ?_
      · exact (StronglyMeasurable.integral_kernel (hfq n).stronglyMeasurable).aestronglyMeasurable
      · refine ae_of_all _ fun s ↦ ?_
        have h3 := norm_integral_le_of_norm_le_const (μ := K s) (f := fun x ↦ f fun i : I ↦ x (r i n))
          (ae_of_all _ fun x ↦ f.norm_coe_le_norm _)
        simpa using h3
      · refine ae_of_all _ fun s ↦ ?_
        have h3 := tendsto_integral_eval (μ := κ s) (fun t ↦ measurable_pi_apply t) (hL s).tendstoInMeasure I
          (r := fun n i ↦ (r i n : ℝ≥0)) (fun i ↦ hrt i) f
        refine h3.congr fun n ↦ ?_
        rw [← hκ s, integral_map hr.aemeasurable (hfq n).aestronglyMeasurable]
    refine tendsto_nhds_unique h2 (h1.congr fun n ↦ ?_)
    rw [← integral_snd_compProd K (hfq n) fun x ↦ f.norm_coe_le_norm _, hrat,
      integral_map hR.aemeasurable (hfq n).aestronglyMeasurable]
    rfl
  have h4 := congrArg (fun μ : Measure (ℝ≥0 → EuclideanSpace ℝ (Fin d)) ↦ μ B) hmain
  rw [snd_restrict_compProd_apply k C hB, Measure.map_apply hXp hB, Measure.restrict_apply (hXp hB),
    setLIntegral_map hC (Kernel.measurable_coe k hB) hT] at h4
  exact h4

end Conditional

/-! ### The two directions -/

section Equivalence

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

/-- The path of a measurable process is measurable. Stated apart, for use where a second σ-field on
`Ω` is in the context. -/
private lemma measurable_path {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ t, Measurable (X t)) :
    Measurable fun ω t ↦ X t ω := measurable_pi_iff.2 hX

/-- Step for `isConditionallyLevyProcess_iff_hasCondStationaryIndepIncrements`: a process in `ℝᵈ`
that is continuous in probability, starts at `0` and has conditionally stationary and independent
increments is conditionally a Lévy process. -/
theorem isConditionallyLevyProcess_of_hasCondStationaryIndepIncrements [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ t, Measurable[m] (X t)) {𝓘 : MeasurableSpace Ω} (hle : 𝓘 ≤ m)
    (h0 : ∀ᵐ ω ∂P, X 0 ω = 0) (hc : IsContinuousInProbability X P) (h : HasCondStationaryIndepIncrements 𝓘 X P) :
    IsConditionallyLevyProcess 𝓘 X P := by
  have hXp : Measurable[m] fun ω t ↦ X t ω := measurable_path hX
  obtain ⟨κ, hκm, hL, hκ⟩ := exists_levy_law (mS := 𝓘) (T := id) (measurable_id'' hle) hX h0 hc
    (by rwa [MeasurableSpace.comap_id])
  refine ⟨hle, κ, hκm, hL, hXp.aemeasurable, fun B hB ↦ ?_⟩
  have hp (ω : Ω) : IsProbabilityMeasure (κ ω) :=
    (Kallenberg.Internal.Feller.IsLevyProcess_isProbabilityMeasure_and_aemeasurable (hL ω)).1
  have hBm : Measurable[𝓘] fun ω ↦ κ ω B := (Measure.measurable_coe hB).comp hκm
  have hBr : Measurable[𝓘] fun ω ↦ (κ ω).real B := hBm.ennreal_toReal
  have hint : Integrable (fun ω ↦ (κ ω).real B) P :=
    .of_bound (hBr.mono hle le_rfl).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle ((integrable_const _).indicator (hXp hB))
    (fun s _ _ ↦ hint.integrableOn) (fun C hC _ ↦ ?_) hBr.stronglyMeasurable.aestronglyMeasurable).symm
  have h1 := hκ C B hC hB
  simp only [id_eq, Set.preimage_id] at h1
  simp_rw [measureReal_def]
  rw [integral_toReal (hBm.mono hle le_rfl).aemeasurable (ae_of_all _ fun ω ↦ measure_lt_top _ _), h1,
    integral_indicator_const _ (hXp hB), measureReal_restrict_apply (hXp hB), smul_eq_mul, mul_one, measureReal_def]

/-- Step for `isConditionallyLevyProcess_iff_hasCondStationaryIndepIncrements`: a conditionally Lévy
process starts at `0`, is continuous in probability, and has conditionally stationary and
independent increments. -/
theorem hasCondStationaryIndepIncrements_of_isConditionallyLevyProcess [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ t, Measurable[m] (X t)) {𝓘 : MeasurableSpace Ω}
    (h : IsConditionallyLevyProcess 𝓘 X P) :
    (∀ᵐ ω ∂P, X 0 ω = 0) ∧ IsContinuousInProbability X P ∧ HasCondStationaryIndepIncrements 𝓘 X P := by
  obtain ⟨hle, κ, hκm, hL, hlaw⟩ := h
  have hXp : Measurable[m] fun ω t ↦ X t ω := measurable_path hX
  have hp (ω : Ω) : IsProbabilityMeasure (κ ω) :=
    (Kallenberg.Internal.Feller.IsLevyProcess_isProbabilityMeasure_and_aemeasurable (hL ω)).1
  have hreal {B : Set (ℝ≥0 → EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
      P.real ((fun ω t ↦ X t ω) ⁻¹' B) = ∫ ω, (κ ω).real B ∂P := by
    rw [← integral_congr_ae (hlaw.condExp_eq B hB), integral_condExp hle, integral_indicator_const _ (hXp hB),
      smul_eq_mul, mul_one]
  refine ⟨?_, fun t ↦ ?_, fun n t ht s A hA ↦ ?_, fun s a B hB ↦ ?_⟩
  · have hB : MeasurableSet {y : ℝ≥0 → EuclideanSpace ℝ (Fin d) | ¬ y 0 = 0} :=
      (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).compl
    have h1 := hreal hB
    have h2 (ω : Ω) : (κ ω).real {y : ℝ≥0 → EuclideanSpace ℝ (Fin d) | ¬ y 0 = 0} = 0 := by
      rw [measureReal_def, ae_iff.1 (hL ω).zero, ENNReal.toReal_zero]
    simp only [h2, integral_zero] at h1
    exact ae_iff.2 ((measureReal_eq_zero_iff).1 h1)
  · rw [tendstoInMeasure_iff_measureReal_dist]
    intro ε hε
    have hB (s : ℝ≥0) : MeasurableSet {y : ℝ≥0 → EuclideanSpace ℝ (Fin d) | ε ≤ dist (y s) (y t)} :=
      measurableSet_le measurable_const ((measurable_pi_apply s).dist (measurable_pi_apply t))
    have h1 : Tendsto (fun s ↦ ∫ ω, (κ ω).real {y | ε ≤ dist (y s) (y t)} ∂P) (𝓝 t) (𝓝 (∫ _, (0 : ℝ) ∂P)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1) ?_ ?_ (integrable_const _) ?_
      · exact Eventually.of_forall fun s ↦ ((((Measure.measurable_coe (hB s)).comp hκm).ennreal_toReal).mono hle
          le_rfl).aestronglyMeasurable
      · refine Eventually.of_forall fun s ↦ ae_of_all _ fun ω ↦ ?_
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_le_one
      · exact ae_of_all _ fun ω ↦ tendstoInMeasure_iff_measureReal_dist.1 ((hL ω).tendstoInMeasure t) ε hε
    rw [integral_zero] at h1
    exact h1.congr fun s ↦ (hreal (hB s)).symm
  · choose! B hB hAB using hA
    have hincr (i : Fin n) : Measurable fun y : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ y (t i.succ) - y (t i.castSucc) :=
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    have h1 := hlaw.condExp_eq (⋂ i ∈ s, (fun y ↦ y (t i.succ) - y (t i.castSucc)) ⁻¹' B i)
      (Finset.measurableSet_biInter s fun i hi ↦ hincr i (hB i hi))
    have h2 : ∀ᵐ ω ∂P, ∀ i ∈ s, (P⟦A i | 𝓘⟧) ω = (κ ω).real ((fun y ↦ y (t i.succ) - y (t i.castSucc)) ⁻¹' B i) := by
      refine (ae_ball_iff s.countable_toSet).2 fun i hi ↦ ?_
      have h3 := hlaw.condExp_eq _ (hincr i (hB i hi))
      rw [← hAB i hi]
      exact h3
    have e1 : (fun ω t ↦ X t ω) ⁻¹' (⋂ i ∈ s, (fun y ↦ y (t i.succ) - y (t i.castSucc)) ⁻¹' B i) = ⋂ i ∈ s, A i := by
      simp only [Set.preimage_iInter]
      exact Set.iInter₂_congr fun i hi ↦ hAB i hi
    rw [e1] at h1
    filter_upwards [h1, h2] with ω w1 w2
    rw [w1, Finset.prod_apply, Finset.prod_congr rfl w2, measureReal_def,
      ((hL ω).hasIndepIncrements n t ht).measure_inter_preimage_eq_mul s hB, ENNReal.toReal_prod]
    rfl
  · have hincr (u v : ℝ≥0) : Measurable fun y : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ y u - y v :=
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    have h1 := hlaw.condExp_eq _ (hincr (s + a) s hB)
    have h2 := hlaw.condExp_eq _ (hincr a 0 hB)
    refine h1.trans (EventuallyEq.trans ?_ h2.symm)
    refine ae_of_all _ fun ω ↦ ?_
    have h3 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ.real B)
      ((hL ω).hasStationaryIncrements s 0 a).map_eq
    simp only [zero_add] at h3
    rw [map_measureReal_apply (hincr _ _) hB, map_measureReal_apply (hincr _ _) hB] at h3
    exact h3

/-- Check of `IsConditionallyLevyProcess` against the words of [kallenberg2021] before Proposition
27.9: `X` is conditionally a Lévy process given `𝓘` iff it is continuous in probability with
`X_0 = 0`, and its increments are conditionally stationary and independent given `𝓘`. -/
theorem isConditionallyLevyProcess_iff_hasCondStationaryIndepIncrements [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ t, Measurable[m] (X t)) {𝓘 : MeasurableSpace Ω} :
    IsConditionallyLevyProcess 𝓘 X P ↔ 𝓘 ≤ m ∧ (∀ᵐ ω ∂P, X 0 ω = 0) ∧ IsContinuousInProbability X P ∧
      HasCondStationaryIndepIncrements 𝓘 X P :=
  ⟨fun h ↦ ⟨h.le, hasCondStationaryIndepIncrements_of_isConditionallyLevyProcess hX h⟩,
    fun ⟨hle, h0, hc, h⟩ ↦ isConditionallyLevyProcess_of_hasCondStationaryIndepIncrements hX hle h0 hc h⟩

end Equivalence

end Kallenberg.Internal.Exchangeability
