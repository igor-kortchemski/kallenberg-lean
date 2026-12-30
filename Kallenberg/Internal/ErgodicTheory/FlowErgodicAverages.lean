/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Prod
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.ErgodicTheory.BirkhoffLpConvergence
public import Kallenberg.Internal.ErgodicTheory.InvariantSigmaFields

/-! # Auxiliary results

[kallenberg2021], 25.9: almost sure convergence for flows, values in [0, ∞].

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.PointwiseErgodicTheorem`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-! ### Integrals over `(0, t]` in `ℝ≥0` -/

/-- Translation of an integral over an interval of `ℝ≥0`. The function need not be measurable. -/
theorem setLIntegral_Ioc_add_eq (F : ℝ≥0 → ℝ≥0∞) (u t : ℝ≥0) :
    ∫⁻ s in Set.Ioc u (u + t), F s ∂lebesgueNNReal = ∫⁻ s in Set.Ioc 0 t, F (s + u) ∂lebesgueNNReal := by
  rw [Kallenberg.Internal.BrownianCalculus.setLIntegral_Ioc_lebesgueNNReal_eq,
    Kallenberg.Internal.BrownianCalculus.setLIntegral_Ioc_lebesgueNNReal_eq,
    ← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
    ← lintegral_add_right_eq_self _ (u : ℝ)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ Set.Ioc ((0 : ℝ≥0) : ℝ) (t : ℝ)
  · have hx' : x + (u : ℝ) ∈ Set.Ioc (u : ℝ) ((u + t : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_add]
      rw [NNReal.coe_zero] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx',
      Real.toNNReal_add hx.1.le u.coe_nonneg, Real.toNNReal_coe]
  · have hx' : x + (u : ℝ) ∉ Set.Ioc (u : ℝ) ((u + t : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_add]
      rw [NNReal.coe_zero] at hx
      exact fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']

/-- The integral over `(0, u + t]` is the integral over `(0, u]` plus the integral over `(0, t]` of
the translated function. -/
theorem setLIntegral_Ioc_zero_add (F : ℝ≥0 → ℝ≥0∞) (u t : ℝ≥0) :
    ∫⁻ s in Set.Ioc 0 (u + t), F s ∂lebesgueNNReal =
      ∫⁻ s in Set.Ioc 0 u, F s ∂lebesgueNNReal + ∫⁻ s in Set.Ioc 0 t, F (s + u) ∂lebesgueNNReal := by
  rw [← setLIntegral_Ioc_add_eq, ← lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl),
    Set.Ioc_union_Ioc_eq_Ioc zero_le le_self_add]

/-- The interval `(0, t]` of `ℝ≥0` has Lebesgue measure `t`. -/
theorem lebesgueNNReal_Ioc_zero (t : ℝ≥0) : lebesgueNNReal (Set.Ioc 0 t) = t := by
  rw [← setLIntegral_one, Kallenberg.Internal.BrownianCalculus.setLIntegral_Ioc_lebesgueNNReal_eq, setLIntegral_one,
    Real.volume_Ioc, NNReal.coe_zero, sub_zero, ENNReal.ofReal_coe_nnreal]

/-- A function bounded by `C` has an integral over `(0, t]` of at most `t * C`. -/
theorem setLIntegral_Ioc_zero_le {F : ℝ≥0 → ℝ≥0∞} {C : ℝ≥0∞} (hF : ∀ s, F s ≤ C) (t : ℝ≥0) :
    ∫⁻ s in Set.Ioc 0 t, F s ∂lebesgueNNReal ≤ t * C := by
  calc ∫⁻ s in Set.Ioc 0 t, F s ∂lebesgueNNReal ≤ ∫⁻ _ in Set.Ioc 0 t, C ∂lebesgueNNReal := lintegral_mono hF
    _ = t * C := by rw [setLIntegral_const, lebesgueNNReal_Ioc_zero, mul_comm]

/-- From integer times to real times: if the averages over `(0, n]` of a function with values in
`[0, ∞]` converge along the integers, then the averages over `(0, t]` converge to the same limit as
`t → ∞`. The limit may be infinite. -/
theorem tendsto_inv_mul_setLIntegral_of_natCast {F : ℝ≥0 → ℝ≥0∞} {L : ℝ≥0∞}
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * ∫⁻ s in Set.Ioc 0 (n : ℝ≥0), F s ∂lebesgueNNReal) atTop (𝓝 L)) :
    Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)⁻¹ * ∫⁻ s in Set.Ioc 0 t, F s ∂lebesgueNNReal) atTop (𝓝 L) := by
  have hr : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ≥0∞)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ≥0∞))).add ENNReal.tendsto_inv_nat_nhds_zero
  have hr' : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ≥0∞)⁻¹)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_inv_iff.2 hr
  have hlow := ENNReal.Tendsto.mul hr' (.inl one_ne_zero) h (.inr ENNReal.one_ne_top)
  have hup := ENNReal.Tendsto.mul hr (.inl one_ne_zero) (h.comp (tendsto_add_atTop_nat 1)) (.inr ENNReal.one_ne_top)
  rw [one_mul] at hlow hup
  have hfl : Tendsto (fun t : ℝ≥0 ↦ ⌊t⌋₊) atTop atTop := tendsto_nat_floor_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlow.comp hfl) (hup.comp hfl) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have hn : (⌊t⌋₊ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.floor_pos.2 ht).ne'
    have hle : (⌊t⌋₊ : ℝ≥0) ≤ t := Nat.floor_le zero_le
    have hlt : (t : ℝ≥0∞) ≤ (⌊t⌋₊ : ℝ≥0∞) + 1 := by exact_mod_cast (Nat.lt_floor_add_one t).le
    simp only [Function.comp_apply]
    rw [← mul_assoc, ← ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inr hn), add_mul, one_mul,
      ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _)]
    exact mul_le_mul' (ENNReal.inv_le_inv.2 hlt) (lintegral_mono_set (Set.Ioc_subset_Ioc_right hle))
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have hn : (⌊t⌋₊ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.floor_pos.2 ht).ne'
    have hle : (⌊t⌋₊ : ℝ≥0∞) ≤ t := by exact_mod_cast Nat.floor_le (zero_le (a := t))
    have hlt : t ≤ ((⌊t⌋₊ + 1 : ℕ) : ℝ≥0) := by exact_mod_cast (Nat.lt_floor_add_one t).le
    have hn1 : ((⌊t⌋₊ + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    have hc : (1 + (⌊t⌋₊ : ℝ≥0∞)⁻¹) * ((⌊t⌋₊ + 1 : ℕ) : ℝ≥0∞)⁻¹ = (⌊t⌋₊ : ℝ≥0∞)⁻¹ := by
      have h1 : 1 + (⌊t⌋₊ : ℝ≥0∞)⁻¹ = (⌊t⌋₊ : ℝ≥0∞)⁻¹ * ((⌊t⌋₊ + 1 : ℕ) : ℝ≥0∞) := by
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _)]
      rw [h1, mul_assoc, ENNReal.mul_inv_cancel hn1 (ENNReal.natCast_ne_top _), mul_one]
    simp only [Function.comp_apply]
    rw [← mul_assoc, hc]
    exact mul_le_mul' (ENNReal.inv_le_inv.2 hle) (lintegral_mono_set (Set.Ioc_subset_Ioc_right hlt))

/-! ### Orbits of a flow -/

section Flow

variable {S : Type*} [MeasurableSpace S] {T : ℝ≥0 → S → S}

/-- In a flow, `T s` after `k` steps of `T 1` is `T (s + k)`. This holds for `k = 0` too, although
`T 0` need not be the identity. -/
theorem IsMeasurableFlow.apply_iterate_one (hT : IsMeasurableFlow T) (s : ℝ≥0) (k : ℕ) (x : S) :
    T s ((T 1)^[k] x) = T (s + k) x := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← Function.comp_apply (f := T s), ← hT.add, ih, Nat.cast_succ,
      add_right_comm, add_assoc]

/-- The integral along the orbit over `(0, t]` is a measurable function of the starting point. -/
theorem IsMeasurableFlow.measurable_setLIntegral (hT : IsMeasurableFlow T) {f : S → ℝ≥0∞} (hf : Measurable f) (t : ℝ≥0) :
    Measurable fun x ↦ ∫⁻ s in Set.Ioc 0 t, f (T s x) ∂lebesgueNNReal := by
  have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  exact (hf.comp hT.measurable_uncurry).lintegral_prod_right'

/-- The integral along the orbit over `(0, n]` is a sum over the iterates of `T 1` of integrals over
`(0, 1]`. -/
theorem IsMeasurableFlow.setLIntegral_Ioc_natCast (hT : IsMeasurableFlow T) (f : S → ℝ≥0∞) (n : ℕ) (x : S) :
    ∫⁻ s in Set.Ioc 0 (n : ℝ≥0), f (T s x) ∂lebesgueNNReal =
      ∑ k ∈ Finset.range n, ∫⁻ s in Set.Ioc 0 1, f (T s ((T 1)^[k] x)) ∂lebesgueNNReal := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.cast_succ, setLIntegral_Ioc_zero_add]
    simp_rw [IsMeasurableFlow.apply_iterate_one hT]

variable {μ : Measure S}

/-- On a set that is invariant under a flow of measure-preserving maps, the average of `f` along the
orbit over `(0, t]` has the same integral as `f`. -/
theorem IsMeasurableFlow.setLIntegral_inv_mul_setLIntegral [SFinite μ] (hT : IsMeasurableFlow T)
    (hμ : ∀ t, MeasurePreserving (T t) μ μ) {f : S → ℝ≥0∞} (hf : Measurable f) {A : Set S}
    (hA : MeasurableSet[MeasurableSpace.jointInvariants T] A) {t : ℝ≥0} (ht : t ≠ 0) :
    ∫⁻ x in A, (t : ℝ≥0∞)⁻¹ * ∫⁻ s in Set.Ioc 0 t, f (T s x) ∂lebesgueNNReal ∂μ = ∫⁻ x in A, f x ∂μ := by
  have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  obtain ⟨hAm, hAi⟩ := measurableSet_jointInvariants_iff.1 hA
  have hs : ∀ s, ∫⁻ x in A, f (T s x) ∂μ = ∫⁻ x in A, f x ∂μ := fun s ↦ by
    have h := (hμ s).setLIntegral_comp_preimage hAm hf
    rwa [hAi s] at h
  rw [lintegral_const_mul _ (IsMeasurableFlow.measurable_setLIntegral hT hf t),
    lintegral_lintegral_swap (f := fun x s ↦ f (T s x)) (hf.comp hT.measurable_uncurry).aemeasurable]
  simp_rw [hs]
  rw [setLIntegral_const, lebesgueNNReal_Ioc_zero, mul_comm (∫⁻ x in A, f x ∂μ), ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 ht) ENNReal.coe_ne_top, one_mul]

/-- The averages along the orbits of a flow converge almost everywhere along the integers, by the
ergodic theorem for the map `T 1`. The limit is written here with the invariant sets of the single
map `T 1`. -/
theorem IsMeasurableFlow.ae_tendsto_natCast_condLExp_invariants [IsProbabilityMeasure μ] (hT : IsMeasurableFlow T)
    (hμ : MeasurePreserving (T 1) μ μ) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * ∫⁻ s in Set.Ioc 0 (n : ℝ≥0), f (T s x) ∂lebesgueNNReal) atTop
      (𝓝 (μ⁻[fun x ↦ ∫⁻ s in Set.Ioc 0 1, f (T s x) ∂lebesgueNNReal | MeasurableSpace.invariants (T 1)] x)) := by
  filter_upwards [MeasurePreserving.ae_tendsto_birkhoffAverage_condLExp hμ (IsMeasurableFlow.measurable_setLIntegral hT hf 1)] with x hx
  simpa only [IsMeasurableFlow.setLIntegral_Ioc_natCast hT] using hx

/-- For a bounded function, the upper limit of the averages along the orbit does not change if the
orbit is started from `T u x`. -/
private theorem IsMeasurableFlow.limsup_average_apply (hT : IsMeasurableFlow T) {f : S → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hfC : ∀ x, f x ≤ C) (u : ℝ≥0) (x : S) :
    limsup (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * ∫⁻ s in Set.Ioc 0 (n : ℝ≥0), f (T s (T u x)) ∂lebesgueNNReal) atTop =
      limsup (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * ∫⁻ s in Set.Ioc 0 (n : ℝ≥0), f (T s x) ∂lebesgueNNReal) atTop := by
  have he : Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * (u * C)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero (.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top hC))
  have hu : ∀ s, f (T s (T u x)) = f (T (s + u) x) := fun s ↦ by rw [hT.add]; rfl
  simp_rw [hu]
  have key : ∀ a b : ℕ → ℝ≥0∞, (∀ n, a n ≤ b n + u * C) →
      limsup (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * a n) atTop ≤ limsup (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * b n) atTop := fun a b hab ↦ by
    rw [← ENNReal.limsup_add_of_right_tendsto_zero he (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * b n)]
    refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
    simp only [Pi.add_apply]
    rw [← mul_add]
    exact mul_le_mul' le_rfl (hab n)
  refine le_antisymm (key _ _ fun n ↦ ?_) (key _ _ fun n ↦ ?_)
  · calc ∫⁻ s in Set.Ioc 0 (n : ℝ≥0), f (T (s + u) x) ∂lebesgueNNReal
        ≤ ∫⁻ s in Set.Ioc 0 (u + n : ℝ≥0), f (T s x) ∂lebesgueNNReal := by
          rw [setLIntegral_Ioc_zero_add (fun s ↦ f (T s x)) u n]
          exact le_add_self
      _ = ∫⁻ s in Set.Ioc 0 (n : ℝ≥0), f (T s x) ∂lebesgueNNReal +
          ∫⁻ s in Set.Ioc 0 u, f (T (s + n) x) ∂lebesgueNNReal := by
          rw [add_comm u, setLIntegral_Ioc_zero_add (fun s ↦ f (T s x)) n u]
      _ ≤ _ := add_le_add le_rfl (setLIntegral_Ioc_zero_le (fun _ ↦ hfC _) u)
  · calc ∫⁻ s in Set.Ioc 0 (n : ℝ≥0), f (T s x) ∂lebesgueNNReal
        ≤ ∫⁻ s in Set.Ioc 0 (u + n : ℝ≥0), f (T s x) ∂lebesgueNNReal :=
          lintegral_mono_set (Set.Ioc_subset_Ioc_right le_add_self)
      _ = ∫⁻ s in Set.Ioc 0 (n : ℝ≥0), f (T (s + u) x) ∂lebesgueNNReal +
          ∫⁻ s in Set.Ioc 0 u, f (T s x) ∂lebesgueNNReal := by
          rw [setLIntegral_Ioc_zero_add (fun s ↦ f (T s x)) u n, add_comm]
      _ ≤ _ := add_le_add le_rfl (setLIntegral_Ioc_zero_le (fun _ ↦ hfC _) u)

/-- The ergodic theorem for flows along the integers, for a bounded function. -/
private theorem IsMeasurableFlow.ae_tendsto_natCast_of_le [IsProbabilityMeasure μ] (hT : IsMeasurableFlow T)
    (hμ : ∀ t, MeasurePreserving (T t) μ μ) {f : S → ℝ≥0∞} (hf : Measurable f) {C : ℝ≥0∞} (hC : C ≠ ∞) (hfC : ∀ x, f x ≤ C) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * ∫⁻ s in Set.Ioc 0 (n : ℝ≥0), f (T s x) ∂lebesgueNNReal) atTop
      (𝓝 (μ⁻[f | MeasurableSpace.jointInvariants T] x)) := by
  let a : ℕ → S → ℝ≥0∞ := fun n x ↦ (n : ℝ≥0∞)⁻¹ * ∫⁻ s in Set.Ioc 0 (n : ℝ≥0), f (T s x) ∂lebesgueNNReal
  have ha : ∀ n, Measurable (a n) := fun n ↦ (IsMeasurableFlow.measurable_setLIntegral hT hf n).const_mul _
  have haC : ∀ n x, a n x ≤ C := fun n x ↦ by
    calc a n x ≤ (n : ℝ≥0∞)⁻¹ * (((n : ℝ≥0) : ℝ≥0∞) * C) := mul_le_mul' le_rfl (setLIntegral_Ioc_zero_le (fun _ ↦ hfC _) _)
      _ = ((n : ℝ≥0∞)⁻¹ * n) * C := by rw [ENNReal.coe_natCast, mul_assoc]
      _ ≤ 1 * C := mul_le_mul' (ENNReal.inv_mul_le_one _) le_rfl
      _ = C := one_mul C
  let φ : S → ℝ≥0∞ := fun x ↦ limsup (fun n ↦ a n x) atTop
  have hφm : Measurable φ := Measurable.limsup ha
  have hφi : ∀ u x, φ (T u x) = φ x := fun u x ↦ IsMeasurableFlow.limsup_average_apply hT hC hfC u x
  have hφj : Measurable[MeasurableSpace.jointInvariants T] φ := fun s hs ↦
    measurableSet_jointInvariants_iff.2 ⟨hφm hs, fun u ↦ by ext x; simp only [Set.mem_preimage, hφi]⟩
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ a n x) atTop (𝓝 (φ x)) := by
    filter_upwards [IsMeasurableFlow.ae_tendsto_natCast_condLExp_invariants hT (hμ 1) hf] with x hx
    have h : φ x = _ := hx.limsup_eq
    rw [h]
    exact hx
  have hφ : φ =ᵐ[μ] μ⁻[f | MeasurableSpace.jointInvariants T] := by
    refine ae_eq_condLExp (jointInvariants_le T) μ f hφj fun A hA ↦ ?_
    have h1 : Tendsto (fun n ↦ ∫⁻ x in A, a n x ∂μ) atTop (𝓝 (∫⁻ x in A, φ x ∂μ)) :=
      tendsto_lintegral_of_dominated_convergence (fun _ ↦ C) ha (fun n ↦ Eventually.of_forall (haC n))
        (by rw [setLIntegral_const]; exact ENNReal.mul_ne_top hC (measure_ne_top μ A)) (ae_restrict_of_ae hlim)
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact (IsMeasurableFlow.setLIntegral_inv_mul_setLIntegral hT hμ hf hA (t := n) (Nat.cast_ne_zero.2 hn)).symm
  filter_upwards [hlim, hφ] with x hx hx'
  rw [← hx']
  exact hx

/-- The ergodic theorem for flows along the integers, on the space of the flow, for a measurable
function with values in `[0, ∞]`. -/
theorem IsMeasurableFlow.ae_tendsto_natCast_condLExp [IsProbabilityMeasure μ] (hT : IsMeasurableFlow T)
    (hμ : ∀ t, MeasurePreserving (T t) μ μ) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * ∫⁻ s in Set.Ioc 0 (n : ℝ≥0), f (T s x) ∂lebesgueNNReal) atTop
      (𝓝 (μ⁻[f | MeasurableSpace.jointInvariants T] x)) := by
  have h𝓘 := jointInvariants_le T
  let L : S → ℝ≥0∞ :=
    μ⁻[fun x ↦ ∫⁻ s in Set.Ioc 0 1, f (T s x) ∂lebesgueNNReal | MeasurableSpace.invariants (T 1)]
  let η : S → ℝ≥0∞ := μ⁻[f | MeasurableSpace.jointInvariants T]
  have hηj : Measurable[MeasurableSpace.jointInvariants T] η := measurable_condLExp _ μ f
  have hLm : Measurable L := measurable_condLExp' _ μ _
  have hL := IsMeasurableFlow.ae_tendsto_natCast_condLExp_invariants hT (hμ 1) hf
  -- lower bound, by truncation
  let g : ℕ → S → ℝ≥0∞ := fun r x ↦ f x ⊓ (r : ℝ≥0∞)
  have hg : ∀ r, Measurable (g r) := fun r ↦ hf.min measurable_const
  have hgmono : Monotone g := fun r s hrs x ↦ inf_le_inf_left _ (Nat.cast_le.2 hrs)
  have hsup : (⨆ r, g r) = f := by
    funext x
    rw [iSup_apply]
    change ⨆ r : ℕ, f x ⊓ (r : ℝ≥0∞) = f x
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have hge : η ≤ᵐ[μ] L := by
    have h1 : ∀ᵐ x ∂μ, ∀ r : ℕ, _ := ae_all_iff.2 fun r : ℕ ↦
      IsMeasurableFlow.ae_tendsto_natCast_of_le hT hμ (hg r) (ENNReal.natCast_ne_top r) fun x ↦ inf_le_right
    have h2 := condLExp_iSup_ae_eq (P := μ) h𝓘 hg hgmono
    rw [hsup] at h2
    filter_upwards [hL, h1, h2] with x hx hx1 hx2
    change (μ⁻[f | MeasurableSpace.jointInvariants T]) x ≤ L x
    rw [hx2]
    exact iSup_le fun r ↦ le_of_tendsto_of_tendsto' (hx1 r) hx fun n ↦
      mul_le_mul' le_rfl (lintegral_mono fun s ↦ inf_le_left)
  -- upper bound on the invariant sets where the conditional expectation is bounded
  have hfin : ∀ᵐ x ∂μ, ∀ r : ℕ, η x ≤ r → η x = L x := by
    refine ae_all_iff.2 fun r ↦ ?_
    have hA : MeasurableSet[MeasurableSpace.jointInvariants T] {x | η x ≤ r} := hηj measurableSet_Iic
    have hint : ∫⁻ x in {x | η x ≤ r}, η x ∂μ = ∫⁻ x in {x | η x ≤ r}, f x ∂μ := setLIntegral_condLExp h𝓘 μ f hA
    refine (ae_restrict_iff' (h𝓘 _ hA)).1 ?_
    refine ae_eq_of_ae_le_of_lintegral_le (ae_restrict_of_ae hge) ?_ hLm.aemeasurable ?_
    · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top r) (measure_ne_top μ {x | η x ≤ r})) ?_
      rw [← setLIntegral_const]
      exact setLIntegral_mono measurable_const fun x hx ↦ hx
    · rw [hint]
      calc ∫⁻ x in {x | η x ≤ r}, L x ∂μ
          = ∫⁻ x in {x | η x ≤ r}, liminf (fun n : ℕ ↦
              (n : ℝ≥0∞)⁻¹ * ∫⁻ s in Set.Ioc 0 (n : ℝ≥0), f (T s x) ∂lebesgueNNReal) atTop ∂μ :=
            lintegral_congr_ae (ae_restrict_of_ae (hL.mono fun x hx ↦ hx.liminf_eq.symm))
        _ ≤ liminf (fun n : ℕ ↦ ∫⁻ x in {x | η x ≤ r},
              (n : ℝ≥0∞)⁻¹ * ∫⁻ s in Set.Ioc 0 (n : ℝ≥0), f (T s x) ∂lebesgueNNReal ∂μ) atTop :=
            lintegral_liminf_le fun n ↦ (IsMeasurableFlow.measurable_setLIntegral hT hf n).const_mul _
        _ = ∫⁻ x in {x | η x ≤ r}, f x ∂μ := by
            refine Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)
            filter_upwards [eventually_ne_atTop 0] with n hn
            exact (IsMeasurableFlow.setLIntegral_inv_mul_setLIntegral hT hμ hf hA (t := n) (Nat.cast_ne_zero.2 hn)).symm
  filter_upwards [hL, hge, hfin] with x hx hx1 hx2
  have hEq : η x = L x := by
    by_cases h : η x = ∞
    · rw [h]
      exact (top_le_iff.1 (h ▸ hx1)).symm
    · obtain ⟨r, hr⟩ := ENNReal.exists_nat_gt h
      exact hx2 r hr.le
  change Tendsto _ _ (𝓝 (η x))
  rw [hEq]
  exact hx

/-- Step for [kallenberg2021], Corollary 25.9, almost sure convergence for `f ≥ 0`, on the space of
the flow: if every map of a measurable flow preserves the probability measure `μ`, then the averages
of `f` along the orbits over `(0, t]` converge almost everywhere, as `t → ∞` through the real
numbers, to the conditional expectation of `f` given the jointly invariant sets. -/
theorem IsMeasurableFlow.ae_tendsto_inv_mul_setLIntegral_condLExp [IsProbabilityMeasure μ] (hT : IsMeasurableFlow T)
    (hμ : ∀ t, MeasurePreserving (T t) μ μ) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∀ᵐ x ∂μ, Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)⁻¹ * ∫⁻ s in Set.Ioc 0 t, f (T s x) ∂lebesgueNNReal) atTop
      (𝓝 (μ⁻[f | MeasurableSpace.jointInvariants T] x)) :=
  (IsMeasurableFlow.ae_tendsto_natCast_condLExp hT hμ hf).mono fun _ hx ↦ tendsto_inv_mul_setLIntegral_of_natCast hx

end Flow

/-! ### The target -/

section Continuous

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type*} [MeasurableSpace S] {ξ : Ω → S}
  {T : ℝ≥0 → S → S}

/-- [kallenberg2021], Corollary 25.9, almost sure convergence for `f ≥ 0`: if every map of a
measurable flow `(T_s)_{s ≥ 0}` preserves the law of `ξ`, then
`t⁻¹ ∫_0^t f(T_s ξ) ds → E(f(ξ) | 𝓘_ξ)` almost surely, as `t → ∞` through the real numbers, for
every measurable `f` with values in `[0, ∞]`. The σ-field `𝓘` consists of the measurable sets that
are invariant under every `T_s`. -/
theorem ae_tendsto_inv_mul_setLIntegral_condLExp_jointInvariants (hξ : Measurable ξ) (hT : IsMeasurableFlow T)
    (hTξ : ∀ t, MeasurePreserving (T t) (P.map ξ) (P.map ξ)) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)⁻¹ * ∫⁻ s in Set.Ioc 0 t, f (T s (ξ ω)) ∂lebesgueNNReal) atTop
      (𝓝 (P⁻[fun ω ↦ f (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] ω)) := by
  have hprob : IsProbabilityMeasure (P.map ξ) := (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).2 inferInstance
  have hcond := condLExp_comp_measurePreserving (jointInvariants_le T) (hξ.measurePreserving P) hf
  filter_upwards [ae_of_ae_map hξ.aemeasurable (IsMeasurableFlow.ae_tendsto_inv_mul_setLIntegral_condLExp hT hTξ hf), hcond] with ω hω hω'
  simp only [Function.comp_apply] at hω'
  rw [← hω'] at hω
  exact hω

end Continuous

end Kallenberg.Internal.ErgodicTheory
