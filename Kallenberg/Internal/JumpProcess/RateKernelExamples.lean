/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.Internal.JumpProcess.Synthesis
public import Kallenberg.Internal.JumpProcess.BackwardEquation
public import Kallenberg.Internal.Markov.Coupling
public import Mathlib.Analysis.PSeries
public import Kallenberg.Internal.JumpProcess.EmbeddedChain
public import Kallenberg.Internal.JumpProcess.Explosion

/-! # Auxiliary results: examples of rate kernels

Lemmas for the proofs of the statements of `Kallenberg.JumpProcess.BinarySplitting`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.JumpProcess

/-! ### Calculus helpers -/

/-- A function whose right derivative vanishes on `[0, ∞)` is constant there. -/
private lemma real_const_of_hasDerivWithinAt_Ici {F : ℝ → ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt F 0 (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : F t = F 0 := by
  have hs : Convex ℝ (Set.Ici (0 : ℝ)) := convex_Ici 0
  have hdiff : DifferentiableOn ℝ F (Set.Ici 0) :=
    fun x hx => (h x hx).differentiableWithinAt
  have hf' : ∀ x ∈ Set.Ici (0 : ℝ), fderivWithin ℝ F (Set.Ici 0) x = 0 := by
    intro x hx
    have hfd : HasFDerivWithinAt F (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ)) (Set.Ici 0) x :=
      (h x hx).hasFDerivWithinAt
    have hEq : fderivWithin ℝ F (Set.Ici 0) x =
        ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ) :=
      hfd.fderivWithin ((uniqueDiffOn_Ici 0) x hx)
    simpa using hEq
  exact (hs.is_const_of_fderivWithin_eq_zero hdiff hf'
    (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht)).symm

/-- Derivative of `x ↦ exp (c * x)`. -/
private lemma hasDerivAt_exp_const_mul (c s : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (c * x)) (Real.exp (c * s) * c) s := by
  have h1 : HasDerivAt (fun x : ℝ => c * x) c s := by
    simpa using (hasDerivAt_id s).const_mul c
  have h2 : HasDerivAt Real.exp (Real.exp (c * s)) (c * s) := Real.hasDerivAt_exp (c * s)
  simpa [Function.comp_def, mul_comm] using h2.comp s h1

/-- Derivative of a Poisson PMF term, with respect to the time variable. -/
private lemma hasDerivAt_poisson_term (c : ℝ) (k : ℕ) (r : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-(c * s)) * (c * s) ^ (k + 1) /
        ((Nat.factorial (k + 1) : ℕ) : ℝ))
      (-c * (Real.exp (-(c * r)) * (c * r) ^ (k + 1) / ((Nat.factorial (k + 1) : ℕ) : ℝ)) +
        c * (Real.exp (-(c * r)) * (c * r) ^ k / ((Nat.factorial k : ℕ) : ℝ))) r := by
  have h1 : HasDerivAt (fun s : ℝ => -(c * s)) (-c) r := by
    have := ((hasDerivAt_id r).const_mul c).neg
    simpa [Pi.neg_def] using this
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(c * s)))
      (Real.exp (-(c * r)) * (-c)) r := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-(c * r))).comp r h1
  have hlin : HasDerivAt (fun s : ℝ => c * s) c r := by
    simpa using (hasDerivAt_id r).const_mul c
  have hpow : HasDerivAt (fun s : ℝ => (c * s) ^ (k + 1))
      (((k + 1 : ℕ) : ℝ) * (c * r) ^ k * c) r := by
    have has := hlin.pow (k + 1)
    rw [show ((fun s : ℝ => c * s) ^ (k + 1)) = fun s : ℝ => (c * s) ^ (k + 1) by
      funext s
      simp] at has
    simpa using has
  have hprod := hexp.mul hpow
  have hdiv := hprod.div_const (((Nat.factorial (k + 1) : ℕ) : ℝ))
  convert hdiv using 1
  have hfact : (((Nat.factorial (k + 1) : ℕ) : ℝ)) = ((k + 1 : ℕ) : ℝ) * ((Nat.factorial k : ℕ) : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    rfl
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hfact]
  field_simp [hk1]

/-- A solution of `u' = -c u` on `[0, ∞)` with `u 0 = 1` is `t ↦ exp (-(c t))`. -/
private lemma eq_exp_neg_mul_of_deriv {c : ℝ} {u : ℝ → ℝ}
    (hu : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt u (-c * u t) (Set.Ici 0) t)
    (h0 : u 0 = 1) {t : ℝ} (ht : 0 ≤ t) : u t = Real.exp (-(c * t)) := by
  let F : ℝ → ℝ := fun s => u s * Real.exp (c * s)
  have hF : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt F 0 (Set.Ici 0) s := by
    intro s hs
    have h1 : HasDerivWithinAt u (-c * u s) (Set.Ici 0) s := hu s hs
    have h2 : HasDerivWithinAt (fun x : ℝ => Real.exp (c * x))
        (Real.exp (c * s) * c) (Set.Ici 0) s :=
      (hasDerivAt_exp_const_mul c s).hasDerivWithinAt
    have h3 := h1.mul h2
    convert h3 using 1
    ring
  have hconst := real_const_of_hasDerivWithinAt_Ici hF ht
  have hF0 : F 0 = 1 := by simp [F, h0]
  have hFt : F t = 1 := by rw [hconst, hF0]
  have hexp : Real.exp (c * t) ≠ 0 := (Real.exp_pos _).ne'
  simp only [F] at hFt
  rw [mul_eq_one_iff_eq_inv₀ hexp] at hFt
  rw [hFt, ← Real.exp_neg]

/-- A solution of `u' = -c u` on `[0, ∞)` vanishing at `0` vanishes identically. -/
private lemma eq_zero_of_deriv_neg_mul {c : ℝ} {u : ℝ → ℝ}
    (hu : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt u (-c * u t) (Set.Ici 0) t)
    (h0 : u 0 = 0) {t : ℝ} (ht : 0 ≤ t) : u t = 0 := by
  let F : ℝ → ℝ := fun s => u s * Real.exp (c * s)
  have hF : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt F 0 (Set.Ici 0) s := by
    intro s hs
    have h1 : HasDerivWithinAt u (-c * u s) (Set.Ici 0) s := hu s hs
    have h2 : HasDerivWithinAt (fun x : ℝ => Real.exp (c * x))
        (Real.exp (c * s) * c) (Set.Ici 0) s :=
      (hasDerivAt_exp_const_mul c s).hasDerivWithinAt
    have h3 := h1.mul h2
    convert h3 using 1
    ring
  have hconst := real_const_of_hasDerivWithinAt_Ici hF ht
  have hF0 : F 0 = 0 := by simp [F, h0]
  have hFt : F t = 0 := by rw [hconst, hF0]
  simp only [F, mul_eq_zero] at hFt
  rcases hFt with h | h
  · exact h
  · exact absurd h (Real.exp_pos _).ne'

/-! ### Path kernel helpers on `ℕ` -/

/-- Measurability of a lower level set of a measurable `ℕ`-valued function. -/
private lemma measurableSet_nat_le (f : (ℕ → ℕ) → ℕ) (hf : Measurable f) (k : ℕ) :
    MeasurableSet {w : ℕ → ℕ | f w ≤ k} := by
  change MeasurableSet (f ⁻¹' Set.Iic k)
  exact hf (Set.to_countable (Set.Iic k)).measurableSet

/-- A path kernel whose steps increase by at most `1` stays below `x + n` at time `n`. -/
private lemma pathKernel_le_measure {κ : Kernel ℕ ℕ} [IsMarkovKernel κ]
    (hκ : ∀ x, κ x (Set.Iic (x + 1)) = 1) (x : ℕ) :
    ∀ n, κ.pathKernel x {w : ℕ → ℕ | w n ≤ x + n} = 1 := by
  intro n
  induction n generalizing x with
  | zero =>
    have hmeas : MeasurableSet {w : ℕ → ℕ | w 0 = x} := by
      have h : Measurable (fun w : ℕ → ℕ => w 0) := measurable_pi_apply 0
      exact h (measurableSet_singleton x)
    have h0 : ∀ᵐ w ∂κ.pathKernel x, w 0 = x :=
      Kallenberg.Internal.Markov.ae_pathKernel_zero (κ := κ) (measurableSet_singleton x)
    have hzero : κ.pathKernel x {w : ℕ → ℕ | w 0 = x}ᶜ = 0 := by
      simpa only [ae_iff, Set.compl_ofPred] using h0
    have hsum := prob_add_prob_compl (μ := κ.pathKernel x) (s := {w : ℕ → ℕ | w 0 = x}) hmeas
    rw [hzero, add_zero] at hsum
    have hm1 : κ.pathKernel x {w : ℕ → ℕ | w 0 = x} = 1 := hsum
    have hsub : {w : ℕ → ℕ | w 0 = x} ⊆ {w : ℕ → ℕ | w 0 ≤ x + 0} := by
      intro w hw
      simp only [Set.mem_ofPred_eq] at hw ⊢
      rw [hw]; omega
    have hle : κ.pathKernel x {w : ℕ → ℕ | w 0 ≤ x + 0} ≤ 1 := prob_le_one
    exact le_antisymm hle (by rw [← hm1]; exact measure_mono hsub)
  | succ n ih =>
    let B : Set (ℕ → ℕ) := {v : ℕ → ℕ | v n ≤ x + n + 1}
    have hv : Measurable (fun v : ℕ → ℕ => v n) := measurable_pi_apply n
    have hB : MeasurableSet B := measurableSet_nat_le (fun v => v n) hv (x + n + 1)
    have hpre : {w : ℕ → ℕ | w (n + 1) ≤ x + (n + 1)}
        = shiftPath 1 ⁻¹' B := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, B, shiftPath]
      omega
    rw [hpre]
    rw [Kallenberg.Internal.Markov.pathKernel_shiftPath_preimage (κ := κ) x 1 hB]
    rw [pow_one]
    have hmeasIic : MeasurableSet (Set.Iic (x + 1) : Set ℕ) :=
      (Set.to_countable (Set.Iic (x + 1))).measurableSet
    have hae_le : ∀ᵐ y ∂κ x, y ≤ x + 1 := by
      rw [ae_iff]
      change κ x (Set.Iic (x + 1))ᶜ = 0
      rw [measure_compl hmeasIic (measure_ne_top _ _), hκ x, measure_univ, tsub_self]
    have hae_int : ∀ᵐ y ∂κ x, κ.pathKernel y B = 1 := by
      filter_upwards [hae_le] with y hy
      have hsub : {v : ℕ → ℕ | v n ≤ y + n} ⊆ B := by
        intro v hv
        simp only [B, Set.mem_ofPred_eq] at hv ⊢
        omega
      have hm1 := ih y
      have hle : κ.pathKernel y B ≤ 1 := prob_le_one
      exact le_antisymm hle (by rw [← hm1]; exact measure_mono hsub)
    rw [lintegral_congr_ae hae_int]
    simp

/-- Under `pathKernel` for steps bounded by `+1`, almost every path stays below `x + n`. -/
private lemma ae_pathKernel_le {κ : Kernel ℕ ℕ} [IsMarkovKernel κ]
    (hκ : ∀ x, κ x (Set.Iic (x + 1)) = 1) (x : ℕ) :
    ∀ᵐ w ∂κ.pathKernel x, ∀ n, w n ≤ x + n := by
  rw [ae_all_iff]
  intro n
  have hm1 := pathKernel_le_measure hκ x n
  refine ae_iff.2 ?_
  have hv : Measurable (fun v : ℕ → ℕ => v n) := measurable_pi_apply n
  have hmeas : MeasurableSet {w : ℕ → ℕ | w n ≤ x + n} :=
    measurableSet_nat_le (fun v => v n) hv (x + n)
  rw [show {w : ℕ → ℕ | ¬ w n ≤ x + n} = {w : ℕ → ℕ | w n ≤ x + n}ᶜ from rfl,
    measure_compl hmeas (measure_ne_top _ _), hm1, measure_univ, tsub_self]

/-- Under `pathKernel` for steps bounded by `+1`, almost every path stays below `w 0 + n`. -/
private lemma ae_pathKernel_le_zero {κ : Kernel ℕ ℕ} [IsMarkovKernel κ]
    (hκ : ∀ x, κ x (Set.Iic (x + 1)) = 1) (x : ℕ) :
    ∀ᵐ w ∂κ.pathKernel x, ∀ n, w n ≤ w 0 + n := by
  filter_upwards [ae_pathKernel_le hκ x,
    Kallenberg.Internal.Markov.ae_pathKernel_zero (κ := κ) (measurableSet_singleton x)] with w hw hw0
  intro n
  rw [hw0]
  exact hw n

/-- A path kernel that always moves from `x` to `x + 1` has deterministic paths `x + n`. -/
private lemma pathKernel_eq_measure {κ : Kernel ℕ ℕ} [IsMarkovKernel κ]
    (hκ : ∀ x, κ x {x + 1} = 1) (x : ℕ) :
    ∀ n, κ.pathKernel x {w : ℕ → ℕ | w n = x + n} = 1 := by
  intro n
  induction n generalizing x with
  | zero =>
    have hmeas : MeasurableSet {w : ℕ → ℕ | w 0 = x} := by
      have h : Measurable (fun w : ℕ → ℕ => w 0) := measurable_pi_apply 0
      exact h (measurableSet_singleton x)
    have h0 : ∀ᵐ w ∂κ.pathKernel x, w 0 = x :=
      Kallenberg.Internal.Markov.ae_pathKernel_zero (κ := κ) (measurableSet_singleton x)
    have hzero : κ.pathKernel x {w : ℕ → ℕ | w 0 = x}ᶜ = 0 := by
      simpa only [ae_iff, Set.compl_ofPred] using h0
    have hsum := prob_add_prob_compl (μ := κ.pathKernel x) (s := {w : ℕ → ℕ | w 0 = x}) hmeas
    rw [hzero, add_zero] at hsum
    have hm1 : κ.pathKernel x {w : ℕ → ℕ | w 0 = x} = 1 := hsum
    have hsub : {w : ℕ → ℕ | w 0 = x} ⊆ {w : ℕ → ℕ | w 0 = x + 0} := by
      intro w hw
      simp only [Set.mem_ofPred_eq] at hw ⊢
      rw [hw]; omega
    have hle : κ.pathKernel x {w : ℕ → ℕ | w 0 = x + 0} ≤ 1 := prob_le_one
    exact le_antisymm hle (by rw [← hm1]; exact measure_mono hsub)
  | succ n ih =>
    let B : Set (ℕ → ℕ) := {v : ℕ → ℕ | v n = x + n + 1}
    have hv : Measurable (fun v : ℕ → ℕ => v n) := measurable_pi_apply n
    have hB : MeasurableSet B := by
      change MeasurableSet ((fun v : ℕ → ℕ => v n) ⁻¹' {x + n + 1})
      exact hv (measurableSet_singleton (x + n + 1))
    have hpre : {w : ℕ → ℕ | w (n + 1) = x + (n + 1)}
        = shiftPath 1 ⁻¹' B := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, B, shiftPath]
      omega
    rw [hpre]
    rw [Kallenberg.Internal.Markov.pathKernel_shiftPath_preimage (κ := κ) x 1 hB]
    rw [pow_one]
    have hmeas1 : MeasurableSet ({x + 1} : Set ℕ) := measurableSet_singleton (x + 1)
    have hae_eq : ∀ᵐ y ∂κ x, y = x + 1 := by
      have hzero : κ x ({x + 1} : Set ℕ)ᶜ = 0 := by
        rw [measure_compl hmeas1 (measure_ne_top _ _), hκ x, measure_univ, tsub_self]
      rw [ae_iff]
      change κ x ({x + 1} : Set ℕ)ᶜ = 0
      exact hzero
    have hae_int : ∀ᵐ y ∂κ x, κ.pathKernel y B = 1 := by
      filter_upwards [hae_eq] with y hy
      have hB' : B = {v : ℕ → ℕ | v n = y + n} := by
        ext v
        simp only [B, Set.mem_ofPred_eq, hy]
        omega
      rw [hB']
      exact ih y
    rw [lintegral_congr_ae hae_int]
    simp

/-- Under `pathKernel` for deterministic `+1` steps, almost every path is `x + n`. -/
private lemma ae_pathKernel_eq {κ : Kernel ℕ ℕ} [IsMarkovKernel κ]
    (hκ : ∀ x, κ x {x + 1} = 1) (x : ℕ) :
    ∀ᵐ w ∂κ.pathKernel x, ∀ n, w n = x + n := by
  rw [ae_all_iff]
  intro n
  have hm1 := pathKernel_eq_measure hκ x n
  refine ae_iff.2 ?_
  have hv : Measurable (fun v : ℕ → ℕ => v n) := measurable_pi_apply n
  have hmeas : MeasurableSet {w : ℕ → ℕ | w n = x + n} := by
    change MeasurableSet ((fun v : ℕ → ℕ => v n) ⁻¹' {x + n})
    exact hv (measurableSet_singleton (x + n))
  rw [show {w : ℕ → ℕ | ¬ w n = x + n} = {w : ℕ → ℕ | w n = x + n}ᶜ from rfl,
    measure_compl hmeas (measure_ne_top _ _), hm1, measure_univ, tsub_self]

/-- Almost everywhere under a kernel mixture when almost everywhere under each fibre. -/
private lemma ae_bind_of_forall_ae' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → Measure β} (hf : AEMeasurable f μ)
    {p : β → Prop} (hp : MeasurableSet {b | p b}) (h : ∀ a, ∀ᵐ b ∂(f a), p b) :
    ∀ᵐ b ∂(μ.bind f), p b := by
  rw [ae_iff]
  change (μ.bind f) {b | p b}ᶜ = 0
  rw [Measure.bind_apply hp.compl hf]
  have hzero : ∀ a, f a {b | p b}ᶜ = 0 := fun a => by
    have := h a
    rw [ae_iff] at this
    simpa only [Set.compl_ofPred] using this
  simp [hzero]

/-- A property of the first coordinate alone transfers from the first marginal to the product. -/
private lemma ae_fst_prod_of_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {p : α → Prop} (hp : MeasurableSet {a | p a})
    (h : ∀ᵐ a ∂μ, p a) : ∀ᵐ z ∂(μ.prod ν), p z.1 := by
  rw [Measure.ae_prod_iff_ae_ae (p := fun z => p z.1) (hp.preimage measurable_fst)]
  filter_upwards [h] with a ha
  exact Filter.Eventually.of_forall fun _ => ha

/-! ### Divergence of the harmonic series in `ℝ≥0∞` and the `13.4` criterion -/

/-- `ofReal` of the inverse of a natural number is bounded by its `ℝ≥0∞` inverse. -/
private lemma ofReal_inv_natCast_le_inv (m : ℕ) :
    ENNReal.ofReal ((m : ℝ)⁻¹) ≤ ((m : ℝ≥0∞))⁻¹ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    rw [ENNReal.ofReal_inv_of_pos hm0, ENNReal.ofReal_natCast]

/-- The shifted harmonic series diverges in `ℝ≥0∞`. -/
private lemma tsum_inv_nat_add_eq_top (k : ℕ) :
    ∑' n : ℕ, ((n + k : ℕ) : ℝ≥0∞)⁻¹ = ∞ := by
  have hreal : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((n + k : ℕ) : ℝ)⁻¹)
      atTop atTop := by
    have hnn : ∀ n : ℕ, 0 ≤ ((n + k : ℕ) : ℝ)⁻¹ := fun n => inv_nonneg.mpr (Nat.cast_nonneg _)
    refine (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).1 ?_
    intro hs
    have hs' : Summable (fun n : ℕ => (n : ℝ)⁻¹) :=
      (summable_nat_add_iff k).1 hs
    exact Real.not_summable_natCast_inv hs'
  rw [ENNReal.tsum_eq_iSup_nat, iSup_eq_top]
  intro a ha
  obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt ha.ne
  have hev : ∀ᶠ N in atTop, (M : ℝ) ≤ ∑ n ∈ Finset.range N, ((n + k : ℕ) : ℝ)⁻¹ :=
    (tendsto_atTop.1 hreal) (M : ℝ)
  obtain ⟨N, hN⟩ := hev.exists
  refine ⟨N, ?_⟩
  have hsum_le : ∑ n ∈ Finset.range N, ENNReal.ofReal (((n + k : ℕ) : ℝ)⁻¹)
      ≤ ∑ n ∈ Finset.range N, ((n + k : ℕ) : ℝ≥0∞)⁻¹ :=
    Finset.sum_le_sum fun n _ => ofReal_inv_natCast_le_inv (n + k)
  have hsum_ofReal : ∑ n ∈ Finset.range N, ENNReal.ofReal (((n + k : ℕ) : ℝ)⁻¹)
      = ENNReal.ofReal (∑ n ∈ Finset.range N, ((n + k : ℕ) : ℝ)⁻¹) :=
    (ENNReal.ofReal_sum_of_nonneg fun n _ => inv_nonneg.mpr (Nat.cast_nonneg _)).symm
  have hMle : (M : ℝ≥0∞) ≤
      ENNReal.ofReal (∑ n ∈ Finset.range N, ((n + k : ℕ) : ℝ)⁻¹) := by
    rw [← ENNReal.ofReal_natCast M]
    exact ENNReal.ofReal_le_ofReal hN
  calc a < (M : ℝ≥0∞) := hM
    _ ≤ ENNReal.ofReal (∑ n ∈ Finset.range N, ((n + k : ℕ) : ℝ)⁻¹) := hMle
    _ = ∑ n ∈ Finset.range N, ENNReal.ofReal (((n + k : ℕ) : ℝ)⁻¹) := hsum_ofReal.symm
    _ ≤ ∑ n ∈ Finset.range N, ((n + k : ℕ) : ℝ≥0∞)⁻¹ := hsum_le

/-- `13.4`: it suffices to control the inverse rates on the first coordinate under `chainClockLaw`.
-/
private lemma ae_div_eq_top_of_ae_inv_eq_top {α : Kernel ℕ ℕ} {ν : Measure ℕ}
    [IsProbabilityMeasure ν]
    (h : ∀ᵐ p ∂chainClockLaw α ν, ∑' n, (α (p.1 n) Set.univ)⁻¹ = ∞) :
    ∀ᵐ p ∂chainClockLaw α ν,
      ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞ := by
  let μpath : Measure (ℕ → ℕ) := ν.bind α.jumpKernel.pathKernel
  let Qexp : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => expMeasure (1 : ℝ)
  have hCL : chainClockLaw α ν = μpath.prod Qexp := rfl
  have hmeasA : MeasurableSet {p : (ℕ → ℕ) × (ℕ → ℝ) |
      ∑' n, (α (p.1 n) Set.univ)⁻¹ = ∞} := by
    have hterm : ∀ n, Measurable (fun p : (ℕ → ℕ) × (ℕ → ℝ) =>
        (α (p.1 n) Set.univ)⁻¹) := by
      intro n
      have hcomp : Measurable (fun p : (ℕ → ℕ) × (ℕ → ℝ) => p.1 n) :=
        (measurable_pi_apply n).comp measurable_fst
      exact ((α.measurable_coe MeasurableSet.univ).comp hcomp).inv
    exact (Measurable.tsum hterm) (measurableSet_singleton ∞)
  have hA : ∀ᵐ y ∂μpath, ∑' n, (α (y n) Set.univ)⁻¹ = ∞ := by
    have h' := h
    rw [hCL, Measure.ae_prod_iff_ae_ae hmeasA] at h'
    filter_upwards [h'] with y hy
    rw [eventually_const] at hy
    exact hy
  have hmeasB : MeasurableSet {p : (ℕ → ℕ) × (ℕ → ℝ) |
      ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞} := by
    have hterm : ∀ n, Measurable (fun p : (ℕ → ℕ) × (ℕ → ℝ) =>
        ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ) := by
      intro n
      have h1 : Measurable (fun p : (ℕ → ℕ) × (ℕ → ℝ) => p.1 n) :=
        (measurable_pi_apply n).comp measurable_fst
      have h2 : Measurable (fun p : (ℕ → ℕ) × (ℕ → ℝ) => p.2 n) :=
        (measurable_pi_apply n).comp measurable_snd
      exact (h2.ennreal_ofReal).div ((α.measurable_coe MeasurableSet.univ).comp h1)
    exact (Measurable.tsum hterm) (measurableSet_singleton ∞)
  rw [hCL, Measure.ae_prod_iff_ae_ae hmeasB]
  filter_upwards [hA] with y hy
  filter_upwards [ae_exp_tsum_eq_top_iff (fun n => (α (y n) Set.univ)⁻¹)] with g hg
  have hG : ∑' n, ENNReal.ofReal (g n) * (α (y n) Set.univ)⁻¹ = ∞ := hg.mpr hy
  simpa only [ENNReal.div_eq_inv_mul, mul_comm] using hG

/-- If the inverse rates are finite on the first coordinate, so are the clock-weighted sums. -/
private lemma ae_div_ne_top_of_ae_inv_ne_top {α : Kernel ℕ ℕ} {ν : Measure ℕ}
    [IsProbabilityMeasure ν]
    (h : ∀ᵐ p ∂chainClockLaw α ν, ∑' n, (α (p.1 n) Set.univ)⁻¹ ≠ ∞) :
    ∀ᵐ p ∂chainClockLaw α ν,
      ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ ≠ ∞ := by
  let μpath : Measure (ℕ → ℕ) := ν.bind α.jumpKernel.pathKernel
  let Qexp : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => expMeasure (1 : ℝ)
  have hCL : chainClockLaw α ν = μpath.prod Qexp := rfl
  have hmeasA : MeasurableSet {p : (ℕ → ℕ) × (ℕ → ℝ) |
      ∑' n, (α (p.1 n) Set.univ)⁻¹ ≠ ∞} := by
    have hterm : ∀ n, Measurable (fun p : (ℕ → ℕ) × (ℕ → ℝ) =>
        (α (p.1 n) Set.univ)⁻¹) := by
      intro n
      have hcomp : Measurable (fun p : (ℕ → ℕ) × (ℕ → ℝ) => p.1 n) :=
        (measurable_pi_apply n).comp measurable_fst
      exact ((α.measurable_coe MeasurableSet.univ).comp hcomp).inv
    exact (Measurable.tsum hterm) (measurableSet_singleton ∞).compl
  have hA : ∀ᵐ y ∂μpath, ∑' n, (α (y n) Set.univ)⁻¹ ≠ ∞ := by
    have h' := h
    rw [hCL, Measure.ae_prod_iff_ae_ae hmeasA] at h'
    filter_upwards [h'] with y hy
    rw [eventually_const] at hy
    exact hy
  have hmeasB : MeasurableSet {p : (ℕ → ℕ) × (ℕ → ℝ) |
      ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ ≠ ∞} := by
    have hterm : ∀ n, Measurable (fun p : (ℕ → ℕ) × (ℕ → ℝ) =>
        ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ) := by
      intro n
      have h1 : Measurable (fun p : (ℕ → ℕ) × (ℕ → ℝ) => p.1 n) :=
        (measurable_pi_apply n).comp measurable_fst
      have h2 : Measurable (fun p : (ℕ → ℕ) × (ℕ → ℝ) => p.2 n) :=
        (measurable_pi_apply n).comp measurable_snd
      exact (h2.ennreal_ofReal).div ((α.measurable_coe MeasurableSet.univ).comp h1)
    exact (Measurable.tsum hterm) (measurableSet_singleton ∞).compl
  rw [hCL, Measure.ae_prod_iff_ae_ae hmeasB]
  filter_upwards [hA] with y hy
  filter_upwards [ae_exp_tsum_eq_top_iff (fun n => (α (y n) Set.univ)⁻¹)] with g hg
  intro hdiv
  have hdiv' : ∑' n, ENNReal.ofReal (g n) * (α (y n) Set.univ)⁻¹ = ∞ := by
    simpa only [ENNReal.div_eq_inv_mul, mul_comm] using hdiv
  exact hy (hg.mp hdiv')

/-! ### The splitting rate kernel -/

/-- The value of `splittingRate a b` at `n`. -/
private lemma splittingRate_apply (a b : ℝ≥0) (n : ℕ) :
    splittingRate a b n = ((n : ℝ≥0∞) * a) • Measure.dirac (n + 1) +
      ((n : ℝ≥0∞) * b) • Measure.dirac (n - 1) := rfl

/-- The total mass of `splittingRate a b` at `n` is `n (a + b)`. -/
private lemma splittingRate_univ (a b : ℝ≥0) (n : ℕ) :
    splittingRate a b n Set.univ = (n : ℝ≥0∞) * ((a : ℝ≥0∞) + (b : ℝ≥0∞)) := by
  rw [splittingRate_apply]
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  ring

/-- The jump kernel of `splittingRate a b` is supported below `x + 1`. -/
private lemma splittingRate_jumpKernel_le (a b : ℝ≥0) (x : ℕ) :
    (splittingRate a b).jumpKernel x (Set.Iic (x + 1)) = 1 := by
  set α := splittingRate a b with hα_def
  have hB : MeasurableSet (Set.Iic (x + 1) : Set ℕ) :=
    (Set.to_countable (Set.Iic (x + 1))).measurableSet
  have hmem1 : x + 1 ∈ Set.Iic (x + 1 : ℕ) := Set.mem_Iic.2 le_rfl
  have hmem0 : x - 1 ∈ Set.Iic (x + 1 : ℕ) := Set.mem_Iic.2 (by omega)
  have hzero : α x (Set.Iic (x + 1))ᶜ = 0 := by
    rw [hα_def, splittingRate_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.dirac_apply, Measure.dirac_apply]
    have h1 : (Set.Iic (x + 1) : Set ℕ)ᶜ.indicator (1 : ℕ → ℝ≥0∞) (x + 1) = 0 := by
      rw [Set.indicator_of_notMem]
      simp
    have h2 : (Set.Iic (x + 1) : Set ℕ)ᶜ.indicator (1 : ℕ → ℝ≥0∞) (x - 1) = 0 := by
      rw [Set.indicator_of_notMem]
      simp only [Set.mem_compl_iff, Set.mem_Iic, not_le]
      omega
    rw [h1, h2, mul_zero, mul_zero, add_zero]
  by_cases h0 : α x Set.univ = 0
  · have hx : x ∈ (Set.Iic (x + 1) : Set ℕ) := Set.mem_Iic.2 (Nat.le_succ x)
    change (if (α x) Set.univ = 0 ∨ (α x) Set.univ = ∞ then Measure.dirac x
      else ((α x) Set.univ)⁻¹ • α x) (Set.Iic (x + 1)) = 1
    rw [ite_eq_left (Or.inl h0)]
    rw [Measure.dirac_apply' _ hB]
    simp [hx]
  · have htop : α x Set.univ ≠ ∞ := by
      rw [hα_def, splittingRate_univ]
      exact (ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.add_lt_top.mpr ⟨ENNReal.coe_lt_top, ENNReal.coe_lt_top⟩)).ne
    change (if (α x) Set.univ = 0 ∨ (α x) Set.univ = ∞ then Measure.dirac x
      else ((α x) Set.univ)⁻¹ • α x) (Set.Iic (x + 1)) = 1
    rw [ite_eq_right (by simp [h0, htop])]
    rw [Measure.smul_apply, smul_eq_mul]
    have hsum := measure_add_measure_compl (μ := α x) (s := (Set.Iic (x + 1) : Set ℕ)) hB
    rw [hzero, add_zero] at hsum
    rw [hsum, ENNReal.inv_mul_cancel h0 htop]

/-- For any path `y` with `y n ≤ y 0 + n`, the inverse rates of `splittingRate a b` diverge. -/
private lemma splittingRate_tsum_inv_eq_top {a b : ℝ≥0} (y : ℕ → ℕ)
    (hy : ∀ n, y n ≤ y 0 + n) :
    ∑' n : ℕ, ((splittingRate a b) (y n) Set.univ)⁻¹ = ∞ := by
  by_cases h : a + b = 0
  · have hterm : ∀ n, ((splittingRate a b) (y n) Set.univ)⁻¹ = ∞ := by
      intro n
      rw [splittingRate_univ]
      have hc : (a : ℝ≥0∞) + (b : ℝ≥0∞) = 0 := by
        rw [← ENNReal.coe_add, h, ENNReal.coe_zero]
      rw [hc, mul_zero, ENNReal.inv_zero]
    rw [tsum_congr hterm]
    exact ENNReal.tsum_const_eq_top_of_ne_zero ENNReal.top_ne_zero
  · set s : ℝ≥0∞ := (a : ℝ≥0∞) + (b : ℝ≥0∞) with hs_def
    have hs0 : s ≠ 0 := by
      rw [hs_def, ← ENNReal.coe_add]
      intro h0
      exact h ((ENNReal.coe_eq_zero).1 h0)
    have hstop : s ≠ ∞ := by
      rw [hs_def]
      exact (ENNReal.add_lt_top.mpr ⟨ENNReal.coe_lt_top, ENNReal.coe_lt_top⟩).ne
    have hsinv : s⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hstop
    have hle : ∀ n : ℕ, ((y 0 + n : ℕ) : ℝ≥0∞)⁻¹ * s⁻¹
        ≤ ((splittingRate a b) (y n) Set.univ)⁻¹ := by
      intro n
      rw [splittingRate_univ]
      change (((y 0 + n : ℕ) : ℝ≥0∞)⁻¹) * s⁻¹
        ≤ (((y n : ℕ) : ℝ≥0∞) * s)⁻¹
      have hL : (((y 0 + n : ℕ) : ℝ≥0∞)⁻¹) * s⁻¹
          = ((((y 0 + n : ℕ) : ℝ≥0∞) * s))⁻¹ := by
        rw [ENNReal.mul_inv (a := ((y 0 + n : ℕ) : ℝ≥0∞)) (b := s)
          (Or.inr hstop) (Or.inl ENNReal.coe_ne_top)]
      rw [hL]
      exact ENNReal.inv_le_inv.mpr (mul_le_mul_left (by exact_mod_cast hy n) s)
    have hsum_lower : ∑' n : ℕ, (((y 0 + n : ℕ) : ℝ≥0∞)⁻¹ * s⁻¹)
        ≤ ∑' n : ℕ, ((splittingRate a b) (y n) Set.univ)⁻¹ :=
      ENNReal.tsum_le_tsum hle
    have hdiv : ∑' n : ℕ, (((y 0 + n : ℕ) : ℝ≥0∞)⁻¹ * s⁻¹) = ∞ := by
      have hfun : (fun n : ℕ => (((y 0 + n : ℕ) : ℝ≥0∞)⁻¹ * s⁻¹))
          = fun n : ℕ => s⁻¹ * ((n + y 0 : ℕ) : ℝ≥0∞)⁻¹ := by
        funext n
        rw [add_comm (y 0), mul_comm]
      rw [hfun, ENNReal.tsum_mul_left, tsum_inv_nat_add_eq_top (y 0)]
      exact ENNReal.mul_top hsinv
    rw [hdiv] at hsum_lower
    exact le_antisymm le_top hsum_lower

/-- [kallenberg2021], before Theorem 13.16: birth and death processes with rates `n a` and `n b` do
not explode, so there is a pure jump-type Markov process with these rates. -/
theorem exists_hasRateKernel_splittingRate (a b : ℝ≥0) :
    ∃ μ : ℝ≥0 → Kernel ℕ ℕ, HasRateKernel μ (splittingRate a b) := by
  set α := splittingRate a b with hα_def
  have hfin : α.IsPointwiseFinite := by
    intro n
    rw [hα_def, splittingRate_univ]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.coe_lt_top, ENNReal.coe_lt_top⟩)
  have hself : ∀ x, α x {x} = 0 := by
    intro x
    rw [hα_def, splittingRate_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.dirac_apply, Measure.dirac_apply]
    by_cases hx : x = 0
    · subst hx
      simp
    · have h2 : x - 1 ≠ x := by omega
      simp [h2]
  refine (tsum_eq_top_iff_exists_hasRateKernel hfin hself).mp ?_
  intro ν hν
  have : IsProbabilityMeasure ν := hν
  have hκ : ∀ x, α.jumpKernel x (Set.Iic (x + 1)) = 1 :=
    splittingRate_jumpKernel_le a b
  have hmeas_le : MeasurableSet {w : ℕ → ℕ | ∀ n, w n ≤ w 0 + n} := by
    have hEq : {w : ℕ → ℕ | ∀ n, w n ≤ w 0 + n}
        = ⋂ n : ℕ, {w : ℕ → ℕ | w n ≤ w 0 + n} := by ext w; simp
    rw [hEq]
    refine MeasurableSet.iInter fun n => ?_
    have hf : Measurable (fun w : ℕ → ℕ => (w n, w 0)) :=
      (measurable_pi_apply n).prodMk (measurable_pi_apply 0)
    have hset : {w : ℕ → ℕ | w n ≤ w 0 + n}
        = (fun w : ℕ → ℕ => (w n, w 0)) ⁻¹' {q : ℕ × ℕ | q.1 ≤ q.2 + n} := rfl
    rw [hset]
    exact hf (Set.Countable.measurableSet (Set.to_countable _))
  have hchain : ∀ᵐ y ∂(ν.bind α.jumpKernel.pathKernel), ∀ n, y n ≤ y 0 + n := by
    refine ae_bind_of_forall_ae' α.jumpKernel.pathKernel.aemeasurable hmeas_le ?_
    intro x
    exact ae_pathKernel_le_zero hκ x
  have hae_le : ∀ᵐ p ∂chainClockLaw α ν, ∀ n, p.1 n ≤ p.1 0 + n := by
    rw [chainClockLaw]
    exact ae_fst_prod_of_ae hmeas_le hchain
  have hinv : ∀ᵐ p ∂chainClockLaw α ν, ∑' n, (α (p.1 n) Set.univ)⁻¹ = ∞ := by
    filter_upwards [hae_le] with p hp
    have h := splittingRate_tsum_inv_eq_top (a := a) (b := b) (p.1) hp
    simpa [hα_def] using h
  exact ae_div_eq_top_of_ae_inv_eq_top hinv

/-- [kallenberg2021], Proposition 13.5 and the pure birth process: the rate kernel `2^n` explodes.
-/
theorem not_hasRateKernel_of_explosion {α : Kernel ℕ ℕ}
    (hα : ∀ n, α n = (2 : ℝ≥0∞) ^ n • Measure.dirac (n + 1)) : ¬ ∃ μ, HasRateKernel μ α := by
  rintro ⟨μ, hμ⟩
  obtain ⟨hfin, hself, -⟩ := HasRateKernel_properties hμ
  have hcond := (tsum_eq_top_iff_exists_hasRateKernel hfin hself).mpr ⟨μ, hμ⟩
  have h0 := hcond (Measure.dirac 0) inferInstance
  have hαuniv : ∀ n, α n Set.univ = (2 : ℝ≥0∞) ^ n := by
    intro n
    rw [hα n, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  have hαuniv0 : ∀ n, α n Set.univ ≠ 0 := by
    intro n
    rw [hαuniv n]
    exact pow_ne_zero n (by norm_num)
  have hαunivtop : ∀ n, α n Set.univ ≠ ∞ := by
    intro n
    rw [hαuniv n]
    exact ENNReal.pow_lt_top (by norm_num : (2 : ℝ≥0∞) < ∞) |>.ne
  have hjump : ∀ n, α.jumpKernel n = Measure.dirac (n + 1) := by
    intro n
    change (if α n Set.univ = 0 ∨ α n Set.univ = ∞ then Measure.dirac n
      else (α n Set.univ)⁻¹ • α n) = Measure.dirac (n + 1)
    rw [ite_eq_right (by simp [hαuniv0 n, hαunivtop n])]
    have h20 : (2 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have h2t : (2 : ℝ≥0∞) ^ n ≠ ∞ :=
      (ENNReal.pow_lt_top (by norm_num : (2 : ℝ≥0∞) < ∞)).ne
    rw [hαuniv n, hα n, smul_smul, ENNReal.inv_mul_cancel h20 h2t, one_smul]
  have hκ : ∀ x, α.jumpKernel x {x + 1} = 1 := by
    intro x
    rw [hjump x, Measure.dirac_apply]
    simp
  let μpath : Measure (ℕ → ℕ) := (Measure.dirac 0).bind α.jumpKernel.pathKernel
  let Qexp : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => expMeasure (1 : ℝ)
  have hCL : chainClockLaw α (Measure.dirac 0) = μpath.prod Qexp := rfl
  have hμpath : μpath = α.jumpKernel.pathKernel 0 := by
    dsimp only [μpath]
    exact Measure.dirac_bind (Kernel.measurable α.jumpKernel.pathKernel) 0
  have hpath_ae : ∀ᵐ y ∂μpath, ∀ k, y k = k := by
    rw [hμpath]
    filter_upwards [ae_pathKernel_eq hκ 0] with y hy
    intro k
    simpa using hy k
  have hmeas_path : MeasurableSet {w : ℕ → ℕ | ∀ k, w k = k} := by
    have hEq : {w : ℕ → ℕ | ∀ k, w k = k} = ⋂ k : ℕ, {w : ℕ → ℕ | w k = k} := by
      ext w; simp
    rw [hEq]
    refine MeasurableSet.iInter fun k => ?_
    have hk : Measurable (fun w : ℕ → ℕ => w k) := measurable_pi_apply k
    exact hk (measurableSet_singleton k)
  have hprod_path : ∀ᵐ p ∂chainClockLaw α (Measure.dirac 0), ∀ k, p.1 k = k := by
    rw [hCL]
    exact ae_fst_prod_of_ae hmeas_path hpath_ae
  have hsum_ae : ∀ᵐ p ∂chainClockLaw α (Measure.dirac 0),
      ∑' k : ℕ, (α (p.1 k) Set.univ)⁻¹ = 2 := by
    filter_upwards [hprod_path] with p hp
    have hfun : (fun k : ℕ => (α (p.1 k) Set.univ)⁻¹) = fun k => (2⁻¹ : ℝ≥0∞) ^ k := by
      funext k
      rw [hαuniv (p.1 k), hp k, ENNReal.inv_pow]
    rw [hfun]
    exact ENNReal.tsum_geometric_two
  have hne : ∀ᵐ p ∂chainClockLaw α (Measure.dirac 0),
      ∑' k : ℕ, (α (p.1 k) Set.univ)⁻¹ ≠ ∞ := by
    filter_upwards [hsum_ae] with p hp
    rw [hp]
    exact (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  have hnotTop := ae_div_ne_top_of_ae_inv_ne_top hne
  have hfalse : ∀ᵐ p ∂chainClockLaw α (Measure.dirac 0), False :=
    (h0.and hnotTop).mono fun p hp => hp.2 hp.1
  rw [ae_iff] at hfalse
  rw [show {a : (ℕ → ℕ) × (ℕ → ℝ) | ¬ False} = Set.univ by ext; simp] at hfalse
  have hprob : IsProbabilityMeasure (chainClockLaw α (Measure.dirac 0)) := by
    unfold chainClockLaw
    infer_instance
  rw [hprob.measure_univ] at hfalse
  exact one_ne_zero hfalse

/-- Check on two states, the second one absorbing: the chain leaves the first state at rate `c`. -/
theorem hasRateKernel_bool {c : ℝ≥0} {α : Kernel Bool Bool} (h0 : α false = c • Measure.dirac true)
    (h1 : α true = 0) {μ : ℝ≥0 → Kernel Bool Bool} (hμ : HasRateKernel μ α) (t : ℝ≥0) :
    μ t false {false} = ENNReal.ofReal (Real.exp (-(c * t))) ∧ μ t true {true} = 1 := by
  obtain ⟨Q, hQ, hαeq⟩ := hμ
  have hμ' : HasRateKernel μ α := ⟨Q, hQ, hαeq⟩
  have hμ0 : μ 0 = Kernel.id := hQ.isTransitionSemigroup.zero
  let f : Bool → ℝ := ({false} : Set Bool).indicator (fun _ => (1 : ℝ))
  have hf_meas : Measurable f := measurable_of_countable f
  have hf_bdd : ∃ C, ∀ x, |f x| ≤ C := ⟨1, by
    intro x
    by_cases hx : x = false <;> simp [f, hx]⟩
  let U : Bool → ℝ → ℝ := fun x r => ∫ z, f z ∂ μ r.toNNReal x
  have hU_eq : ∀ (x : Bool) (s : ℝ), U x s = (μ s.toNNReal x).real {false} := by
    intro x s
    exact integral_indicator_one (measurableSet_singleton (false : Bool))
  have hU_deriv : ∀ (x : Bool) (tr : ℝ≥0),
      HasDerivWithinAt (U x) (∫ y, (U y (tr : ℝ) - U x (tr : ℝ)) ∂ α x)
        (Set.Ici 0) (tr : ℝ) := by
    intro x tr
    have hd := (hasDerivWithinAt_semigroup hμ' hf_meas hf_bdd x).1 tr
    simpa [U] using hd
  have hint_false (g : Bool → ℝ) :
      ∫ y, g y ∂ α false = (c : ℝ) * g true := by
    rw [h0]
    change ∫ y, g y ∂ ((c : ℝ≥0∞) • Measure.dirac true) = (c : ℝ) * g true
    rw [integral_smul_measure g (c : ℝ≥0∞), integral_dirac, smul_eq_mul]
    simp
  have hint_true (g : Bool → ℝ) :
      ∫ y, g y ∂ α true = 0 := by
    rw [h1]
    simp
  have hU_true_zero : U true 0 = 0 := by
    dsimp only [U]
    rw [show (0 : ℝ).toNNReal = 0 by norm_num, hμ0]
    change ∫ z, f z ∂ Measure.dirac true = 0
    rw [integral_dirac]
    simp [f]
  have hU_true_const : ∀ r : ℝ, 0 ≤ r → U true r = U true 0 := by
    intro r hr
    refine real_const_of_hasDerivWithinAt_Ici (F := U true) ?_ hr
    intro s hs
    let tr : ℝ≥0 := ⟨s, hs⟩
    have hd := hU_deriv true tr
    have hzero : (∫ y, (U y (tr : ℝ) - U true (tr : ℝ)) ∂ α true) = 0 :=
      hint_true (fun y => U y (tr : ℝ) - U true (tr : ℝ))
    have htr : (tr : ℝ) = s := rfl
    rw [hzero, htr] at hd
    exact hd
  have hU_true_zero' : ∀ r : ℝ, 0 ≤ r → U true r = 0 := by
    intro r hr
    rw [hU_true_const r hr, hU_true_zero]
  have hreal_true_zero : (μ t true).real {false} = 0 := by
    have h := hU_eq true (t : ℝ)
    rw [show (t : ℝ).toNNReal = t by simp] at h
    rw [← h, hU_true_zero' (t : ℝ) t.coe_nonneg]
  have hprob_true : IsProbabilityMeasure (μ t true) :=
    (hQ.isTransitionSemigroup.isMarkovKernel t).isProbabilityMeasure true
  have hμtruefalse : μ t true {false} = 0 := by
    have hfin : μ t true {false} ≠ ∞ := measure_ne_top _ _
    have hto : (μ t true {false}).toReal = 0 := by
      rw [← measureReal_def]
      exact hreal_true_zero
    rcases (ENNReal.toReal_eq_zero_iff _).1 hto with h | h
    · exact h
    · exact absurd h hfin
  have hμtruetrue : μ t true {true} = 1 := by
    have hcompl : ({true} : Set Bool) = ({false} : Set Bool)ᶜ := by
      ext b; cases b <;> simp
    have hsum := prob_add_prob_compl (μ := μ t true) (s := ({false} : Set Bool))
      (measurableSet_singleton (false : Bool))
    rw [← hcompl, hμtruefalse, zero_add] at hsum
    exact hsum
  have hU_false_zero : U false 0 = 1 := by
    dsimp only [U]
    rw [show (0 : ℝ).toNNReal = 0 by norm_num, hμ0]
    change ∫ z, f z ∂ Measure.dirac false = 1
    rw [integral_dirac]
    simp [f]
  have hU_false_deriv : ∀ r : ℝ, 0 ≤ r →
      HasDerivWithinAt (U false) (-(c : ℝ) * U false r) (Set.Ici 0) r := by
    intro r hr
    let tr : ℝ≥0 := ⟨r, hr⟩
    have hd := hU_deriv false tr
    have htr : (tr : ℝ) = r := rfl
    have hrhs : (∫ y, (U y (tr : ℝ) - U false (tr : ℝ)) ∂ α false)
        = -(c : ℝ) * U false r := by
      rw [hint_false]
      have htrue0 : U true (tr : ℝ) = 0 := hU_true_zero' (tr : ℝ) tr.coe_nonneg
      rw [htrue0, htr]
      ring
    rw [hrhs, htr] at hd
    exact hd
  have hfalse_real : (μ t false).real {false} = Real.exp (-((c : ℝ) * (t : ℝ))) := by
    have h := eq_exp_neg_mul_of_deriv hU_false_deriv hU_false_zero t.coe_nonneg
    have h' := hU_eq false (t : ℝ)
    rw [show (t : ℝ).toNNReal = t by simp] at h'
    rw [← h', h]
  have hprob_false : IsProbabilityMeasure (μ t false) :=
    (hQ.isTransitionSemigroup.isMarkovKernel t).isProbabilityMeasure false
  have hfalse_enn : μ t false {false} = ENNReal.ofReal (Real.exp (-(c * t))) := by
    have hfin : μ t false {false} ≠ ∞ := measure_ne_top _ _
    have hof : ENNReal.ofReal ((μ t false).real {false}) = μ t false {false} := by
      rw [measureReal_def, ENNReal.ofReal_toReal hfin]
    have hexp : Real.exp (-((c : ℝ) * (t : ℝ))) = Real.exp (-(c * t)) := by
      congr 1
    rw [← hof, hfalse_real, hexp]
  exact ⟨hfalse_enn, hμtruetrue⟩

/-! ### The Poisson rate kernel -/

/-- Under `chainClockLaw` with deterministic `+1` jumps, almost every path is `x + n`. -/
private lemma ae_chainClockLaw_dirac_eq {α : Kernel ℕ ℕ}
    (hκ : ∀ x, α.jumpKernel x {x + 1} = 1) (x : ℕ) :
    ∀ᵐ p ∂chainClockLaw α (Measure.dirac x), ∀ k, p.1 k = x + k := by
  let μpath : Measure (ℕ → ℕ) := (Measure.dirac x).bind α.jumpKernel.pathKernel
  let Qexp : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => expMeasure (1 : ℝ)
  have hCL : chainClockLaw α (Measure.dirac x) = μpath.prod Qexp := rfl
  have hμpath : μpath = α.jumpKernel.pathKernel x := by
    dsimp only [μpath]
    exact Measure.dirac_bind (Kernel.measurable α.jumpKernel.pathKernel) x
  have hpath_ae : ∀ᵐ y ∂μpath, ∀ k, y k = x + k := by
    rw [hμpath]
    exact ae_pathKernel_eq hκ x
  have hmeas_path : MeasurableSet {w : ℕ → ℕ | ∀ k, w k = x + k} := by
    have hEq : {w : ℕ → ℕ | ∀ k, w k = x + k} = ⋂ k : ℕ, {w : ℕ → ℕ | w k = x + k} := by
      ext w; simp
    rw [hEq]
    refine MeasurableSet.iInter fun k => ?_
    have hk : Measurable (fun w : ℕ → ℕ => w k) := measurable_pi_apply k
    exact hk (measurableSet_singleton (x + k))
  rw [hCL]
  exact ae_fst_prod_of_ae hmeas_path hpath_ae

/-- The backward equation for the real-valued mass of a singleton. -/
private lemma hasDerivWithinAt_real_singleton
    {μ : ℝ≥0 → Kernel ℕ ℕ} {α : Kernel ℕ ℕ} {c : ℝ≥0}
    (hμ : HasRateKernel μ α) (hα : ∀ n, α n = c • Measure.dirac (n + 1)) (j m : ℕ) :
    ∀ r : ℝ, 0 ≤ r → HasDerivWithinAt
      (fun s : ℝ => (μ s.toNNReal m).real {j})
      ((c : ℝ) * ((μ r.toNNReal (m + 1)).real {j} - (μ r.toNNReal m).real {j}))
      (Set.Ici 0) r := by
  let f : ℕ → ℝ := ({j} : Set ℕ).indicator (fun _ => (1 : ℝ))
  have hf_meas : Measurable f := measurable_of_countable f
  have hf_bdd : ∃ C, ∀ x, |f x| ≤ C := ⟨1, by
    intro x
    by_cases hx : x = j <;> simp [f, hx]⟩
  let U : ℕ → ℝ → ℝ := fun m r => ∫ z, f z ∂ μ r.toNNReal m
  have hU_eq : ∀ (m : ℕ) (s : ℝ), U m s = (μ s.toNNReal m).real {j} := by
    intro m s
    exact integral_indicator_one (measurableSet_singleton j)
  have hderiv : ∀ (m : ℕ) (tr : ℝ≥0),
      HasDerivWithinAt (U m) (∫ y, (U y (tr : ℝ) - U m (tr : ℝ)) ∂ α m)
        (Set.Ici 0) (tr : ℝ) := by
    intro m tr
    have hd := (hasDerivWithinAt_semigroup hμ hf_meas hf_bdd m).1 tr
    simpa [U] using hd
  intro r hr
  let tr : ℝ≥0 := ⟨r, hr⟩
  have htr : (tr : ℝ) = r := rfl
  have htr_to : (tr : ℝ).toNNReal = tr := Real.toNNReal_coe
  have hd := hderiv m tr
  have hint : (∫ y, (U y (tr : ℝ) - U m (tr : ℝ)) ∂ α m)
      = (c : ℝ) * (U (m + 1) (tr : ℝ) - U m (tr : ℝ)) := by
    rw [hα m]
    change ∫ y, (U y (tr : ℝ) - U m (tr : ℝ)) ∂ ((c : ℝ≥0∞) • Measure.dirac (m + 1))
      = (c : ℝ) * (U (m + 1) (tr : ℝ) - U m (tr : ℝ))
    rw [integral_smul_measure, integral_dirac, smul_eq_mul]
    simp
  have hrhs : (c : ℝ) * (U (m + 1) (tr : ℝ) - U m (tr : ℝ))
      = (c : ℝ) * ((μ r.toNNReal (m + 1)).real {j} - (μ r.toNNReal m).real {j}) := by
    rw [← htr]
    rw [hU_eq (m + 1) (tr : ℝ), hU_eq m (tr : ℝ), htr_to]
  have hfun : U m = fun s : ℝ => (μ s.toNNReal m).real {j} := by
    funext s
    exact hU_eq m s
  rw [hint, hrhs] at hd
  rw [hfun] at hd
  exact hd

/-- For the Poisson rate kernel with `c > 0`, the process cannot go below its starting state. -/
private lemma poisson_zero_below {c : ℝ≥0} {α : Kernel ℕ ℕ}
    (hα : ∀ n, α n = c • Measure.dirac (n + 1)) (hc : 0 < c)
    {μ : ℝ≥0 → Kernel ℕ ℕ} (hμ : HasRateKernel μ α)
    (t : ℝ≥0) (n j : ℕ) (hjn : j < n) : μ t n {j} = 0 := by
  obtain ⟨Q, hQ, hαeq⟩ := hμ
  have hμ' : HasRateKernel μ α := ⟨Q, hQ, hαeq⟩
  have huniv : ∀ x, α x Set.univ = (c : ℝ≥0∞) := by
    intro x
    rw [hα x]
    change ((c : ℝ≥0∞) • Measure.dirac (x + 1)) Set.univ = (c : ℝ≥0∞)
    rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  have hjump : ∀ x, α.jumpKernel x = Measure.dirac (x + 1) := by
    intro x
    have hcx0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (ne_of_gt hc)
    have hcxtop : (c : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
    change (if α x Set.univ = 0 ∨ α x Set.univ = ∞ then Measure.dirac x
      else (α x Set.univ)⁻¹ • α x) = Measure.dirac (x + 1)
    rw [ite_eq_right (by simp [huniv x, hcx0, hcxtop])]
    rw [huniv x, hα x]
    change ((c : ℝ≥0∞)⁻¹ • ((c : ℝ≥0∞) • Measure.dirac (x + 1))) = Measure.dirac (x + 1)
    rw [smul_smul, ENNReal.inv_mul_cancel hcx0 hcxtop, one_smul]
  have hκ : ∀ x, α.jumpKernel x {x + 1} = 1 := by
    intro x
    rw [hjump x, Measure.dirac_apply]
    simp
  have hae_eq : ∀ᵐ p ∂chainClockLaw α (Measure.dirac n), ∀ k, p.1 k = n + k :=
    ae_chainClockLaw_dirac_eq hκ n
  have hae_ge : ∀ᵐ p ∂chainClockLaw α (Measure.dirac n), n ≤ clockPath α p.1 p.2 t := by
    filter_upwards [hae_eq] with p hp
    dsimp only [clockPath]
    have hm := hp (sSup {k : ℕ | holdingSum α p.1 p.2 k ≤ (t : ℝ≥0∞)})
    rw [hm]
    omega
  have hmeas_clock : Measurable fun p : (ℕ → ℕ) × (ℕ → ℝ) =>
      fun s : ℝ≥0 => clockPath α p.1 p.2 s :=
    measurable_pi_iff.2 fun s => measurable_clockPath_coord α s
  have hRaw := raw_path_law_determined hμ' hQ n
  have hzero : ((chainClockLaw α (Measure.dirac n)).map
      (fun p : (ℕ → ℕ) × (ℕ → ℝ) => fun s : ℝ≥0 => clockPath α p.1 p.2 s))
      {x : ℝ≥0 → ℕ | x t = j} = 0 := by
    have hcoord : Measurable (fun x : ℝ≥0 → ℕ => x t) := measurable_pi_apply t
    rw [show {x : ℝ≥0 → ℕ | x t = j} = (fun x : ℝ≥0 → ℕ => x t) ⁻¹' {j} from rfl,
      Measure.map_apply hmeas_clock (hcoord (measurableSet_singleton j))]
    have hzero_ae : ∀ᵐ p ∂chainClockLaw α (Measure.dirac n),
        clockPath α p.1 p.2 t ≠ j := by
      filter_upwards [hae_ge] with p hp
      omega
    rw [ae_iff] at hzero_ae
    have hset : ((fun p : (ℕ → ℕ) × (ℕ → ℝ) => fun s : ℝ≥0 => clockPath α p.1 p.2 s) ⁻¹'
        ((fun x : ℝ≥0 → ℕ => x t) ⁻¹' {j})) =
        {a : (ℕ → ℕ) × (ℕ → ℝ) | clockPath α a.1 a.2 t = j} := by
      ext a; simp
    rw [hset]
    simpa only [not_ne_iff] using hzero_ae
  have hlaw : IsPathLaw (fun s t' => μ (t' - s)) (Measure.dirac n) ((Q n).map Subtype.val) :=
    hQ.isPathLaw n
  have hmap_t : ((Q n).map Subtype.val).map (fun x : ℝ≥0 → ℕ => x t) = μ t n := by
    have : IsProbabilityMeasure ((Q n).map Subtype.val) := hlaw.isProbabilityMeasure
    have hmap_bot : ((Q n).map Subtype.val).map (fun x : ℝ≥0 → ℕ => x 0) = Measure.dirac n := by
      simpa using hlaw.map_bot
    rw [Kallenberg.Internal.Markov.map_eq_bind_initial hlaw.hasTransitionKernels t, hmap_bot]
    exact Measure.dirac_bind (Kernel.measurable (μ t)) n
  have hcoord : Measurable (fun x : ℝ≥0 → ℕ => x t) := measurable_pi_apply t
  rw [← hmap_t, Measure.map_apply hcoord (measurableSet_singleton j), hRaw]
  exact hzero

/-- For the Poisson rate kernel with `c > 0`, the transition masses solve the backward equations. -/
private lemma real_singleton_poisson {c : ℝ≥0} {α : Kernel ℕ ℕ}
    (hα : ∀ n, α n = c • Measure.dirac (n + 1))
    {μ : ℝ≥0 → Kernel ℕ ℕ} (hμ : HasRateKernel μ α)
    (hzero_below : ∀ (t : ℝ≥0) (n j : ℕ), j < n → μ t n {j} = 0)
    (t : ℝ≥0) (n j : ℕ) (hnj : n ≤ j) :
    (μ t n).real {j} =
      Real.exp (-((c : ℝ) * (t : ℝ))) * ((c : ℝ) * (t : ℝ)) ^ (j - n) /
        ((Nat.factorial (j - n) : ℕ) : ℝ) := by
  obtain ⟨Q, hQ, hαeq⟩ := hμ
  have hμ' : HasRateKernel μ α := ⟨Q, hQ, hαeq⟩
  have hμ0 : μ 0 = Kernel.id := hQ.isTransitionSemigroup.zero
  let U : ℕ → ℝ → ℝ := fun m r => (μ r.toNNReal m).real {j}
  have hU_deriv : ∀ m : ℕ, ∀ r : ℝ, 0 ≤ r →
      HasDerivWithinAt (U m) ((c : ℝ) * (U (m + 1) r - U m r)) (Set.Ici 0) r := by
    intro m r hr
    exact hasDerivWithinAt_real_singleton hμ' hα j m r hr
  have hU0_eq (m : ℕ) : U m 0 = if m = j then 1 else 0 := by
    dsimp only [U]
    rw [show (0 : ℝ).toNNReal = 0 by norm_num, hμ0]
    change (Measure.dirac m).real {j} = if m = j then 1 else 0
    rw [measureReal_def, Measure.dirac_apply]
    by_cases hmj : m = j
    · subst hmj
      simp
    · simp [hmj]
  have hmain : ∀ k : ℕ, ∀ m : ℕ, m + k = j → ∀ r : ℝ, 0 ≤ r →
      U m r = Real.exp (-((c : ℝ) * r)) * ((c : ℝ) * r) ^ k /
        ((Nat.factorial k : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro m hm r hr
      have hmj : m = j := by omega
      have hzero_next : ∀ s : ℝ, 0 ≤ s → U (m + 1) s = 0 := by
        intro s hs
        dsimp only [U]
        have h := hzero_below s.toNNReal (m + 1) j (by omega)
        rw [measureReal_def, h]
        simp
      have hUderiv : ∀ s : ℝ, 0 ≤ s →
          HasDerivWithinAt (U m) (-(c : ℝ) * U m s) (Set.Ici 0) s := by
        intro s hs
        have hd := hU_deriv m s hs
        have hrhs : (c : ℝ) * (U (m + 1) s - U m s) = -(c : ℝ) * U m s := by
          rw [hzero_next s hs]
          ring
        rw [hrhs] at hd
        exact hd
      have hU0 : U m 0 = 1 := by
        rw [hU0_eq m]
        simp [hmj]
      have hsol := eq_exp_neg_mul_of_deriv hUderiv hU0 hr
      simpa [Nat.factorial] using hsol
    | succ k ih =>
      intro m hm r hr
      have hm1 : (m + 1) + k = j := by omega
      let cR : ℝ := (c : ℝ)
      let E : ℝ → ℝ := fun s => Real.exp (-(cR * s)) * (cR * s) ^ (k + 1) /
        ((Nat.factorial (k + 1) : ℕ) : ℝ)
      have hE_deriv : ∀ s : ℝ, HasDerivAt E
          (-cR * E s + cR * (Real.exp (-(cR * s)) * (cR * s) ^ k /
            ((Nat.factorial k : ℕ) : ℝ))) s := by
        intro s
        simpa [E, cR] using hasDerivAt_poisson_term cR k s
      have hD_deriv : ∀ s : ℝ, 0 ≤ s →
          HasDerivWithinAt (fun x : ℝ => U m x - E x) (-cR * (U m s - E s)) (Set.Ici 0) s := by
        intro s hs
        have hUm := hU_deriv m s hs
        have hE : HasDerivWithinAt E (-cR * E s + cR * (Real.exp (-(cR * s)) * (cR * s) ^ k / ((Nat.factorial k : ℕ) : ℝ))) (Set.Ici 0) s := (hE_deriv s).hasDerivWithinAt (s := Set.Ici 0)
        have hE' : HasDerivWithinAt E (-cR * E s + cR * U (m + 1) s) (Set.Ici 0) s := by
          have hstep_s := ih (m + 1) hm1 s hs
          have hEq : Real.exp (-(cR * s)) * (cR * s) ^ k / ((Nat.factorial k : ℕ) : ℝ) =
              U (m + 1) s := by
            rw [hstep_s]
          rwa [hEq] at hE
        have hsub := hUm.sub hE'
        convert hsub using 1
        ring
      have hD0 : (fun x : ℝ => U m x - E x) 0 = 0 := by
        have hmj : m ≠ j := by omega
        have hUm0 : U m 0 = 0 := by
          rw [hU0_eq m]
          simp [hmj]
        have hE0 : E 0 = 0 := by
          simp [E]
        simp [hUm0, hE0]
      have hzeroD := eq_zero_of_deriv_neg_mul hD_deriv hD0 hr
      have hm_eq : U m r = E r := sub_eq_zero.mp hzeroD
      rw [hm_eq]
  have hk : n + (j - n) = j := by omega
  have h := hmain (j - n) n hk (t : ℝ) t.coe_nonneg
  dsimp only [U] at h
  rw [show (t : ℝ).toNNReal = t by simp] at h
  exact h

/-- Forward direction of the Poisson check, for `c > 0`. -/
private lemma hasRateKernel_poisson_forward_pos {c : ℝ≥0} {α : Kernel ℕ ℕ}
    (hα : ∀ n, α n = c • Measure.dirac (n + 1)) (hc : 0 < c)
    {μ : ℝ≥0 → Kernel ℕ ℕ} (hμ : HasRateKernel μ α) :
    ∀ t n, μ t n = (poissonMeasure (c * t)).map fun k => n + k := by
  obtain ⟨Q, hQ, hαeq⟩ := hμ
  have hμ' : HasRateKernel μ α := ⟨Q, hQ, hαeq⟩
  have hzero_below := poisson_zero_below hα hc hμ'
  intro t n
  refine Measure.ext_of_singleton fun j => ?_
  by_cases hjn : j < n
  · have hL : μ t n {j} = 0 := hzero_below t n j hjn
    have hR : ((poissonMeasure (c * t)).map fun k => n + k) {j} = 0 := by
      have hm : Measurable (fun k : ℕ => n + k) := measurable_of_countable _
      rw [Measure.map_apply hm (measurableSet_singleton j)]
      have hempty : (fun k : ℕ => n + k) ⁻¹' {j} = (∅ : Set ℕ) := by
        ext k
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        omega
      rw [hempty, measure_empty]
    rw [hL, hR]
  · have hnj : n ≤ j := le_of_not_gt hjn
    have hprob : IsProbabilityMeasure (μ t n) :=
      (hQ.isTransitionSemigroup.isMarkovKernel t).isProbabilityMeasure n
    have hL : μ t n {j} = ENNReal.ofReal
        (Real.exp (-((c : ℝ) * (t : ℝ))) * ((c : ℝ) * (t : ℝ)) ^ (j - n) /
          ((Nat.factorial (j - n) : ℕ) : ℝ)) := by
      have hfin : μ t n {j} ≠ ∞ := measure_ne_top _ _
      have hreal := real_singleton_poisson hα hμ' hzero_below t n j hnj
      have hto : ((μ t n) {j}).toReal = (μ t n).real {j} := (measureReal_def _ _).symm
      rw [← ENNReal.ofReal_toReal hfin, hto, hreal]
    have hR : ((poissonMeasure (c * t)).map fun k => n + k) {j} = ENNReal.ofReal
        (Real.exp (-((c : ℝ) * (t : ℝ))) * ((c : ℝ) * (t : ℝ)) ^ (j - n) /
          ((Nat.factorial (j - n) : ℕ) : ℝ)) := by
      have hm : Measurable (fun k : ℕ => n + k) := measurable_of_countable _
      rw [Measure.map_apply hm (measurableSet_singleton j)]
      have hpre : (fun k : ℕ => n + k) ⁻¹' {j} = {j - n} := by
        ext k
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        omega
      rw [hpre, poissonMeasure_singleton]
      congr 1
    rw [hL, hR]

/-- The Poisson law of parameter `0` is the Dirac mass at `0`. -/
private lemma poissonMeasure_zero : poissonMeasure (0 : ℝ≥0) = Measure.dirac (0 : ℕ) := by
  refine Measure.ext_of_singleton fun a => ?_
  rw [poissonMeasure, Measure.sum_smul_dirac_singleton]
  by_cases ha : a = 0
  · subst ha
    simp
  · have hapos : 0 < a := Nat.pos_of_ne_zero ha
    have h0c : ((0 : ℝ≥0) : ℝ) = 0 := by norm_num
    rw [h0c, zero_pow ha]
    simp [ha]

/-- Forward direction of the Poisson check when `c = 0`. -/
private lemma hasRateKernel_poisson_forward_zero {α : Kernel ℕ ℕ}
    (hα : ∀ n, α n = (0 : ℝ≥0) • Measure.dirac (n + 1))
    {μ : ℝ≥0 → Kernel ℕ ℕ} (hμ : HasRateKernel μ α) :
    ∀ t n, μ t n = (poissonMeasure (0 * t)).map fun k => n + k := by
  have hα0 : α = 0 := by
    refine Kernel.ext fun n => ?_
    rw [hα n, zero_smul]
    rfl
  have hid : HasRateKernel (fun _ : ℝ≥0 => (Kernel.id : Kernel ℕ ℕ)) α := by
    rw [hα0]
    exact hasRateKernel_id
  have heq : μ = fun _ : ℝ≥0 => Kernel.id := HasRateKernel_semigroup_unique hμ hid
  intro t n
  rw [heq]
  change Measure.dirac n = (poissonMeasure (0 * t)).map fun k => n + k
  rw [show (0 : ℝ≥0) * t = 0 by simp, poissonMeasure_zero, Measure.map_dirac]
  simp

/-- Forward direction of the Poisson check for every `c`. -/
private lemma hasRateKernel_poisson_forward {c : ℝ≥0} {α : Kernel ℕ ℕ}
    (hα : ∀ n, α n = c • Measure.dirac (n + 1))
    {μ : ℝ≥0 → Kernel ℕ ℕ} (hμ : HasRateKernel μ α) :
    ∀ t n, μ t n = (poissonMeasure (c * t)).map fun k => n + k := by
  by_cases hc : c = 0
  · subst hc
    exact hasRateKernel_poisson_forward_zero hα hμ
  · exact hasRateKernel_poisson_forward_pos hα (lt_of_le_of_ne (zero_le (a := c)) (Ne.symm hc)) hμ

/-- Backward direction of the Poisson check. -/
private lemma hasRateKernel_poisson_backward {c : ℝ≥0} {α : Kernel ℕ ℕ}
    (hα : ∀ n, α n = c • Measure.dirac (n + 1))
    {μ : ℝ≥0 → Kernel ℕ ℕ}
    (hμ : ∀ t n, μ t n = (poissonMeasure (c * t)).map fun k => n + k) :
    HasRateKernel μ α := by
  have huniv : ∀ n, α n Set.univ = (c : ℝ≥0∞) := by
    intro n
    rw [hα n]
    change ((c : ℝ≥0∞) • Measure.dirac (n + 1)) Set.univ = (c : ℝ≥0∞)
    rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  have hfin : α.IsPointwiseFinite := fun n => by
    rw [huniv n]
    exact ENNReal.coe_lt_top
  have hself : ∀ x, α x {x} = 0 := by
    intro x
    rw [hα x]
    change ((c : ℝ≥0∞) • Measure.dirac (x + 1)) {x} = 0
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
    simp
  have hcond : ∀ ν : Measure ℕ, IsProbabilityMeasure ν →
      ∀ᵐ p ∂chainClockLaw α ν,
        ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞ := by
    intro ν hν
    have : IsProbabilityMeasure ν := hν
    have hinv : ∀ᵐ p ∂chainClockLaw α ν, ∑' n, (α (p.1 n) Set.univ)⁻¹ = ∞ := by
      apply Filter.Eventually.of_forall
      intro p
      have hterm : ∀ n, (α (p.1 n) Set.univ)⁻¹ = (c : ℝ≥0∞)⁻¹ := by
        intro n
        rw [huniv (p.1 n)]
      rw [tsum_congr hterm]
      exact ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top)
    exact ae_div_eq_top_of_ae_inv_eq_top hinv
  obtain ⟨μ', hμ'⟩ := (tsum_eq_top_iff_exists_hasRateKernel hfin hself).mp hcond
  have hμeq : μ' = μ := by
    funext t
    refine Kernel.ext fun n => ?_
    rw [hasRateKernel_poisson_forward hα hμ' t n, hμ t n]
  rw [← hμeq]
  exact hμ'

/-- Check on the Poisson process of rate `c`: with the rate kernel `c δ_{n+1}` at `n`, the kernels
are the translated Poisson laws. -/
theorem hasRateKernel_poisson {c : ℝ≥0} {α : Kernel ℕ ℕ} (hα : ∀ n, α n = c • Measure.dirac (n + 1))
    {μ : ℝ≥0 → Kernel ℕ ℕ} :
    HasRateKernel μ α ↔ ∀ t n, μ t n = (poissonMeasure (c * t)).map fun k => n + k :=
  ⟨hasRateKernel_poisson_forward hα, hasRateKernel_poisson_backward hα⟩

end Kallenberg.Internal.JumpProcess
