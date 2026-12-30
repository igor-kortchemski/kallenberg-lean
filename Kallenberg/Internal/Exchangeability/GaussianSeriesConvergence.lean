/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.RotatableGaussianMoments
public import Kallenberg.Internal.Exchangeability.RotatableJointSums
public import Kallenberg.Process.Independence
public import Kallenberg.Internal.LimitTheorems.ThreeSeries
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.PSeries

/-! # Auxiliary results

Convergence of the Gaussian series, and divergence without the centering term.

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.RotatableArrays`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Exchangeability

section SeparateConst

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- A nonnegative real series whose partial sums converge has summable terms. -/
private lemma summable_of_tendsto_sum_range_nonneg {f : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n) {x : ℝ}
    (h : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 x)) :
    Summable f := by
  have hmono : Monotone fun n : ℕ => ∑ i ∈ Finset.range n, f i := by
    intro a b hab
    exact Finset.sum_mono_set_of_nonneg hf (Finset.range_mono hab)
  refine summable_of_sum_range_le (c := x) hf fun n => ?_
  refine ge_of_tendsto_of_frequently h ?_
  exact Filter.frequently_atTop.2 fun m =>
    ⟨max m n, le_max_left m n, hmono (le_max_right m n)⟩

/-- The set of coefficient pairs `(σ, α)` with `∑ α k² < ∞` is measurable. -/
private lemma measurableSet_summable_sq_coeff :
    MeasurableSet {c : ℝ × (ℕ → ℝ) | Summable fun k => c.2 k ^ 2} := by
  have hset : {c : ℝ × (ℕ → ℝ) | Summable fun k => c.2 k ^ 2} =
      {c | ∃ x, Tendsto (fun n => ∑ k ∈ Finset.range n, c.2 k ^ 2) atTop (𝓝 x)} := by
    ext c
    constructor
    · intro hc
      exact ⟨∑' k, c.2 k ^ 2, (Summable.hasSum_iff_tendsto_nat hc).mp hc.hasSum⟩
    · rintro ⟨x, hx⟩
      exact summable_of_tendsto_sum_range_nonneg (fun k => sq_nonneg (c.2 k)) hx
  rw [hset]
  refine measurableSet_exists_tendsto (l := atTop) (γ := ℝ) (β := ℝ × (ℕ → ℝ)) ?_
  intro n
  refine Finset.measurable_sum _ fun k _ => ?_
  exact ((measurable_pi_apply k).comp measurable_snd).pow_const 2

/-- Step for [kallenberg2021], Theorem 28.19 (i): the partial sums of `c k * ξ k i * η k j` converge
almost surely for independent standard Gaussian arrays `ξ`, `η` and constants `c` with `∑ c k² < ∞`.
-/
theorem ae_exists_tendsto_sum_mul_of_summable_sq
    {ξ η : ℕ → ℕ → Ω → ℝ}
    (hstd : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ => ξ t.1 t.2) (fun t : ℕ × ℕ => η t.1 t.2)) P)
    (c : ℕ → ℝ) (hc : Summable fun k => c k ^ 2) (i j : ℕ) :
    ∀ᵐ ω ∂P, ∃ x, Tendsto (fun n => ∑ k ∈ Finset.range n, c k * ξ k i ω * η k j ω)
      atTop (𝓝 x) := by
  have : IsProbabilityMeasure P := (hstd.hasLaw (Sum.inl (0, 0))).isProbabilityMeasure
  let Z : ℕ ⊕ ℕ → Ω → ℝ := fun s =>
    match s with
    | Sum.inl k => ξ k i
    | Sum.inr k => η k j
  have hZ : iIndepFun Z P := by
    let g : ℕ ⊕ ℕ → (ℕ × ℕ) ⊕ (ℕ × ℕ) := fun s =>
      match s with
      | Sum.inl k => Sum.inl (k, i)
      | Sum.inr k => Sum.inr (k, j)
    have hg : Function.Injective g := by
      intro a b hab
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          simp [g] at hab
          exact congrArg Sum.inl hab
        | inr b => simp [g] at hab
      | inr a =>
        cases b with
        | inl b => simp [g] at hab
        | inr b =>
          simp [g] at hab
          exact congrArg Sum.inr hab
    have h := hstd.iIndepFun.precomp hg
    have hZeq : (fun s => (Sum.elim (fun t : ℕ × ℕ => ξ t.1 t.2)
        (fun t : ℕ × ℕ => η t.1 t.2)) (g s)) = Z := by
      funext s
      cases s <;> rfl
    rwa [hZeq] at h
  let mZ : (ℕ ⊕ ℕ) → MeasurableSpace Ω := fun t =>
    MeasurableSpace.comap (Z t) (inferInstance : MeasurableSpace ℝ)
  have hmZ : iIndep mZ P :=
    (iIndepFun_iff_iIndep (fun _ : ℕ ⊕ ℕ => (inferInstance : MeasurableSpace ℝ)) Z P).mp hZ
  let B : ℕ → Set (ℕ ⊕ ℕ) := fun k => {Sum.inl k, Sum.inr k}
  have hB : ∀ k l, k ≠ l → Disjoint (B k) (B l) := by
    intro k l hkl
    rw [Set.disjoint_left]
    intro x hx hy
    simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with h | h <;> simp_all
  have hle : ∀ t, mZ t ≤ m := by
    intro t
    cases t with
    | inl k => exact (hstd.measurable (Sum.inl (k, i))).comap_le
    | inr k => exact (hstd.measurable (Sum.inr (k, j))).comap_le
  have hblock := hmZ.biSup_of_pairwiseDisjoint hle B hB
  have hprod_le : ∀ k, MeasurableSpace.comap
      (fun ω => Z (Sum.inl k) ω * Z (Sum.inr k) ω) (inferInstance : MeasurableSpace ℝ) ≤
      ⨆ t ∈ B k, mZ t := by
    intro k
    have h1 : Measurable[⨆ t ∈ B k, mZ t] (Z (Sum.inl k)) := by
      have hle1 : mZ (Sum.inl k) ≤ ⨆ t ∈ B k, mZ t :=
        le_iSup₂ (f := fun t (_ : t ∈ B k) => mZ t) (Sum.inl k) (by simp [B])
      exact (measurable_iff_comap_le.mpr le_rfl : Measurable[mZ (Sum.inl k)] (Z (Sum.inl k))).mono
        hle1 le_rfl
    have h2 : Measurable[⨆ t ∈ B k, mZ t] (Z (Sum.inr k)) := by
      have hle2 : mZ (Sum.inr k) ≤ ⨆ t ∈ B k, mZ t :=
        le_iSup₂ (f := fun t (_ : t ∈ B k) => mZ t) (Sum.inr k) (by simp [B])
      exact (measurable_iff_comap_le.mpr le_rfl : Measurable[mZ (Sum.inr k)] (Z (Sum.inr k))).mono
        hle2 le_rfl
    exact (h1.mul h2).comap_le
  have hIprod : iIndep (fun k => MeasurableSpace.comap
      (fun ω => Z (Sum.inl k) ω * Z (Sum.inr k) ω) (inferInstance : MeasurableSpace ℝ)) P :=
    iIndep_of_iIndep_of_le hblock hprod_le
  have hprod : iIndepFun (fun k : ℕ => fun ω => Z (Sum.inl k) ω * Z (Sum.inr k) ω) P :=
    (iIndepFun_iff_iIndep (fun _ : ℕ => (inferInstance : MeasurableSpace ℝ))
      (fun k : ℕ => fun ω => Z (Sum.inl k) ω * Z (Sum.inr k) ω) P).mpr hIprod
  let Y : ℕ → Ω → ℝ := fun k ω => c k * ξ k i ω * η k j ω
  have hYeq : Y = fun k => (fun x : ℝ => c k * x) ∘ (fun ω => Z (Sum.inl k) ω * Z (Sum.inr k) ω) := by
    funext k ω
    simp [Y, Z, mul_assoc]
  have hYind : iIndepFun Y P := by
    rw [hYeq]
    exact hprod.comp _ fun k => measurable_const.mul measurable_id
  have hYmeas : ∀ k, Measurable (Y k) := by
    intro k
    have h1 : Measurable (fun ω => Z (Sum.inl k) ω) := by
      change Measurable (ξ k i)
      exact hstd.measurable (Sum.inl (k, i))
    have h2 : Measurable (fun ω => Z (Sum.inr k) ω) := by
      change Measurable (η k j)
      exact hstd.measurable (Sum.inr (k, j))
    have hm : Measurable (fun ω => c k * (ξ k i ω * η k j ω)) :=
      measurable_const.mul (h1.mul h2)
    simpa [Y, mul_assoc] using hm
  have hYmem : ∀ k, MemLp (Y k) 2 P := by
    intro k
    have hmul : MemLp (fun ω => Z (Sum.inl k) ω * Z (Sum.inr k) ω) 2 P := by
      change MemLp (fun ω => ξ k i ω * η k j ω) 2 P
      exact memLp_mul_of_isStandardGaussianFamily hstd
        (s := Sum.inl (k, i)) (t := Sum.inr (k, j)) (by simp)
    have := hmul.const_mul (c k)
    simpa [Y, Z, mul_assoc] using this
  have hYmean : ∀ k, ∫ ω, Y k ω ∂P = 0 := by
    intro k
    have hind : ξ k i ⟂ᵢ[P] η k j := hstd.iIndepFun.indepFun
      (i := Sum.inl (k, i)) (j := Sum.inr (k, j)) (by simp)
    have hprodzero : ∫ ω, ξ k i ω * η k j ω ∂P = 0 := by
      refine integral_mul_eq_zero_of_indepFun_of_integral_eq_zero hind ?_ ?_ ?_
      · exact (hstd.measurable (Sum.inl (k, i))).aestronglyMeasurable
      · exact (hstd.measurable (Sum.inr (k, j))).aestronglyMeasurable
      · exact integral_eq_zero_of_isStandardGaussianFamily hstd (Sum.inl (k, i))
    have hconst : ∫ ω, c k * (ξ k i ω * η k j ω) ∂P = 0 := by
      rw [integral_const_mul, hprodzero, mul_zero]
    simpa [Y, mul_assoc] using hconst
  have hYvar : ∀ k, variance (Y k) P = c k ^ 2 := by
    intro k
    have hv : variance (fun ω => Z (Sum.inl k) ω * Z (Sum.inr k) ω) P = 1 := by
      change variance (fun ω => ξ k i ω * η k j ω) P = 1
      exact variance_mul_of_isStandardGaussianFamily hstd
        (s := Sum.inl (k, i)) (t := Sum.inr (k, j)) (by simp)
    have h1 : variance (fun ω => c k * (Z (Sum.inl k) ω * Z (Sum.inr k) ω)) P = c k ^ 2 := by
      rw [variance_const_mul, hv, mul_one]
    have hYk : Y k = fun ω => c k * (Z (Sum.inl k) ω * Z (Sum.inr k) ω) := by
      funext ω
      simp [Y, Z, mul_assoc]
    rw [hYk, h1]
  have hsumvar : Summable fun k => variance (Y k) P := by
    convert hc using 1
    funext k
    exact hYvar k
  have hconv := Kallenberg.Internal.LimitTheorems.ThreeSeries.ae_exists_tendsto_sum_of_summable_variance
    (P := P) hYmeas hYind hYmem hYmean hsumvar
  filter_upwards [hconv] with ω hω
  obtain ⟨x, hx⟩ := hω
  refine ⟨x, ?_⟩
  rw [tendsto_atTop'] at hx ⊢
  intro U hU
  obtain ⟨N, hN⟩ := hx U hU
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : N ≤ m := by omega
  exact hN m hm

end SeparateConst

section DivergenceWithoutCentering

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

private lemma summable_one_div_succ_sq :
    Summable fun h : ℕ => (1 / ((h : ℝ) + 1)) ^ 2 := by
  have hbase : Summable fun n : ℕ => 1 / (n : ℝ) ^ 2 :=
    (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
  have hshift : Summable fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    simpa using (_root_.summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr hbase
  refine hshift.congr fun h => ?_
  simp [Nat.cast_add, Nat.cast_one]

/-- The centered square series `∑ (ξ_{hi}² - 1)/(h + 1)` converges almost surely. -/
private lemma ae_exists_tendsto_sum_sq_sub_one_div {ξ : ℕ → ℕ → Ω → ℝ}
    (hξ : IsStandardGaussianFamily (fun t : ℕ × ℕ => ξ t.1 t.2) P) (i : ℕ) :
    ∀ᵐ ω ∂P, ∃ x, Tendsto (fun n => ∑ h ∈ Finset.range n,
      (1 / ((h : ℝ) + 1)) * (ξ h i ω ^ 2 - 1)) atTop (𝓝 x) := by
  have : IsProbabilityMeasure P := (hξ.hasLaw (0, 0)).isProbabilityMeasure
  let Y : ℕ → Ω → ℝ := fun h ω => (1 / ((h : ℝ) + 1)) * (ξ h i ω ^ 2 - 1)
  have hind : iIndepFun (fun h : ℕ => ξ h i) P := by
    let e : ℕ → ℕ × ℕ := fun h => (h, i)
    have he : Function.Injective e := by
      intro a b h
      simpa [e] using h
    exact hξ.iIndepFun.precomp he
  have hYind : iIndepFun Y P := by
    have hcomp : iIndepFun (fun h : ℕ => fun ω => ξ h i ω ^ 2 - 1) P :=
      hind.comp (fun (_ : ℕ) (x : ℝ) => x ^ 2 - 1)
        (fun _ => (measurable_id.pow_const 2).sub_const 1)
    have hcomp2 := hcomp.comp (fun (h : ℕ) (x : ℝ) => (1 / ((h : ℝ) + 1)) * x)
      (fun h => measurable_const.mul measurable_id)
    have hcomp3 : iIndepFun (fun h : ℕ => fun ω =>
        (1 / ((h : ℝ) + 1)) * (ξ h i ω ^ 2 - 1)) P := by
      simpa only [Function.comp_def, one_div] using hcomp2
    simpa [Y] using hcomp3
  have hYmeas : ∀ h, Measurable (Y h) := by
    intro h
    have hsq : Measurable (fun ω => ξ h i ω ^ 2) :=
      (hξ.measurable (h, i)).pow_const 2
    exact measurable_const.mul (hsq.sub_const 1)
  have hYmem : ∀ h, MemLp (Y h) 2 P := by
    intro h
    have hmem : MemLp (fun ω => ξ h i ω ^ 2 - 1) 2 P :=
      (memLp_sq_of_isStandardGaussianFamily hξ (h, i)).sub (memLp_const 1)
    have := hmem.const_mul (1 / ((h : ℝ) + 1))
    simpa [Y] using this
  have hYmean : ∀ h, ∫ ω, Y h ω ∂P = 0 := by
    intro h
    have hsq_int := integrable_sq_of_isStandardGaussianFamily hξ (h, i)
    have hcent : ∫ ω, (ξ h i ω ^ 2 - 1) ∂P = 0 := by
      rw [integral_sub hsq_int (integrable_const 1),
        integral_sq_eq_one_of_isStandardGaussianFamily hξ (h, i)]
      simp
    have h1 : ∫ ω, (1 / ((h : ℝ) + 1)) * (ξ h i ω ^ 2 - 1) ∂P = 0 := by
      rw [integral_const_mul, hcent, mul_zero]
    simpa [Y] using h1
  have hYvar : ∀ h, variance (Y h) P = 2 * (1 / ((h : ℝ) + 1)) ^ 2 := by
    intro h
    have hvar := variance_const_mul (1 / ((h : ℝ) + 1)) (fun ω => ξ h i ω ^ 2 - 1) P
    rw [variance_sq_sub_one_of_isStandardGaussianFamily hξ (h, i)] at hvar
    have hYeq : Y h = fun ω => (1 / ((h : ℝ) + 1)) * (ξ h i ω ^ 2 - 1) := rfl
    rw [hYeq, hvar]
    ring
  have hsumvar : Summable fun h => variance (Y h) P := by
    have hmul := summable_one_div_succ_sq.mul_left 2
    convert hmul using 1
    funext h
    rw [hYvar]
  have hconv := Kallenberg.Internal.LimitTheorems.ThreeSeries.ae_exists_tendsto_sum_of_summable_variance
    (P := P) hYmeas hYind hYmem hYmean hsumvar
  filter_upwards [hconv] with ω hω
  obtain ⟨x, hx⟩ := hω
  refine ⟨x, ?_⟩
  rw [tendsto_atTop'] at hx ⊢
  intro U hU
  obtain ⟨N, hN⟩ := hx U hU
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : N ≤ m := by omega
  exact hN m hm

/-- [kallenberg2021], after Theorem 28.19: without the centering term `δ_{ij} δ_{hk}` the double
series of part (ii) need not converge: for `i = j` and `α_{hk} = δ_{hk} / (h + 1)` the partial sums
tend to infinity, although `∑ α_{hk}² < ∞`. -/
theorem ae_tendsto_atTop_sum_sq_div_of_isStandardGaussianFamily {ξ : ℕ → ℕ → Ω → ℝ}
    (hξ : IsStandardGaussianFamily (fun t : ℕ × ℕ ↦ ξ t.1 t.2) P) (i : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ h ∈ Finset.range n, ∑ k ∈ Finset.range n,
      (if h = k then 1 / ((h : ℝ) + 1) else 0) * (ξ h i ω * ξ k i ω)) atTop atTop := by
  have hconv := ae_exists_tendsto_sum_sq_sub_one_div hξ i
  have hharm : Tendsto (fun n : ℕ => ∑ h ∈ Finset.range n, (1 / ((h : ℝ) + 1) : ℝ))
      atTop atTop := by
    simpa [Nat.cast_add, Nat.cast_one] using Real.tendsto_sum_range_one_div_nat_succ_atTop
  filter_upwards [hconv] with ω hω
  obtain ⟨x, hx⟩ := hω
  have hsum : ∀ n : ℕ,
      ∑ h ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (if h = k then 1 / ((h : ℝ) + 1) else 0) * (ξ h i ω * ξ k i ω)
      = (∑ h ∈ Finset.range n, (1 / ((h : ℝ) + 1)) * (ξ h i ω ^ 2 - 1))
        + ∑ h ∈ Finset.range n, (1 / ((h : ℝ) + 1)) := by
    intro n
    have hin : ∀ h ∈ Finset.range n,
        ∑ k ∈ Finset.range n,
          (if h = k then 1 / ((h : ℝ) + 1) else 0) * (ξ h i ω * ξ k i ω)
        = (1 / ((h : ℝ) + 1)) * (ξ h i ω ^ 2 - 1) + 1 / ((h : ℝ) + 1) := by
      intro h hh
      rw [Finset.sum_eq_single h]
      · simp [sq]
        ring
      · intro k _ hkh
        simp [Ne.symm hkh]
      · intro hnot
        exact absurd hh hnot
    rw [Finset.sum_congr rfl hin, Finset.sum_add_distrib]
  have hlim : Tendsto (fun n : ℕ =>
      (∑ h ∈ Finset.range n, (1 / ((h : ℝ) + 1)) * (ξ h i ω ^ 2 - 1))
        + ∑ h ∈ Finset.range n, (1 / ((h : ℝ) + 1))) atTop atTop :=
    hx.add_atTop hharm
  exact hlim.congr fun n => (hsum n).symm

end DivergenceWithoutCentering

section SeparateGeneral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- [kallenberg2021], Theorem 28.19 (i), the convergence of the series: the partial sums of
`σ ζ_{ij} + ∑_k α_k ξ_{ki} η_{kj}` converge almost surely. -/
theorem exists_ae_tendsto_separateGaussianSum {σ : Ω → ℝ} {α : ℕ → Ω → ℝ}
    {ξ η ζ : ℕ → ℕ → Ω → ℝ} (h : IsSeparateGaussianSystem σ α ξ η ζ P) (i j : ℕ) :
    ∀ᵐ ω ∂P, ∃ x, Tendsto (fun n ↦ separateGaussianSum σ α ξ η ζ n i j ω) atTop (𝓝 x) := by
  let GIdx := (ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ))
  let gauss : GIdx → Ω → ℝ := Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
    (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) (fun t : ℕ × ℕ ↦ ζ t.1 t.2))
  have hG : IsStandardGaussianFamily gauss P := h.isStandardGaussianFamily
  have : IsProbabilityMeasure P := (hG.hasLaw (Sum.inl (0, 0))).isProbabilityMeasure
  let C := ℝ × (ℕ → ℝ)
  let coeff : Ω → C := fun ω => (σ ω, fun k => α k ω)
  let gaussSeq : Ω → (GIdx → ℝ) := fun ω s => gauss s ω
  let Gtype := ((ℕ × ℕ) → ℝ) × (((ℕ × ℕ) → ℝ) × ((ℕ × ℕ) → ℝ))
  let e : Gtype → (GIdx → ℝ) := fun p =>
    Sum.elim p.1 (Sum.elim p.2.1 p.2.2)
  have he : Measurable e := by
    refine measurable_pi_iff.mpr fun s => ?_
    cases s with
    | inl t => exact (measurable_pi_apply t).comp measurable_fst
    | inr s' =>
        cases s' with
        | inl t => exact (measurable_pi_apply t).comp measurable_snd.fst
        | inr t => exact (measurable_pi_apply t).comp measurable_snd.snd
  have hgaussSeq_eq : (fun ω => e (fun t : ℕ × ℕ => ξ t.1 t.2 ω,
      (fun t : ℕ × ℕ => η t.1 t.2 ω, fun t : ℕ × ℕ => ζ t.1 t.2 ω))) = gaussSeq := by
    funext ω s
    cases s with
    | inl t => rfl
    | inr s' =>
        cases s' with
        | inl t => rfl
        | inr t => rfl
  have hind : IndepFun coeff gaussSeq P := by
    have h1 := h.indepFun_coefficients.comp measurable_id he
    have h2 : IndepFun coeff (fun ω => e (fun t : ℕ × ℕ => ξ t.1 t.2 ω,
        (fun t : ℕ × ℕ => η t.1 t.2 ω, fun t : ℕ × ℕ => ζ t.1 t.2 ω))) P := by
      simpa [Function.comp_def, coeff] using h1
    rwa [hgaussSeq_eq] at h2
  have hcoeff_meas : Measurable coeff :=
    h.measurable_noise.prodMk (measurable_pi_iff.mpr h.measurable_coefficient)
  have hgaussSeq_meas : Measurable gaussSeq := by
    refine measurable_pi_iff.mpr fun s => ?_
    cases s with
    | inl t => exact hG.measurable (Sum.inl t)
    | inr s' =>
        cases s' with
        | inl t => exact hG.measurable (Sum.inr (Sum.inl t))
        | inr t => exact hG.measurable (Sum.inr (Sum.inr t))
  let μC := P.map coeff
  let μG := P.map gaussSeq
  have hmap : P.map (fun ω => (coeff ω, gaussSeq ω)) = μC.prod μG :=
    hind.map_prod_eq_prod_map_map hcoeff_meas.aemeasurable hgaussSeq_meas.aemeasurable
  let sepSum : (C × (GIdx → ℝ)) → ℕ → ℝ := fun p n =>
    p.1.1 * p.2 (Sum.inr (Sum.inr (i, j))) +
      ∑ k ∈ Finset.range n,
        p.1.2 k * p.2 (Sum.inl (k, i)) * p.2 (Sum.inr (Sum.inl (k, j)))
  let S : Set (C × (GIdx → ℝ)) :=
    {p | ∃ x : ℝ, Tendsto (fun n => sepSum p n) atTop (𝓝 x)}
  have hcoeff1_meas : Measurable fun p : C × (GIdx → ℝ) => p.1.1 := measurable_fst.fst
  have hcoeff2_meas : Measurable fun p : C × (GIdx → ℝ) => p.1.2 := measurable_fst.snd
  have heval : ∀ s : GIdx, Measurable fun p : C × (GIdx → ℝ) => p.2 s :=
    fun s => (measurable_pi_apply s).comp measurable_snd
  have hcoeff_eval : ∀ k : ℕ, Measurable fun p : C × (GIdx → ℝ) => p.1.2 k :=
    fun k => (measurable_pi_apply k).comp hcoeff2_meas
  have hsep_meas : ∀ n : ℕ, Measurable fun p : C × (GIdx → ℝ) => sepSum p n := by
    intro n
    refine (hcoeff1_meas.mul (heval _)).add ?_
    refine Finset.measurable_sum _ fun k _ => ?_
    exact ((hcoeff_eval k).mul (heval (Sum.inl (k, i)))).mul
      (heval (Sum.inr (Sum.inl (k, j))))
  have hconv_meas : MeasurableSet S :=
    MeasureTheory.measurableSet_exists_tendsto (l := atTop) (f := fun n p => sepSum p n) hsep_meas
  have hconv_meas' : MeasurableSet
      {p : C × (GIdx → ℝ) | ∃ x, Tendsto (fun n => sepSum p n) atTop (𝓝 x)} := hconv_meas
  have hsum_coeff : ∀ᵐ c ∂μC, Summable fun k => c.2 k ^ 2 := by
    rw [show μC = P.map coeff from rfl]
    rw [MeasureTheory.ae_map_iff hcoeff_meas.aemeasurable measurableSet_summable_sq_coeff]
    simpa [coeff] using h.ae_summable
  have hG_std : IsStandardGaussianFamily (fun s (u : GIdx → ℝ) => u s) μG :=
    isStandardGaussianFamily_map_pi hG
  let inel : (ℕ × ℕ) ⊕ (ℕ × ℕ) → GIdx := fun s =>
    match s with
    | Sum.inl t => Sum.inl t
    | Sum.inr t => Sum.inr (Sum.inl t)
  have hinel : Function.Injective inel := by
    intro a b hab
    cases a with
    | inl a =>
        cases b with
        | inl b =>
            simp [inel] at hab
            cases hab
            rfl
        | inr b => simp [inel] at hab
    | inr a =>
        cases b with
        | inl b => simp [inel] at hab
        | inr b =>
            simp [inel] at hab
            cases hab
            rfl
  have hstd2 : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ => fun u : GIdx → ℝ => u (Sum.inl t))
        (fun t : ℕ × ℕ => fun u : GIdx → ℝ => u (Sum.inr (Sum.inl t)))) μG := by
    have h2 := isStandardGaussianFamily_of_injective hG_std hinel
    have hfun : (fun s u => u (inel s)) =
        Sum.elim (fun t : ℕ × ℕ => fun u : GIdx → ℝ => u (Sum.inl t))
          (fun t : ℕ × ℕ => fun u : GIdx → ℝ => u (Sum.inr (Sum.inl t))) := by
      funext s u
      cases s <;> rfl
    rwa [hfun] at h2
  have hG_ae : ∀ c : C, Summable (fun k => c.2 k ^ 2) →
      ∀ᵐ u ∂μG, ∃ x, Tendsto (fun n => sepSum (c, u) n) atTop (𝓝 x) := by
    intro c hc
    have hsum := ae_exists_tendsto_sum_mul_of_summable_sq (P := μG)
      (ξ := fun h k u => u (Sum.inl (h, k)))
      (η := fun h k u => u (Sum.inr (Sum.inl (h, k))))
      hstd2 c.2 hc i j
    filter_upwards [hsum] with u hu
    obtain ⟨x, hx⟩ := hu
    refine ⟨c.1 * u (Sum.inr (Sum.inr (i, j))) + x, ?_⟩
    have hconst := hx.const_add (c.1 * u (Sum.inr (Sum.inr (i, j))))
    simpa [sepSum] using hconst
  have hprod_ae : ∀ᵐ p ∂μC.prod μG,
      ∃ x, Tendsto (fun n => sepSum p n) atTop (𝓝 x) := by
    rw [Measure.ae_prod_iff_ae_ae hconv_meas']
    filter_upwards [hsum_coeff] with c hc
    exact hG_ae c hc
  have hpair_meas : Measurable fun ω => (coeff ω, gaussSeq ω) :=
    hcoeff_meas.prodMk hgaussSeq_meas
  have hprod_ae' : ∀ᵐ p ∂P.map (fun ω => (coeff ω, gaussSeq ω)), p ∈ S := by
    have h := hprod_ae
    rw [← hmap] at h
    simpa [S] using h
  have hback : ∀ᵐ ω ∂P, (coeff ω, gaussSeq ω) ∈ S :=
    (MeasureTheory.ae_map_iff hpair_meas.aemeasurable hconv_meas').mp hprod_ae'
  filter_upwards [hback] with ω hω
  obtain ⟨x, hx⟩ := hω
  refine ⟨x, ?_⟩
  have hconv_eq : (fun n => sepSum (coeff ω, gaussSeq ω) n) =
      (fun n => separateGaussianSum σ α ξ η ζ n i j ω) := by
    funext n
    simp [sepSum, coeff, gaussSeq, gauss, separateGaussianSum]
  rw [hconv_eq] at hx
  exact hx

end SeparateGeneral

section JointGeneral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- [kallenberg2021], Theorem 28.19 (ii) and the remark after it, the convergence of the double
series: the partial sums over the squares `h, k < n` converge almost surely. -/
theorem exists_ae_tendsto_jointGaussianSum {ρ σ σ' : Ω → ℝ} {α : ℕ → ℕ → Ω → ℝ}
    {ξ ζ : ℕ → ℕ → Ω → ℝ} (h : IsJointGaussianSystem ρ σ σ' α ξ ζ P) (i j : ℕ) :
    ∀ᵐ ω ∂P, ∃ x, Tendsto (fun n ↦ jointGaussianSum ρ σ σ' α ξ ζ n i j ω) atTop (𝓝 x) := by
  let GIdx := (ℕ × ℕ) ⊕ (ℕ × ℕ)
  let gauss : GIdx → Ω → ℝ :=
    Sum.elim (fun t : ℕ × ℕ => ξ t.1 t.2) (fun t : ℕ × ℕ => ζ t.1 t.2)
  have hG : IsStandardGaussianFamily gauss P := h.isStandardGaussianFamily
  have : IsProbabilityMeasure P := (hG.hasLaw (Sum.inl (0, 0))).isProbabilityMeasure
  let C := ℝ × ℝ × ℝ × ((ℕ × ℕ) → ℝ)
  let coeff : Ω → C := fun ω => (ρ ω, σ ω, σ' ω, fun t : ℕ × ℕ => α t.1 t.2 ω)
  let gaussSeq : Ω → (GIdx → ℝ) := fun ω s => gauss s ω
  let Gtype := ((ℕ × ℕ) → ℝ) × ((ℕ × ℕ) → ℝ)
  let e : Gtype → (GIdx → ℝ) := fun p => Sum.elim p.1 p.2
  have he : Measurable e := by
    refine measurable_pi_iff.mpr fun s => ?_
    cases s with
    | inl t => exact (measurable_pi_apply t).comp measurable_fst
    | inr t => exact (measurable_pi_apply t).comp measurable_snd
  have hgaussSeq_eq : (fun ω => e (fun t : ℕ × ℕ => ξ t.1 t.2 ω,
      fun t : ℕ × ℕ => ζ t.1 t.2 ω)) = gaussSeq := by
    funext ω s
    cases s <;> rfl
  have hind : IndepFun coeff gaussSeq P := by
    have h1 := h.indepFun_coefficients.comp measurable_id he
    have h2 : IndepFun coeff (fun ω => e (fun t : ℕ × ℕ => ξ t.1 t.2 ω,
        fun t : ℕ × ℕ => ζ t.1 t.2 ω)) P := by
      simpa [Function.comp_def, coeff] using h1
    rwa [hgaussSeq_eq] at h2
  have hcoeff_meas : Measurable coeff := by
    refine h.measurable_diagonal.prodMk ?_
    refine h.measurable_noise.prodMk ?_
    refine h.measurable_noise'.prodMk ?_
    exact measurable_pi_iff.mpr fun t => h.measurable_coefficient t.1 t.2
  have hgaussSeq_meas : Measurable gaussSeq := by
    refine measurable_pi_iff.mpr fun s => ?_
    cases s with
    | inl t => exact hG.measurable (Sum.inl t)
    | inr t => exact hG.measurable (Sum.inr t)
  let μC := P.map coeff
  let μG := P.map gaussSeq
  have hmap : P.map (fun ω => (coeff ω, gaussSeq ω)) = μC.prod μG :=
    hind.map_prod_eq_prod_map_map hcoeff_meas.aemeasurable hgaussSeq_meas.aemeasurable
  let jointSum : (C × (GIdx → ℝ)) → ℕ → ℝ := fun p n =>
    (if i = j then p.1.1 else 0) + p.1.2.1 * p.2 (Sum.inr (i, j)) +
      p.1.2.2.1 * p.2 (Sum.inr (j, i)) +
      ∑ h ∈ Finset.range n, ∑ k ∈ Finset.range n,
        p.1.2.2.2 (h, k) * (p.2 (Sum.inl (h, i)) * p.2 (Sum.inl (k, j)) -
          if i = j ∧ h = k then 1 else 0)
  let S : Set (C × (GIdx → ℝ)) :=
    {p | ∃ x : ℝ, Tendsto (fun n => jointSum p n) atTop (𝓝 x)}
  have hρ_meas : Measurable fun p : C × (GIdx → ℝ) => p.1.1 := measurable_fst.fst
  have hσ_meas : Measurable fun p : C × (GIdx → ℝ) => p.1.2.1 := measurable_fst.snd.fst
  have hσ'_meas : Measurable fun p : C × (GIdx → ℝ) => p.1.2.2.1 := measurable_fst.snd.snd.fst
  have hα_meas : Measurable fun p : C × (GIdx → ℝ) => p.1.2.2.2 := measurable_fst.snd.snd.snd
  have heval : ∀ s : GIdx, Measurable fun p : C × (GIdx → ℝ) => p.2 s :=
    fun s => (measurable_pi_apply s).comp measurable_snd
  have hjoint_meas : ∀ n : ℕ, Measurable fun p : C × (GIdx → ℝ) => jointSum p n := by
    intro n
    have hconst : Measurable fun p : C × (GIdx → ℝ) => (if i = j then p.1.1 else 0) := by
      by_cases hij : i = j
      · simp only [hij, ite_true]
        exact hρ_meas
      · simp only [hij, ite_false]
        exact measurable_const
    have h1 : Measurable fun p : C × (GIdx → ℝ) => p.1.2.1 * p.2 (Sum.inr (i, j)) :=
      hσ_meas.mul (heval _)
    have h2 : Measurable fun p : C × (GIdx → ℝ) => p.1.2.2.1 * p.2 (Sum.inr (j, i)) :=
      hσ'_meas.mul (heval _)
    have hsum : Measurable fun p : C × (GIdx → ℝ) =>
        ∑ h ∈ Finset.range n, ∑ k ∈ Finset.range n,
          (fun p : C × (GIdx → ℝ) =>
            p.1.2.2.2 (h, k) * (p.2 (Sum.inl (h, i)) * p.2 (Sum.inl (k, j)) -
              if i = j ∧ h = k then 1 else 0)) p := by
      refine Finset.measurable_sum _ fun h _ => Finset.measurable_sum _ fun k _ => ?_
      have hαeval : Measurable fun p : C × (GIdx → ℝ) => p.1.2.2.2 (h, k) :=
        (measurable_pi_apply (h, k)).comp hα_meas
      have hprod : Measurable fun p : C × (GIdx → ℝ) =>
          p.2 (Sum.inl (h, i)) * p.2 (Sum.inl (k, j)) :=
        (heval _).mul (heval _)
      have hind : Measurable fun _ : C × (GIdx → ℝ) => (if i = j ∧ h = k then (1 : ℝ) else 0) :=
        measurable_const
      exact hαeval.mul (hprod.sub hind)
    exact ((hconst.add h1).add h2).add hsum
  have hconv_meas : MeasurableSet S :=
    MeasureTheory.measurableSet_exists_tendsto (l := atTop)
      (f := fun n p => jointSum p n) hjoint_meas
  have hconv_meas' : MeasurableSet
      {p : C × (GIdx → ℝ) | ∃ x, Tendsto (fun n => jointSum p n) atTop (𝓝 x)} := hconv_meas
  have hsum_coeff : ∀ᵐ c ∂μC, Summable fun t : ℕ × ℕ => c.2.2.2 t ^ 2 := by
    rw [show μC = P.map coeff from rfl]
    rw [MeasureTheory.ae_map_iff hcoeff_meas.aemeasurable measurableSet_summable_sq_coeff_joint]
    simpa [coeff] using h.ae_summable
  have hG_std : IsStandardGaussianFamily (fun s (u : GIdx → ℝ) => u s) μG :=
    isStandardGaussianFamily_map_pi hG
  have hξ_std : IsStandardGaussianFamily
      (fun t : ℕ × ℕ => fun u : GIdx → ℝ => u (Sum.inl t)) μG := by
    have h := isStandardGaussianFamily_of_injective hG_std (f := Sum.inl)
      (by intro a b hab; cases hab; rfl)
    simpa using h
  have hG_ae : ∀ c : C, Summable (fun t : ℕ × ℕ => c.2.2.2 t ^ 2) →
      ∀ᵐ u ∂μG, ∃ x, Tendsto (fun n => jointSum (c, u) n) atTop (𝓝 x) := by
    intro c hc
    have hc' : Summable fun t : ℕ × ℕ => (fun h k => c.2.2.2 (h, k)) t.1 t.2 ^ 2 := hc
    let ξG : ℕ → ℕ → (GIdx → ℝ) → ℝ := fun h k u => u (Sum.inl (h, k))
    have hξG : IsStandardGaussianFamily (fun t : ℕ × ℕ => ξG t.1 t.2) μG := by
      simpa [ξG] using hξ_std
    have hsum := ae_exists_tendsto_joint_sum_of_summable_sq (P := μG) hξG
      (c := fun h k => c.2.2.2 (h, k)) hc' i j
    filter_upwards [hsum] with u hu
    obtain ⟨x, hx⟩ := hu
    let constTerm : ℝ := (if i = j then c.1 else 0) + c.2.1 * u (Sum.inr (i, j)) +
      c.2.2.1 * u (Sum.inr (j, i))
    refine ⟨constTerm + x, ?_⟩
    have hconst := hx.const_add constTerm
    refine hconst.congr fun n => ?_
    simp [jointSum, constTerm]
    ring
  have hprod_ae : ∀ᵐ p ∂μC.prod μG,
      ∃ x, Tendsto (fun n => jointSum p n) atTop (𝓝 x) := by
    rw [Measure.ae_prod_iff_ae_ae hconv_meas']
    filter_upwards [hsum_coeff] with c hc
    exact hG_ae c hc
  have hpair_meas : Measurable fun ω => (coeff ω, gaussSeq ω) :=
    hcoeff_meas.prodMk hgaussSeq_meas
  have hprod_ae' : ∀ᵐ p ∂P.map (fun ω => (coeff ω, gaussSeq ω)), p ∈ S := by
    have h := hprod_ae
    rw [← hmap] at h
    simpa [S] using h
  have hback : ∀ᵐ ω ∂P, (coeff ω, gaussSeq ω) ∈ S :=
    (MeasureTheory.ae_map_iff hpair_meas.aemeasurable hconv_meas').mp hprod_ae'
  filter_upwards [hback] with ω hω
  obtain ⟨x, hx⟩ := hω
  refine ⟨x, ?_⟩
  have hconv_eq : (fun n => jointSum (coeff ω, gaussSeq ω) n) =
      (fun n => jointGaussianSum ρ σ σ' α ξ ζ n i j ω) := by
    funext n
    simp [jointSum, coeff, gaussSeq, gauss, jointGaussianSum]
  rw [hconv_eq] at hx
  exact hx

end JointGeneral

end Kallenberg.Internal.Exchangeability
