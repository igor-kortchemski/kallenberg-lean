/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Internal.Exchangeability.RotatableGaussianMoments
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Martingale.Convergence

/-! # Centered quadratic Gaussian series with constant coefficients

The square partial sums of `∑_{h,k} c_{hk} (ξ_{hi} ξ_{kj} - δ_{ij} δ_{hk})`, for a standard Gaussian
array `ξ` and constant square-summable coefficients, converge almost surely, with an estimate of the
remainder in `L²`. Used for the representation of jointly rotatable arrays ([kallenberg2021],
Theorem 28.19 (ii)). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Exchangeability

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- The integral of the square of a finite linear combination of independent standard Gaussian
variables in one column is the sum of the squared coefficients. -/
private lemma integral_sq_sum_coord {ξ : ℕ → ℕ → Ω → ℝ}
    (hξ : IsStandardGaussianFamily (fun t : ℕ × ℕ => ξ t.1 t.2) P)
    (c : ℕ → ℝ) (n i : ℕ) :
    ∫ ω, (∑ h ∈ Finset.range n, c h * ξ h i ω) ^ 2 ∂P =
      ∑ h ∈ Finset.range n, (c h) ^ 2 := by
  have : IsProbabilityMeasure P := (hξ.hasLaw (0, 0)).isProbabilityMeasure
  let X : ℕ → Ω → ℝ := fun h ω => c h * ξ h i ω
  have hindcoords : iIndepFun (fun h : ℕ => ξ h i) P := by
    let e : ℕ → ℕ × ℕ := fun h => (h, i)
    have he : Function.Injective e := by
      intro a b h
      simpa [e] using h
    exact hξ.iIndepFun.precomp he
  have hind : iIndepFun X P := by
    have h := hindcoords.comp (fun (h : ℕ) (x : ℝ) => c h * x)
      (fun h => measurable_const.mul measurable_id)
    simpa [Function.comp_def, X] using h
  have hXmem : ∀ h, MemLp (X h) 2 P := fun h =>
    (memLp_two_of_isStandardGaussianFamily hξ (h, i)).const_mul (c h)
  have hsumvar : variance (∑ h ∈ Finset.range n, X h) P =
      ∑ h ∈ Finset.range n, variance (X h) P := by
    have hpair : Set.Pairwise (↑(Finset.range n) : Set ℕ) fun a b => X a ⟂ᵢ[P] X b := by
      intro a _ b _ hab
      exact hind.indepFun hab
    simpa [Finset.sum_apply] using IndepFun.variance_sum (fun h _ => hXmem h) hpair
  have hmean : ∫ ω, (∑ h ∈ Finset.range n, X h ω) ∂P = 0 := by
    rw [integral_finsetSum _ fun h _ => (hXmem h).integrable one_le_two]
    refine Finset.sum_eq_zero fun h _ => ?_
    simp [X, integral_const_mul, integral_eq_zero_of_isStandardGaussianFamily hξ (h, i)]
  have hvarX : ∀ h, variance (X h) P = (c h) ^ 2 := by
    intro h
    have hvc : variance (fun ω => ξ h i ω) P = 1 :=
      variance_coord_of_isStandardGaussianFamily hξ (h, i)
    rw [show X h = fun ω => c h * ξ h i ω from rfl, variance_const_mul, hvc, mul_one]
  let F : Ω → ℝ := fun ω => ∑ h ∈ Finset.range n, X h ω
  have hFmeas : Measurable F :=
    Finset.measurable_sum _ fun h _ => measurable_const.mul (hξ.measurable (h, i))
  have hvarF : variance F P =
      ∫ ω, (∑ h ∈ Finset.range n, c h * ξ h i ω) ^ 2 ∂P := by
    rw [variance_of_integral_eq_zero (μ := P) hFmeas.aemeasurable hmean]
  have hvar_eq : variance F P = variance (∑ h ∈ Finset.range n, X h) P := by
    refine variance_congr (Eventually.of_forall fun ω => ?_)
    simp [F, Finset.sum_apply]
  calc ∫ ω, (∑ h ∈ Finset.range n, c h * ξ h i ω) ^ 2 ∂P
      = variance F P := hvarF.symm
    _ = variance (∑ h ∈ Finset.range n, X h) P := hvar_eq
    _ = ∑ h ∈ Finset.range n, variance (X h) P := hsumvar
    _ = ∑ h ∈ Finset.range n, (c h) ^ 2 := by
          refine Finset.sum_congr rfl fun h _ => hvarX h

/-- The increments of the sums of `c` over the squares `h, k < n`. -/
private lemma sum_range_increment_identity (c : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ r ∈ Finset.range n,
        ((∑ h ∈ Finset.range r, c h r ^ 2) + (∑ k ∈ Finset.range r, c r k ^ 2) + c r r ^ 2)
      = ∑ h ∈ Finset.range n, ∑ k ∈ Finset.range n, c h k ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hR : ∑ h ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), c h k ^ 2 =
        (∑ h ∈ Finset.range n, ∑ k ∈ Finset.range n, c h k ^ 2)
          + (∑ h ∈ Finset.range n, c h n ^ 2)
          + (∑ k ∈ Finset.range n, c n k ^ 2) + c n n ^ 2 := by
      rw [Finset.sum_range_succ]
      have hinner : ∀ h, ∑ k ∈ Finset.range (n + 1), c h k ^ 2 =
          (∑ k ∈ Finset.range n, c h k ^ 2) + c h n ^ 2 := fun h =>
        Finset.sum_range_succ (fun k => c h k ^ 2) n
      simp_rw [hinner]
      rw [Finset.sum_add_distrib]
      ring
    rw [hR]
    ring

/-- For a nonnegative function on `ℕ × ℕ`, summability is equivalent to convergence of the
partial sums over squares. -/
private lemma summable_nonneg_iff_exists_tendsto_sum_sq {f : ℕ × ℕ → ℝ}
    (hf : ∀ t, 0 ≤ f t) :
    Summable f ↔ ∃ x, Tendsto (fun n => ∑ h ∈ Finset.range n, ∑ k ∈ Finset.range n, f (h, k))
      atTop (𝓝 x) := by
  constructor
  · intro hsum
    let sq : ℕ → Finset (ℕ × ℕ) := fun n => (Finset.range n) ×ˢ (Finset.range n)
    have hsq_tendsto : Tendsto sq atTop (atTop : Filter (Finset (ℕ × ℕ))) := by
      rw [tendsto_atTop]
      intro s
      refine eventually_atTop.2 ⟨s.sup (fun t : ℕ × ℕ => max t.1 t.2) + 1, fun n hn => ?_⟩
      intro t ht
      simp only [sq, Finset.mem_product, Finset.mem_range]
      have hmax : max t.1 t.2 ≤ s.sup (fun t : ℕ × ℕ => max t.1 t.2) :=
        Finset.le_sup (f := fun t : ℕ × ℕ => max t.1 t.2) ht
      omega
    refine ⟨∑' t, f t, ?_⟩
    have hconv := hsum.hasSum.comp hsq_tendsto
    simpa [Function.comp_def, sq, Finset.sum_product] using hconv
  · rintro ⟨x, hx⟩
    let S : ℕ → ℝ := fun n => ∑ h ∈ Finset.range n, ∑ k ∈ Finset.range n, f (h, k)
    have hSmono : Monotone S := by
      intro a b hab
      have h1 : S a ≤ ∑ h ∈ Finset.range b, ∑ k ∈ Finset.range a, f (h, k) := by
        refine Finset.sum_mono_set_of_nonneg (fun h => ?_) (Finset.range_mono hab)
        exact Finset.sum_nonneg fun k _ => hf (h, k)
      have h2 : (∑ h ∈ Finset.range b, ∑ k ∈ Finset.range a, f (h, k)) ≤ S b := by
        refine Finset.sum_le_sum fun h _ => ?_
        exact Finset.sum_mono_set_of_nonneg (fun k => hf (h, k)) (Finset.range_mono hab)
      exact h1.trans h2
    have hSle : ∀ n, S n ≤ x := by
      intro n
      refine ge_of_tendsto_of_frequently hx ?_
      refine Filter.frequently_atTop.2 fun m =>
        ⟨max m n, le_max_left m n, hSmono (le_max_right m n)⟩
    refine summable_of_sum_le (c := x) (fun t => hf t) fun s => ?_
    let N : ℕ := s.sup (fun t : ℕ × ℕ => max t.1 t.2) + 1
    have hsub : s ⊆ (Finset.range N) ×ˢ (Finset.range N) := by
      intro t ht
      simp only [Finset.mem_product, Finset.mem_range]
      have hmax : max t.1 t.2 ≤ s.sup (fun t : ℕ × ℕ => max t.1 t.2) :=
        Finset.le_sup (f := fun t : ℕ × ℕ => max t.1 t.2) ht
      omega
    have hsum_le : ∑ t ∈ s, f t ≤ ∑ t ∈ (Finset.range N) ×ˢ (Finset.range N), f t :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => hf t)
    have hsquare : ∑ t ∈ (Finset.range N) ×ˢ (Finset.range N), f t = S N := by
      rw [Finset.sum_product]
    rw [hsquare] at hsum_le
    exact hsum_le.trans (hSle N)

/-- For `(ρ, σ, σ', α)`, the set with `∑ α_{hk}² < ∞` is measurable. -/
lemma measurableSet_summable_sq_coeff_joint :
    MeasurableSet
      {c : ℝ × ℝ × ℝ × ((ℕ × ℕ) → ℝ) | Summable fun t : ℕ × ℕ => c.2.2.2 t ^ 2} := by
  have hset : {c : ℝ × ℝ × ℝ × ((ℕ × ℕ) → ℝ) |
        Summable fun t : ℕ × ℕ => c.2.2.2 t ^ 2} =
      {c | ∃ x, Tendsto (fun n => ∑ h ∈ Finset.range n, ∑ k ∈ Finset.range n,
        c.2.2.2 (h, k) ^ 2) atTop (𝓝 x)} := by
    ext c
    exact summable_nonneg_iff_exists_tendsto_sum_sq (fun t => sq_nonneg _)
  rw [hset]
  refine measurableSet_exists_tendsto (l := atTop) (γ := ℝ)
    (β := ℝ × ℝ × ℝ × ((ℕ × ℕ) → ℝ)) ?_
  intro n
  refine Finset.measurable_sum _ fun h _ => Finset.measurable_sum _ fun k _ => ?_
  have hαeval : Measurable fun c : ℝ × ℝ × ℝ × ((ℕ × ℕ) → ℝ) => c.2.2.2 (h, k) :=
    (measurable_pi_apply (h, k)).comp measurable_snd.snd.snd
  exact hαeval.pow_const 2

/-- The almost sure convergence and the `L²` estimate of the remainder together, by martingale
convergence. -/
private lemma joint_const_convergence_and_tail
    {ξ : ℕ → ℕ → Ω → ℝ}
    (hξ : IsStandardGaussianFamily (fun t : ℕ × ℕ => ξ t.1 t.2) P)
    (c : ℕ → ℕ → ℝ) (hc : Summable fun t : ℕ × ℕ => c t.1 t.2 ^ 2) (i j : ℕ) :
    (∀ᵐ ω ∂P, ∃ x, Tendsto (fun n => ∑ h ∈ Finset.range n, ∑ k ∈ Finset.range n,
      c h k * (ξ h i ω * ξ k j ω - if i = j ∧ h = k then 1 else 0)) atTop (𝓝 x)) ∧
    ∃ L : Ω → ℝ,
      (∀ᵐ ω ∂P, Tendsto (fun n => ∑ h ∈ Finset.range n, ∑ k ∈ Finset.range n,
        c h k * (ξ h i ω * ξ k j ω - if i = j ∧ h = k then 1 else 0)) atTop (𝓝 (L ω))) ∧
      MemLp L 2 P ∧
      ∀ n : ℕ, ∫ ω, (L ω - (∑ h ∈ Finset.range n, ∑ k ∈ Finset.range n,
        c h k * (ξ h i ω * ξ k j ω - if i = j ∧ h = k then 1 else 0))) ^ 2 ∂P ≤
        4 * ∑' t : ℕ × ℕ, if n ≤ max t.1 t.2 then c t.1 t.2 ^ 2 else 0 := by
  have : IsProbabilityMeasure P := (hξ.hasLaw (0, 0)).isProbabilityMeasure
  let coord : ℕ × ℕ → Ω → ℝ := fun t ω => ξ t.1 t.2 ω
  have hcoord_meas : ∀ t, Measurable (coord t) := fun t => hξ.measurable t
  let mξ : ℕ × ℕ → MeasurableSpace Ω := fun t =>
    MeasurableSpace.comap (coord t) (inferInstance : MeasurableSpace ℝ)
  have hI : iIndep mξ P :=
    (iIndepFun_iff_iIndep (fun _ : ℕ × ℕ => (inferInstance : MeasurableSpace ℝ)) coord P).mp
      hξ.iIndepFun
  have hle : ∀ t, mξ t ≤ m := fun t => (hcoord_meas t).comap_le
  let base : ℕ → MeasurableSpace Ω := fun n => ⨆ t ∈ {t : ℕ × ℕ | t.1 < n}, mξ t
  have hbase_mono : Monotone base := by
    intro n n' hnn'
    refine iSup₂_le fun t ht => ?_
    exact le_iSup₂ (f := fun t (_ : t ∈ {t : ℕ × ℕ | t.1 < n'}) => mξ t) t
      (lt_of_lt_of_le ht hnn')
  have hbase_le : ∀ n, base n ≤ m := fun n => iSup₂_le fun t _ => hle t
  let ℱ : Filtration ℕ m := ⟨base, hbase_mono, hbase_le⟩
  let rowField : ℕ → MeasurableSpace Ω := fun n => ⨆ t ∈ {t : ℕ × ℕ | t.1 = n}, mξ t
  have hrow_le_m : ∀ n, rowField n ≤ m := fun n => iSup₂_le fun t _ => hle t
  have hrow_indep : ∀ n, Indep (ℱ n) (rowField n) P := by
    intro n
    refine indep_iSup_of_disjoint hle hI ?_
    rw [Set.disjoint_left]
    intro t ht1 ht2
    simp only [Set.mem_ofPred_eq] at ht1 ht2
    omega
  have hcoord_filt : ∀ n t, t.1 < n → Measurable[ℱ n] (coord t) := by
    intro n t ht
    have hle_t : mξ t ≤ ℱ n :=
      le_iSup₂ (f := fun t (_ : t ∈ {t : ℕ × ℕ | t.1 < n}) => mξ t) t ht
    exact (measurable_iff_comap_le.mpr le_rfl : Measurable[mξ t] (coord t)).mono hle_t le_rfl
  have hrow_coord : ∀ n l, Measurable[rowField n] (coord (n, l)) := by
    intro n l
    have h1 : mξ (n, l) ≤ rowField n :=
      le_iSup₂ (f := fun t (_ : t ∈ {t : ℕ × ℕ | t.1 = n}) => mξ t) (n, l) rfl
    exact (measurable_iff_comap_le.mpr le_rfl : Measurable[mξ (n, l)] (coord (n, l))).mono h1 le_rfl
  let J : ℕ → Ω → ℝ := fun n ω =>
    ∑ h ∈ Finset.range n, ∑ k ∈ Finset.range n,
      c h k * (ξ h i ω * ξ k j ω - if i = j ∧ h = k then 1 else 0)
  let U : ℕ → Ω → ℝ := fun n ω => ∑ h ∈ Finset.range n, c h n * ξ h i ω
  let V : ℕ → Ω → ℝ := fun n ω => ∑ k ∈ Finset.range n, c n k * ξ k j ω
  let D : ℕ → Ω → ℝ := fun n ω => c n n * (ξ n i ω * ξ n j ω - if i = j then 1 else 0)
  have hU_meas : ∀ n, Measurable[ℱ n] (U n) := by
    intro n
    refine Finset.measurable_sum _ fun h hh => ?_
    have hh' : h < n := Finset.mem_range.mp hh
    exact measurable_const.mul (hcoord_filt n (h, i) hh')
  have hV_meas : ∀ n, Measurable[ℱ n] (V n) := by
    intro n
    refine Finset.measurable_sum _ fun k hk => ?_
    have hk' : k < n := Finset.mem_range.mp hk
    exact measurable_const.mul (hcoord_filt n (k, j) hk')
  have hU_int : ∀ n, Integrable (U n) P := by
    intro n
    refine integrable_finsetSum _ fun h _ => ?_
    exact (integrable_of_isStandardGaussianFamily hξ (h, i)).const_mul (c h n)
  have hV_int : ∀ n, Integrable (V n) P := by
    intro n
    refine integrable_finsetSum _ fun k _ => ?_
    exact (integrable_of_isStandardGaussianFamily hξ (k, j)).const_mul (c n k)
  have hterm_memLp : ∀ h k, MemLp (fun ω => ξ h i ω * ξ k j ω -
      if i = j ∧ h = k then (1 : ℝ) else 0) 2 P := by
    intro h k
    by_cases hcnd : i = j ∧ h = k
    · obtain ⟨rfl, rfl⟩ := hcnd
      have hsq := memLp_sq_of_isStandardGaussianFamily hξ (h, i)
      have hif : (if i = i ∧ h = h then (1 : ℝ) else 0) = 1 := by simp
      rw [hif]
      refine (memLp_congr_ae ?_).mpr (hsq.sub (memLp_const 1))
      refine Eventually.of_forall fun ω => ?_
      simp [Pi.sub_apply, sq]
    · have hif : (if i = j ∧ h = k then (1 : ℝ) else 0) = 0 := by simp [hcnd]
      have h := memLp_mul_coord_of_isStandardGaussianFamily hξ h k i j
      simpa [hif] using h
  have hJ_memLp : ∀ n, MemLp (J n) 2 P := by
    intro n
    have hinner : ∀ h, MemLp (fun ω => ∑ k ∈ Finset.range n,
        c h k * (ξ h i ω * ξ k j ω - if i = j ∧ h = k then 1 else 0)) 2 P := by
      intro h
      have hh := memLp_finsetSum' (Finset.range n)
        (f := fun k ω => c h k * (ξ h i ω * ξ k j ω - if i = j ∧ h = k then 1 else 0))
        (fun k _ => by
          have hh := (hterm_memLp h k).const_mul (c h k)
          simpa [Pi.mul_apply] using hh)
      refine (memLp_congr_ae ?_).mpr hh
      refine Eventually.of_forall fun ω => ?_
      simp [Finset.sum_apply]
    have houter := memLp_finsetSum' (Finset.range n)
      (f := fun h ω => ∑ k ∈ Finset.range n,
        c h k * (ξ h i ω * ξ k j ω - if i = j ∧ h = k then 1 else 0))
      (fun h _ => hinner h)
    refine (memLp_congr_ae ?_).mpr houter
    refine Eventually.of_forall fun ω => ?_
    simp [J, Finset.sum_apply]
  have hJ_int : ∀ n, Integrable (J n) P := fun n => (hJ_memLp n).integrable one_le_two
  have hJ_meas : ∀ n, Measurable[ℱ n] (J n) := by
    intro n
    refine Finset.measurable_sum _ fun h hh => Finset.measurable_sum _ fun k hk => ?_
    have hh' : h < n := Finset.mem_range.mp hh
    have hk' : k < n := Finset.mem_range.mp hk
    have h1 : Measurable[ℱ n] (coord (h, i)) := hcoord_filt n (h, i) hh'
    have h2 : Measurable[ℱ n] (coord (k, j)) := hcoord_filt n (k, j) hk'
    have hind : Measurable[ℱ n] (fun _ : Ω => (if i = j ∧ h = k then (1 : ℝ) else 0)) :=
      measurable_const
    have hsub : Measurable[ℱ n] (fun ω => coord (h, i) ω * coord (k, j) ω -
        if i = j ∧ h = k then (1 : ℝ) else 0) := (h1.mul h2).sub hind
    simpa [J, coord] using hsub.const_mul (c h k)
  have hadapt : StronglyAdapted ℱ J := fun n => (hJ_meas n).stronglyMeasurable
  have hinc : ∀ n, J (n + 1) - J n = fun ω =>
      U n ω * ξ n j ω + V n ω * ξ n i ω +
        c n n * (ξ n i ω * ξ n j ω - if i = j then 1 else 0) := by
    intro n
    funext ω
    simp only [J, U, V, Pi.sub_apply, Finset.sum_range_succ, Finset.sum_add_distrib]
    have hA : (∑ h ∈ Finset.range n,
        c h n * (ξ h i ω * ξ n j ω - if i = j ∧ h = n then 1 else 0))
        = (∑ h ∈ Finset.range n, c h n * ξ h i ω) * ξ n j ω := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun h hh => ?_
      have hne : h ≠ n := ne_of_lt (Finset.mem_range.mp hh)
      have hne' : ¬ (i = j ∧ h = n) := fun hc => hne hc.2
      simp only [hne', ite_false]
      ring
    have hB : (∑ k ∈ Finset.range n,
        c n k * (ξ n i ω * ξ k j ω - if i = j ∧ n = k then 1 else 0))
        = (∑ k ∈ Finset.range n, c n k * ξ k j ω) * ξ n i ω := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : n ≠ k := by
        have : k < n := Finset.mem_range.mp hk
        omega
      have hne' : ¬ (i = j ∧ n = k) := fun hc => hne hc.2
      simp only [hne', ite_false]
      ring
    rw [hA, hB]
    simp only [and_true]
    ring

  have hcoord_int : ∀ t, Integrable (coord t) P := fun t => integrable_of_isStandardGaussianFamily hξ t
  have hint_mul_row : ∀ n {f g : Ω → ℝ}, Measurable[ℱ n] f → Integrable f P →
      Measurable[rowField n] g → Integrable g P → Integrable (fun ω => f ω * g ω) P := by
    intro n f g hf hf_int hg hg_int
    have hfg_ind : f ⟂ᵢ[P] g := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le (hrow_indep n) hf.comap_le hg.comap_le
    exact hfg_ind.integrable_mul hf_int hg_int
  have hcond_mul_row : ∀ n {f g : Ω → ℝ}, Measurable[ℱ n] f → Integrable f P →
      Measurable[rowField n] g → Integrable g P →
      P[fun ω => f ω * g ω | ℱ n] =ᵐ[P] fun ω => f ω * (∫ ω', g ω' ∂P) := by
    intro n f g hf hf_int hg hg_int
    have hfg_ind : f ⟂ᵢ[P] g := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le (hrow_indep n) hf.comap_le hg.comap_le
    have hfg_int : Integrable (fun ω => f ω * g ω) P :=
      hfg_ind.integrable_mul hf_int hg_int
    have hpull := condExp_mul_of_aestronglyMeasurable_left (m := ℱ n)
      hf.aestronglyMeasurable hfg_int hg_int
    have hgcond : P[g | ℱ n] =ᵐ[P] fun _ => ∫ ω', g ω' ∂P :=
      condExp_indep_eq (hrow_le_m n) (ℱ.le n) hg.stronglyMeasurable (hrow_indep n).symm
    refine hpull.trans ?_
    filter_upwards [hgcond] with ω hω
    simp [Pi.mul_apply, hω]
  have hcondA : ∀ n, P[fun ω => U n ω * ξ n j ω | ℱ n] =ᵐ[P] 0 := by
    intro n
    have h1 := hcond_mul_row n (hU_meas n) (hU_int n) (hrow_coord n j) (hcoord_int (n, j))
    have h2 : (∫ ω, coord (n, j) ω ∂P) = 0 :=
      integral_eq_zero_of_isStandardGaussianFamily hξ (n, j)
    filter_upwards [h1] with ω hω
    simpa [coord, h2] using hω
  have hcondB : ∀ n, P[fun ω => V n ω * ξ n i ω | ℱ n] =ᵐ[P] 0 := by
    intro n
    have h1 := hcond_mul_row n (hV_meas n) (hV_int n) (hrow_coord n i) (hcoord_int (n, i))
    have h2 : (∫ ω, coord (n, i) ω ∂P) = 0 :=
      integral_eq_zero_of_isStandardGaussianFamily hξ (n, i)
    filter_upwards [h1] with ω hω
    simpa [coord, h2] using hω
  have hcondD : ∀ n, P[fun ω => c n n * (ξ n i ω * ξ n j ω - if i = j then 1 else 0) | ℱ n]
      =ᵐ[P] 0 := by
    intro n
    let X : Ω → ℝ := fun ω => coord (n, i) ω * coord (n, j) ω
    let δ : ℝ := if i = j then 1 else 0
    have hX_meas : Measurable[rowField n] X := (hrow_coord n i).mul (hrow_coord n j)
    have hX_mem : MemLp X 2 P := by
      simpa [X, coord] using memLp_mul_coord_of_isStandardGaussianFamily hξ n n i j
    have hX_int : Integrable X P := hX_mem.integrable one_le_two
    have hintX : ∫ ω, X ω ∂P = δ := by
      have h := integral_mul_coord_eq_ite hξ n i j
      simpa [X, δ, coord] using h
    have hcondX : P[X | ℱ n] =ᵐ[P] fun _ => δ := by
      have h := condExp_indep_eq (hrow_le_m n) (ℱ.le n) hX_meas.stronglyMeasurable (hrow_indep n).symm
      simpa [hintX] using h
    have hXsub : P[fun ω => X ω - δ | ℱ n] =ᵐ[P] 0 := by
      have hsub_fun : (fun ω => X ω - δ) =ᵐ[P] (X - fun _ : Ω => δ) :=
        Eventually.of_forall fun ω => by simp [Pi.sub_apply]
      have hsub' : P[fun ω => X ω - δ | ℱ n] =ᵐ[P]
          P[X | ℱ n] - P[(fun _ : Ω => δ) | ℱ n] :=
        (condExp_congr_ae hsub_fun).trans (condExp_sub hX_int (integrable_const δ) (ℱ n))
      have hc : P[(fun _ : Ω => δ) | ℱ n] = fun _ => δ :=
        condExp_const (μ := P) (m := ℱ n) (ℱ.le n) δ
      filter_upwards [hsub', hcondX] with ω h1 h2
      rw [h1]
      simp only [Pi.sub_apply]
      rw [h2, congrFun hc ω]
      simp
    have hfinal : P[fun ω => c n n * (X ω - δ) | ℱ n] =ᵐ[P] 0 := by
      refine (condExp_smul (μ := P) (m := ℱ n) (c n n) (fun ω => X ω - δ)).trans ?_
      filter_upwards [hXsub] with ω hω
      simp [Pi.smul_apply, hω]
    simpa [X, δ, coord, Pi.smul_apply] using hfinal

  have hA_int : ∀ n, Integrable (fun ω => U n ω * ξ n j ω) P := by
    intro n
    simpa [coord] using hint_mul_row n (hU_meas n) (hU_int n)
      (hrow_coord n j) (hcoord_int (n, j))
  have hB_int : ∀ n, Integrable (fun ω => V n ω * ξ n i ω) P := by
    intro n
    simpa [coord] using hint_mul_row n (hV_meas n) (hV_int n)
      (hrow_coord n i) (hcoord_int (n, i))
  have hD_mem : ∀ n, MemLp (D n) 2 P := by
    intro n
    have hbase : MemLp (fun ω => ξ n i ω * ξ n j ω - if i = j then (1 : ℝ) else 0) 2 P := by
      by_cases hij : i = j
      · subst hij
        have hsq := memLp_sq_of_isStandardGaussianFamily hξ (n, i)
        have hif : (if i = i then (1 : ℝ) else 0) = 1 := by simp
        rw [hif]
        refine (memLp_congr_ae ?_).mpr (hsq.sub (memLp_const 1))
        refine Eventually.of_forall fun ω => ?_
        simp [Pi.sub_apply, sq]
      · have hif : (if i = j then (1 : ℝ) else 0) = 0 := by simp [hij]
        have h := memLp_mul_coord_of_isStandardGaussianFamily hξ n n i j
        refine (memLp_congr_ae ?_).mpr h
        refine Eventually.of_forall fun ω => ?_
        simp [hif]
    have h2 := hbase.const_mul (c n n)
    refine (memLp_congr_ae ?_).mpr h2
    refine Eventually.of_forall fun ω => ?_
    simp [D]
  have hD_int : ∀ n, Integrable (D n) P := fun n => (hD_mem n).integrable one_le_two
  have hcond_inc : ∀ n, P[fun ω => J (n + 1) ω - J n ω | ℱ n] =ᵐ[P] 0 := by
    intro n
    have hcongr : (fun ω => J (n + 1) ω - J n ω) =ᵐ[P]
        (fun ω => (U n ω * ξ n j ω + V n ω * ξ n i ω) + D n ω) := by
      refine Eventually.of_forall fun ω => ?_
      have h := congrFun (hinc n) ω
      simpa [Pi.sub_apply, D] using h
    have hgoal_form : (fun ω => (U n ω * ξ n j ω + V n ω * ξ n i ω) + D n ω) =ᵐ[P]
        (((fun ω => U n ω * ξ n j ω) + fun ω => V n ω * ξ n i ω) + D n) := by
      refine Eventually.of_forall fun ω => ?_
      simp [Pi.add_apply]
    have hsum : P[((fun ω => U n ω * ξ n j ω) + fun ω => V n ω * ξ n i ω) + D n | ℱ n]
        =ᵐ[P] 0 := by
      have hAB := condExp_add (hA_int n) (hB_int n) (ℱ n)
      have hABD := condExp_add ((hA_int n).add (hB_int n)) (hD_int n) (ℱ n)
      filter_upwards [hABD, hAB, hcondA n, hcondB n, hcondD n] with ω h1 h2 h3 h4 h5
      rw [h1]
      simp only [Pi.add_apply]
      rw [h2]
      simp only [Pi.add_apply]
      rw [h3, h4]
      simpa [D] using h5
    have hsum' : P[fun ω => (U n ω * ξ n j ω + V n ω * ξ n i ω) + D n ω | ℱ n] =ᵐ[P] 0 :=
      (condExp_congr_ae hgoal_form).trans hsum
    exact (condExp_congr_ae hcongr).trans hsum'
  have hmart : Martingale J ℱ P :=
    martingale_of_condExp_sub_eq_zero_nat hadapt hJ_int hcond_inc

  have hU_memLp : ∀ n, MemLp (U n) 2 P := by
    intro n
    have h := memLp_finsetSum' (Finset.range n)
      (f := fun h ω => c h n * ξ h i ω)
      (fun h _ => (memLp_two_of_isStandardGaussianFamily hξ (h, i)).const_mul (c h n))
    refine (memLp_congr_ae ?_).mpr h
    refine Eventually.of_forall fun ω => ?_
    simp [U, Finset.sum_apply]
  have hV_memLp : ∀ n, MemLp (V n) 2 P := by
    intro n
    have h := memLp_finsetSum' (Finset.range n)
      (f := fun k ω => c n k * ξ k j ω)
      (fun k _ => (memLp_two_of_isStandardGaussianFamily hξ (k, j)).const_mul (c n k))
    refine (memLp_congr_ae ?_).mpr h
    refine Eventually.of_forall fun ω => ?_
    simp [V, Finset.sum_apply]
  have hU_indep_coord : ∀ n l, U n ⟂ᵢ[P] coord (n, l) := by
    intro n l
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le (hrow_indep n) (hU_meas n).comap_le (hrow_coord n l).comap_le
  have hV_indep_coord : ∀ n l, V n ⟂ᵢ[P] coord (n, l) := by
    intro n l
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le (hrow_indep n) (hV_meas n).comap_le (hrow_coord n l).comap_le
  have hA2_int : ∀ n, Integrable (fun ω => (U n ω * ξ n j ω) ^ 2) P := by
    intro n
    have hU2 : Integrable (fun ω => U n ω ^ 2) P := (hU_memLp n).integrable_sq
    have hξ2 : Integrable (fun ω => coord (n, j) ω ^ 2) P :=
      integrable_sq_of_isStandardGaussianFamily hξ (n, j)
    have hsq_ind : (fun ω => U n ω ^ 2) ⟂ᵢ[P] (fun ω => coord (n, j) ω ^ 2) :=
      (hU_indep_coord n j).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    have h := hsq_ind.integrable_mul hU2 hξ2
    refine h.congr ?_
    refine Eventually.of_forall fun ω => ?_
    simp [coord]
    ring
  have hB2_int : ∀ n, Integrable (fun ω => (V n ω * ξ n i ω) ^ 2) P := by
    intro n
    have hV2 : Integrable (fun ω => V n ω ^ 2) P := (hV_memLp n).integrable_sq
    have hξ2 : Integrable (fun ω => coord (n, i) ω ^ 2) P :=
      integrable_sq_of_isStandardGaussianFamily hξ (n, i)
    have hsq_ind : (fun ω => V n ω ^ 2) ⟂ᵢ[P] (fun ω => coord (n, i) ω ^ 2) :=
      (hV_indep_coord n i).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    have h := hsq_ind.integrable_mul hV2 hξ2
    refine h.congr ?_
    refine Eventually.of_forall fun ω => ?_
    simp [coord]
    ring
  have hA2_eq : ∀ n, ∫ ω, (U n ω * ξ n j ω) ^ 2 ∂P =
      ∑ h ∈ Finset.range n, (c h n) ^ 2 := by
    intro n
    have hU2 : Integrable (fun ω => U n ω ^ 2) P := (hU_memLp n).integrable_sq
    have hξ2 : Integrable (fun ω => coord (n, j) ω ^ 2) P :=
      integrable_sq_of_isStandardGaussianFamily hξ (n, j)
    have hsq_ind : (fun ω => U n ω ^ 2) ⟂ᵢ[P] (fun ω => coord (n, j) ω ^ 2) :=
      (hU_indep_coord n j).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    have h := hsq_ind.integral_fun_mul_eq_mul_integral hU2.aestronglyMeasurable hξ2.aestronglyMeasurable
    calc ∫ ω, (U n ω * ξ n j ω) ^ 2 ∂P
        = ∫ ω, U n ω ^ 2 * coord (n, j) ω ^ 2 ∂P := by
            refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
            simp [coord]
            ring
      _ = (∫ ω, U n ω ^ 2 ∂P) * (∫ ω, coord (n, j) ω ^ 2 ∂P) := h
      _ = (∫ ω, U n ω ^ 2 ∂P) * 1 := by
            rw [integral_sq_eq_one_of_isStandardGaussianFamily hξ (n, j)]
      _ = ∑ h ∈ Finset.range n, (c h n) ^ 2 := by
            rw [mul_one]
            exact integral_sq_sum_coord hξ (fun h => c h n) n i
  have hB2_eq : ∀ n, ∫ ω, (V n ω * ξ n i ω) ^ 2 ∂P =
      ∑ k ∈ Finset.range n, (c n k) ^ 2 := by
    intro n
    have hV2 : Integrable (fun ω => V n ω ^ 2) P := (hV_memLp n).integrable_sq
    have hξ2 : Integrable (fun ω => coord (n, i) ω ^ 2) P :=
      integrable_sq_of_isStandardGaussianFamily hξ (n, i)
    have hsq_ind : (fun ω => V n ω ^ 2) ⟂ᵢ[P] (fun ω => coord (n, i) ω ^ 2) :=
      (hV_indep_coord n i).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    have h := hsq_ind.integral_fun_mul_eq_mul_integral hV2.aestronglyMeasurable hξ2.aestronglyMeasurable
    calc ∫ ω, (V n ω * ξ n i ω) ^ 2 ∂P
        = ∫ ω, V n ω ^ 2 * coord (n, i) ω ^ 2 ∂P := by
            refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
            simp [coord]
            ring
      _ = (∫ ω, V n ω ^ 2 ∂P) * (∫ ω, coord (n, i) ω ^ 2 ∂P) := h
      _ = (∫ ω, V n ω ^ 2 ∂P) * 1 := by
            rw [integral_sq_eq_one_of_isStandardGaussianFamily hξ (n, i)]
      _ = ∑ k ∈ Finset.range n, (c n k) ^ 2 := by
            rw [mul_one]
            exact integral_sq_sum_coord hξ (fun k => c n k) n j

  have hD2_le : ∀ n, ∫ ω, (D n ω) ^ 2 ∂P ≤ 2 * (c n n) ^ 2 := by
    intro n
    have hbase := integral_mul_coord_sub_ite_sq_le_two hξ n i j
    have hfun : (fun ω => (D n ω) ^ 2) =ᵐ[P]
        fun ω => (c n n) ^ 2 * (ξ n i ω * ξ n j ω - if i = j then 1 else 0) ^ 2 := by
      refine Eventually.of_forall fun ω => ?_
      simp [D]
      ring
    rw [integral_congr_ae hfun, integral_const_mul]
    have hm := mul_le_mul_of_nonneg_left hbase (sq_nonneg (c n n))
    nlinarith [hm]
  have hdiff_mem : ∀ n, MemLp (fun ω => J (n + 1) ω - J n ω) 2 P := by
    intro n
    have h := (hJ_memLp (n + 1)).sub (hJ_memLp n)
    refine (memLp_congr_ae ?_).mpr h
    refine Eventually.of_forall fun ω => ?_
    simp [Pi.sub_apply]
  have hinc_sq_bound : ∀ n, ∫ ω, (J (n + 1) ω - J n ω) ^ 2 ∂P ≤
      4 * ((∑ h ∈ Finset.range n, (c h n) ^ 2) + (∑ k ∈ Finset.range n, (c n k) ^ 2)
        + (c n n) ^ 2) := by
    intro n
    let A : Ω → ℝ := fun ω => U n ω * ξ n j ω
    let B : Ω → ℝ := fun ω => V n ω * ξ n i ω
    have hAint : Integrable (fun ω => A ω ^ 2) P := by simpa [A] using hA2_int n
    have hBint : Integrable (fun ω => B ω ^ 2) P := by simpa [B] using hB2_int n
    have hD2int : Integrable (fun ω => (D n ω) ^ 2) P := (hD_mem n).integrable_sq
    have hABint : Integrable (fun ω => A ω ^ 2 + B ω ^ 2) P := by
      have h := hAint.add hBint
      refine h.congr ?_
      refine Eventually.of_forall fun ω => ?_
      simp [Pi.add_apply]
    have h4int : Integrable (fun ω => 4 * (A ω ^ 2 + B ω ^ 2)) P := hABint.const_mul 4
    have h2int : Integrable (fun ω => 2 * (D n ω) ^ 2) P := hD2int.const_mul 2
    let G : Ω → ℝ := fun ω => 4 * (A ω ^ 2 + B ω ^ 2) + 2 * (D n ω) ^ 2
    have hGint : Integrable G P := by
      have h := h4int.add h2int
      refine h.congr ?_
      refine Eventually.of_forall fun ω => ?_
      simp [G, Pi.add_apply]
    have hpoint : ∀ ω, (J (n + 1) ω - J n ω) ^ 2 ≤ G ω := by
      intro ω
      have hincn := congrFun (hinc n) ω
      have hdiff : J (n + 1) ω - J n ω = A ω + B ω + D n ω := by
        simpa [Pi.sub_apply, A, B] using hincn
      rw [hdiff]
      dsimp [G, A, B]
      nlinarith [sq_nonneg (U n ω * ξ n j ω - V n ω * ξ n i ω),
        sq_nonneg (U n ω * ξ n j ω + V n ω * ξ n i ω - D n ω)]
    have hint_le : ∫ ω, (J (n + 1) ω - J n ω) ^ 2 ∂P ≤ ∫ ω, G ω ∂P :=
      integral_mono ((hdiff_mem n).integrable_sq) hGint (fun ω => hpoint ω)
    have hG_eq : ∫ ω, G ω ∂P =
        4 * ((∫ ω, A ω ^ 2 ∂P) + (∫ ω, B ω ^ 2 ∂P)) + 2 * (∫ ω, (D n ω) ^ 2 ∂P) := by
      dsimp [G]
      rw [integral_add h4int h2int, integral_const_mul, integral_const_mul,
        integral_add hAint hBint]
    have hAeq : ∫ ω, A ω ^ 2 ∂P = ∑ h ∈ Finset.range n, (c h n) ^ 2 := by
      simpa [A] using hA2_eq n
    have hBeq : ∫ ω, B ω ^ 2 ∂P = ∑ k ∈ Finset.range n, (c n k) ^ 2 := by
      simpa [B] using hB2_eq n
    calc ∫ ω, (J (n + 1) ω - J n ω) ^ 2 ∂P
        ≤ ∫ ω, G ω ∂P := hint_le
      _ = 4 * ((∫ ω, A ω ^ 2 ∂P) + (∫ ω, B ω ^ 2 ∂P)) + 2 * (∫ ω, (D n ω) ^ 2 ∂P) := hG_eq
      _ ≤ 4 * ((∑ h ∈ Finset.range n, (c h n) ^ 2) + (∑ k ∈ Finset.range n, (c n k) ^ 2))
            + 2 * (2 * (c n n) ^ 2) := by
          have hD2 := hD2_le n
          rw [hAeq, hBeq]
          nlinarith [hD2]
      _ = 4 * ((∑ h ∈ Finset.range n, (c h n) ^ 2) + (∑ k ∈ Finset.range n, (c n k) ^ 2)
            + (c n n) ^ 2) := by ring
  have hcross_zero : ∀ n, ∫ ω, J n ω * (J (n + 1) ω - J n ω) ∂P = 0 := by
    intro n
    let Δ : Ω → ℝ := fun ω => J (n + 1) ω - J n ω
    have hΔ_mem : MemLp Δ 2 P := by simpa [Δ] using hdiff_mem n
    have hJ_mem : MemLp (J n) 2 P := hJ_memLp n
    have hΔ_int : Integrable Δ P := hΔ_mem.integrable one_le_two
    have hprod_int : Integrable (fun ω => J n ω * Δ ω) P := by
      have h := hJ_mem.integrable_mul hΔ_mem
      refine h.congr ?_
      refine Eventually.of_forall fun ω => ?_
      simp [Pi.mul_apply]
    have hpull := condExp_mul_of_aestronglyMeasurable_left (m := ℱ n)
      (hJ_meas n).aestronglyMeasurable hprod_int hΔ_int
    have hcondΔ : P[Δ | ℱ n] =ᵐ[P] 0 := by
      have h := hcond_inc n
      refine (condExp_congr_ae ?_).trans h
      refine Eventually.of_forall fun ω => ?_
      simp [Δ]
    have hprod_cond : P[fun ω => J n ω * Δ ω | ℱ n] =ᵐ[P] 0 := by
      filter_upwards [hpull, hcondΔ] with ω h1 h2
      change (P[J n * Δ | ℱ n]) ω = (0 : Ω → ℝ) ω
      rw [h1]
      simp [Pi.mul_apply, h2]
    have h_int_eq : ∫ ω, J n ω * Δ ω ∂P =
        ∫ ω, (P[fun ω => J n ω * Δ ω | ℱ n]) ω ∂P :=
      (MeasureTheory.integral_condExp (μ := P) (m := ℱ n) (ℱ.le n)).symm
    rw [h_int_eq, integral_congr_ae hprod_cond]
    simp
  have hJ_sq_step : ∀ n, ∫ ω, (J (n + 1) ω) ^ 2 ∂P =
      ∫ ω, (J n ω) ^ 2 ∂P + ∫ ω, (J (n + 1) ω - J n ω) ^ 2 ∂P := by
    intro n
    let Δ : Ω → ℝ := fun ω => J (n + 1) ω - J n ω
    have hJ2 : Integrable (fun ω => (J n ω) ^ 2) P := (hJ_memLp n).integrable_sq
    have hΔ2 : Integrable (fun ω => (Δ ω) ^ 2) P := by
      have h := (hdiff_mem n).integrable_sq
      refine h.congr ?_
      refine Eventually.of_forall fun ω => ?_
      simp [Δ]
    have hprod_int : Integrable (fun ω => J n ω * Δ ω) P := by
      have h := (hJ_memLp n).integrable_mul (show MemLp Δ 2 P by simpa [Δ] using hdiff_mem n)
      refine h.congr ?_
      refine Eventually.of_forall fun ω => ?_
      simp [Pi.mul_apply]
    have h2int : Integrable (fun ω => 2 * (J n ω * Δ ω)) P := hprod_int.const_mul 2
    have hinner_int : Integrable (fun ω => (J n ω) ^ 2 + 2 * (J n ω * Δ ω)) P := by
      have h := hJ2.add h2int
      refine h.congr ?_
      refine Eventually.of_forall fun ω => ?_
      simp [Pi.add_apply]
    have hsq : ∫ ω, (J (n + 1) ω) ^ 2 ∂P =
        ∫ ω, ((J n ω) ^ 2 + 2 * (J n ω * Δ ω)) + (Δ ω) ^ 2 ∂P := by
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      have hrew : J (n + 1) ω = J n ω + Δ ω := by
        simp [Δ]
      dsimp
      rw [hrew]
      ring
    rw [hsq]
    have hadd := integral_add hinner_int hΔ2
    have hadd2 := integral_add hJ2 h2int
    rw [hadd, hadd2, integral_const_mul, hcross_zero n]
    ring

  have hF_le_tsum : ∀ n, (∑ h ∈ Finset.range n, ∑ k ∈ Finset.range n, c h k ^ 2) ≤
      ∑' t : ℕ × ℕ, c t.1 t.2 ^ 2 := by
    intro n
    have h := Summable.sum_le_tsum
      (s := (Finset.range n) ×ˢ (Finset.range n))
      (f := fun t : ℕ × ℕ => c t.1 t.2 ^ 2)
      (fun t _ => sq_nonneg _) hc
    rwa [Finset.sum_product] at h
  have hJ_sq_le : ∀ n, ∫ ω, (J n ω) ^ 2 ∂P ≤ 4 * ∑' t : ℕ × ℕ, c t.1 t.2 ^ 2 := by
    intro n
    have hfinite : ∀ m, ∫ ω, (J m ω) ^ 2 ∂P ≤
        4 * (∑ h ∈ Finset.range m, ∑ k ∈ Finset.range m, c h k ^ 2) := by
      intro m
      induction m with
      | zero =>
          simp [J]
      | succ m ih =>
          have hsumid := sum_range_increment_identity c (m + 1)
          rw [Finset.sum_range_succ, sum_range_increment_identity c m] at hsumid
          calc ∫ ω, (J (m + 1) ω) ^ 2 ∂P
              = ∫ ω, (J m ω) ^ 2 ∂P + ∫ ω, (J (m + 1) ω - J m ω) ^ 2 ∂P :=
                  hJ_sq_step m
            _ ≤ 4 * (∑ h ∈ Finset.range m, ∑ k ∈ Finset.range m, c h k ^ 2)
                + 4 * ((∑ h ∈ Finset.range m, c h m ^ 2)
                  + (∑ k ∈ Finset.range m, c m k ^ 2) + c m m ^ 2) :=
                  add_le_add ih (hinc_sq_bound m)
            _ = 4 * ((∑ h ∈ Finset.range m, ∑ k ∈ Finset.range m, c h k ^ 2)
                + ((∑ h ∈ Finset.range m, c h m ^ 2)
                  + (∑ k ∈ Finset.range m, c m k ^ 2) + c m m ^ 2)) := by ring
            _ = 4 * (∑ h ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1), c h k ^ 2) := by
                  rw [hsumid]
    exact (hfinite n).trans (mul_le_mul_of_nonneg_left (hF_le_tsum n) (by norm_num))
  let C : ℝ := 4 * ∑' t : ℕ × ℕ, c t.1 t.2 ^ 2
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by norm_num) (tsum_nonneg fun t => sq_nonneg _)
  have hbdd : ∀ n, eLpNorm (J n) 1 P ≤ ((1 + C).toNNReal : ℝ≥0∞) := by
    intro n
    rw [eLpNorm_one_eq_lintegral_enorm (hJ_int n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hJ_int n)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ∫ ω, ‖J n ω‖ ∂P ≤ ∫ ω, (1 + J n ω ^ 2) ∂P := by
      refine integral_mono (hJ_int n).norm
        ((integrable_const 1).add (hJ_memLp n).integrable_sq) fun ω => ?_
      simp only [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|J n ω| - 1), sq_abs (J n ω), abs_nonneg (J n ω)]
    have h2 : ∫ ω, (1 + J n ω ^ 2) ∂P = 1 + ∫ ω, J n ω ^ 2 ∂P := by
      rw [integral_add (integrable_const 1) (hJ_memLp n).integrable_sq, integral_const]
      norm_num
    have h3 : ∫ ω, J n ω ^ 2 ∂P ≤ C := by
      dsimp [C]
      exact hJ_sq_le n
    calc ∫ ω, ‖J n ω‖ ∂P ≤ ∫ ω, (1 + J n ω ^ 2) ∂P := h1
      _ = 1 + ∫ ω, J n ω ^ 2 ∂P := h2
      _ ≤ 1 + C := by linarith [h3]
  let L : Ω → ℝ := ℱ.limitProcess J P
  have hL_meas : Measurable L := by
    have h := (Filtration.stronglyMeasurable_limitProcess (P := P) (𝓕 := ℱ) (X := J)).mono
      (iSup_le ℱ.le)
    exact h.measurable
  have hL_ae : ∀ᵐ ω ∂P, Tendsto (fun n => J n ω) atTop (𝓝 (L ω)) :=
    hmart.submartingale.ae_tendsto_limitProcess (R := ((1 + C).toNNReal : ℝ≥0)) hbdd
  have hJ_diff_sq : ∀ n m, n ≤ m →
      ∫ ω, (J m ω - J n ω) ^ 2 ∂P =
        (∫ ω, (J m ω) ^ 2 ∂P) - ∫ ω, (J n ω) ^ 2 ∂P := by
    intro n m hnm
    have hdiff_mem : MemLp (fun ω => J m ω - J n ω) 2 P := by
      have h := (hJ_memLp m).sub (hJ_memLp n)
      refine (memLp_congr_ae ?_).mpr h
      exact Eventually.of_forall fun ω => by simp [Pi.sub_apply]
    have hdiff_int : Integrable (fun ω => J m ω - J n ω) P := hdiff_mem.integrable one_le_two
    have hcondΔ : P[fun ω => J m ω - J n ω | ℱ n] =ᵐ[P] 0 := by
      have hmar : P[J m | ℱ n] =ᵐ[P] J n := hmart.2 n m hnm
      have hself_eq := condExp_of_stronglyMeasurable (ℱ.le n) (hadapt n) (hJ_int n)
      have hself : P[J n | ℱ n] =ᵐ[P] J n :=
        Eventually.of_forall fun ω => congrFun hself_eq ω
      have hsub := condExp_sub (hJ_int m) (hJ_int n) (ℱ n)
      have hsub_fun : (fun ω => J m ω - J n ω) =ᵐ[P] (J m - J n) :=
        Eventually.of_forall fun ω => by simp [Pi.sub_apply]
      refine ((condExp_congr_ae hsub_fun).trans hsub).trans ?_
      filter_upwards [hmar, hself] with ω h1 h2
      simp [Pi.sub_apply, h1, h2]
    have hprod_int : Integrable (fun ω => J n ω * (J m ω - J n ω)) P := by
      have h := (hJ_memLp n).integrable_mul hdiff_mem
      refine h.congr ?_
      exact Eventually.of_forall fun ω => by simp [Pi.mul_apply]
    have hpull := condExp_mul_of_aestronglyMeasurable_left (m := ℱ n)
      (hJ_meas n).aestronglyMeasurable hprod_int hdiff_int
    have hprod_cond : P[fun ω => J n ω * (J m ω - J n ω) | ℱ n] =ᵐ[P] 0 := by
      have hfun : (fun ω => J n ω * (J m ω - J n ω)) =
          (fun ω => J n ω) * (fun ω => J m ω - J n ω) := by
        funext ω
        simp [Pi.mul_apply]
      filter_upwards [hpull, hcondΔ] with ω h1 h2
      rw [hfun]
      rw [h1]
      simp [Pi.mul_apply, h2]
    have hcross : ∫ ω, J n ω * (J m ω - J n ω) ∂P = 0 := by
      have h_int_eq : ∫ ω, J n ω * (J m ω - J n ω) ∂P =
          ∫ ω, (P[fun ω => J n ω * (J m ω - J n ω) | ℱ n]) ω ∂P :=
        (MeasureTheory.integral_condExp (μ := P) (m := ℱ n) (ℱ.le n)).symm
      rw [h_int_eq, integral_congr_ae hprod_cond]
      simp
    have hsq_expand : (fun ω => (J m ω - J n ω) ^ 2) =ᵐ[P]
        fun ω => (J m ω) ^ 2 - 2 * (J n ω * (J m ω - J n ω)) - (J n ω) ^ 2 :=
      Eventually.of_forall fun ω => by ring
    have h2cross : Integrable (fun ω => 2 * (J n ω * (J m ω - J n ω))) P :=
      hprod_int.const_mul 2
    have hdiff12 : Integrable (fun ω => (J m ω) ^ 2 - 2 * (J n ω * (J m ω - J n ω))) P := by
      have h := ((hJ_memLp m).integrable_sq).sub h2cross
      refine h.congr ?_
      exact Eventually.of_forall fun ω => by simp [Pi.sub_apply]
    rw [integral_congr_ae hsq_expand]
    rw [integral_sub hdiff12 ((hJ_memLp n).integrable_sq),
      integral_sub ((hJ_memLp m).integrable_sq) h2cross, integral_const_mul, hcross]
    ring
  have hJ_sq_tsum : ∀ m, ∫ ω, (J m ω) ^ 2 ∂P =
      ∑ r ∈ Finset.range m, ∫ ω, (J (r + 1) ω - J r ω) ^ 2 ∂P := by
    intro m
    induction m with
    | zero =>
        have hJ0 : J 0 = (0 : Ω → ℝ) := by funext ω; simp [J]
        simp [hJ0]
    | succ m ih =>
        rw [hJ_sq_step m, ih, Finset.sum_range_succ]
  have hJ_diff_sum : ∀ n m, n ≤ m →
      ∫ ω, (J m ω - J n ω) ^ 2 ∂P =
        ∑ r ∈ Finset.Ico n m, ∫ ω, (J (r + 1) ω - J r ω) ^ 2 ∂P := by
    intro n m hnm
    rw [hJ_diff_sq n m hnm, hJ_sq_tsum m, hJ_sq_tsum n, Finset.sum_Ico_eq_sub _ hnm]
  let tail : ℕ → ℝ := fun n =>
    ∑' t : ℕ × ℕ, if n ≤ max t.1 t.2 then c t.1 t.2 ^ 2 else 0
  have htail_summable : ∀ n, Summable fun t : ℕ × ℕ =>
      if n ≤ max t.1 t.2 then c t.1 t.2 ^ 2 else 0 := by
    intro n
    refine Summable.of_nonneg_of_le (g := fun t : ℕ × ℕ =>
      if n ≤ max t.1 t.2 then c t.1 t.2 ^ 2 else 0)
      (f := fun t : ℕ × ℕ => c t.1 t.2 ^ 2) ?_ ?_ hc
    · intro t
      split_ifs <;> [exact sq_nonneg _; exact le_rfl]
    · intro t
      split_ifs with h
      · exact le_rfl
      · exact sq_nonneg _
  have htail_nonneg : ∀ n, 0 ≤ tail n := by
    intro n
    dsimp [tail]
    exact tsum_nonneg fun t => by
      split_ifs <;> [exact sq_nonneg _; exact le_rfl]
  let F : ℕ → ℝ := fun r =>
    ∑ h ∈ Finset.range r, ∑ k ∈ Finset.range r, c h k ^ 2
  let f : ℕ × ℕ → ℝ := fun t => c t.1 t.2 ^ 2
  have hFdiff_le_tail : ∀ n m, n ≤ m → F m - F n ≤ tail n := by
    intro n m hnm
    let A : Finset (ℕ × ℕ) := (Finset.range m) ×ˢ (Finset.range m)
    let Pm : ℕ × ℕ → Prop := fun t => n ≤ max t.1 t.2
    have hFm : F m = ∑ t ∈ A, f t := by
      simp [F, A, f, Finset.sum_product]
    have hFn : F n = ∑ t ∈ A.filter (fun t => ¬ Pm t), f t := by
      have hfilter : A.filter (fun t => ¬ Pm t) = (Finset.range n) ×ˢ (Finset.range n) := by
        ext t
        simp only [A, Pm, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      rw [hfilter, Finset.sum_product]
    have hsplit := Finset.sum_filter_add_sum_filter_not A Pm f
    have hPsum : ∑ t ∈ A.filter Pm, f t = F m - F n := by
      have hFm' : F m = (∑ t ∈ A.filter Pm, f t) + F n := by
        rw [hFm, ← hsplit, hFn]
      linarith
    rw [← hPsum]
    let g : ℕ × ℕ → ℝ := fun t => if Pm t then f t else 0
    have hsum_eq : ∑ t ∈ A.filter Pm, f t = ∑ t ∈ A.filter Pm, g t := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have hPt : Pm t := (Finset.mem_filter.mp ht).2
      simp [g, hPt]
    rw [hsum_eq]
    have hsummable : Summable g := by
      refine Summable.of_nonneg_of_le (g := g) (f := f) ?_ ?_ hc
      · intro t
        dsimp [g]
        split_ifs <;> [exact sq_nonneg _; exact le_rfl]
      · intro t
        dsimp [g]
        split_ifs with h
        · exact le_rfl
        · exact sq_nonneg _
    have hle := Summable.sum_le_tsum (s := A.filter Pm) (f := g) (fun t _ => by
      dsimp [g]
      split_ifs <;> [exact sq_nonneg _; exact le_rfl]) hsummable
    simpa [g, Pm, f, tail] using hle
  let inc : ℕ → ℝ := fun r =>
    (∑ h ∈ Finset.range r, c h r ^ 2) + (∑ k ∈ Finset.range r, c r k ^ 2) + c r r ^ 2
  have hIco_eq : ∀ n m, n ≤ m → ∑ r ∈ Finset.Ico n m, inc r = F m - F n := by
    intro n m hnm
    rw [Finset.sum_Ico_eq_sub _ hnm]
    have h1 := sum_range_increment_identity c m
    have h2 := sum_range_increment_identity c n
    simpa [F, inc] using congrArg₂ (· - ·) h1 h2
  have hinc_to_tail : ∀ n m, n ≤ m → ∑ r ∈ Finset.Ico n m, inc r ≤ tail n := by
    intro n m hnm
    rw [hIco_eq n m hnm]
    exact hFdiff_le_tail n m hnm
  have htail_step : ∀ n m, n ≤ m →
      ∫ ω, (J m ω - J n ω) ^ 2 ∂P ≤ 4 * tail n := by
    intro n m hnm
    rw [hJ_diff_sum n m hnm]
    calc ∑ r ∈ Finset.Ico n m, ∫ ω, (J (r + 1) ω - J r ω) ^ 2 ∂P
        ≤ ∑ r ∈ Finset.Ico n m, 4 * inc r := by
            refine Finset.sum_le_sum fun r _ => ?_
            simpa [inc] using hinc_sq_bound r
      _ = 4 * ∑ r ∈ Finset.Ico n m, inc r := by rw [Finset.mul_sum]
      _ ≤ 4 * tail n := by
            exact mul_le_mul_of_nonneg_left (hinc_to_tail n m hnm) (by norm_num)
  have hF_meas : ∀ n m, Measurable fun ω =>
      ENNReal.ofReal ((J (m + n) ω - J n ω) ^ 2) := by
    intro n m
    have hJm : Measurable (J (m + n)) := (hJ_meas (m + n)).mono (ℱ.le (m + n)) le_rfl
    have hJn : Measurable (J n) := (hJ_meas n).mono (ℱ.le n) le_rfl
    exact ENNReal.continuous_ofReal.measurable.comp ((hJm.sub hJn).pow_const 2)
  have hF_lim_ae : ∀ n, ∀ᵐ ω ∂P,
      Tendsto (fun m => ENNReal.ofReal ((J (m + n) ω - J n ω) ^ 2)) atTop
        (𝓝 (ENNReal.ofReal ((L ω - J n ω) ^ 2))) := by
    intro n
    filter_upwards [hL_ae] with ω hω
    have hshift : Tendsto (fun m : ℕ => J (m + n) ω) atTop (𝓝 (L ω)) :=
      hω.comp (tendsto_add_atTop_nat n)
    have hsub := hshift.sub_const (J n ω)
    have hsq : Tendsto (fun m => (J (m + n) ω - J n ω) ^ 2) atTop
        (𝓝 ((L ω - J n ω) ^ 2)) :=
      (continuous_id.pow 2).tendsto (L ω - J n ω) |>.comp hsub
    exact ENNReal.tendsto_ofReal hsq
  have htail_lin : ∀ n, ∫⁻ ω, ENNReal.ofReal ((L ω - J n ω) ^ 2) ∂P ≤
      ENNReal.ofReal (4 * tail n) := by
    intro n
    let Fseq : ℕ → Ω → ℝ≥0∞ := fun m ω =>
      ENNReal.ofReal ((J (m + n) ω - J n ω) ^ 2)
    have hFseq_meas : ∀ m, Measurable (Fseq m) := fun m => hF_meas n m
    have hinf_eq : ∀ᵐ ω ∂P,
        liminf (fun m => Fseq m ω) atTop = ENNReal.ofReal ((L ω - J n ω) ^ 2) := by
      filter_upwards [hF_lim_ae n] with ω hω
      exact Filter.Tendsto.liminf_eq hω
    have hfat := lintegral_liminf_le (μ := P) (u := atTop) (f := Fseq) hFseq_meas
    have hbound_each : ∀ m, ∫⁻ ω, Fseq m ω ∂P ≤ ENNReal.ofReal (4 * tail n) := by
      intro m
      have hreal := htail_step n (m + n) (Nat.le_add_left n m)
      have hdiff_mem : MemLp (fun ω => J (m + n) ω - J n ω) 2 P := by
        have h := (hJ_memLp (m + n)).sub (hJ_memLp n)
        refine (memLp_congr_ae ?_).mpr h
        exact Eventually.of_forall fun ω => by simp [Pi.sub_apply]
      have hconv := ofReal_integral_eq_lintegral_ofReal (hdiff_mem.integrable_sq)
        (Eventually.of_forall fun ω => sq_nonneg _)
      rw [← hconv]
      exact ENNReal.ofReal_le_ofReal hreal
    have hliminf_le : liminf (fun m => ∫⁻ ω, Fseq m ω ∂P) atTop ≤
        ENNReal.ofReal (4 * tail n) :=
      Filter.liminf_le_of_frequently_le'
        (Filter.Frequently.of_forall fun m => hbound_each m)
    calc ∫⁻ ω, ENNReal.ofReal ((L ω - J n ω) ^ 2) ∂P
        = ∫⁻ ω, liminf (fun m => Fseq m ω) atTop ∂P := (lintegral_congr_ae hinf_eq).symm
      _ ≤ liminf (fun m => ∫⁻ ω, Fseq m ω ∂P) atTop := hfat
      _ ≤ ENNReal.ofReal (4 * tail n) := hliminf_le
  have hJ0_eq : J 0 = (0 : Ω → ℝ) := by funext ω; simp [J]
  have hL_memLp : MemLp L 2 P := by
    have h0 := htail_lin 0
    have h0' : ∫⁻ ω, ENNReal.ofReal ((L ω) ^ 2) ∂P ≤ ENNReal.ofReal (4 * tail 0) := by
      simpa [hJ0_eq] using h0
    have hfin : ∫⁻ ω, ENNReal.ofReal ((L ω) ^ 2) ∂P < ∞ :=
      lt_of_le_of_lt h0' ENNReal.ofReal_lt_top
    exact memLp_two_of_lintegral_ofReal_sq_lt_top hL_meas hfin
  refine ⟨?_, ?_⟩
  · filter_upwards [hL_ae] with ω hω
    exact ⟨L ω, hω⟩
  · refine ⟨L, hL_ae, hL_memLp, ?_⟩
    intro n
    have hdiff_mem : MemLp (fun ω => L ω - J n ω) 2 P := by
      have h := hL_memLp.sub (hJ_memLp n)
      refine (memLp_congr_ae ?_).mpr h
      exact Eventually.of_forall fun ω => by simp [Pi.sub_apply]
    have hconv := ofReal_integral_eq_lintegral_ofReal (hdiff_mem.integrable_sq)
      (Eventually.of_forall fun ω => sq_nonneg _)
    have hlin := htail_lin n
    rw [← hconv] at hlin
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlin

/-- Step for [kallenberg2021], Theorem 28.19 (ii): for constant square-summable coefficients, there
is an almost sure limit `L` of the centered quadratic partial sums `M_n`, in `L²`, satisfying
`E (L - M_n)² ≤ 4 ∑_{max(h,k) ≥ n} c_{h,k}²`. -/
theorem exists_limit_and_tail_sq_joint_sum_of_summable_sq
    {ξ : ℕ → ℕ → Ω → ℝ}
    (hξ : IsStandardGaussianFamily (fun t : ℕ × ℕ => ξ t.1 t.2) P)
    {c : ℕ → ℕ → ℝ} (hc : Summable fun t : ℕ × ℕ => c t.1 t.2 ^ 2) (i j : ℕ) :
    ∃ L : Ω → ℝ,
      (∀ᵐ ω ∂P, Tendsto (fun n => ∑ h ∈ Finset.range n, ∑ k ∈ Finset.range n,
        c h k * (ξ h i ω * ξ k j ω - if i = j ∧ h = k then 1 else 0)) atTop (𝓝 (L ω))) ∧
      MemLp L 2 P ∧
      ∀ n : ℕ, ∫ ω, (L ω - (∑ h ∈ Finset.range n, ∑ k ∈ Finset.range n,
        c h k * (ξ h i ω * ξ k j ω - if i = j ∧ h = k then 1 else 0))) ^ 2 ∂P ≤
        4 * ∑' t : ℕ × ℕ, if n ≤ max t.1 t.2 then c t.1 t.2 ^ 2 else 0 :=
  (joint_const_convergence_and_tail hξ c hc i j).2

/-- Step for [kallenberg2021], Theorem 28.19 (ii): the centered quadratic partial sums of a standard
Gaussian array with constants `c` and `∑ c h k² < ∞` converge almost surely. -/
theorem ae_exists_tendsto_joint_sum_of_summable_sq
    {ξ : ℕ → ℕ → Ω → ℝ}
    (hξ : IsStandardGaussianFamily (fun t : ℕ × ℕ => ξ t.1 t.2) P)
    {c : ℕ → ℕ → ℝ} (hc : Summable fun t : ℕ × ℕ => c t.1 t.2 ^ 2) (i j : ℕ) :
    ∀ᵐ ω ∂P, ∃ x, Tendsto (fun n =>
      ∑ h ∈ Finset.range n, ∑ k ∈ Finset.range n,
        c h k * (ξ h i ω * ξ k j ω - if i = j ∧ h = k then 1 else 0)) atTop (𝓝 x) :=
  (joint_const_convergence_and_tail hξ c hc i j).1

end Kallenberg.Internal.Exchangeability
