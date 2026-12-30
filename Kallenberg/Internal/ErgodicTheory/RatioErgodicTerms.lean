/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.PositiveOperatorLp

/-! # Auxiliary results ([kallenberg2021], 26.5: the individual terms)

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.RatioErgodic`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

section IndividualTerms

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S} {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}

/-- The positive part dominates the function. -/
private lemma le_posPart (h : Lp ℝ 1 μ) : h ≤ Lp.posPart h := by
  rw [← Lp.coeFn_le]
  filter_upwards [Lp.coeFn_posPart h] with s hs
  rw [hs]
  exact le_max_left _ _

/-- The positive part is nonnegative. -/
private lemma posPart_nonneg (h : Lp ℝ 1 μ) : 0 ≤ Lp.posPart h := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [Lp.coeFn_posPart h] with s hs
  rw [hs]
  exact le_max_right _ _

/-- Almost everywhere, `S_{m+n} g = S_m g + S_n (T^m g)`. -/
private lemma ae_birkhoffSum_add_right_apply (g : Lp ℝ 1 μ) (m n : ℕ) :
    ∀ᵐ s ∂μ,
      (birkhoffSum T id (m + n) g : Lp ℝ 1 μ) s =
        (birkhoffSum T id m g : Lp ℝ 1 μ) s +
          (birkhoffSum T id n (T^[m] g) : Lp ℝ 1 μ) s := by
  have h : (birkhoffSum T id (m + n) g : Lp ℝ 1 μ) =
      (birkhoffSum T id m g : Lp ℝ 1 μ) + (birkhoffSum T id n (T^[m] g) : Lp ℝ 1 μ) :=
    birkhoffSum_add_right_apply T id m n g
  rw [h]
  exact Lp.coeFn_add _ _

/-- Almost everywhere, `S_n g ≥ 0` and `S_{n+1} g ≥ g` for `g ≥ 0`. -/
private lemma ae_birkhoffSum_nonneg_ge_self (hT : IsPositiveLpContraction T) {g : Lp ℝ 1 μ} (hg : 0 ≤ g) :
    ∀ᵐ s ∂μ, ∀ n : ℕ,
      0 ≤ (birkhoffSum T id n g : Lp ℝ 1 μ) s ∧
        g s ≤ (birkhoffSum T id (n + 1) g : Lp ℝ 1 μ) s := by
  filter_upwards [ae_birkhoffSum_nonneg_and_monotone hT.nonneg hg] with s hs n
  exact ⟨hs.1 n, by simpa using hs.2 (Nat.le_add_left 1 n)⟩

/-- The deficit `T^n f - ε S_{n+1} g` used in the telescoping argument. -/
private noncomputable def iterateDeficit (f g : Lp ℝ 1 μ) (ε : ℝ) (n : ℕ) : Lp ℝ 1 μ :=
  (T^[n] f : Lp ℝ 1 μ) - ε • (birkhoffSum T id (n + 1) g : Lp ℝ 1 μ)

/-- The deficit satisfies `h_{n+1} = T h_n - ε g`. -/
private lemma iterateDeficit_succ_eq (f g : Lp ℝ 1 μ) (ε : ℝ) (n : ℕ) :
    iterateDeficit (T := T) f g ε (n + 1) = T (iterateDeficit (T := T) f g ε n) - ε • g := by
  unfold iterateDeficit
  rw [Function.iterate_succ_apply', birkhoffSum_succ_eq_add_map (T := T) (n := n + 1)]
  rw [map_sub, map_smul, smul_add, sub_add_eq_sub_sub, sub_right_comm]

/-- The deficit satisfies `h_{n+1} ≤ T h_n⁺ - ε g`. -/
private lemma iterateDeficit_succ_le (hT : IsPositiveLpContraction T) (f g : Lp ℝ 1 μ) (ε : ℝ) (n : ℕ) :
    iterateDeficit (T := T) f g ε (n + 1) ≤
      T (Lp.posPart (iterateDeficit (T := T) f g ε n)) - ε • g := by
  rw [iterateDeficit_succ_eq (T := T)]
  exact sub_le_sub_right ((monotone_iff_map_nonneg T).2 hT.nonneg (le_posPart _)) _

/-- Almost everywhere, `h_{n+1}⁺ ≤ T h_n⁺ - ε 1_{h_{n+1} > 0} g`. -/
private lemma iterateDeficit_ae_le (hT : IsPositiveLpContraction T) (f g : Lp ℝ 1 μ) (ε : ℝ) (n : ℕ) :
    ∀ᵐ s ∂μ,
      (Lp.posPart (iterateDeficit (T := T) f g ε (n + 1)) : Lp ℝ 1 μ) s ≤
        (T (Lp.posPart (iterateDeficit (T := T) f g ε n)) : Lp ℝ 1 μ) s -
          ε * (if s ∈ {x | 0 < (iterateDeficit (T := T) f g ε (n + 1)) x} then g s else 0) := by
  have hle_lp : iterateDeficit (T := T) f g ε (n + 1) ≤
      (T (Lp.posPart (iterateDeficit (T := T) f g ε n)) : Lp ℝ 1 μ) - ε • g :=
    iterateDeficit_succ_le hT f g ε n
  have hle : (⇑(iterateDeficit (T := T) f g ε (n + 1)) : S → ℝ) ≤ᵐ[μ]
      ⇑((T (Lp.posPart (iterateDeficit (T := T) f g ε n)) : Lp ℝ 1 μ) - ε • g) :=
    (Lp.coeFn_le _ _).mpr hle_lp
  have hsub := Lp.coeFn_sub (T (Lp.posPart (iterateDeficit (T := T) f g ε n)) : Lp ℝ 1 μ) (ε • g)
  have hsmul := Lp.coeFn_smul ε g
  have hpos := Lp.coeFn_posPart (iterateDeficit (T := T) f g ε (n + 1))
  have hTnonneg : 0 ≤ᵐ[μ] ⇑(T (Lp.posPart (iterateDeficit (T := T) f g ε n)) : Lp ℝ 1 μ) :=
    (Lp.coeFn_nonneg _).mpr (hT.nonneg _ (posPart_nonneg _))
  filter_upwards [hle, hsub, hsmul, hpos, hTnonneg] with s hle_s hsub_s hsmul_s hpos_s hTnonneg_s
  have hx_le : (iterateDeficit (T := T) f g ε (n + 1)) s ≤
      (T (Lp.posPart (iterateDeficit (T := T) f g ε n)) : Lp ℝ 1 μ) s - ε * g s := by
    have h1 := hle_s
    rw [hsub_s, Pi.sub_apply, hsmul_s, Pi.smul_apply] at h1
    exact h1
  rw [hpos_s]
  by_cases hx : 0 < (iterateDeficit (T := T) f g ε (n + 1)) s
  · simp only [hx, ite_true, max_eq_left (le_of_lt hx)]
    exact hx_le
  · simp only [hx, ite_false, mul_zero, sub_zero, max_eq_right (le_of_not_gt hx)]
    exact hTnonneg_s

/-- The set where the deficit is positive is measurable. -/
private lemma measurableSet_iterateDeficit_pos (f g : Lp ℝ 1 μ) (ε : ℝ) (n : ℕ) :
    MeasurableSet {x : S | 0 < (iterateDeficit (T := T) f g ε n) x} := by
  have hm : Measurable fun x : S => (iterateDeficit (T := T) f g ε n) x :=
    (Lp.stronglyMeasurable (iterateDeficit (T := T) f g ε n)).measurable
  exact measurableSet_lt measurable_const hm

/-- Integrating the pointwise step inequality gives the telescoping step. -/
private lemma integral_iterateDeficit_succ_le
    (hT : IsPositiveLpContraction T) (f g : Lp ℝ 1 μ) (ε : ℝ) (n : ℕ) :
    ε * ∫ s in {x : S | 0 < (iterateDeficit (T := T) f g ε (n + 1)) x}, g s ∂μ ≤
      (∫ s, (Lp.posPart (iterateDeficit (T := T) f g ε n) : Lp ℝ 1 μ) s ∂μ) -
        ∫ s, (Lp.posPart (iterateDeficit (T := T) f g ε (n + 1)) : Lp ℝ 1 μ) s ∂μ := by
  set A : Set S := {x : S | 0 < (iterateDeficit (T := T) f g ε (n + 1)) x} with hAdef
  have hA : MeasurableSet A := measurableSet_iterateDeficit_pos (T := T) f g ε (n + 1)
  have hg_int : Integrable (fun s => g s) μ := memLp_one_iff_integrable.mp (Lp.memLp g)
  have h_int_l : Integrable (fun s => (Lp.posPart (iterateDeficit (T := T) f g ε (n + 1)) : Lp ℝ 1 μ) s) μ :=
    memLp_one_iff_integrable.mp (Lp.memLp _)
  have h_int_T : Integrable (fun s => (T (Lp.posPart (iterateDeficit (T := T) f g ε n)) : Lp ℝ 1 μ) s) μ :=
    memLp_one_iff_integrable.mp (Lp.memLp _)
  have h_int_ind : Integrable (fun s => ε * (if s ∈ A then g s else 0)) μ := by
    have hind : Integrable (A.indicator fun s => g s) μ := hg_int.indicator hA
    have := hind.const_mul ε
    simpa [Set.indicator] using this
  have h_int_rhs : Integrable
      (fun s => (T (Lp.posPart (iterateDeficit (T := T) f g ε n)) : Lp ℝ 1 μ) s -
        ε * (if s ∈ A then g s else 0)) μ :=
    h_int_T.sub h_int_ind
  have hmono : ∫ s, (Lp.posPart (iterateDeficit (T := T) f g ε (n + 1)) : Lp ℝ 1 μ) s ∂μ ≤
      ∫ s, ((T (Lp.posPart (iterateDeficit (T := T) f g ε n)) : Lp ℝ 1 μ) s -
        ε * (if s ∈ A then g s else 0)) ∂μ :=
    integral_mono_ae h_int_l h_int_rhs (iterateDeficit_ae_le hT f g ε n)
  have hrewrite : ∫ s, ((T (Lp.posPart (iterateDeficit (T := T) f g ε n)) : Lp ℝ 1 μ) s -
        ε * (if s ∈ A then g s else 0)) ∂μ =
      (∫ s, (T (Lp.posPart (iterateDeficit (T := T) f g ε n)) : Lp ℝ 1 μ) s ∂μ) -
        ε * ∫ s in A, g s ∂μ := by
    rw [integral_sub h_int_T h_int_ind, integral_const_mul]
    have hind : ∫ (s : S), (if s ∈ A then g s else 0) ∂μ = ∫ s in A, g s ∂μ := by
      simpa [Set.indicator] using integral_indicator (μ := μ) (f := fun s => g s) hA
    rw [hind]
  rw [hrewrite] at hmono
  have hnorm1 : ∫ s, (T (Lp.posPart (iterateDeficit (T := T) f g ε n)) : Lp ℝ 1 μ) s ∂μ ≤
      ∫ s, (Lp.posPart (iterateDeficit (T := T) f g ε n) : Lp ℝ 1 μ) s ∂μ := by
    rw [integral_eq_norm_of_nonneg _ (hT.nonneg _ (posPart_nonneg _)),
      integral_eq_norm_of_nonneg _ (posPart_nonneg _)]
    exact hT.norm_le _
  linarith

/-- The positive part of `h_0 = f - ε g` is at most `f` in `L¹`. -/
private lemma posPart_iterateDeficit_zero_le {f g : Lp ℝ 1 μ}
    (hf : 0 ≤ f) (hg : 0 ≤ g) {ε : ℝ} (hε : 0 < ε) :
    Lp.posPart (iterateDeficit (T := T) f g ε 0) ≤ f := by
  have hS1 : (birkhoffSum T id 1 g : Lp ℝ 1 μ) = g := by
    simp
  have hdef : iterateDeficit (T := T) f g ε 0 = f - ε • g := by
    unfold iterateDeficit
    simp [hS1]
  rw [← Lp.coeFn_le]
  filter_upwards [Lp.coeFn_posPart (iterateDeficit (T := T) f g ε 0),
    Lp.coeFn_sub f (ε • g),
    Lp.coeFn_smul ε g,
    (Lp.coeFn_nonneg f).mpr hf,
    (Lp.coeFn_nonneg g).mpr hg] with s hpos hsub hsmul hf_s hg_s
  have hval : (iterateDeficit (T := T) f g ε 0) s = f s - ε * g s := by
    rw [hdef, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul]
  rw [hpos, hval]
  have hf_s' : 0 ≤ f s := hf_s
  have hsub_le : f s - ε * g s ≤ f s := by
    have : 0 ≤ ε * g s := mul_nonneg hε.le hg_s
    linarith
  exact max_le hsub_le hf_s'

/-- The integral of the positive part of `h_0 = f - ε g` is at most `∫ f`. -/
private lemma integral_posPart_iterateDeficit_zero_le
    {f g : Lp ℝ 1 μ} (hf : 0 ≤ f) (hg : 0 ≤ g) {ε : ℝ} (hε : 0 < ε) :
    ∫ s, (Lp.posPart (iterateDeficit (T := T) f g ε 0) : Lp ℝ 1 μ) s ∂μ ≤
      ∫ s, f s ∂μ :=
  integral_mono_ae (memLp_one_iff_integrable.mp (Lp.memLp _))
    (memLp_one_iff_integrable.mp (Lp.memLp f))
    ((Lp.coeFn_le _ _).mpr (posPart_iterateDeficit_zero_le hf hg hε))

/-- Telescoping the step inequality gives the bound `ε ∑_{n<N} ∫_{A_{n+1}} g ≤ ∫ f`. -/
private lemma telescope_bound
    (hT : IsPositiveLpContraction T) {f g : Lp ℝ 1 μ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ε * ∑ n ∈ Finset.range N,
        ∫ s in {x : S | 0 < (iterateDeficit (T := T) f g ε (n + 1)) x}, g s ∂μ ≤
      ∫ s, f s ∂μ := by
  have hstep : ∀ n : ℕ,
      ε * ∫ s in {x : S | 0 < (iterateDeficit (T := T) f g ε (n + 1)) x}, g s ∂μ ≤
        (∫ s, (Lp.posPart (iterateDeficit (T := T) f g ε n) : Lp ℝ 1 μ) s ∂μ) -
          ∫ s, (Lp.posPart (iterateDeficit (T := T) f g ε (n + 1)) : Lp ℝ 1 μ) s ∂μ :=
    fun n => integral_iterateDeficit_succ_le hT f g ε n
  calc
    ε * ∑ n ∈ Finset.range N,
        ∫ s in {x : S | 0 < (iterateDeficit (T := T) f g ε (n + 1)) x}, g s ∂μ
        = ∑ n ∈ Finset.range N,
            ε * ∫ s in {x : S | 0 < (iterateDeficit (T := T) f g ε (n + 1)) x}, g s ∂μ := by
          rw [Finset.mul_sum]
    _ ≤ ∑ n ∈ Finset.range N,
          ((∫ s, (Lp.posPart (iterateDeficit (T := T) f g ε n) : Lp ℝ 1 μ) s ∂μ) -
            ∫ s, (Lp.posPart (iterateDeficit (T := T) f g ε (n + 1)) : Lp ℝ 1 μ) s ∂μ) :=
          Finset.sum_le_sum fun n _ => hstep n
    _ = (∫ s, (Lp.posPart (iterateDeficit (T := T) f g ε 0) : Lp ℝ 1 μ) s ∂μ) -
          ∫ s, (Lp.posPart (iterateDeficit (T := T) f g ε N) : Lp ℝ 1 μ) s ∂μ := by
          rw [Finset.sum_range_sub']
    _ ≤ ∫ s, (Lp.posPart (iterateDeficit (T := T) f g ε 0) : Lp ℝ 1 μ) s ∂μ := by
          have hnonneg : 0 ≤ ∫ s, (Lp.posPart (iterateDeficit (T := T) f g ε N) : Lp ℝ 1 μ) s ∂μ :=
            integral_nonneg_of_ae ((Lp.coeFn_nonneg _).mpr (posPart_nonneg _))
          linarith
    _ ≤ ∫ s, f s ∂μ := integral_posPart_iterateDeficit_zero_le hf hg hε

/-- The telescoping bound in `ℝ≥0∞`. -/
private lemma ofReal_sum_setIntegral_le
    (hT : IsPositiveLpContraction T) {f g : Lp ℝ 1 μ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ENNReal.ofReal ε *
      ∑ n ∈ Finset.range N,
        ∫⁻ s in {x : S | 0 < (iterateDeficit (T := T) f g ε (n + 1)) x},
          ENNReal.ofReal (g s) ∂μ ≤
      ENNReal.ofReal (∫ s, f s ∂μ) := by
  set S_N : ℝ := ∑ n ∈ Finset.range N,
    ∫ s in {x : S | 0 < (iterateDeficit (T := T) f g ε (n + 1)) x}, g s ∂μ with hS_N
  have hnonneg_term : ∀ n ∈ Finset.range N,
      0 ≤ ∫ s in {x : S | 0 < (iterateDeficit (T := T) f g ε (n + 1)) x}, g s ∂μ := by
    intro n _
    exact integral_nonneg_of_ae (ae_restrict_of_ae ((Lp.coeFn_nonneg g).mpr hg))
  have hreal : ε * S_N ≤ ∫ s, f s ∂μ := telescope_bound hT hf hg hε N
  have hS : ENNReal.ofReal S_N =
      ∑ n ∈ Finset.range N,
        ∫⁻ s in {x : S | 0 < (iterateDeficit (T := T) f g ε (n + 1)) x},
          ENNReal.ofReal (g s) ∂μ := by
    rw [hS_N, ENNReal.ofReal_sum_of_nonneg hnonneg_term]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact ofReal_integral_eq_lintegral_ofReal (memLp_one_iff_integrable.mp (Lp.memLp g)).integrableOn
      (ae_restrict_of_ae ((Lp.coeFn_nonneg g).mpr hg))
  rw [← hS, ← ENNReal.ofReal_mul hε.le]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Summing over all `n`, the lintegral of the exceedance indicators is finite. -/
private lemma tsum_lintegral_iterateDeficit_le
    (hT : IsPositiveLpContraction T) {f g : Lp ℝ 1 μ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    {ε : ℝ} (hε : 0 < ε) :
    ∑' n : ℕ,
        ∫⁻ s in {x : S | 0 < (iterateDeficit (T := T) f g ε (n + 1)) x},
          ENNReal.ofReal (g s) ∂μ ≤
      ENNReal.ofReal (∫ s, f s ∂μ) * (ENNReal.ofReal ε)⁻¹ := by
  have hε0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have hεtop : ENNReal.ofReal ε ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  have hN := ofReal_sum_setIntegral_le hT hf hg hε N
  calc
    ∑ n ∈ Finset.range N,
        ∫⁻ s in {x : S | 0 < (iterateDeficit (T := T) f g ε (n + 1)) x},
          ENNReal.ofReal (g s) ∂μ
        = (ENNReal.ofReal ε)⁻¹ *
            (ENNReal.ofReal ε * ∑ n ∈ Finset.range N,
              ∫⁻ s in {x : S | 0 < (iterateDeficit (T := T) f g ε (n + 1)) x},
                ENNReal.ofReal (g s) ∂μ) := by
            rw [ENNReal.inv_mul_cancel_left hε0 hεtop]
    _ ≤ (ENNReal.ofReal ε)⁻¹ * ENNReal.ofReal (∫ s, f s ∂μ) :=
            mul_le_mul_right hN _
    _ = ENNReal.ofReal (∫ s, f s ∂μ) * (ENNReal.ofReal ε)⁻¹ := by rw [mul_comm]

/-- Almost everywhere, the sum of the indicators of exceedance is finite. -/
private lemma ae_tsum_indicator_lt_top
    (hT : IsPositiveLpContraction T) {f g : Lp ℝ 1 μ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ s ∂μ,
      (∑' n : ℕ, ({x : S | 0 < (iterateDeficit (T := T) f g ε (n + 1)) x}).indicator
        (fun s => ENNReal.ofReal (g s)) s) < ⊤ := by
  let A : ℕ → Set S := fun k => {x : S | 0 < (iterateDeficit (T := T) f g ε k) x}
  let F : S → ℝ≥0∞ := fun s =>
    ∑' n : ℕ, (A (n + 1)).indicator (fun s => ENNReal.ofReal (g s)) s
  have hg_meas : Measurable fun s => ENNReal.ofReal (g s) :=
    (Lp.stronglyMeasurable g).measurable.ennreal_ofReal
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k =>
    measurableSet_iterateDeficit_pos (T := T) f g ε k
  have hterm_meas : ∀ n : ℕ,
      Measurable fun s => (A (n + 1)).indicator (fun s => ENNReal.ofReal (g s)) s := by
    intro n
    exact hg_meas.indicator (hA_meas (n + 1))
  have hF_meas : Measurable F := Measurable.tsum hterm_meas
  have hlintegral : ∫⁻ s, F s ∂μ =
      ∑' n : ℕ, ∫⁻ s in A (n + 1), ENNReal.ofReal (g s) ∂μ := by
    change ∫⁻ s, ∑' n : ℕ, (A (n + 1)).indicator (fun s => ENNReal.ofReal (g s)) s ∂μ = _
    rw [lintegral_tsum (fun n => (hterm_meas n).aemeasurable)]
    exact tsum_congr fun n => lintegral_indicator (hA_meas (n + 1)) _
  have hle := tsum_lintegral_iterateDeficit_le hT hf hg hε
  have hC_lt_top : ENNReal.ofReal (∫ s, f s ∂μ) * (ENNReal.ofReal ε)⁻¹ < ⊤ := by
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hε)
  have hsum_lt_top : (∑' n : ℕ, ∫⁻ s in A (n + 1), ENNReal.ofReal (g s) ∂μ) < ⊤ :=
    lt_of_le_of_lt hle hC_lt_top
  have hint_neq_top : ∫⁻ s, F s ∂μ ≠ ⊤ := by
    rw [hlintegral]
    exact hsum_lt_top.ne
  exact ae_lt_top hF_meas hint_neq_top

/-- For `f, g ≥ 0` and `ε > 0`, almost everywhere on `{g > 0}`, one has `T^(n+1) f ≤ ε S_{n+2} g`
from some index on. -/
private lemma ae_eventually_iterate_succ_le_mul_birkhoffSum
    (hT : IsPositiveLpContraction T) {f g : Lp ℝ 1 μ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ s ∂μ, 0 < g s →
      ∀ᶠ n : ℕ in atTop,
        (T^[n + 1] f : Lp ℝ 1 μ) s ≤ ε * (birkhoffSum T id (n + 2) g : Lp ℝ 1 μ) s := by
  have hF := ae_tsum_indicator_lt_top hT hf hg hε
  have hdef : ∀ᵐ s ∂μ, ∀ n : ℕ,
      (iterateDeficit (T := T) f g ε (n + 1)) s =
        (T^[n + 1] f : Lp ℝ 1 μ) s - ε * (birkhoffSum T id (n + 2) g : Lp ℝ 1 μ) s := by
    refine ae_all_iff.2 fun n => ?_
    filter_upwards [Lp.coeFn_sub ((T^[n + 1] f : Lp ℝ 1 μ))
        (ε • (birkhoffSum T id (n + 2) g : Lp ℝ 1 μ)),
      Lp.coeFn_smul ε (birkhoffSum T id (n + 2) g : Lp ℝ 1 μ)] with s hsub hsmul
    unfold iterateDeficit
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul]
  filter_upwards [hF, hdef] with s hF_s hdef_s hg_pos
  let c : ℝ≥0∞ := ENNReal.ofReal (g s)
  have hc : 0 < c := ENNReal.ofReal_pos.mpr hg_pos
  let u : ℕ → ℝ≥0∞ := fun n =>
    ({x : S | 0 < (iterateDeficit (T := T) f g ε (n + 1)) x}).indicator
      (fun s => ENNReal.ofReal (g s)) s
  have hu_ne_top : ∑' n : ℕ, u n ≠ ⊤ := hF_s.ne
  have hlim : Tendsto u atTop (𝓝 0) := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hu_ne_top
  have hev : ∀ᶠ n : ℕ in atTop, u n < c := hlim.eventually (Iio_mem_nhds hc)
  filter_upwards [hev] with n hn
  have hnotmem : s ∉ {x : S | 0 < (iterateDeficit (T := T) f g ε (n + 1)) x} := by
    intro hmem
    have : u n = c := by
      simp [u, hmem, c]
    rw [this] at hn
    exact lt_irrefl c hn
  have hle : (iterateDeficit (T := T) f g ε (n + 1)) s ≤ 0 :=
    le_of_not_gt hnotmem
  rw [hdef_s n] at hle
  linarith

/-- For `f, g ≥ 0` and `ε > 0`, almost everywhere on `{g > 0}`, one has `T^n f ≤ ε S_{n+1} g` from
some index on. -/
private lemma ae_eventually_iterate_le_mul_birkhoffSum
    (hT : IsPositiveLpContraction T) {f g : Lp ℝ 1 μ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ s ∂μ, 0 < g s →
      ∀ᶠ n : ℕ in atTop,
        (T^[n] f : Lp ℝ 1 μ) s ≤ ε * (birkhoffSum T id (n + 1) g : Lp ℝ 1 μ) s := by
  filter_upwards [ae_eventually_iterate_succ_le_mul_birkhoffSum hT hf hg hε] with s hs hg_pos
  rw [eventually_atTop] at hs ⊢
  obtain ⟨N, hN⟩ := hs hg_pos
  refine ⟨N + 1, fun n hn => ?_⟩
  have hNn : N ≤ n - 1 := by omega
  have h := hN (n - 1) hNn
  have hn1 : n - 1 + 1 = n := by omega
  have hn2 : n - 1 + 2 = n + 1 := by omega
  simpa [hn1, hn2] using h

/-- For fixed `ε > 0`, the ratio is eventually in `[0, ε]` where `g > 0`. -/
private lemma ae_eventually_ratio_nonneg_le
    (hT : IsPositiveLpContraction T) {f g : Lp ℝ 1 μ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ s ∂μ, 0 < g s →
      ∀ᶠ n : ℕ in atTop,
        0 ≤ (T^[n] f : Lp ℝ 1 μ) s / (birkhoffSum T id (n + 1) g : Lp ℝ 1 μ) s ∧
        (T^[n] f : Lp ℝ 1 μ) s / (birkhoffSum T id (n + 1) g : Lp ℝ 1 μ) s ≤ ε := by
  have hle := ae_eventually_iterate_le_mul_birkhoffSum hT hf hg hε
  have hf_nonneg : ∀ᵐ s ∂μ, ∀ n : ℕ, 0 ≤ (T^[n] f : Lp ℝ 1 μ) s := by
    refine ae_all_iff.2 fun n => ?_
    exact (Lp.coeFn_nonneg (T^[n] f : Lp ℝ 1 μ)).mpr (iterate_nonneg hT.nonneg hf n)
  have hg_birk := ae_birkhoffSum_nonneg_ge_self hT hg
  filter_upwards [hle, hf_nonneg, hg_birk] with s hle_s hf_s hg_birk_s
  intro hg_pos
  filter_upwards [hle_s hg_pos] with n hn
  have hden_pos : 0 < (birkhoffSum T id (n + 1) g : Lp ℝ 1 μ) s :=
    lt_of_lt_of_le hg_pos (hg_birk_s n).2
  have hnum_nonneg : 0 ≤ (T^[n] f : Lp ℝ 1 μ) s := hf_s n
  constructor
  · exact div_nonneg hnum_nonneg hden_pos.le
  · exact (div_le_iff₀ hden_pos).mpr hn

/-- For `f, g ≥ 0`, `T^n f / S_{n+1} g → 0` almost everywhere on `{g > 0}`. -/
private lemma ae_tendsto_iterate_div_birkhoffSum_zero_of_nonneg
    (hT : IsPositiveLpContraction T) {f g : Lp ℝ 1 μ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    ∀ᵐ s ∂μ, 0 < g s →
      Tendsto (fun n : ℕ ↦ (T^[n] f : Lp ℝ 1 μ) s /
        (birkhoffSum T id (n + 1) g : Lp ℝ 1 μ) s) atTop (𝓝 0) := by
  have hforall : ∀ j : ℕ, ∀ᵐ s ∂μ, 0 < g s →
      ∀ᶠ n : ℕ in atTop,
        0 ≤ (T^[n] f : Lp ℝ 1 μ) s / (birkhoffSum T id (n + 1) g : Lp ℝ 1 μ) s ∧
        (T^[n] f : Lp ℝ 1 μ) s / (birkhoffSum T id (n + 1) g : Lp ℝ 1 μ) s ≤ (1 : ℝ) / (j + 1) := by
    intro j
    have hj : (0 : ℝ) < 1 / (j + 1) := by positivity
    exact ae_eventually_ratio_nonneg_le hT hf hg hj
  filter_upwards [ae_all_iff.2 hforall] with s hs hg_s
  rw [Metric.tendsto_atTop]
  intro δ hδ
  rw [← eventually_atTop]
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
  filter_upwards [(hs j) hg_s] with n hn
  have habs : |(T^[n] f : Lp ℝ 1 μ) s / (birkhoffSum T id (n + 1) g : Lp ℝ 1 μ) s| < δ := by
    rw [abs_of_nonneg hn.1]
    exact lt_of_le_of_lt hn.2 hj
  rw [Real.dist_eq, sub_zero]
  exact habs

/-- For `f, g ≥ 0`, `T^n f / S_{n+1} g → 0` almost everywhere on `{S_∞ g > 0}`. -/
private lemma ae_tendsto_iterate_div_birkhoffSum_zero_of_nonneg_orbitSum
    (hT : IsPositiveLpContraction T) {f g : Lp ℝ 1 μ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    ∀ᵐ s ∂μ, 0 < orbitSum T g s →
      Tendsto (fun n : ℕ ↦ (T^[n] f : Lp ℝ 1 μ) s /
        (birkhoffSum T id (n + 1) g : Lp ℝ 1 μ) s) atTop (𝓝 0) := by
  have hlim_all : ∀ᵐ s ∂μ, ∀ m : ℕ, 0 < (T^[m] g : Lp ℝ 1 μ) s →
      Tendsto (fun n : ℕ ↦ (T^[n] (T^[m] f) : Lp ℝ 1 μ) s /
        (birkhoffSum T id (n + 1) (T^[m] g) : Lp ℝ 1 μ) s) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun m => ?_
    exact ae_tendsto_iterate_div_birkhoffSum_zero_of_nonneg hT
      (iterate_nonneg hT.nonneg hf m) (iterate_nonneg hT.nonneg hg m)
  have hf_nonneg : ∀ᵐ s ∂μ, ∀ m : ℕ, 0 ≤ (T^[m] f : Lp ℝ 1 μ) s := by
    refine ae_all_iff.2 fun m => ?_
    exact (Lp.coeFn_nonneg _).mpr (iterate_nonneg hT.nonneg hf m)
  have hg_birk := ae_birkhoffSum_nonneg_ge_self hT hg
  have h_ge : ∀ᵐ s ∂μ, ∀ m n : ℕ,
      0 ≤ (birkhoffSum T id n (T^[m] g) : Lp ℝ 1 μ) s ∧
        (T^[m] g : Lp ℝ 1 μ) s ≤ (birkhoffSum T id (n + 1) (T^[m] g) : Lp ℝ 1 μ) s := by
    refine ae_all_iff.2 fun m => ?_
    exact ae_birkhoffSum_nonneg_ge_self hT (iterate_nonneg hT.nonneg hg m)
  have h_add : ∀ᵐ s ∂μ, ∀ m n : ℕ,
      (birkhoffSum T id (n + m + 1) g : Lp ℝ 1 μ) s =
        (birkhoffSum T id m g : Lp ℝ 1 μ) s +
          (birkhoffSum T id (n + 1) (T^[m] g) : Lp ℝ 1 μ) s := by
    refine ae_all_iff.2 fun m => ae_all_iff.2 fun n => ?_
    have h_idx : m + (n + 1) = n + m + 1 := by omega
    simpa [h_idx] using ae_birkhoffSum_add_right_apply (T := T) g m (n + 1)
  filter_upwards [hlim_all, hf_nonneg, hg_birk, h_ge, h_add] with s hlim_s hf_s hg_birk_s h_ge_s h_add_s
  intro horb
  have hex : ∃ m : ℕ, 0 < (T^[m] g : Lp ℝ 1 μ) s := by
    by_contra h
    have hle0 : ∀ k : ℕ, (T^[k] g : Lp ℝ 1 μ) s ≤ 0 := by
      intro k
      exact le_of_not_gt (fun hk => h ⟨k, hk⟩)
    have hzero : ∀ k : ℕ, ENNReal.ofReal ((T^[k] g : Lp ℝ 1 μ) s) = 0 := by
      intro k
      exact ENNReal.ofReal_eq_zero.mpr (hle0 k)
    have hsum0 : orbitSum T g s = 0 := by
      rw [orbitSum, ENNReal.tsum_eq_zero]
      exact hzero
    exact (ne_of_gt horb) hsum0
  obtain ⟨m, hm_pos⟩ := hex
  have hlim_m := hlim_s m hm_pos
  have hlim_m' : Tendsto (fun n : ℕ ↦
      (T^[n + m] f : Lp ℝ 1 μ) s /
        (birkhoffSum T id (n + 1) (T^[m] g) : Lp ℝ 1 μ) s) atTop (𝓝 0) := by
    simpa only [Function.iterate_add_apply] using hlim_m
  let u : ℕ → ℝ := fun k =>
    (T^[k] f : Lp ℝ 1 μ) s / (birkhoffSum T id (k + 1) g : Lp ℝ 1 μ) s
  let a : ℕ → ℝ := fun n =>
    (T^[n + m] f : Lp ℝ 1 μ) s /
      (birkhoffSum T id (n + 1) (T^[m] g) : Lp ℝ 1 μ) s
  have hle : ∀ n : ℕ, ‖u (n + m)‖ ≤ a n := by
    intro n
    have hden_pos : 0 < (birkhoffSum T id (n + 1) (T^[m] g) : Lp ℝ 1 μ) s :=
      lt_of_lt_of_le hm_pos (h_ge_s m n).2
    have hfull_pos : 0 < (birkhoffSum T id (n + m + 1) g : Lp ℝ 1 μ) s := by
      rw [h_add_s m n]
      linarith [(hg_birk_s m).1, hden_pos]
    have hden_le : (birkhoffSum T id (n + 1) (T^[m] g) : Lp ℝ 1 μ) s ≤
        (birkhoffSum T id (n + m + 1) g : Lp ℝ 1 μ) s := by
      rw [h_add_s m n]
      linarith [(hg_birk_s m).1]
    have hnum_nonneg : 0 ≤ (T^[n + m] f : Lp ℝ 1 μ) s := hf_s (n + m)
    have hquot_nonneg : 0 ≤ u (n + m) := div_nonneg hnum_nonneg hfull_pos.le
    have hquot_le : u (n + m) ≤ a n := by
      exact div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
    rw [Real.norm_eq_abs, abs_of_nonneg hquot_nonneg]
    exact hquot_le
  have hu_shift : Tendsto (fun n : ℕ ↦ u (n + m)) atTop (𝓝 0) :=
    squeeze_zero_norm hle hlim_m'
  exact (tendsto_add_atTop_iff_nat m).mp hu_shift

/-- [kallenberg2021], Lemma 26.5: under the assumptions of Theorem 26.4, `T^n f / S_{n+1} g → 0`
almost everywhere on the set where `S_∞ g > 0`. -/
theorem ae_tendsto_iterate_div_birkhoffSum_zero
    (hT : IsPositiveLpContraction T) (f : Lp ℝ 1 μ) {g : Lp ℝ 1 μ} (hg : 0 ≤ g) :
    ∀ᵐ s ∂μ, 0 < orbitSum T g s →
      Tendsto (fun n : ℕ ↦ (T^[n] f : Lp ℝ 1 μ) s / (birkhoffSum T id (n + 1) g : Lp ℝ 1 μ) s) atTop (𝓝 0) := by
  have h_abs := ae_tendsto_iterate_div_birkhoffSum_zero_of_nonneg_orbitSum hT
    (f := |f|) (g := g) (abs_nonneg f) hg
  have habs_iter : ∀ᵐ s ∂μ, ∀ k : ℕ,
      |(T^[k] f : Lp ℝ 1 μ) s| ≤ (T^[k] |f| : Lp ℝ 1 μ) s := by
    refine ae_all_iff.2 fun k => ?_
    filter_upwards [Lp.coeFn_abs (T^[k] f : Lp ℝ 1 μ),
      (Lp.coeFn_le _ _).mpr (abs_iterate_le hT.nonneg f k)] with s habs hle
    rwa [habs] at hle
  have hg_birk := ae_birkhoffSum_nonneg_ge_self hT hg
  have hf_abs_nonneg : ∀ᵐ s ∂μ, ∀ k : ℕ, 0 ≤ (T^[k] |f| : Lp ℝ 1 μ) s := by
    refine ae_all_iff.2 fun k => ?_
    exact (Lp.coeFn_nonneg _).mpr (iterate_nonneg hT.nonneg (abs_nonneg f) k)
  filter_upwards [h_abs, habs_iter, hg_birk, hf_abs_nonneg] with
    s h_abs_s habs_s hg_birk_s hf_abs_s horb
  have hlim := h_abs_s horb
  refine squeeze_zero_norm (a := fun n : ℕ =>
    (T^[n] |f| : Lp ℝ 1 μ) s / (birkhoffSum T id (n + 1) g : Lp ℝ 1 μ) s) ?_ hlim
  intro n
  have hden_nonneg : 0 ≤ (birkhoffSum T id (n + 1) g : Lp ℝ 1 μ) s := (hg_birk_s (n + 1)).1
  have hnum : |(T^[n] f : Lp ℝ 1 μ) s| ≤ (T^[n] |f| : Lp ℝ 1 μ) s := habs_s n
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hden_nonneg]
  exact div_le_div_of_nonneg_right hnum hden_nonneg

end IndividualTerms

end Kallenberg.Internal.ErgodicTheory
