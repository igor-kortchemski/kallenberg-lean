/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.Internal.JumpProcess.ContinuousTimeChains
public import Kallenberg.Markov.ChainDefinitions
public import Kallenberg.Internal.Markov.Coupling
public import Kallenberg.Internal.Markov.Ergodic

public import Kallenberg.Internal.JumpProcess.Synthesis
import all Kallenberg.Internal.JumpProcess.Synthesis
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.JumpProcess.RateKernel
public import Kallenberg.Internal.JumpProcess.BackwardEquation

/-! # Auxiliary results ([kallenberg2021], 13.13)

Lemmas for the proofs of the statements of `Kallenberg.JumpProcess.ContinuousTimeChains`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

set_option linter.style.longFile 4600

namespace Kallenberg.Internal.JumpProcess

/-! ### Convergence of the transition kernels -/

/-- For a transition semigroup, the power of a single-step kernel is the semigroup at the multiplied
time. -/
private lemma kernel_pow_mu_mul {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S}
    (hμ : Kernel.IsTransitionSemigroup μ) (h : ℝ≥0) (n : ℕ) :
    (μ h) ^ n = μ ((n : ℝ≥0) * h) := by
  induction n with
  | zero =>
      rw [pow_zero]
      simpa [hμ.zero] using (show (1 : Kernel S S) = Kernel.id from rfl)
  | succ n ih =>
      rw [pow_succ, ih]
      have harg : (((n + 1 : ℕ) : ℝ≥0) * h) = h + (n : ℝ≥0) * h := by
        rw [Nat.cast_add, Nat.cast_one]; ring
      rw [harg, hμ.add]
      rfl

/-- Every state is aperiodic for every skeleton of a pure jump-type chain, since the diagonal is
positive. -/
private lemma isAperiodicState_mu {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {μ : ℝ≥0 → Kernel S S}
    {Q : Kernel S (PureJumpPath S)} (hQ : IsPureJumpFamily μ Q) (j : S) (h : ℝ≥0) :
    (μ h).IsAperiodicState j := by
  unfold ProbabilityTheory.Kernel.IsAperiodicState
  have hper := (Kallenberg.Internal.Markov.period_eq_iff (μ h) j).1 1
  refine hper.2 ⟨⟨1, le_rfl, by simpa using transition_self_pos hQ h j⟩, ?_⟩
  intro m
  constructor
  · intro hm
    have hm1 : m = 1 := Nat.dvd_one.1 hm
    subst hm1
    intro n hn _
    exact one_dvd n
  · intro H
    exact H 1 le_rfl (by simpa using transition_self_pos hQ h j)

/-- The transition probability `t ↦ p^t_{ij}` is Lipschitz, with a constant depending only on the
rate of `i`; it is the integral of the derivative given by the backward equation
`[kallenberg2021], Theorem 13.9`. -/
private lemma lipschitz_transition_singleton {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [MeasurableSingletonClass S] {μ : ℝ≥0 → Kernel S S}
    {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}
    (hQ : IsPureJumpFamily μ Q) (hα : HasRateKernel μ α) (i j : S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ≥0,
      |(μ t i {j}).toReal - (μ s i {j}).toReal| ≤ C * |(t : ℝ) - (s : ℝ)| := by
  let f : S → ℝ := Set.indicator {j} (fun _ => (1 : ℝ))
  have hf : Measurable f := Measurable.indicator measurable_const (measurableSet_singleton j)
  have hbdd : ∀ x, |f x| ≤ (1 : ℝ) := by
    intro x
    by_cases hx : x = j <;> simp [f, hx]
  have hfin : α.IsPointwiseFinite := (HasRateKernel_properties hα).1
  let G : ℝ → ℝ := fun s => ∫ z, f z ∂ μ s.toNNReal i
  let G' : ℝ → ℝ := fun s => ∫ y, ((∫ z, f z ∂ μ s.toNNReal y) -
    ∫ z, f z ∂ μ s.toNNReal i) ∂α i
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt G (G' x) (Set.Ici 0) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    have h := (hasDerivWithinAt_semigroup hα hf ⟨1, hbdd⟩ i).1 x.toNNReal
    have hxeq : ((x.toNNReal : ℝ≥0) : ℝ) = x := Real.coe_toNNReal x hx0
    rw [hxeq] at h
    exact h
  have hbound : ∀ t : ℝ, t ∈ Set.Ici 0 → ‖G' t‖ ≤ 2 * (α i Set.univ).toReal := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have hgen := abs_generator_le_backward (Q := Q) hQ hfin (f := f) (C := 1) hbdd t.toNNReal i
    rw [Real.norm_eq_abs]
    simpa [G'] using hgen
  let C : ℝ := 2 * (α i Set.univ).toReal
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC0, fun s t => ?_⟩
  have hs : (s : ℝ) ∈ Set.Ici (0 : ℝ) := by exact_mod_cast s.coe_nonneg
  have ht : (t : ℝ) ∈ Set.Ici (0 : ℝ) := by exact_mod_cast t.coe_nonneg
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := G) (f' := G') (s := Set.Ici (0 : ℝ)) (x := (s : ℝ)) (y := (t : ℝ))
    hderiv hbound (convex_Ici 0) hs ht
  have hGs : G (s : ℝ) = (μ s i {j}).toReal := by
    dsimp [G, f]
    rw [integral_indicator_const (1 : ℝ) (measurableSet_singleton j)]
    simp [Measure.real_def, smul_eq_mul]
  have hGt : G (t : ℝ) = (μ t i {j}).toReal := by
    dsimp [G, f]
    rw [integral_indicator_const (1 : ℝ) (measurableSet_singleton j)]
    simp [Measure.real_def, smul_eq_mul]
  rw [← hGs, ← hGt, ← Real.norm_eq_abs]
  simpa [Real.norm_eq_abs, C] using hlip

/-- For an aperiodic state, the discrete return probability divided by the mean return time is at
most `1`. -/
private lemma hit_limit_le_one {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] (i j : S) :
    κ.hitProb i j / κ.meanReturnTime j ≤ 1 := by
  have hm : MeasurableSet {j} := measurableSet_singleton j
  have hmean : 1 ≤ κ.meanReturnTime j := (Kallenberg.Internal.Markov.one_le_meanReturnTime κ hm).1
  have hhit : κ.hitProb i j ≤ 1 := Kallenberg.Internal.Markov.hitProb_le_one i j
  calc
    κ.hitProb i j / κ.meanReturnTime j ≤ 1 / κ.meanReturnTime j := by gcongr
    _ ≤ 1 / 1 := by gcongr
    _ = 1 := by simp

/-- The product of a natural number `m * n` with `1 / n` is `m` in `ℝ≥0`. -/
private lemma natCast_mul_one_div_nnreal {m n : ℕ} (hn : 1 ≤ n) :
    (((m * n : ℕ) : ℝ≥0) * (1 / (n : ℝ≥0))) = (m : ℝ≥0) := by
  have hn0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  calc
    (((m * n : ℕ) : ℝ≥0) * (1 / (n : ℝ≥0)))
        = ((m : ℝ≥0) * (n : ℝ≥0)) * ((n : ℝ≥0)⁻¹) := by
          rw [Nat.cast_mul, one_div]
    _ = (m : ℝ≥0) * ((n : ℝ≥0) * (n : ℝ≥0)⁻¹) := by ring
    _ = (m : ℝ≥0) := by rw [mul_inv_cancel₀ hn0, mul_one]

set_option linter.style.haveILetI false in
/-- The transition probabilities `t ↦ p^t_{ij}` converge as `t → ∞`; the limit is the discrete
theorem's limit along the skeleton at time `1`, by uniform continuity. -/
private lemma tendsto_transition_to_skeleton_limit {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Countable S] [DiscreteMeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}
    [IsMarkovKernel (μ 1)]
    (hQ : IsPureJumpFamily μ Q) (hα : HasRateKernel μ α) {i j : S} :
    Tendsto (fun t : ℝ≥0 ↦ (μ t i {j}).toReal) atTop
      (𝓝 (((μ 1).hitProb i j / (μ 1).meanReturnTime j).toReal)) := by
  set L : ℝ≥0∞ := (μ 1).hitProb i j / (μ 1).meanReturnTime j with hL_def
  have hLle : L ≤ 1 := hit_limit_le_one (κ := μ 1) i j
  have hLtop : L ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hLle
  have hlim1 : Tendsto (fun n : ℕ ↦ (μ (n : ℝ≥0) i {j}).toReal) atTop (𝓝 L.toReal) := by
    have h := Kallenberg.Internal.Markov.tendsto_pow_apply_singleton (κ := μ 1) (i := i) (j := j)
      (isAperiodicState_mu hQ j 1)
    have hfun : (fun n : ℕ ↦ ((μ 1) ^ n) i {j}) = fun n : ℕ ↦ μ (n : ℝ≥0) i {j} := by
      funext n
      rw [kernel_pow_mu_mul hQ.isTransitionSemigroup 1 n]
      norm_num
    rw [hfun] at h
    exact (ENNReal.tendsto_toReal hLtop).comp h
  obtain ⟨C, hC0, hlip⟩ := lipschitz_transition_singleton hQ hα i j
  -- auxiliary convergence along each grid `1/n`
  have hgrid : ∀ n : ℕ, 1 ≤ n →
      Tendsto (fun k : ℕ ↦ (μ ((k : ℝ≥0) / (n : ℝ≥0)) i {j}).toReal) atTop (𝓝 L.toReal) := by
    intro n hn
    have hn0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    letI : IsMarkovKernel (μ (1 / (n : ℝ≥0) : ℝ≥0)) :=
      hQ.isTransitionSemigroup.isMarkovKernel (1 / (n : ℝ≥0))
    have hper := isAperiodicState_mu hQ j (1 / (n : ℝ≥0))
    have h := Kallenberg.Internal.Markov.tendsto_pow_apply_singleton
      (κ := μ (1 / (n : ℝ≥0) : ℝ≥0)) (i := i) (j := j) hper
    set Ln : ℝ≥0∞ := (μ (1 / (n : ℝ≥0) : ℝ≥0)).hitProb i j /
      (μ (1 / (n : ℝ≥0) : ℝ≥0)).meanReturnTime j
    have hLnle : Ln ≤ 1 := hit_limit_le_one (κ := μ (1 / (n : ℝ≥0) : ℝ≥0)) i j
    have hLntop : Ln ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hLnle
    have hsub : Tendsto (fun m : ℕ ↦ m * n) atTop atTop :=
      tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right m (by omega : 0 < n)) tendsto_id
    have hreal : Tendsto (fun k : ℕ ↦ (((μ (1 / (n : ℝ≥0) : ℝ≥0)) ^ k) i {j}).toReal)
        atTop (𝓝 Ln.toReal) :=
      (ENNReal.tendsto_toReal hLntop).comp h
    have h' : Tendsto (fun m : ℕ ↦ (((μ (1 / (n : ℝ≥0) : ℝ≥0)) ^ (m * n)) i {j}).toReal)
        atTop (𝓝 Ln.toReal) := hreal.comp hsub
    have h'' : Tendsto (fun m : ℕ ↦ (μ (m : ℝ≥0) i {j}).toReal) atTop (𝓝 Ln.toReal) := by
      refine h'.congr fun m => ?_
      rw [kernel_pow_mu_mul hQ.isTransitionSemigroup (1 / (n : ℝ≥0) : ℝ≥0) (m * n)]
      rw [natCast_mul_one_div_nnreal hn]
    have heq : Ln.toReal = L.toReal := tendsto_nhds_unique h'' hlim1
    rw [← heq]
    refine hreal.congr fun k => ?_
    rw [kernel_pow_mu_mul hQ.isTransitionSemigroup (1 / (n : ℝ≥0) : ℝ≥0) k]
    rw [mul_one_div]
  -- finish with Lipschitz continuity and the floor approximation
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hCn : Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ C * ((n : ℝ)⁻¹)) atTop (𝓝 (C * 0)) :=
      (tendsto_const_nhds (x := C)).mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
    simpa [div_eq_mul_inv] using h1
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hCn (ε / 2) hε2)
  let n : ℕ := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsmall : C / (n : ℝ) < ε / 2 := by
    have hthis := hN n (le_max_left N 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC0 (by positivity))] at hthis
    exact hthis
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 (hgrid n hn1) (ε / 2) hε2)
  refine ⟨(((K + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0)), fun t ht => ?_⟩
  have htn_ge : ((K + 1 : ℕ) : ℝ) ≤ (t : ℝ) * (n : ℝ) := by
    have ht' : (((K + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ (t : ℝ) := by
      have h1 : ((((K + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0) : ℝ≥0) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      simpa [NNReal.coe_div, NNReal.coe_natCast] using h1
    rw [div_le_iff₀ hn_pos] at ht'
    simpa [mul_comm] using ht'
  let k : ℕ := ⌊(t : ℝ) * (n : ℝ)⌋₊
  have hk_ge : K + 1 ≤ k := Nat.le_floor htn_ge
  have hkK : k ≥ K := by omega
  have hkn_le : (k : ℝ) ≤ (t : ℝ) * (n : ℝ) := Nat.floor_le (by positivity)
  let s : ℝ≥0 := (k : ℝ≥0) / (n : ℝ≥0)
  have hs_eq : (s : ℝ) = (k : ℝ) / (n : ℝ) := by
    simp [s, NNReal.coe_div]
  have hst_le : s ≤ t := by
    rw [← NNReal.coe_le_coe, hs_eq]
    exact (div_le_iff₀ hn_pos).2 hkn_le
  have ht_lt : (t : ℝ) < (k : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((t : ℝ) * (n : ℝ))
    have hdiv : (t : ℝ) < ((k : ℝ) + 1) / (n : ℝ) := by
      rw [lt_div_iff₀ hn_pos]
      linarith
    have hdiv' : ((k : ℝ) + 1) / (n : ℝ) = (k : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by
      field_simp
    rw [← hdiv']
    exact hdiv
  have hdiff_le : |(t : ℝ) - (s : ℝ)| ≤ 1 / (n : ℝ) := by
    rw [hs_eq, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hst_le))]
    have := ht_lt
    have : (t : ℝ) - (k : ℝ) / (n : ℝ) < 1 / (n : ℝ) := by linarith
    exact le_of_lt this
  have hlip_t : |(μ t i {j}).toReal - (μ s i {j}).toReal| ≤ C * |(t : ℝ) - (s : ℝ)| := hlip s t
  have hstep1 : |(μ t i {j}).toReal - (μ s i {j}).toReal| < ε / 2 := by
    calc
      |(μ t i {j}).toReal - (μ s i {j}).toReal| ≤ C * |(t : ℝ) - (s : ℝ)| := hlip_t
      _ ≤ C * (1 / (n : ℝ)) := by gcongr
      _ = C / (n : ℝ) := by ring
      _ < ε / 2 := hsmall
  have hstep2 : |(μ s i {j}).toReal - L.toReal| < ε / 2 := by
    have hkdist := hK k hkK
    simpa [s, Real.dist_eq] using hkdist
  have hdist : dist ((μ t i {j}).toReal) L.toReal < ε := by
    rw [Real.dist_eq]
    calc
      |(μ t i {j}).toReal - L.toReal|
          ≤ |(μ t i {j}).toReal - (μ s i {j}).toReal| + |(μ s i {j}).toReal - L.toReal| :=
            abs_sub_le _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hstep1 hstep2
      _ = ε := by ring
  exact hdist

/-! ### Integrals with respect to Lebesgue measure on the half-line -/

/-- The range of the inclusion `ℝ≥0 → ℝ` is `[0, ∞)`. -/
private lemma range_nnreal_coe : Set.range ((↑) : ℝ≥0 → ℝ) = Set.Ici 0 := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩; exact x.coe_nonneg
  · intro hy; exact ⟨⟨y, hy⟩, rfl⟩

/-- Integration on `ℝ≥0` with `lebesgueNNReal` is integration on `[0, ∞)` in `ℝ`. -/
private lemma lintegral_lebesgueNNReal_eq {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t : ℝ≥0, F t ∂lebesgueNNReal = ∫⁻ y in Set.Ici (0 : ℝ), F y ∂volume := by
  have hme : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  have hmap : lebesgueNNReal.map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Set.Ici (0 : ℝ)) := by
    rw [lebesgueNNReal, hme.map_comap, range_nnreal_coe]
  calc
    ∫⁻ t : ℝ≥0, F t ∂lebesgueNNReal
        = ∫⁻ t : ℝ≥0, F (((↑) : ℝ≥0 → ℝ) t) ∂lebesgueNNReal := rfl
    _ = ∫⁻ y, F y ∂(lebesgueNNReal.map ((↑) : ℝ≥0 → ℝ)) :=
          (lintegral_map hF hme.measurable).symm
    _ = ∫⁻ y in Set.Ici (0 : ℝ), F y ∂volume := by rw [hmap]

/-- For a nonnegative measurable function on `ℝ`, its integral on `ℝ≥0` with `lebesgueNNReal`
equals its integral on `[0, ∞)`. -/
private lemma integral_lebesgueNNReal_eq {g : ℝ → ℝ} (hg : Measurable g)
    (hnn : ∀ y ∈ Set.Ici (0 : ℝ), 0 ≤ g y) :
    ∫ t : ℝ≥0, g t ∂lebesgueNNReal = ∫ y in Set.Ici (0 : ℝ), g y ∂volume := by
  have hnn1 : 0 ≤ᵐ[lebesgueNNReal] (fun t : ℝ≥0 => g (t : ℝ)) := by
    filter_upwards with t
    exact hnn (t : ℝ) (by exact_mod_cast t.coe_nonneg)
  have hnn2 : 0 ≤ᵐ[volume.restrict (Set.Ici (0 : ℝ))] (fun y : ℝ => g y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    exact hnn y hy
  have hgm : Measurable (fun t : ℝ≥0 => g (t : ℝ)) := hg.comp measurable_subtype_coe
  rw [integral_eq_lintegral_of_nonneg_ae hnn1 hgm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hnn2 hg.aestronglyMeasurable]
  have hlin := lintegral_lebesgueNNReal_eq (F := fun y : ℝ => ENNReal.ofReal (g y))
    (hg.ennreal_ofReal)
  exact congrArg ENNReal.toReal hlin

/-- The Laplace integral of the exponential density on `(T, ∞)`. -/
private lemma integral_exp_mul_Ioi_eq (lam T : ℝ) (hlam : 0 < lam) :
    ∫ y in Set.Ioi T, lam * Real.exp (-lam * y) = Real.exp (-lam * T) := by
  have h1 : ∫ y in Set.Ioi T, lam * Real.exp (-lam * y) =
      lam * ∫ y in Set.Ioi T, Real.exp ((-lam) * y) := by
    rw [integral_const_mul]
  have h2 := integral_exp_mul_Ioi (a := -lam) (by linarith) T
  rw [h1, h2]
  have hlam0 : lam ≠ 0 := ne_of_gt hlam
  rw [show -lam * T = -(lam * T) by ring]
  field_simp [hlam0]

/-- The exponential density `lam * exp (-lam * y)` is integrable on `(T, ∞)`. -/
private lemma exp_neg_lam_integrableOn (lam T : ℝ) (hlam : 0 < lam) :
    IntegrableOn (fun y : ℝ => lam * Real.exp (-lam * y)) (Set.Ioi T) := by
  simpa [IntegrableOn, mul_comm] using (exp_neg_integrableOn_Ioi (a := T) hlam).const_mul lam

set_option linter.style.haveILetI false in
/-- Abelian theorem for the Laplace transform of a bounded measurable function with a limit at
infinity. -/
private lemma abelian_exp {f : ℝ → ℝ} (hf : Measurable f)
    (hf0 : ∀ y ∈ Set.Ici (0 : ℝ), 0 ≤ f y)
    (hf1 : ∀ y ∈ Set.Ici (0 : ℝ), f y ≤ 1)
    {L : ℝ} (hL : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun lam : ℝ => lam * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-lam * y) * f y)
      (𝓝[>] 0) (𝓝 L) := by
  have hL0 : 0 ≤ L := ge_of_tendsto hL ((eventually_ge_atTop (0 : ℝ)).mono fun y hy => hf0 y hy)
  have hL1 : L ≤ 1 := le_of_tendsto hL ((eventually_ge_atTop (0 : ℝ)).mono fun y hy => hf1 y hy)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨T0, hT0⟩ := Metric.tendsto_atTop.1 hL (ε / 4) hε4
  let T : ℝ := max T0 1
  have hTpos : 0 < T := by positivity
  have hTgeT0 : T0 ≤ T := le_max_left _ _
  have hTge1 : 1 ≤ T := le_max_right _ _
  have htail : ∀ y ≥ T, |f y - L| < ε / 4 := fun y hy => by
    have h := hT0 y (le_trans hTgeT0 hy)
    rwa [Real.dist_eq] at h
  have hbound2 : ∀ y ∈ Set.Ici (0 : ℝ), |f y - L| ≤ 2 := by
    intro y hy
    have h1 : |f y| ≤ 1 := by
      rw [abs_of_nonneg (hf0 y hy)]
      exact hf1 y hy
    have h2 : |L| ≤ 1 := by
      rw [abs_of_nonneg hL0]
      exact hL1
    exact (abs_sub _ _).trans (by linarith)
  refine Filter.mem_of_superset (Ioo_mem_nhdsGT (show (0:ℝ) < ε / (8 * T) by positivity)) ?_
  intro lam hlam
  have hlam0 : 0 < lam := hlam.1
  have hlamlt : lam < ε / (8 * T) := hlam.2
  have hbase : IntegrableOn (fun y : ℝ => lam * Real.exp (-lam * y)) (Set.Ioi 0) :=
    exp_neg_lam_integrableOn lam 0 hlam0
  have hg_meas : Measurable (fun y : ℝ => lam * (Real.exp (-lam * y) * (f y - L))) := by
    have h1 : Measurable (fun y : ℝ => Real.exp (-lam * y)) :=
      Real.measurable_exp.comp (measurable_const.mul measurable_id)
    exact measurable_const.mul (h1.mul (hf.sub measurable_const))
  have hg_norm : ∀ y ∈ Set.Ioi (0 : ℝ),
      ‖lam * (Real.exp (-lam * y) * (f y - L))‖ ≤ 2 * (lam * Real.exp (-lam * y)) := by
    intro y hy
    have hfyL : |f y - L| ≤ 2 := hbound2 y (le_of_lt hy)
    have hexp_pos : 0 < Real.exp (-lam * y) := Real.exp_pos _
    have hy0 : 0 < y := hy
    have hexp_le : Real.exp (-lam * y) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [hy0, hlam0]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hlam0, abs_mul, abs_of_pos hexp_pos]
    calc
      lam * (Real.exp (-lam * y) * |f y - L|)
          ≤ lam * (Real.exp (-lam * y) * 2) := by gcongr
      _ = 2 * (lam * Real.exp (-lam * y)) := by ring
  have hg_int : IntegrableOn (fun y : ℝ => lam * (Real.exp (-lam * y) * (f y - L))) (Set.Ioi 0) :=
    (hbase.const_mul 2).mono' hg_meas.aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using hg_norm y hy)
  have hfun1_meas : Measurable (fun y : ℝ => lam * (Real.exp (-lam * y) * f y)) := by
    have h1 : Measurable (fun y : ℝ => Real.exp (-lam * y)) :=
      Real.measurable_exp.comp (measurable_const.mul measurable_id)
    exact measurable_const.mul (h1.mul hf)
  have hfun1_norm : ∀ y ∈ Set.Ioi (0 : ℝ),
      ‖lam * (Real.exp (-lam * y) * f y)‖ ≤ lam * Real.exp (-lam * y) := by
    intro y hy
    have hfy : |f y| ≤ 1 := by
      rw [abs_of_nonneg (hf0 y (le_of_lt hy))]
      exact hf1 y (le_of_lt hy)
    have hexp_pos : 0 < Real.exp (-lam * y) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hlam0, abs_mul, abs_of_pos hexp_pos]
    calc
      lam * (Real.exp (-lam * y) * |f y|)
          ≤ lam * (Real.exp (-lam * y) * 1) := by gcongr
      _ = lam * Real.exp (-lam * y) := by ring
  have hfun1_int : IntegrableOn (fun y : ℝ => lam * (Real.exp (-lam * y) * f y)) (Set.Ioi 0) :=
    hbase.mono' hfun1_meas.aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using hfun1_norm y hy)
  have hfun2_int : IntegrableOn (fun y : ℝ => L * (lam * Real.exp (-lam * y))) (Set.Ioi 0) :=
    hbase.const_mul L
  have hEq : lam * (∫ y in Set.Ioi (0 : ℝ), Real.exp (-lam * y) * f y) - L =
      ∫ y in Set.Ioi (0 : ℝ), lam * (Real.exp (-lam * y) * (f y - L)) := by
    have hcalc : ∫ y in Set.Ioi (0 : ℝ), lam * (Real.exp (-lam * y) * (f y - L)) =
        ∫ y in Set.Ioi (0 : ℝ), (lam * (Real.exp (-lam * y) * f y) - L * (lam * Real.exp (-lam * y))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      ring
    rw [hcalc, integral_sub hfun1_int hfun2_int]
    have hc1 : ∫ y in Set.Ioi (0 : ℝ), lam * (Real.exp (-lam * y) * f y) =
        lam * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-lam * y) * f y := by
      rw [integral_const_mul]
    have hc2 : ∫ y in Set.Ioi (0 : ℝ), L * (lam * Real.exp (-lam * y)) =
        L * ∫ y in Set.Ioi (0 : ℝ), lam * Real.exp (-lam * y) := by
      rw [integral_const_mul]
    rw [hc1, hc2, integral_exp_mul_Ioi_eq lam 0 hlam0]
    simp
  have hsplit : ∫ y in Set.Ioi (0 : ℝ), lam * (Real.exp (-lam * y) * (f y - L)) =
      (∫ y in Set.Ioc (0 : ℝ) T, lam * (Real.exp (-lam * y) * (f y - L))) +
        ∫ y in Set.Ioi T, lam * (Real.exp (-lam * y) * (f y - L)) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 T ∪ Set.Ioi T := by
      ext y
      simp only [Set.mem_Ioi, Set.mem_Ioc, Set.mem_union]
      constructor
      · intro hy
        by_cases h : y ≤ T
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr (lt_of_not_ge h)
      · rintro (⟨hy, _⟩ | hy)
        · exact hy
        · exact lt_trans (by linarith) hy
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) T) (Set.Ioi T) := by
      rw [Set.disjoint_iff_forall_ne]
      intro x hx y hy hxy
      rw [Set.mem_Ioc] at hx
      rw [Set.mem_Ioi] at hy
      linarith
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hg_int.mono_set Set.Ioc_subset_Ioi_self) (hg_int.mono_set (Set.Ioi_subset_Ioi (by linarith)))]
  have hA_bound : ‖∫ y in Set.Ioc (0 : ℝ) T, lam * (Real.exp (-lam * y) * (f y - L))‖ ≤ 2 * lam * T := by
    haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) := ⟨by
      rw [Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top⟩
    have hnorm := norm_integral_le_of_norm_le_const
      (μ := volume.restrict (Set.Ioc (0 : ℝ) T))
      (f := fun y : ℝ => lam * (Real.exp (-lam * y) * (f y - L))) (C := 2 * lam)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        have hy0 : 0 < y := hy.1
        have hfyL : |f y - L| ≤ 2 := hbound2 y (le_of_lt hy0)
        have hexp_pos : 0 < Real.exp (-lam * y) := Real.exp_pos _
        have hexp_le : Real.exp (-lam * y) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith [hy0, hlam0]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hlam0, abs_mul, abs_of_pos hexp_pos]
        calc
          lam * (Real.exp (-lam * y) * |f y - L|)
              ≤ lam * (Real.exp (-lam * y) * 2) := by gcongr
          _ ≤ lam * (1 * 2) := by gcongr
          _ = 2 * lam := by ring)
    have hvol : (volume.restrict (Set.Ioc (0 : ℝ) T)).real Set.univ = T := by
      rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc]
      rw [ENNReal.toReal_ofReal (sub_nonneg.2 (by linarith))]
      ring
    rw [hvol] at hnorm
    calc
      ‖∫ y in Set.Ioc (0 : ℝ) T, lam * (Real.exp (-lam * y) * (f y - L))‖
          ≤ (2 * lam) * T := hnorm
      _ = 2 * lam * T := by ring
  have hB_bound : ‖∫ y in Set.Ioi T, lam * (Real.exp (-lam * y) * (f y - L))‖ ≤ ε / 4 := by
    have hbaseT : IntegrableOn (fun y : ℝ => lam * Real.exp (-lam * y)) (Set.Ioi T) :=
      exp_neg_lam_integrableOn lam T hlam0
    have hRHS_int : IntegrableOn (fun y : ℝ => (ε / 4) * (lam * Real.exp (-lam * y))) (Set.Ioi T) :=
      hbaseT.const_mul (ε / 4)
    have hnorm_int : IntegrableOn (fun y : ℝ => ‖lam * (Real.exp (-lam * y) * (f y - L))‖) (Set.Ioi T) :=
      (hg_int.mono_set (Set.Ioi_subset_Ioi (by linarith))).norm
    calc
      ‖∫ y in Set.Ioi T, lam * (Real.exp (-lam * y) * (f y - L))‖
          ≤ ∫ y in Set.Ioi T, ‖lam * (Real.exp (-lam * y) * (f y - L))‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ y in Set.Ioi T, (ε / 4) * (lam * Real.exp (-lam * y)) := by
            refine setIntegral_mono_on hnorm_int hRHS_int measurableSet_Ioi ?_
            intro y hy
            have hfyL : |f y - L| ≤ 2 := hbound2 y (le_of_lt (lt_trans (by linarith) hy))
            have hsmall : |f y - L| < ε / 4 := htail y (le_of_lt hy)
            have hexp_pos : 0 < Real.exp (-lam * y) := Real.exp_pos _
            have hnorm_eq : ‖lam * (Real.exp (-lam * y) * (f y - L))‖ =
                lam * (Real.exp (-lam * y) * |f y - L|) := by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos hlam0, abs_mul, abs_of_pos hexp_pos]
            rw [hnorm_eq]
            have : lam * (Real.exp (-lam * y) * |f y - L|) ≤
                lam * (Real.exp (-lam * y) * (ε / 4)) := by
              gcongr
            calc
              lam * (Real.exp (-lam * y) * |f y - L|)
                  ≤ lam * (Real.exp (-lam * y) * (ε / 4)) := this
              _ = (ε / 4) * (lam * Real.exp (-lam * y)) := by ring
      _ = (ε / 4) * Real.exp (-lam * T) := by
            rw [integral_const_mul, integral_exp_mul_Ioi_eq lam T hlam0]
      _ ≤ ε / 4 := by
            have hexp_le : Real.exp (-lam * T) ≤ 1 := by
              rw [Real.exp_le_one_iff]; nlinarith [hlam0, hTpos]
            nlinarith [hε]
  have htotal : ‖lam * (∫ y in Set.Ioi (0 : ℝ), Real.exp (-lam * y) * f y) - L‖ ≤
      2 * lam * T + ε / 4 := by
    rw [hEq, hsplit]
    calc
      ‖(∫ y in Set.Ioc (0 : ℝ) T, lam * (Real.exp (-lam * y) * (f y - L))) +
          ∫ y in Set.Ioi T, lam * (Real.exp (-lam * y) * (f y - L))‖
          ≤ ‖∫ y in Set.Ioc (0 : ℝ) T, lam * (Real.exp (-lam * y) * (f y - L))‖ +
            ‖∫ y in Set.Ioi T, lam * (Real.exp (-lam * y) * (f y - L))‖ := norm_add_le _ _
      _ ≤ 2 * lam * T + ε / 4 := add_le_add hA_bound hB_bound
  have hlt : 2 * lam * T < ε / 2 := by
    have h1 : lam * T < (ε / (8 * T)) * T := mul_lt_mul_of_pos_right hlamlt hTpos
    have h2 : (ε / (8 * T)) * T = ε / 8 := by
      field_simp [ne_of_gt hTpos]
    rw [h2] at h1
    nlinarith
  have hfinal : ‖lam * (∫ y in Set.Ioi (0 : ℝ), Real.exp (-lam * y) * f y) - L‖ < ε := by
    calc
      _ ≤ 2 * lam * T + ε / 4 := htotal
      _ < ε / 2 + ε / 4 := by linarith
      _ < ε := by linarith
  simpa [Real.dist_eq] using hfinal

private lemma holdingSum_ne_top_of_hitTime {S : Type*} [MeasurableSpace S]
    {α : Kernel S S} {j i : S} (hj0 : α j Set.univ ≠ 0)
    {y : ℕ → S} {g : ℕ → ℝ} (h0 : y 0 = i)
    (habs : ∀ k, α (y k) Set.univ = 0 → y (k + 1) = y k)
    {n : ℕ} (hn : hitTime j y = (n : ℕ∞)) :
    holdingSum α y g n ≠ ∞ := by
  have hyn : y n = j := ((Kallenberg.Internal.Markov.hitTime_eq_coe_iff j y n).1 hn).2.1
  have hprev : ∀ k, 1 ≤ k → k < n → y k ≠ j :=
    ((Kallenberg.Internal.Markov.hitTime_eq_coe_iff j y n).1 hn).2.2
  have hnonzero : ∀ k < n, α (y k) Set.univ ≠ 0 := by
    intro k hk
    by_contra hzero0
    have hstay : ∀ m : ℕ, y (k + m) = y k := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [show k + (m + 1) = (k + m) + 1 by omega,
            habs (k + m) (by rw [ih]; exact hzero0), ih]
    have hyn_eq : y n = y k := by
      have hkn : n = k + (n - k) := by omega
      rw [hkn]
      exact hstay (n - k)
    have hyk_ne : y k ≠ j := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [h0]
        by_cases hij : i = j
        · rw [h0] at hzero0
          rw [hij] at hzero0
          exact absurd hzero0 hj0
        · exact hij
      · exact hprev k hkpos hk
    exact hyk_ne (hyn_eq.symm.trans hyn)
  have hterm : ∀ k ∈ Finset.range n,
      ENNReal.ofReal (g k) / α (y k) Set.univ ≠ ∞ := by
    intro k hk
    have hkn : k < n := Finset.mem_range.1 hk
    have hden_ne0 : α (y k) Set.univ ≠ 0 := hnonzero k hkn
    exact ENNReal.div_ne_top ENNReal.ofReal_ne_top hden_ne0
  unfold holdingSum
  exact ENNReal.sum_ne_top.2 hterm

private lemma clockPath_at_hit {S : Type*} [MeasurableSpace S] {α : Kernel S S}
    (hfin : α.IsPointwiseFinite) {y : ℕ → S} {g : ℕ → ℝ} {n : ℕ}
    (hpos : ∀ k, 0 < g k) (hτ : Tendsto (holdingSum α y g) atTop (𝓝 ∞))
    (hne : holdingSum α y g n ≠ ∞) :
    clockPath α y g (holdingSum α y g n).toNNReal = y n ∧
      ∀ u : ℝ≥0, clockPath α y g ((holdingSum α y g n).toNNReal + u) =
        clockPath α (shiftPath n y) (shiftResidual n 0 g) u := by
  set s : ℝ≥0 := (holdingSum α y g n).toNNReal with hs_def
  have hs_eq : (s : ℝ≥0∞) = holdingSum α y g n := ENNReal.coe_toNNReal hne
  have hlt : holdingSum α y g n < holdingSum α y g (n + 1) :=
    holdingSum_lt_succ_of_ne_top α hfin y g n (hpos n) hne
  have h1 : holdingSum α y g n ≤ (s : ℝ≥0∞) := by rw [hs_eq]
  have h2 : (s : ℝ≥0∞) < holdingSum α y g (n + 1) := by rw [hs_eq]; exact hlt
  have hat : clockPath α y g s = y n :=
    clockPath_eq_of_le_lt α y g s hτ h1 h2
  refine ⟨hat, fun u => ?_⟩
  have hgood : (y, g) ∈ futureGoodSet α n s :=
    (mem_futureGoodSet_iff α hfin (y, g) n s (hpos n)).2 ⟨h1, h2⟩
  have hshift := clockPath_add_eq_shift_of_good (α := α) hfin y g n s u hpos hτ hgood
  have hcoeff : ((s : ℝ) - (holdingSum α y g n).toReal) *
      (α (y n) Set.univ).toReal = 0 := by
    have hsreal : (s : ℝ) = (holdingSum α y g n).toReal := by
      rw [← ENNReal.coe_toReal s, hs_eq]
    rw [hsreal, sub_self, zero_mul]
  rw [hcoeff] at hshift
  simpa using hshift

private lemma clockPath_exists_interval {S : Type*} [MeasurableSpace S] {α : Kernel S S}
    {y : ℕ → S} {g : ℕ → ℝ}
    (hτ : Tendsto (holdingSum α y g) atTop (𝓝 ∞)) (t : ℝ≥0) :
    ∃ k : ℕ, holdingSum α y g k ≤ (t : ℝ≥0∞) ∧ (t : ℝ≥0∞) < holdingSum α y g (k + 1) := by
  obtain ⟨k, h1, h2, _⟩ := exists_holdingSum_le_lt (holdingSum α y g) t (by simp [holdingSum]) hτ
  exact ⟨k, h1, h2⟩

private lemma clockPath_eq_y0_of_lt_first {S : Type*} [MeasurableSpace S] {α : Kernel S S}
    {y : ℕ → S} {g : ℕ → ℝ}
    (hτ : Tendsto (holdingSum α y g) atTop (𝓝 ∞)) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < holdingSum α y g 1) :
    clockPath α y g t = y 0 := by
  obtain ⟨k, h1, h2⟩ := clockPath_exists_interval (α := α) hτ t
  have hk0 : k = 0 := by
    by_contra hk
    have hk1 : 1 ≤ k := by omega
    have hmono := holdingSum_mono_synth α y g hk1
    exact (not_lt_of_ge (le_trans hmono h1)) ht
  subst hk0
  exact clockPath_eq_of_le_lt α y g t hτ h1 h2

private lemma holdingSum_one_pos {S : Type*} [MeasurableSpace S] {α : Kernel S S}
    (hfin : α.IsPointwiseFinite) {i : S} {y : ℕ → S} {g : ℕ → ℝ}
    (h0 : y 0 = i) (hpos : ∀ k, 0 < g k) : 0 < holdingSum α y g 1 := by
  unfold holdingSum
  rw [Finset.sum_range_one, h0]
  exact ENNReal.div_pos (ENNReal.ofReal_pos.2 (hpos 0)).ne' (hfin i).ne

private lemma holdingSum_one_ne_top_of_eq {S : Type*} [MeasurableSpace S] {α : Kernel S S}
    {j : S} (hj0 : α j Set.univ ≠ 0) {y : ℕ → S} {g : ℕ → ℝ} (h0 : y 0 = j) :
    holdingSum α y g 1 ≠ ∞ := by
  unfold holdingSum
  rw [Finset.sum_range_one, h0]
  exact ENNReal.div_ne_top ENNReal.ofReal_ne_top hj0

private lemma exitTime_clockPath_of_eq {S : Type*} [MeasurableSpace S] {α : Kernel S S}
    (hfin : α.IsPointwiseFinite) {j : S} (hj0 : α j Set.univ ≠ 0)
    {y : ℕ → S} {g : ℕ → ℝ} (h0 : y 0 = j)
    (hpos : ∀ k, 0 < g k) (hτ : Tendsto (holdingSum α y g) atTop (𝓝 ∞))
    (hy1 : y 1 ≠ j) :
    exitTime j (clockPath α y g) = ((holdingSum α y g 1).toNNReal : WithTop ℝ≥0) := by
  classical
  let x : ℝ≥0 → S := clockPath α y g
  let s : ℝ≥0 := (holdingSum α y g 1).toNNReal
  have hne1 : holdingSum α y g 1 ≠ ∞ := holdingSum_one_ne_top_of_eq hj0 h0
  have hs_eq : (s : ℝ≥0∞) = holdingSum α y g 1 := ENNReal.coe_toNNReal hne1
  have hsum1_pos : 0 < holdingSum α y g 1 := holdingSum_one_pos hfin h0 hpos
  have hs_pos : 0 < s := ENNReal.toNNReal_pos hsum1_pos.ne' hne1
  have hlt12 : holdingSum α y g 1 < holdingSum α y g 2 :=
    holdingSum_lt_succ_of_ne_top α hfin y g 1 (hpos 1) hne1
  have hcp1 : x s = y 1 := by
    refine clockPath_eq_of_le_lt α y g s hτ ?_ ?_
    · rw [hs_eq]
    · rw [hs_eq]; exact hlt12
  let Eset : Set (WithTop ℝ≥0) :=
    (fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t : ℝ≥0 | 0 < t ∧ x t ≠ j}
  change sInf Eset = (s : WithTop ℝ≥0)
  have hmem : (s : WithTop ℝ≥0) ∈ Eset := ⟨s, ⟨hs_pos, by rw [hcp1]; exact hy1⟩, rfl⟩
  have hbdd : BddBelow Eset := ⟨0, fun a _ => bot_le⟩
  refine le_antisymm ?_ ?_
  · exact csInf_le hbdd hmem
  · refine le_csInf ⟨(s : WithTop ℝ≥0), hmem⟩ ?_
    rintro a ⟨t, ⟨htpos, htne⟩, rfl⟩
    rw [WithTop.coe_le_coe] at *
    by_contra hts
    have hts'' : t < s := lt_of_not_ge hts
    have hts' : (t : ℝ≥0∞) < holdingSum α y g 1 := by
      rw [← hs_eq]
      exact_mod_cast hts''
    have hxt : x t = y 0 := clockPath_eq_y0_of_lt_first hτ hts'
    exact htne (by rw [hxt, h0])

private lemma exitTime_clockPath_of_ne {S : Type*} [MeasurableSpace S] {α : Kernel S S}
    (hfin : α.IsPointwiseFinite) {j i : S} (hij : i ≠ j)
    {y : ℕ → S} {g : ℕ → ℝ} (h0 : y 0 = i)
    (hpos : ∀ k, 0 < g k) (hτ : Tendsto (holdingSum α y g) atTop (𝓝 ∞)) :
    exitTime j (clockPath α y g) = 0 := by
  classical
  let x : ℝ≥0 → S := clockPath α y g
  let Eset : Set (WithTop ℝ≥0) :=
    (fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t : ℝ≥0 | 0 < t ∧ x t ≠ j}
  change sInf Eset = 0
  have hnonneg : (0 : WithTop ℝ≥0) ≤ sInf Eset := bot_le
  refine le_antisymm ?_ hnonneg
  let r : ℝ≥0 :=
    if h : holdingSum α y g 1 = ∞ then 1 else (holdingSum α y g 1).toNNReal / 2
  have hr_pos : 0 < r := by
    dsimp [r]
    split_ifs with h
    · norm_num
    · have hi0 : α i Set.univ ≠ 0 := by
        intro hzero
        apply h
        rw [holdingSum, Finset.sum_range_one, h0, hzero]
        exact ENNReal.div_zero (ENNReal.ofReal_pos.2 (hpos 0)).ne'
      exact half_pos (ENNReal.toNNReal_pos
        (ne_of_gt (holdingSum_one_pos hfin h0 hpos)) h)
  have hr_lt : (r : ℝ≥0∞) < holdingSum α y g 1 := by
    dsimp [r]
    split_ifs with h
    · rw [h]; exact ENNReal.coe_lt_top
    · have hpos1 : 0 < holdingSum α y g 1 := holdingSum_one_pos hfin h0 hpos
      have hne : holdingSum α y g 1 ≠ 0 := ne_of_gt hpos1
      have hto : 0 < (holdingSum α y g 1).toNNReal := ENNReal.toNNReal_pos hne h
      have hhalf : (holdingSum α y g 1).toNNReal / 2 < (holdingSum α y g 1).toNNReal :=
        half_lt_self hto
      have hlt' : ((((holdingSum α y g 1).toNNReal / 2 : ℝ≥0) : ℝ≥0∞)) <
          ((holdingSum α y g 1).toNNReal : ℝ≥0∞) := by exact_mod_cast hhalf
      rwa [ENNReal.coe_toNNReal h] at hlt'
  have hxr : x r = i := by
    change clockPath α y g r = i
    rw [clockPath_eq_y0_of_lt_first hτ hr_lt, h0]
  have hrmem : (r : WithTop ℝ≥0) ∈ Eset := ⟨r, ⟨hr_pos, by rw [hxr]; exact hij⟩, rfl⟩
  have hle : sInf Eset ≤ (r : WithTop ℝ≥0) := csInf_le ⟨0, fun a _ => bot_le⟩ hrmem
  by_contra hgt
  have hpos_exit : (0 : WithTop ℝ≥0) < sInf Eset := lt_of_not_ge hgt
  cases hE : sInf Eset with
  | top =>
      rw [hE] at hle hpos_exit
      exact (not_lt_of_ge hle) (WithTop.coe_lt_top r)
  | coe e =>
      rw [hE] at hpos_exit hle
      have hepos : 0 < e := by exact_mod_cast hpos_exit
      let r' : ℝ≥0 := min r (e / 2)
      have hr'_pos : 0 < r' := lt_min hr_pos (by positivity)
      have hr'_le_r : r' ≤ r := min_le_left _ _
      have hr'_lt_e : r' < e := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hepos)
      have hr'_lt : (r' : ℝ≥0∞) < holdingSum α y g 1 :=
        lt_of_le_of_lt (by exact_mod_cast hr'_le_r) hr_lt
      have hxr' : x r' = i := by
        change clockPath α y g r' = i
        rw [clockPath_eq_y0_of_lt_first hτ hr'_lt, h0]
      have hr'mem : (r' : WithTop ℝ≥0) ∈ Eset := ⟨r', ⟨hr'_pos, by rw [hxr']; exact hij⟩, rfl⟩
      have hle' : sInf Eset ≤ (r' : WithTop ℝ≥0) := csInf_le ⟨0, fun a _ => bot_le⟩ hr'mem
      rw [hE] at hle'
      have : e ≤ r' := WithTop.coe_le_coe.1 hle'
      exact (not_lt_of_ge this) hr'_lt_e

private lemma holdingSum_lt_of_lt {S : Type*} [MeasurableSpace S] {α : Kernel S S}
    (hfin : α.IsPointwiseFinite) {y : ℕ → S} {g : ℕ → ℝ} (hpos : ∀ k, 0 < g k)
    {k m : ℕ} (hkm : k < m) (hm : holdingSum α y g m ≠ ∞) :
    holdingSum α y g k < holdingSum α y g m := by
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases hkm_eq : k = m
      · subst k
        have hm_le : holdingSum α y g m ≤ holdingSum α y g (m + 1) :=
          holdingSum_mono_synth α y g (Nat.le_succ m)
        have hm_ne : holdingSum α y g m ≠ ∞ := ne_top_of_le_ne_top hm hm_le
        exact holdingSum_lt_succ_of_ne_top α hfin y g m (hpos m) hm_ne
      · have hlt : k < m := by omega
        have hm_le : holdingSum α y g m ≤ holdingSum α y g (m + 1) :=
          holdingSum_mono_synth α y g (Nat.le_succ m)
        have hm_ne : holdingSum α y g m ≠ ∞ := ne_top_of_le_ne_top hm hm_le
        exact lt_trans (ih hlt hm_ne) (holdingSum_lt_succ_of_ne_top α hfin y g m (hpos m) hm_ne)

private lemma hitTime_top_ne {S : Type*} {j : S} {y : ℕ → S} (hN : hitTime j y = ⊤) :
    ∀ k : ℕ, 1 ≤ k → y k ≠ j := by
  intro k hk hyk
  have hle : hitTime j y ≤ (k : ℕ∞) :=
    (Kallenberg.Internal.Markov.hitTime_le_coe_iff j y k).2 ⟨k, hk, le_rfl, hyk⟩
  rw [hN] at hle
  exact absurd hle (by simp)

private lemma returnTime_clockPath_top {S : Type*} [MeasurableSpace S] {α : Kernel S S}
    (hfin : α.IsPointwiseFinite) {j i : S} (hj0 : α j Set.univ ≠ 0)
    {y : ℕ → S} {g : ℕ → ℝ} (h0 : y 0 = i)
    (hpos : ∀ k, 0 < g k) (hτ : Tendsto (holdingSum α y g) atTop (𝓝 ∞))
    (hy1 : i = j → y 1 ≠ j) (hN : hitTime j y = ⊤) :
    returnTime j (clockPath α y g) = ⊤ := by
  classical
  let x : ℝ≥0 → S := clockPath α y g
  have hne : ∀ k : ℕ, 1 ≤ k → y k ≠ j := hitTime_top_ne hN
  have hno : ∀ t : ℝ≥0, exitTime j x < (t : WithTop ℝ≥0) → x t ≠ j := by
    intro t ht
    by_cases hij : i = j
    · have h0j : y 0 = j := by rw [h0, hij]
      have hy1ne : y 1 ≠ j := hy1 hij
      have hex : exitTime j x = ((holdingSum α y g 1).toNNReal : WithTop ℝ≥0) :=
        exitTime_clockPath_of_eq hfin hj0 h0j hpos hτ hy1ne
      have hne1 : holdingSum α y g 1 ≠ ∞ := holdingSum_one_ne_top_of_eq hj0 h0j
      have hs_eq : (((holdingSum α y g 1).toNNReal : ℝ≥0) : ℝ≥0∞) = holdingSum α y g 1 :=
        ENNReal.coe_toNNReal hne1
      have ht_gt : ((holdingSum α y g 1).toNNReal : ℝ≥0) < t := by
        rw [hex] at ht
        exact WithTop.coe_lt_coe.1 ht
      obtain ⟨k, h1, h2⟩ := clockPath_exists_interval (α := α) hτ t
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have hkz : k = 0 := by omega
        subst hkz
        have ht_lt : (t : ℝ≥0∞) < holdingSum α y g 1 := by simpa using h2
        have hlt' : (((holdingSum α y g 1).toNNReal : ℝ≥0) : ℝ≥0∞) < (t : ℝ≥0∞) := by
          exact_mod_cast ht_gt
        rw [hs_eq] at hlt'
        exact (not_lt_of_ge ht_lt.le) hlt'
      rw [show x t = y k from clockPath_eq_of_le_lt α y g t hτ h1 h2]
      exact hne k hk1
    · have hex : exitTime j x = 0 := exitTime_clockPath_of_ne hfin hij h0 hpos hτ
      rw [hex] at ht
      have htpos : 0 < t := by
        have hlt : (0 : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := ht
        exact WithTop.coe_lt_coe.1 hlt
      obtain ⟨k, h1, h2⟩ := clockPath_exists_interval (α := α) hτ t
      rw [show x t = y k from clockPath_eq_of_le_lt α y g t hτ h1 h2]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [h0]; exact hij
      · exact hne k hk
  have hSempty : {t : ℝ≥0 | exitTime j x < (t : WithTop ℝ≥0) ∧ x t = j} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    exact hno t h.1 h.2
  unfold returnTime
  rw [hSempty, Set.image_empty]
  simp

private lemma returnTime_clockPath_finite {S : Type*} [MeasurableSpace S] {α : Kernel S S}
    (hfin : α.IsPointwiseFinite) {j i : S} (hj0 : α j Set.univ ≠ 0)
    {y : ℕ → S} {g : ℕ → ℝ} (h0 : y 0 = i)
    (hpos : ∀ k, 0 < g k) (hτ : Tendsto (holdingSum α y g) atTop (𝓝 ∞))
    (habs : ∀ k, α (y k) Set.univ = 0 → y (k + 1) = y k)
    (hy1 : i = j → y 1 ≠ j) {n : ℕ} (hn : hitTime j y = (n : ℕ∞)) :
    returnTime j (clockPath α y g) = ((holdingSum α y g n).toNNReal : WithTop ℝ≥0) := by
  classical
  let x : ℝ≥0 → S := clockPath α y g
  let s : ℝ≥0 := (holdingSum α y g n).toNNReal
  have hne : holdingSum α y g n ≠ ∞ :=
    holdingSum_ne_top_of_hitTime hj0 h0 habs hn
  have hs_eq : (s : ℝ≥0∞) = holdingSum α y g n := ENNReal.coe_toNNReal hne
  have hhit := (Kallenberg.Internal.Markov.hitTime_eq_coe_iff j y n).1 hn
  have hn1 : 1 ≤ n := hhit.1
  have hyn : y n = j := hhit.2.1
  have hprev : ∀ k, 1 ≤ k → k < n → y k ≠ j := hhit.2.2
  have hnpos : 0 < n := by omega
  have hs_pos : 0 < s := by
    have hsum_fin : holdingSum α y g n < ∞ := lt_top_iff_ne_top.2 hne
    unfold holdingSum at hsum_fin
    have hterm_fin : ENNReal.ofReal (g 0) / α (y 0) Set.univ < ∞ :=
      (ENNReal.sum_lt_top.1 hsum_fin) 0 (Finset.mem_range.2 hnpos)
    have hden_ne0 : α (y 0) Set.univ ≠ 0 := by
      intro hz
      rw [hz] at hterm_fin
      have : ENNReal.ofReal (g 0) / (0 : ℝ≥0∞) = ∞ :=
        ENNReal.div_zero (ENNReal.ofReal_pos.2 (hpos 0)).ne'
      rw [this] at hterm_fin
      exact absurd hterm_fin (lt_irrefl _)
    have hterm_pos : 0 < ENNReal.ofReal (g 0) / α (y 0) Set.univ :=
      ENNReal.div_pos (ENNReal.ofReal_pos.2 (hpos 0)).ne' (hfin (y 0)).ne
    have hsum_pos : 0 < holdingSum α y g n := by
      unfold holdingSum
      have hle := Finset.single_le_sum
        (f := fun k => ENNReal.ofReal (g k) / α (y k) Set.univ)
        (fun k _ => zero_le) (Finset.mem_range.2 hnpos)
      exact hterm_pos.trans_le hle
    exact ENNReal.toNNReal_pos hsum_pos.ne' hne
  have hcp_s : x s = j := by
    rw [show x s = y n from (clockPath_at_hit hfin hpos hτ hne).1, hyn]
  have hexit_lt : exitTime j x < (s : WithTop ℝ≥0) := by
    by_cases hij : i = j
    · have h0j : y 0 = j := by rw [h0, hij]
      have hy1ne : y 1 ≠ j := hy1 hij
      have h1_lt_n : 1 < n := by
        rcases lt_or_eq_of_le hn1 with h | heq
        · exact h
        · exfalso
          have hy1j : y 1 = j := by simpa [heq] using hyn
          exact hy1ne hy1j
      have hne1 : holdingSum α y g 1 ≠ ∞ := holdingSum_one_ne_top_of_eq hj0 h0j
      have hlt_sum : holdingSum α y g 1 < holdingSum α y g n :=
        holdingSum_lt_of_lt hfin hpos h1_lt_n hne
      have hlt_nn : (holdingSum α y g 1).toNNReal < s := by
        change (holdingSum α y g 1).toNNReal < (holdingSum α y g n).toNNReal
        exact (ENNReal.toNNReal_lt_toNNReal hne1 hne).2 hlt_sum
      have hex := exitTime_clockPath_of_eq hfin hj0 h0j hpos hτ hy1ne
      rw [hex]
      exact WithTop.coe_lt_coe.2 hlt_nn
    · have hex := exitTime_clockPath_of_ne hfin hij h0 hpos hτ
      rw [hex]
      exact WithTop.coe_lt_coe.2 hs_pos
  have hno_before : ∀ t : ℝ≥0, exitTime j x < (t : WithTop ℝ≥0) → (t : ℝ≥0) < s → x t ≠ j := by
    intro t ht ht_lt_s hxt
    obtain ⟨k, h1, h2⟩ := clockPath_exists_interval (α := α) hτ t
    have hx_yk : x t = y k := clockPath_eq_of_le_lt α y g t hτ h1 h2
    have hk_lt_n : k < n := by
      by_contra hkn
      have hnk : n ≤ k := le_of_not_gt hkn
      have hmono := holdingSum_mono_synth α y g hnk
      have ht_lt : (t : ℝ≥0∞) < (s : ℝ≥0∞) := by exact_mod_cast ht_lt_s
      rw [hs_eq] at ht_lt
      exact (not_lt_of_ge (le_trans hmono h1)) ht_lt
    by_cases hij : i = j
    · have h0j : y 0 = j := by rw [h0, hij]
      have hy1ne : y 1 ≠ j := hy1 hij
      have hne1 : holdingSum α y g 1 ≠ ∞ := holdingSum_one_ne_top_of_eq hj0 h0j
      have hex := exitTime_clockPath_of_eq hfin hj0 h0j hpos hτ hy1ne
      rw [hex] at ht
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hkz : k = 0 := by omega
        subst hkz
        have ht_lt_tau1 : (t : ℝ≥0∞) < holdingSum α y g 1 := by simpa using h2
        have ht_gt_τ1 : ((holdingSum α y g 1).toNNReal : ℝ≥0) < t := WithTop.coe_lt_coe.1 ht
        have hlt' : (((holdingSum α y g 1).toNNReal : ℝ≥0) : ℝ≥0∞) < (t : ℝ≥0∞) := by
          exact_mod_cast ht_gt_τ1
        rw [ENNReal.coe_toNNReal hne1] at hlt'
        exact (not_lt_of_ge ht_lt_tau1.le) hlt'
      rw [hx_yk] at hxt
      exact hprev k hk_pos hk_lt_n hxt
    · have hex := exitTime_clockPath_of_ne hfin hij h0 hpos hτ
      rw [hex] at ht
      have ht_pos : 0 < t := WithTop.coe_lt_coe.1 ht
      rw [hx_yk] at hxt
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [h0] at hxt
        exact hij hxt
      · exact hprev k hk_pos hk_lt_n hxt
  let Eset : Set (WithTop ℝ≥0) :=
    (fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t : ℝ≥0 | exitTime j x < (t : WithTop ℝ≥0) ∧ x t = j}
  change sInf Eset = (s : WithTop ℝ≥0)
  have hmem : (s : WithTop ℝ≥0) ∈ Eset := ⟨s, ⟨hexit_lt, hcp_s⟩, rfl⟩
  have hbdd : BddBelow Eset := ⟨0, fun a _ => bot_le⟩
  refine le_antisymm ?_ ?_
  · exact csInf_le hbdd hmem
  · refine le_csInf ⟨(s : WithTop ℝ≥0), hmem⟩ ?_
    rintro a ⟨t, ⟨ht_exit, ht_j⟩, rfl⟩
    rw [WithTop.coe_le_coe] at *
    by_contra hts
    have hts' : t < s := lt_of_not_ge hts
    exact hno_before t ht_exit hts' ht_j

private lemma clockPath_eq_iff_interval {S : Type*} [MeasurableSpace S] {α : Kernel S S}
    {y : ℕ → S} {g : ℕ → ℝ} {t : ℝ≥0} {j : S}
    (hτ : Tendsto (holdingSum α y g) atTop (𝓝 ∞)) :
    clockPath α y g t = j ↔
      ∃ k : ℕ, holdingSum α y g k ≤ (t : ℝ≥0∞) ∧
        (t : ℝ≥0∞) < holdingSum α y g (k + 1) ∧ y k = j := by
  constructor
  · intro h
    obtain ⟨k, h1, h2⟩ := clockPath_exists_interval (α := α) hτ t
    refine ⟨k, h1, h2, ?_⟩
    rw [← clockPath_eq_of_le_lt α y g t hτ h1 h2]
    exact h
  · rintro ⟨k, h1, h2, hyk⟩
    rw [clockPath_eq_of_le_lt α y g t hτ h1 h2, hyk]

private lemma ae_chainClockLaw_good {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {α : Kernel S S} (hα : ∃ μ : ℝ≥0 → Kernel S S, HasRateKernel μ α)
    (ν : Measure S) [IsProbabilityMeasure ν] :
    ∀ᵐ p ∂chainClockLaw α ν,
      (∑' n : ℕ, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞) ∧
        (∀ n : ℕ, 0 < p.2 n) := by
  filter_upwards [ae_tsum_eq_top_of_hasRateKernel hα ν, ae_chainClockLaw_clocks_pos α (ν := ν)]
    with p hp1 hp2
  exact ⟨hp1, hp2⟩

set_option linter.style.haveILetI false in
private lemma aemeasurable_clockPath_pair {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Countable S] [DiscreteMeasurableSpace S]
    {α : Kernel S S} (hα : ∃ μ : ℝ≥0 → Kernel S S, HasRateKernel μ α)
    (i : S) :
    AEMeasurable (fun q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 =>
      clockPath α q.1.1 q.1.2 q.2)
      ((chainClockLaw α (Measure.dirac i)).prod lebesgueNNReal) := by
  classical
  let P : Measure ((ℕ → S) × (ℕ → ℝ)) := chainClockLaw α (Measure.dirac i)
  let μ : Measure (((ℕ → S) × (ℕ → ℝ)) × ℝ≥0) := P.prod lebesgueNNReal
  let GoodP : Set ((ℕ → S) × (ℕ → ℝ)) :=
    {p | (∑' n : ℕ, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞) ∧
      (∀ n : ℕ, 0 < p.2 n)}
  have hGoodP_meas : MeasurableSet GoodP := by
    have h1 : MeasurableSet {p : (ℕ → S) × (ℕ → ℝ) |
        ∑' n : ℕ, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞} :=
      measurableSet_tsum_div_eq_top α
    have h2 : MeasurableSet {p : (ℕ → S) × (ℕ → ℝ) | ∀ n : ℕ, 0 < p.2 n} := by
      have hset : {p : (ℕ → S) × (ℕ → ℝ) | ∀ n : ℕ, 0 < p.2 n} =
          ⋂ n : ℕ, {p | 0 < p.2 n} := by ext p; simp
      rw [hset]
      refine MeasurableSet.iInter fun n => ?_
      exact measurableSet_lt measurable_const
        ((measurable_pi_apply n).comp measurable_snd)
    exact h1.inter h2
  have hGoodP_ae : ∀ᵐ p ∂P, p ∈ GoodP :=
    ae_chainClockLaw_good hα (Measure.dirac i)
  have hGoodP_compl : P GoodPᶜ = 0 := by
    have h := ae_iff.1 hGoodP_ae
    simpa [Set.compl_def] using h
  haveI : SigmaFinite lebesgueNNReal := sigmaFinite_lebesgueNNReal
  have hae_good : ∀ᵐ q ∂μ, q.1 ∈ GoodP := by
    rw [ae_iff]
    have hset : {q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 | q.1 ∉ GoodP} =
        GoodPᶜ ×ˢ (Set.univ : Set ℝ≥0) := by ext q; simp
    rw [hset, Measure.prod_prod, hGoodP_compl, zero_mul]
  -- the measurable set of pairs where the value equals `j`
  let B : S → Set (((ℕ → S) × (ℕ → ℝ)) × ℝ≥0) := fun j =>
    {q | q.1 ∈ GoodP ∧ ∃ k : ℕ,
      holdingSum α q.1.1 q.1.2 k ≤ (q.2 : ℝ≥0∞) ∧
        (q.2 : ℝ≥0∞) < holdingSum α q.1.1 q.1.2 (k + 1) ∧ q.1.1 k = j}
  have hB_meas : ∀ j, MeasurableSet (B j) := by
    intro j
    refine MeasurableSet.inter (hGoodP_meas.preimage measurable_fst) ?_
    have hU : MeasurableSet (⋃ k : ℕ, {q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 |
        holdingSum α q.1.1 q.1.2 k ≤ (q.2 : ℝ≥0∞) ∧
          (q.2 : ℝ≥0∞) < holdingSum α q.1.1 q.1.2 (k + 1) ∧ q.1.1 k = j}) := by
      refine MeasurableSet.iUnion fun k => ?_
      have hHmeas : Measurable fun q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 =>
          holdingSum α q.1.1 q.1.2 k :=
        (measurable_holdingSum_synth α k).comp measurable_fst
      have hHmeas1 : Measurable fun q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 =>
          holdingSum α q.1.1 q.1.2 (k + 1) :=
        (measurable_holdingSum_synth α (k + 1)).comp measurable_fst
      have ht_meas : Measurable fun q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 => (q.2 : ℝ≥0∞) :=
        ENNReal.continuous_coe.measurable.comp measurable_snd
      have hk_meas : Measurable fun q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 => q.1.1 k :=
        (measurable_pi_apply k).comp (measurable_fst.comp measurable_fst)
      exact (measurableSet_le hHmeas ht_meas).inter
        ((measurableSet_lt ht_meas hHmeas1).inter (hk_meas (measurableSet_singleton j)))
    change MeasurableSet {q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 | ∃ k : ℕ,
        holdingSum α q.1.1 q.1.2 k ≤ (q.2 : ℝ≥0∞) ∧
          (q.2 : ℝ≥0∞) < holdingSum α q.1.1 q.1.2 (k + 1) ∧ q.1.1 k = j}
    rw [show {q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 | ∃ k : ℕ,
        holdingSum α q.1.1 q.1.2 k ≤ (q.2 : ℝ≥0∞) ∧
          (q.2 : ℝ≥0∞) < holdingSum α q.1.1 q.1.2 (k + 1) ∧ q.1.1 k = j} =
        ⋃ k : ℕ, {q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 |
          holdingSum α q.1.1 q.1.2 k ≤ (q.2 : ℝ≥0∞) ∧
            (q.2 : ℝ≥0∞) < holdingSum α q.1.1 q.1.2 (k + 1) ∧ q.1.1 k = j} by
      ext q; simp]
    exact hU
  have hiff : ∀ (q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0) (j : S), q.1 ∈ GoodP →
      (clockPath α q.1.1 q.1.2 q.2 = j ↔ q ∈ B j) := by
    intro q j hq
    have hτ : Tendsto (holdingSum α q.1.1 q.1.2) atTop (𝓝 ∞) :=
      (tendsto_holdingSum_iff_tsum α q.1.1 q.1.2).2 hq.1
    have hiffq := clockPath_eq_iff_interval (α := α) (y := q.1.1) (g := q.1.2)
      (t := q.2) (j := j) hτ
    exact ⟨fun h => ⟨hq, hiffq.1 h⟩, fun h => hiffq.2 h.2⟩
  refine aemeasurable_to_countable (f := fun q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 =>
      clockPath α q.1.1 q.1.2 q.2) (μ := μ) ?_
  intro q
  have hzero : μ {q' : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 | q'.1 ∉ GoodP} = 0 := by
    have hset : {q' : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 | q'.1 ∉ GoodP} =
        GoodPᶜ ×ˢ (Set.univ : Set ℝ≥0) := by ext q'; simp
    rw [hset, Measure.prod_prod, hGoodP_compl, zero_mul]
  have hcongr : B (clockPath α q.1.1 q.1.2 q.2) =ᵐ[μ]
      {q' : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 | clockPath α q'.1.1 q'.1.2 q'.2 =
        clockPath α q.1.1 q.1.2 q.2} := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · have hsub : (B (clockPath α q.1.1 q.1.2 q.2)) \
          {q' : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 | clockPath α q'.1.1 q'.1.2 q'.2 =
            clockPath α q.1.1 q.1.2 q.2} ⊆
          {q' : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 | q'.1 ∉ GoodP} := by
        intro q' hq'
        rw [Set.mem_sdiff] at hq'
        by_contra hbad
        have hgood : q'.1 ∈ GoodP := by simpa using hbad
        have hcl : clockPath α q'.1.1 q'.1.2 q'.2 = clockPath α q.1.1 q.1.2 q.2 :=
          (hiff q' _ hq'.1.1).2 hq'.1
        exact hq'.2 hcl
      exact measure_mono_null hsub hzero
    · have hsub : {q' : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 |
            clockPath α q'.1.1 q'.1.2 q'.2 = clockPath α q.1.1 q.1.2 q.2} \ 
          (B (clockPath α q.1.1 q.1.2 q.2)) ⊆
          {q' : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 | q'.1 ∉ GoodP} := by
        intro q' hq'
        rw [Set.mem_sdiff] at hq'
        by_contra hbad
        have hgood : q'.1 ∈ GoodP := by simpa using hbad
        exact hq'.2 ((hiff q' (clockPath α q.1.1 q.1.2 q.2) hgood).1 hq'.1)
      exact measure_mono_null hsub hzero
  exact (hB_meas (clockPath α q.1.1 q.1.2 q.2)).nullMeasurableSet.congr hcongr

private noncomputable def expNegTime (lam : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-lam * (t : ℝ)))

private noncomputable def expNegReturn (lam : ℝ) (τ : WithTop ℝ≥0) : ℝ≥0∞ :=
  if τ = ⊤ then 0 else expNegTime lam (τ.untopD 0)

private noncomputable def occLaplace {S : Type*} [MeasurableSpace S] (α : Kernel S S)
    (lam : ℝ) (j : S) (p : (ℕ → S) × (ℕ → ℝ)) : ℝ≥0∞ :=
  ∫⁻ t : ℝ≥0, expNegTime lam t *
    ({p' : (ℕ → S) × (ℕ → ℝ) | clockPath α p'.1 p'.2 t = j}.indicator (fun _ => (1 : ℝ≥0∞))) p
    ∂lebesgueNNReal

private lemma measurable_expNegTime (lam : ℝ) :
    Measurable fun t : ℝ≥0 => expNegTime lam t := by
  dsimp [expNegTime]
  have h1 : Measurable fun t : ℝ≥0 => (-lam * (t : ℝ)) :=
    measurable_const.mul measurable_subtype_coe
  exact (Real.measurable_exp.comp h1).ennreal_ofReal

private lemma map_eval_eq_mu_renewal {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S}
    {Q : Kernel S (PureJumpPath S)} (hQ : IsPureJumpFamily μ Q) (x : S) (t : ℝ≥0) :
    (Q x).map (fun y : PureJumpPath S ↦ y.1 t) = μ t x := by
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have hmap := Kallenberg.Internal.Markov.map_eq_bind_initial (hQ.isPathLaw x).hasTransitionKernels t
  have hzero : ((Q x).map Subtype.val).map (fun z : ℝ≥0 → S ↦ z 0) = Measure.dirac x := by
    simpa using (hQ.isPathLaw x).map_bot
  have hzero' : (Q x).map (fun y : PureJumpPath S ↦ y.1 0) = Measure.dirac x := by
    calc
      (Q x).map (fun y : PureJumpPath S ↦ y.1 0)
          = (Q x).map ((fun z : ℝ≥0 → S ↦ z 0) ∘ Subtype.val) := rfl
      _ = ((Q x).map Subtype.val).map (fun z : ℝ≥0 → S ↦ z 0) :=
        (Measure.map_map (measurable_pi_apply (0 : ℝ≥0)) measurable_subtype_coe).symm
      _ = Measure.dirac x := hzero
  have hzeroRaw : ((Q x).map Subtype.val).map (fun z : ℝ≥0 → S ↦ z 0) =
      (Q x).map (fun y : PureJumpPath S ↦ y.1 0) :=
    Measure.map_map (measurable_pi_apply (0 : ℝ≥0)) measurable_subtype_coe
  have hmap' : (Q x).map (fun y : PureJumpPath S ↦ y.1 t) =
      ((Q x).map (fun y : PureJumpPath S ↦ y.1 0)).bind (μ t) := by
    calc
      (Q x).map (fun y : PureJumpPath S ↦ y.1 t)
          = ((Q x).map Subtype.val).map (fun z : ℝ≥0 → S ↦ z t) :=
        (Measure.map_map (measurable_pi_apply t) measurable_subtype_coe).symm
      _ = (μ t) ∘ₘ ((Q x).map Subtype.val).map (fun z : ℝ≥0 → S ↦ z 0) := hmap
      _ = (μ t) ∘ₘ (Q x).map (fun y : PureJumpPath S ↦ y.1 0) := by rw [hzeroRaw]
  rw [hmap', hzero', Measure.dirac_bind (Kernel.measurable (μ t)) x]

private lemma map_clockPath_eq_Q {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}
    (hQ : IsPureJumpFamily μ Q) (hα : HasRateKernel μ α) (x : S) :
    (chainClockLaw α (Measure.dirac x)).map (fun p t ↦ clockPath α p.1 p.2 t) =
      (Q x).map Subtype.val := by
  have hfin : α.IsPointwiseFinite := (HasRateKernel_properties hα).1
  have hself : ∀ y, α y {y} = 0 := (HasRateKernel_properties hα).2.1
  have h : ∀ ν : Measure S, IsProbabilityMeasure ν →
      ∀ᵐ p ∂chainClockLaw α ν,
        ∑' n : ℕ, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞ :=
    fun ν _ => ae_tsum_eq_top_of_hasRateKernel ⟨μ, hα⟩ ν
  have hαclock : HasRateKernel (clockSemigroup α) α :=
    hasRateKernel_clockSemigroup hfin hself h
  have hμeq : μ = clockSemigroup α := HasRateKernel_semigroup_unique hα hαclock
  have hQclock : IsPureJumpFamily (clockSemigroup α) Q := by rw [← hμeq]; exact hQ
  exact (map_clockPath_eq_kernel_raw hfin h hQclock x).symm

set_option linter.style.haveILetI false in
private lemma aemeasurable_occLaplace_integrand {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Countable S] [DiscreteMeasurableSpace S]
    {α : Kernel S S} (hα : ∃ μ : ℝ≥0 → Kernel S S, HasRateKernel μ α)
    (i : S) (lam : ℝ) (j : S) :
    AEMeasurable (Function.uncurry fun p : (ℕ → S) × (ℕ → ℝ) =>
      fun t : ℝ≥0 => expNegTime lam t *
        ({p' : (ℕ → S) × (ℕ → ℝ) | clockPath α p'.1 p'.2 t = j}.indicator
          (fun _ => (1 : ℝ≥0∞))) p)
      ((chainClockLaw α (Measure.dirac i)).prod lebesgueNNReal) := by
  classical
  let P : Measure ((ℕ → S) × (ℕ → ℝ)) := chainClockLaw α (Measure.dirac i)
  let μ : Measure (((ℕ → S) × (ℕ → ℝ)) × ℝ≥0) := P.prod lebesgueNNReal
  have hjoint : AEMeasurable (fun q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 =>
      clockPath α q.1.1 q.1.2 q.2) μ := aemeasurable_clockPath_pair hα i
  have hpred : NullMeasurableSet {q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 |
      clockPath α q.1.1 q.1.2 q.2 = j} μ :=
    hjoint.nullMeasurableSet_preimage (measurableSet_singleton j)
  have hind : AEMeasurable (fun q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 =>
      ({q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 | clockPath α q.1.1 q.1.2 q.2 = j}.indicator
        (fun _ => (1 : ℝ≥0∞))) q) μ :=
    (aemeasurable_indicator_const_iff (1 : ℝ≥0∞)).2 hpred
  have hexp : AEMeasurable (fun q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 =>
      expNegTime lam q.2) μ :=
    ((measurable_expNegTime lam).comp measurable_snd).aemeasurable
  have hprod := hexp.mul hind
  refine hprod.congr ?_
  filter_upwards with q
  by_cases h : clockPath α q.1.1 q.1.2 q.2 = j
  · simp [Function.uncurry, Set.indicator, h]
  · simp [Function.uncurry, Set.indicator, h]

set_option linter.style.haveILetI false in
private lemma aemeasurable_occLaplace {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Countable S] [DiscreteMeasurableSpace S]
    {α : Kernel S S} (hα : ∃ μ : ℝ≥0 → Kernel S S, HasRateKernel μ α)
    (i : S) (lam : ℝ) (j : S) :
    AEMeasurable (fun p : (ℕ → S) × (ℕ → ℝ) => occLaplace α lam j p)
      (chainClockLaw α (Measure.dirac i)) := by
  haveI : SigmaFinite lebesgueNNReal := sigmaFinite_lebesgueNNReal
  have hF := aemeasurable_occLaplace_integrand hα i lam j
  simpa [occLaplace] using hF.lintegral_prod_right

set_option linter.style.haveILetI false in
private lemma occLaplace_lintegral_eq {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Countable S] [DiscreteMeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}
    (hQ : IsPureJumpFamily μ Q) (hα : HasRateKernel μ α) (i j : S) (lam : ℝ) :
    ∫⁻ p, occLaplace α lam j p ∂chainClockLaw α (Measure.dirac i)
      = ∫⁻ t : ℝ≥0, expNegTime lam t * μ t i {j} ∂lebesgueNNReal := by
  haveI : SigmaFinite lebesgueNNReal := sigmaFinite_lebesgueNNReal
  haveI : IsProbabilityMeasure (chainClockLaw α (Measure.dirac i)) := by
    unfold chainClockLaw
    infer_instance
  let P : Measure ((ℕ → S) × (ℕ → ℝ)) := chainClockLaw α (Measure.dirac i)
  have hF := aemeasurable_occLaplace_integrand ⟨μ, hα⟩ i lam j
  have hswap := MeasureTheory.lintegral_lintegral_swap hF
  calc
    ∫⁻ p, occLaplace α lam j p ∂P
        = ∫⁻ p, ∫⁻ t : ℝ≥0, expNegTime lam t *
            ({p' : (ℕ → S) × (ℕ → ℝ) | clockPath α p'.1 p'.2 t = j}.indicator
              (fun _ => (1 : ℝ≥0∞))) p ∂lebesgueNNReal ∂P := rfl
    _ = ∫⁻ t : ℝ≥0, ∫⁻ p, expNegTime lam t *
            ({p' : (ℕ → S) × (ℕ → ℝ) | clockPath α p'.1 p'.2 t = j}.indicator
              (fun _ => (1 : ℝ≥0∞))) p ∂P ∂lebesgueNNReal := hswap
    _ = ∫⁻ t : ℝ≥0, expNegTime lam t * μ t i {j} ∂lebesgueNNReal := by
      refine lintegral_congr fun t => ?_
      have hmeas : MeasurableSet {p : (ℕ → S) × (ℕ → ℝ) | clockPath α p.1 p.2 t = j} :=
        (measurable_clockPath_coord_synth α t) (measurableSet_singleton j)
      have hfun : (fun p : (ℕ → S) × (ℕ → ℝ) => expNegTime lam t *
          ({p' : (ℕ → S) × (ℕ → ℝ) | clockPath α p'.1 p'.2 t = j}.indicator
            (fun _ => (1 : ℝ≥0∞))) p)
          = fun p => expNegTime lam t *
            ({p : (ℕ → S) × (ℕ → ℝ) | clockPath α p.1 p.2 t = j}.indicator
              (fun _ => (1 : ℝ≥0∞))) p := rfl
      rw [lintegral_const_mul _ (measurable_const.indicator hmeas)]
      rw [lintegral_indicator_const hmeas (1 : ℝ≥0∞)]
      simp
      -- relate P to μ t i
      have hpush := map_clockPath_eq_Q hQ hα i
      have hmeas_t : Measurable fun p : (ℕ → S) × (ℕ → ℝ) => clockPath α p.1 p.2 t :=
        measurable_clockPath_coord_synth α t
      have hP1 : P {p : (ℕ → S) × (ℕ → ℝ) | clockPath α p.1 p.2 t = j} =
          (P.map (fun p => clockPath α p.1 p.2 t)) {j} := by
        rw [Measure.map_apply hmeas_t (measurableSet_singleton j)]
        rfl
      rw [hP1]
      have hmap1 : P.map (fun p : (ℕ → S) × (ℕ → ℝ) => clockPath α p.1 p.2 t) =
          (P.map (fun p t => clockPath α p.1 p.2 t)).map (fun z : ℝ≥0 → S => z t) := by
        rw [Measure.map_map (measurable_pi_apply t)
          (measurable_pi_iff.2 fun s => measurable_clockPath_coord_synth α s)]
        rfl
      rw [hmap1, hpush]
      congr 1
      rw [Measure.map_map (measurable_pi_apply t) measurable_subtype_coe]
      change (Measure.map (fun y : PureJumpPath S => y.1 t) (Q i)) {j} = (μ t i) {j}
      rw [map_eval_eq_mu_renewal hQ i t]

private noncomputable def expNegENN (lam : ℝ) (a : ℝ≥0∞) : ℝ≥0∞ :=
  if a = ⊤ then 0 else ENNReal.ofReal (Real.exp (-lam * a.toReal))

private lemma measurable_expNegENN (lam : ℝ) : Measurable (expNegENN lam) := by
  classical
  refine Measurable.ite (measurableSet_singleton ⊤) measurable_const ?_
  have h1 : Measurable fun a : ℝ≥0∞ => (-lam * a.toReal) :=
    measurable_const.mul ENNReal.measurable_toReal
  exact (Real.measurable_exp.comp h1).ennreal_ofReal

private lemma expNegENN_coe (lam : ℝ) (t : ℝ≥0) :
    expNegENN lam (t : ℝ≥0∞) = expNegTime lam t := by
  simp [expNegENN, expNegTime]

private lemma expNegENN_top (lam : ℝ) : expNegENN lam ⊤ = 0 := by simp [expNegENN]

private def clockGood {S : Type*} [MeasurableSpace S] (α : Kernel S S) :
    Set ((ℕ → S) × (ℕ → ℝ)) :=
  {p | (∑' n : ℕ, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞) ∧
    (∀ n : ℕ, 0 < p.2 n)}

private lemma measurableSet_clockGood {S : Type*} [MeasurableSpace S] (α : Kernel S S) :
    MeasurableSet (clockGood (S := S) α) := by
  classical
  have h1 : MeasurableSet {p : (ℕ → S) × (ℕ → ℝ) |
      ∑' n : ℕ, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞} :=
    measurableSet_tsum_div_eq_top α
  have h2 : MeasurableSet {p : (ℕ → S) × (ℕ → ℝ) | ∀ n : ℕ, 0 < p.2 n} := by
    have hset : {p : (ℕ → S) × (ℕ → ℝ) | ∀ n : ℕ, 0 < p.2 n} =
        ⋂ n : ℕ, {p | 0 < p.2 n} := by ext p; simp
    rw [hset]
    refine MeasurableSet.iInter fun n => ?_
    exact measurableSet_lt measurable_const ((measurable_pi_apply n).comp measurable_snd)
  exact h1.inter h2

private noncomputable def occLaplaceMeas {S : Type*} [MeasurableSpace S] (α : Kernel S S)
    (lam : ℝ) (j : S) (p : (ℕ → S) × (ℕ → ℝ)) : ℝ≥0∞ :=
  ∫⁻ t : ℝ≥0, expNegTime lam t *
    ({p' : (ℕ → S) × (ℕ → ℝ) | p' ∈ clockGood α ∧ ∃ k : ℕ,
      holdingSum α p'.1 p'.2 k ≤ (t : ℝ≥0∞) ∧
        (t : ℝ≥0∞) < holdingSum α p'.1 p'.2 (k + 1) ∧ p'.1 k = j}.indicator
      (fun _ => (1 : ℝ≥0∞))) p ∂lebesgueNNReal

private lemma measurableSet_clockFiber {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] {α : Kernel S S} (j : S) :
    MeasurableSet {q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 |
      q.1 ∈ clockGood α ∧ ∃ k : ℕ,
        holdingSum α q.1.1 q.1.2 k ≤ (q.2 : ℝ≥0∞) ∧
          (q.2 : ℝ≥0∞) < holdingSum α q.1.1 q.1.2 (k + 1) ∧ q.1.1 k = j} := by
  classical
  refine MeasurableSet.inter ((measurableSet_clockGood α).preimage measurable_fst) ?_
  have hU : MeasurableSet (⋃ k : ℕ, {q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 |
      holdingSum α q.1.1 q.1.2 k ≤ (q.2 : ℝ≥0∞) ∧
        (q.2 : ℝ≥0∞) < holdingSum α q.1.1 q.1.2 (k + 1) ∧ q.1.1 k = j}) := by
    refine MeasurableSet.iUnion fun k => ?_
    have hHmeas : Measurable fun q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 =>
        holdingSum α q.1.1 q.1.2 k :=
      (measurable_holdingSum_synth α k).comp measurable_fst
    have hHmeas1 : Measurable fun q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 =>
        holdingSum α q.1.1 q.1.2 (k + 1) :=
      (measurable_holdingSum_synth α (k + 1)).comp measurable_fst
    have ht_meas : Measurable fun q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 => (q.2 : ℝ≥0∞) :=
      ENNReal.continuous_coe.measurable.comp measurable_snd
    have hk_meas : Measurable fun q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 => q.1.1 k :=
      (measurable_pi_apply k).comp (measurable_fst.comp measurable_fst)
    exact (measurableSet_le hHmeas ht_meas).inter
      ((measurableSet_lt ht_meas hHmeas1).inter (hk_meas (measurableSet_singleton j)))
  change MeasurableSet {q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 | ∃ k : ℕ,
      holdingSum α q.1.1 q.1.2 k ≤ (q.2 : ℝ≥0∞) ∧
        (q.2 : ℝ≥0∞) < holdingSum α q.1.1 q.1.2 (k + 1) ∧ q.1.1 k = j}
  rw [show {q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 | ∃ k : ℕ,
      holdingSum α q.1.1 q.1.2 k ≤ (q.2 : ℝ≥0∞) ∧
        (q.2 : ℝ≥0∞) < holdingSum α q.1.1 q.1.2 (k + 1) ∧ q.1.1 k = j} =
      ⋃ k : ℕ, {q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 |
        holdingSum α q.1.1 q.1.2 k ≤ (q.2 : ℝ≥0∞) ∧
          (q.2 : ℝ≥0∞) < holdingSum α q.1.1 q.1.2 (k + 1) ∧ q.1.1 k = j} by
    ext q; simp]
  exact hU

set_option linter.style.haveILetI false in
private lemma measurable_occLaplaceMeas {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    {α : Kernel S S} (j : S) (lam : ℝ) :
    Measurable fun p : (ℕ → S) × (ℕ → ℝ) => occLaplaceMeas α lam j p := by
  haveI : SigmaFinite lebesgueNNReal := sigmaFinite_lebesgueNNReal
  have hjoint : Measurable (Function.uncurry fun p : (ℕ → S) × (ℕ → ℝ) =>
      fun t : ℝ≥0 => expNegTime lam t *
        ({p' : (ℕ → S) × (ℕ → ℝ) | p' ∈ clockGood α ∧ ∃ k : ℕ,
          holdingSum α p'.1 p'.2 k ≤ (t : ℝ≥0∞) ∧
            (t : ℝ≥0∞) < holdingSum α p'.1 p'.2 (k + 1) ∧ p'.1 k = j}.indicator
          (fun _ => (1 : ℝ≥0∞))) p) := by
    have hexp : Measurable fun q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 => expNegTime lam q.2 :=
      (measurable_expNegTime lam).comp measurable_snd
    have hset := measurableSet_clockFiber (α := α) j
    have hind : Measurable fun q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 =>
        ({q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 |
          q.1 ∈ clockGood α ∧ ∃ k : ℕ,
            holdingSum α q.1.1 q.1.2 k ≤ (q.2 : ℝ≥0∞) ∧
              (q.2 : ℝ≥0∞) < holdingSum α q.1.1 q.1.2 (k + 1) ∧ q.1.1 k = j}.indicator
          (fun _ => (1 : ℝ≥0∞))) q :=
      measurable_const.indicator hset
    have hfun : (Function.uncurry fun p : (ℕ → S) × (ℕ → ℝ) =>
        fun t : ℝ≥0 => expNegTime lam t *
          ({p' : (ℕ → S) × (ℕ → ℝ) | p' ∈ clockGood α ∧ ∃ k : ℕ,
            holdingSum α p'.1 p'.2 k ≤ (t : ℝ≥0∞) ∧
              (t : ℝ≥0∞) < holdingSum α p'.1 p'.2 (k + 1) ∧ p'.1 k = j}.indicator
            (fun _ => (1 : ℝ≥0∞))) p)
        = (fun q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 => expNegTime lam q.2 *
          ({q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 |
            q.1 ∈ clockGood α ∧ ∃ k : ℕ,
              holdingSum α q.1.1 q.1.2 k ≤ (q.2 : ℝ≥0∞) ∧
                (q.2 : ℝ≥0∞) < holdingSum α q.1.1 q.1.2 (k + 1) ∧ q.1.1 k = j}.indicator
            (fun _ => (1 : ℝ≥0∞))) q) := by
      funext q
      rfl
    rw [hfun]
    exact hexp.mul hind
  simpa [occLaplaceMeas] using hjoint.lintegral_prod_right

private lemma occLaplace_eq_occLaplaceMeas_of_good {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    {α : Kernel S S} {lam : ℝ} {j : S} {p : (ℕ → S) × (ℕ → ℝ)}
    (hp : p ∈ clockGood α) : occLaplace α lam j p = occLaplaceMeas α lam j p := by
  classical
  have hτ : Tendsto (holdingSum α p.1 p.2) atTop (𝓝 ∞) :=
    (tendsto_holdingSum_iff_tsum α p.1 p.2).2 hp.1
  unfold occLaplace occLaplaceMeas
  refine lintegral_congr fun t => ?_
  have hiff : clockPath α p.1 p.2 t = j ↔
      p ∈ {p' : (ℕ → S) × (ℕ → ℝ) | p' ∈ clockGood α ∧ ∃ k : ℕ,
        holdingSum α p'.1 p'.2 k ≤ (t : ℝ≥0∞) ∧
          (t : ℝ≥0∞) < holdingSum α p'.1 p'.2 (k + 1) ∧ p'.1 k = j} := by
    rw [clockPath_eq_iff_interval (α := α) (y := p.1) (g := p.2) (t := t) (j := j) hτ]
    constructor
    · rintro ⟨k, h1, h2, hk⟩
      exact ⟨hp, k, h1, h2, hk⟩
    · rintro ⟨-, k, h1, h2, hk⟩
      exact ⟨k, h1, h2, hk⟩
  by_cases h : clockPath α p.1 p.2 t = j
  · have hmem : p ∈ {p' : (ℕ → S) × (ℕ → ℝ) | p' ∈ clockGood α ∧ ∃ k : ℕ,
        holdingSum α p'.1 p'.2 k ≤ (t : ℝ≥0∞) ∧
          (t : ℝ≥0∞) < holdingSum α p'.1 p'.2 (k + 1) ∧ p'.1 k = j} := hiff.1 h
    simp [Set.indicator, h, hmem]
  · have hmem : p ∉ {p' : (ℕ → S) × (ℕ → ℝ) | p' ∈ clockGood α ∧ ∃ k : ℕ,
        holdingSum α p'.1 p'.2 k ≤ (t : ℝ≥0∞) ∧
          (t : ℝ≥0∞) < holdingSum α p'.1 p'.2 (k + 1) ∧ p'.1 k = j} := fun hm => h (hiff.2 hm)
    simp [Set.indicator, h, hmem]

private lemma jumpTime_one_clockPath_eq {S : Type*} [MeasurableSpace S] {α : Kernel S S}
    (hfin : α.IsPointwiseFinite) {j : S} (hj0 : α j Set.univ ≠ 0)
    {y : ℕ → S} {g : ℕ → ℝ} (h0 : y 0 = j)
    (hpos : ∀ k, 0 < g k) (hτ : Tendsto (holdingSum α y g) atTop (𝓝 ∞))
    (hy1 : y 1 ≠ j) :
    jumpTime (clockPath α y g) 1 = ((holdingSum α y g 1).toNNReal : WithTop ℝ≥0) := by
  set s : ℝ≥0 := (holdingSum α y g 1).toNNReal with hs_def
  have hne1 : holdingSum α y g 1 ≠ ∞ := holdingSum_one_ne_top_of_eq hj0 h0
  have hs_eq : (s : ℝ≥0∞) = holdingSum α y g 1 := ENNReal.coe_toNNReal hne1
  have hsum1_pos : 0 < holdingSum α y g 1 := holdingSum_one_pos hfin h0 hpos
  have hs_pos : 0 < s := ENNReal.toNNReal_pos hsum1_pos.ne' hne1
  have hlt12 : holdingSum α y g 1 < holdingSum α y g 2 :=
    holdingSum_lt_succ_of_ne_top α hfin y g 1 (hpos 1) hne1
  have hcp1 : clockPath α y g s = y 1 := by
    refine clockPath_eq_of_le_lt α y g s hτ ?_ ?_
    · rw [hs_eq]
    · rw [hs_eq]; exact hlt12
  have hcp0 : clockPath α y g 0 = y 0 :=
    clockPath_zero_of_pos α hfin y g (hpos 0) hτ
  have hpure : IsPureJumpPath (clockPath α y g) :=
    clockPath_isPureJumpPath_of_good α hfin y g hpos hτ
  have hconst : ∀ r : ℝ≥0, 0 ≤ r → r < s → clockPath α y g r = clockPath α y g 0 := by
    intro r hr hrs
    have hrs' : (r : ℝ≥0∞) < holdingSum α y g 1 := by
      rw [← hs_eq]
      exact_mod_cast hrs
    have hcr : clockPath α y g r = y 0 := clockPath_eq_y0_of_lt_first hτ hrs'
    rw [hcr, hcp0]
  have hne : clockPath α y g s ≠ clockPath α y g 0 := by
    rw [hcp1, hcp0, h0]
    exact hy1
  have hnext := (nextJump_eq_coe_iff hpure 0 s).2 ⟨hs_pos, hne, hconst⟩
  rw [jumpTime_one]
  exact hnext

private lemma timeToENNReal_gt_coe_iff {x : WithTop ℝ≥0} {t : ℝ≥0} :
    (t : ℝ≥0∞) < timeToENNReal x ↔ (t : WithTop ℝ≥0) < x := by
  cases x with
  | top =>
      simp only [timeToENNReal]
      exact ⟨fun _ => ENNReal.coe_lt_top, fun _ => ENNReal.coe_lt_top⟩
  | coe r =>
      change (t : ℝ≥0∞) < (r : ℝ≥0∞) ↔ (t : WithTop ℝ≥0) < (r : WithTop ℝ≥0)
      rw [WithTop.coe_lt_coe]
      exact ENNReal.coe_lt_coe

private lemma ae_clockGood_prob {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {α : Kernel S S} (hα : ∃ μ : ℝ≥0 → Kernel S S, HasRateKernel μ α)
    {ν : Measure S} [IsProbabilityMeasure ν] :
    ∀ᵐ p ∂chainClockLaw α ν, p ∈ clockGood α := by
  filter_upwards [ae_tsum_eq_top_of_hasRateKernel hα ν, ae_chainClockLaw_clocks_pos α (ν := ν)]
    with p hp1 hp2
  exact ⟨hp1, hp2⟩

set_option linter.style.haveILetI false in
private lemma measure_holdingSum_one_gt {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [MeasurableSingletonClass S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}
    (hQ : IsPureJumpFamily μ Q) (hα : HasRateKernel μ α) {j : S}
    (hj : ¬ IsAbsorbing (Q j) j) (t : ℝ≥0) :
    chainClockLaw α (Measure.dirac j) {p | (t : ℝ≥0∞) < holdingSum α p.1 p.2 1}
      = ENNReal.ofReal (Real.exp (-((holdingRate (Q j)).toReal) * (t : ℝ))) := by
  classical
  let P : Measure ((ℕ → S) × (ℕ → ℝ)) := chainClockLaw α (Measure.dirac j)
  have hfin : α.IsPointwiseFinite := (HasRateKernel_properties hα).1
  have hself : ∀ x, α x {x} = 0 := (HasRateKernel_properties hα).2.1
  have hspec := HasRateKernel_jumpKernel_spec hα hQ j
  have hαuniv : α j Set.univ = holdingRate (Q j) := hspec.1
  have hhc := hasLaw_jumpTime_one hQ hj
  have hcpos : 0 < holdingRate (Q j) := hhc.1
  have hctop : holdingRate (Q j) < ∞ := hhc.2.1
  have hj0 : α j Set.univ ≠ 0 := by rw [hαuniv]; exact ne_of_gt hcpos
  have hκjj : α.jumpKernel j {j} = 0 := by
    have hjump : α.jumpKernel j = (α j Set.univ)⁻¹ • α j := by
      dsimp [Kernel.jumpKernel]
      simp [hαuniv, ne_of_gt hcpos, ne_of_lt hctop]
    rw [hjump, Measure.smul_apply, smul_eq_mul, hself j, mul_zero]
  let Good : Set ((ℕ → S) × (ℕ → ℝ)) :=
    clockGood α ∩ {p | p.1 0 = j} ∩ {p | p.1 1 ≠ j}
  have hGood_meas : MeasurableSet Good := by
    refine MeasurableSet.inter (MeasurableSet.inter (measurableSet_clockGood α) ?_) ?_
    · exact ((measurable_pi_apply 0 : Measurable fun w : ℕ → S => w 0).comp
        measurable_fst) (measurableSet_singleton j)
    · exact ((measurable_pi_apply 1 : Measurable fun w : ℕ → S => w 1).comp
        measurable_fst) (measurableSet_singleton j).compl
  have hGood_ae : ∀ᵐ p ∂P, p ∈ Good := by
    filter_upwards [ae_clockGood_prob ⟨μ, hα⟩ (ν := Measure.dirac j),
      ae_chainClockLaw_fst_zero α j,
      ae_chainClockLaw_fst_one_ne α hκjj] with p hp0 hp1 hp2
    exact ⟨⟨hp0, hp1⟩, hp2⟩
  have _ : IsProbabilityMeasure P := by
    unfold P chainClockLaw
    infer_instance
  have hGood_P : P Good = 1 := by
    have hcompl : P Goodᶜ = 0 := ae_iff.1 hGood_ae
    calc
      P Good = P Good + P Goodᶜ := by rw [hcompl, add_zero]
      _ = 1 := by simpa using prob_add_prob_compl hGood_meas
  have h : ∀ ν : Measure S, IsProbabilityMeasure ν →
      ∀ᵐ p ∂chainClockLaw α ν,
        ∑' n : ℕ, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞ :=
    fun ν _ => ae_tsum_eq_top_of_hasRateKernel ⟨μ, hα⟩ ν
  have hαclock : HasRateKernel (clockSemigroup α) α :=
    hasRateKernel_clockSemigroup hfin hself h
  have hμeq : μ = clockSemigroup α := HasRateKernel_semigroup_unique hα hαclock
  have hQclock : IsPureJumpFamily (clockSemigroup α) Q := by rw [← hμeq]; exact hQ
  obtain ⟨Y, hYm, hYeq, hQeq⟩ :=
    exists_pureJumpPath_representation hfin h hQclock j
  have hY_event : ∀ᵐ p ∂P,
      ((t : ℝ≥0∞) < holdingSum α p.1 p.2 1) ↔
        (t : WithTop ℝ≥0) < jumpTime (Y p).1 1 := by
    filter_upwards [hGood_ae, hYeq] with p hp hYp
    obtain ⟨⟨hpgood, hp0⟩, hp1⟩ := hp
    have hτ : Tendsto (holdingSum α p.1 p.2) atTop (𝓝 ∞) :=
      (tendsto_holdingSum_iff_tsum α p.1 p.2).2 hpgood.1
    have hjump := jumpTime_one_clockPath_eq hfin hj0 hp0 hpgood.2 hτ hp1
    rw [hYp, hjump, ← timeToENNReal_gt_coe_iff]
    have hcoe : timeToENNReal (((holdingSum α p.1 p.2 1).toNNReal : ℝ≥0) : WithTop ℝ≥0) =
        holdingSum α p.1 p.2 1 := by
      change (((holdingSum α p.1 p.2 1).toNNReal : ℝ≥0) : ℝ≥0∞) = _
      exact ENNReal.coe_toNNReal (by
        unfold holdingSum
        rw [Finset.sum_range_one, hp0]
        exact ENNReal.div_ne_top ENNReal.ofReal_ne_top hj0)
    rw [hcoe]
  have hmeas_Y : MeasurableSet {y : PureJumpPath S | (t : WithTop ℝ≥0) < jumpTime y.1 1} := by
    change MeasurableSet ((fun y : PureJumpPath S => jumpTime y.1 1) ⁻¹' Set.Ioi (t : WithTop ℝ≥0))
    exact measurable_jumpTime (S := S) 1 (measurableSet_Ioi (a := (t : WithTop ℝ≥0)))
  have hP_eq : P {p | (t : ℝ≥0∞) < holdingSum α p.1 p.2 1} =
      Q j {y : PureJumpPath S | (t : WithTop ℝ≥0) < jumpTime y.1 1} := by
    rw [hQeq, Measure.map_apply hYm hmeas_Y]
    refine measure_congr ?_
    filter_upwards [hY_event] with p hp
    exact propext hp
  have htail : Q j {y : PureJumpPath S | (t : WithTop ℝ≥0) < jumpTime y.1 1} =
      tailProb (Q j) t := rfl
  rw [hP_eq, htail, tailProb_eq_exp_of_isPureJumpFamily hQ j t]
  have hrate : (holdingRate (Q j)).toReal = rateOf (Q j) := by
    rw [holdingRate_eq_ofReal_rateOf hQ j hj]
    exact ENNReal.toReal_ofReal (rateOf_nonneg hQ j)
  rw [hrate]

open scoped Classical in
private noncomputable def preLaplace {S : Type*} [MeasurableSpace S] (α : Kernel S S)
    (lam : ℝ) (i j : S) (p : (ℕ → S) × (ℕ → ℝ)) : ℝ≥0∞ :=
  if i = j then
    ∫⁻ t : ℝ≥0, expNegTime lam t *
      ({p' : (ℕ → S) × (ℕ → ℝ) | (t : ℝ≥0∞) < holdingSum α p'.1 p'.2 1}.indicator
        (fun _ => (1 : ℝ≥0∞))) p ∂lebesgueNNReal
  else 0

private lemma measurable_toNNReal_real : Measurable Real.toNNReal := by
  change Measurable fun y : ℝ => (⟨max y 0, le_max_right y 0⟩ : ℝ≥0)
  exact (measurable_id.max measurable_const).subtype_mk

private lemma lintegral_shift_lebesgueNNReal {F : ℝ≥0 → ℝ≥0∞} (hF : Measurable F) (s : ℝ≥0) :
    ∫⁻ t : ℝ≥0, (if s ≤ t then F (t - s) else 0) ∂lebesgueNNReal
      = ∫⁻ u : ℝ≥0, F u ∂lebesgueNNReal := by
  classical
  let Fℝ : ℝ → ℝ≥0∞ := fun y => if 0 ≤ y then F y.toNNReal else 0
  have hFℝ : Measurable Fℝ := by
    refine Measurable.ite measurableSet_Ici ?_ measurable_const
    exact hF.comp measurable_toNNReal_real
  let Lℝ : ℝ → ℝ≥0∞ := (Set.Ici (s : ℝ)).indicator (fun y : ℝ => F (y - s).toNNReal)
  have hLℝ : Measurable Lℝ := by
    refine Measurable.indicator ?_ measurableSet_Ici
    exact hF.comp (measurable_toNNReal_real.comp (measurable_id.sub measurable_const))
  have hfun_eq : (fun t : ℝ≥0 => (if s ≤ t then F (t - s) else 0)) =
      fun t : ℝ≥0 => Lℝ (t : ℝ) := by
    funext t
    by_cases h : s ≤ t
    · have htr : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast h
      have hsub : ((t : ℝ) - s).toNNReal = t - s := by
        apply NNReal.coe_injective
        rw [Real.coe_toNNReal _ (sub_nonneg.2 htr), NNReal.coe_sub h]
      have hmem : (t : ℝ) ∈ Set.Ici (s : ℝ) := by simpa [Set.mem_Ici] using htr
      simp only [Lℝ, Set.indicator_of_mem hmem, h, ↓reduceIte]
      exact congrArg F hsub
    · have htr : ¬ (s : ℝ) ≤ (t : ℝ) := fun hh => h (by exact_mod_cast hh)
      have hmem : (t : ℝ) ∉ Set.Ici (s : ℝ) := by simpa [Set.mem_Ici] using htr
      simp only [Lℝ, Set.indicator_of_notMem hmem, h, ↓reduceIte]
  rw [hfun_eq, lintegral_lebesgueNNReal_eq (F := Lℝ) hLℝ]
  -- rewrite the integral over Ici 0 of Lℝ as integral over Ici s
  have hset : ∫⁻ y in Set.Ici (0 : ℝ), Lℝ y ∂volume =
      ∫⁻ y in Set.Ici (s : ℝ), F (y - s).toNNReal ∂volume := by
    rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun y => ?_
    by_cases h0 : y ∈ Set.Ici (0 : ℝ)
    · by_cases hs : y ∈ Set.Ici (s : ℝ) <;> simp [Lℝ, Set.indicator, h0, hs]
    · have hs : y ∉ Set.Ici (s : ℝ) := fun h => h0 (le_trans s.coe_nonneg h)
      simp [Lℝ, Set.indicator, h0, hs]
  rw [hset]
  -- translate on ℝ: y = z + s
  let G : ℝ → ℝ≥0∞ := (Set.Ici (s : ℝ)).indicator (fun y : ℝ => F (y - s).toNNReal)
  have hG_meas : Measurable G := hLℝ
  have htrans : ∫⁻ y in Set.Ici (s : ℝ), F (y - s).toNNReal ∂volume =
      ∫⁻ z : ℝ, Fℝ z ∂volume := by
    rw [← lintegral_indicator measurableSet_Ici]
    calc
      ∫⁻ y : ℝ, G y ∂volume = ∫⁻ z : ℝ, G (z + (s : ℝ)) ∂volume := by
        rw [MeasureTheory.lintegral_add_right_eq_self G (s : ℝ)]
      _ = ∫⁻ z : ℝ, Fℝ z ∂volume := by
        refine lintegral_congr fun z => ?_
        by_cases hz : (0 : ℝ) ≤ z
        · have hmem : z + (s : ℝ) ∈ Set.Ici (s : ℝ) := by simp [hz]
          have hsub : z + (s : ℝ) - s = z := by ring
          simp only [G, Set.indicator_of_mem hmem, Fℝ, hz, ↓reduceIte, hsub]
        · have hmem : z + (s : ℝ) ∉ Set.Ici (s : ℝ) := by
            simp only [Set.mem_Ici, not_le]; linarith
          simp only [G, Set.indicator_of_notMem hmem, Fℝ, hz, ↓reduceIte]
  rw [htrans]
  -- back to the measure on ℝ≥0
  have hcompl_zero : ∫⁻ z in Set.Iio (0 : ℝ), Fℝ z ∂volume = 0 := by
    rw [← lintegral_indicator measurableSet_Iio]
    have hzero : (Set.Iio (0 : ℝ)).indicator Fℝ = fun _ => 0 := by
      funext z
      by_cases hz : z < (0 : ℝ)
      · simp [Set.indicator, Fℝ, hz, not_le.mpr hz]
      · simp [Set.indicator, hz]
    rw [hzero]
    simp
  have hinv : ∫⁻ z : ℝ, Fℝ z ∂volume = ∫⁻ z in Set.Ici (0 : ℝ), Fℝ z ∂volume := by
    have h := lintegral_add_compl (μ := (volume : Measure ℝ)) (s := Set.Ici (0 : ℝ)) Fℝ measurableSet_Ici
    rw [show (Set.Ici (0 : ℝ))ᶜ = Set.Iio (0 : ℝ) by ext z; simp] at h
    rw [hcompl_zero, add_zero] at h
    exact h.symm
  have hback : ∫⁻ z : ℝ, Fℝ z ∂volume = ∫⁻ u : ℝ≥0, F u ∂lebesgueNNReal := by
    calc
      ∫⁻ z : ℝ, Fℝ z ∂volume = ∫⁻ z in Set.Ici (0 : ℝ), Fℝ z ∂volume := hinv
      _ = ∫⁻ u : ℝ≥0, Fℝ (u : ℝ) ∂lebesgueNNReal :=
            (lintegral_lebesgueNNReal_eq (F := Fℝ) hFℝ).symm
      _ = ∫⁻ u : ℝ≥0, F u ∂lebesgueNNReal := by
            refine lintegral_congr fun u => ?_
            simp [Fℝ]
  exact hback

private noncomputable def shiftPair {S : Type*} (n : ℕ) (p : (ℕ → S) × (ℕ → ℝ)) :
    (ℕ → S) × (ℕ → ℝ) :=
  (shiftPath n p.1, shiftResidual n 0 p.2)

private lemma measurable_shiftPair {S : Type*} [MeasurableSpace S] (n : ℕ) :
    Measurable (shiftPair (S := S) n) := by
  have hy : Measurable fun p : (ℕ → S) × (ℕ → ℝ) => shiftPath n p.1 :=
    (Measurable.of_eval fun k => measurable_pi_apply (k + n)).comp measurable_fst
  have hg : Measurable fun p : (ℕ → S) × (ℕ → ℝ) => shiftResidual n 0 p.2 :=
    ((measurable_shiftResidual n 0).comp measurable_snd)
  exact hy.prodMk hg

private lemma expNegTime_add (lam : ℝ) (s u : ℝ≥0) :
    expNegTime lam (s + u) = expNegTime lam s * expNegTime lam u := by
  dsimp [expNegTime]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [← Real.exp_add]
  congr 1
  ring

private lemma tsum_shift_eq_top {f : ℕ → ℝ≥0∞} (h : ∑' k, f k = ∞) (n : ℕ)
    (hsticky : ∀ k, f k = ∞ → ∀ j, f (k + j) = ∞) : ∑' k, f (n + k) = ∞ := by
  by_contra hne
  have hle : ∑' k, f k ≤ (∑ k ∈ Finset.range n, f k) + (∑' k, f (n + k)) := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun m => ?_
    by_cases hm : m ≤ n
    · have h1 : ∑ k ∈ Finset.range m, f k ≤ ∑ k ∈ Finset.range n, f k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (fun _ _ _ => zero_le)
      exact le_trans h1 le_self_add
    · have hm' : n ≤ m := le_of_not_ge hm
      obtain ⟨r, rfl⟩ : ∃ r, m = n + r := ⟨m - n, by omega⟩
      rw [Finset.sum_range_add]
      have h2 : ∑ k ∈ Finset.range r, f (n + k) ≤ ∑' k, f (n + k) :=
        ENNReal.sum_le_tsum (Finset.range r)
      exact add_le_add_right h2 _
  have hsum_fin : ∑ k ∈ Finset.range n, f k ≠ ∞ := by
    refine ENNReal.sum_ne_top.2 fun k hk => ?_
    by_contra hfk
    have hkn : k < n := Finset.mem_range.1 hk
    have hfn : f n = ∞ := by
      have := hsticky k hfk (n - k)
      rwa [Nat.add_sub_cancel' (le_of_lt hkn)] at this
    have htail : ∑' j, f (n + j) = ∞ := by
      refine top_unique ?_
      rw [ENNReal.tsum_eq_iSup_nat]
      have h1 : ∑ j ∈ Finset.range 1, f (n + j) = ∞ := by simpa using hfn
      rw [← h1]
      exact le_iSup (fun m => ∑ j ∈ Finset.range m, f (n + j)) 1
    exact hne htail
  have hfin_rhs : (∑ k ∈ Finset.range n, f k) + (∑' k, f (n + k)) ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨hsum_fin, hne⟩
  have htotal_fin : ∑' k, f k ≠ ∞ := ne_top_of_le_ne_top hfin_rhs hle
  exact htotal_fin h

private lemma clockGood_shiftPair {S : Type*} [MeasurableSpace S] {α : Kernel S S}
    {p : (ℕ → S) × (ℕ → ℝ)} (hp : p ∈ clockGood α)
    (habs : ∀ k, α (p.1 k) Set.univ = 0 → p.1 (k + 1) = p.1 k) (n : ℕ) :
    shiftPair n p ∈ clockGood α := by
  constructor
  · let f : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (p.2 k) / α (p.1 k) Set.univ
    have hsticky : ∀ k, f k = ∞ → ∀ j, f (k + j) = ∞ := by
      intro k hfk j
      have hk0 : α (p.1 k) Set.univ = 0 := by
        by_contra hne0
        exact (ENNReal.div_ne_top ENNReal.ofReal_ne_top hne0) hfk
      have hstay : ∀ m : ℕ, p.1 (k + m) = p.1 k := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            rw [show k + (m + 1) = (k + m) + 1 by omega,
              habs (k + m) (by rw [ih]; exact hk0), ih]
      have hden : α (p.1 (k + j)) Set.univ = 0 := by rw [hstay j]; exact hk0
      rw [show f (k + j) = ENNReal.ofReal (p.2 (k + j)) / α (p.1 (k + j)) Set.univ from rfl, hden]
      exact ENNReal.div_zero (ENNReal.ofReal_pos.2 (hp.2 (k + j))).ne'
    have hnew : ∑' k, ENNReal.ofReal ((shiftPair n p).2 k) /
        α ((shiftPair n p).1 k) Set.univ = ∞ := by
      have hshift : (fun k => ENNReal.ofReal ((shiftPair n p).2 k) /
          α ((shiftPair n p).1 k) Set.univ) = fun k => f (n + k) := by
        funext k
        by_cases hk : k = 0
        · subst hk; simp [f, shiftPair, shiftResidual_zero_congr, shiftPath]
        · simp [f, shiftPair, shiftResidual_zero_congr, shiftPath, Nat.add_comm, hk]
      rw [hshift]
      exact tsum_shift_eq_top hp.1 n hsticky
    exact hnew
  · intro k
    simp only [shiftPair, shiftResidual_zero_congr]
    by_cases hk : k = 0
    · subst hk; simpa using hp.2 n
    · simp [hk, hp.2 (n + k)]

end Kallenberg.Internal.JumpProcess

namespace Kallenberg.Internal.JumpProcess

private lemma measurable_clockPath_fixed {S : Type*} [MeasurableSpace S]
    [Countable S] [DiscreteMeasurableSpace S]
    {α : Kernel S S} {y : ℕ → S} {g : ℕ → ℝ}
    (hτ : Tendsto (holdingSum α y g) atTop (𝓝 ∞)) :
    Measurable fun t : ℝ≥0 => clockPath α y g t := by
  classical
  refine measurable_to_countable' fun j => ?_
  have hset : (fun t : ℝ≥0 => clockPath α y g t) ⁻¹' {j} =
      ⋃ k : ℕ, {t : ℝ≥0 | holdingSum α y g k ≤ (t : ℝ≥0∞) ∧
        (t : ℝ≥0∞) < holdingSum α y g (k + 1) ∧ y k = j} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    rw [clockPath_eq_iff_interval (α := α) (y := y) (g := g) (t := t) (j := j) hτ]
  rw [hset]
  refine MeasurableSet.iUnion fun k => ?_
  have ht : Measurable fun t : ℝ≥0 => (t : ℝ≥0∞) := ENNReal.continuous_coe.measurable
  have hmeas1 : MeasurableSet {t : ℝ≥0 | holdingSum α y g k ≤ (t : ℝ≥0∞)} :=
    measurableSet_le measurable_const ht
  have hmeas2 : MeasurableSet {t : ℝ≥0 | (t : ℝ≥0∞) < holdingSum α y g (k + 1)} :=
    measurableSet_lt ht measurable_const
  by_cases hyk : y k = j
  · have hset2 : {t : ℝ≥0 | holdingSum α y g k ≤ (t : ℝ≥0∞) ∧
        (t : ℝ≥0∞) < holdingSum α y g (k + 1) ∧ y k = j} =
        {t : ℝ≥0 | holdingSum α y g k ≤ (t : ℝ≥0∞)} ∩
          {t : ℝ≥0 | (t : ℝ≥0∞) < holdingSum α y g (k + 1)} := by
      ext t
      simp [hyk]
    rw [hset2]
    exact hmeas1.inter hmeas2
  · have hset2 : {t : ℝ≥0 | holdingSum α y g k ≤ (t : ℝ≥0∞) ∧
        (t : ℝ≥0∞) < holdingSum α y g (k + 1) ∧ y k = j} = ∅ := by
      ext t
      simp [hyk]
    rw [hset2]
    exact MeasurableSet.empty

set_option linter.style.haveILetI false in
private lemma occLaplace_decomp_of_good {S : Type*} [MeasurableSpace S]
    [Countable S] [DiscreteMeasurableSpace S]
    {α : Kernel S S} (hfin : α.IsPointwiseFinite) {i j : S}
    (hj0 : α j Set.univ ≠ 0) (lam : ℝ)
    {p : (ℕ → S) × (ℕ → ℝ)} (hp : p ∈ clockGood α)
    (habs : ∀ k, α (p.1 k) Set.univ = 0 → p.1 (k + 1) = p.1 k)
    (h0 : p.1 0 = i) (hy1 : i = j → p.1 1 ≠ j) :
    occLaplace α lam j p =
      preLaplace α lam i j p +
        (if hitTime j p.1 = ⊤ then 0 else
          expNegENN lam (holdingSum α p.1 p.2 (hitTime j p.1).toNat) *
            occLaplace α lam j (shiftPair (hitTime j p.1).toNat p)) := by
  classical
  let y : ℕ → S := p.1
  let g : ℕ → ℝ := p.2
  let x : ℝ≥0 → S := clockPath α y g
  have hτ : Tendsto (holdingSum α y g) atTop (𝓝 ∞) :=
    (tendsto_holdingSum_iff_tsum α y g).2 hp.1
  have hpos : ∀ k, 0 < g k := hp.2
  have h0y : y 0 = i := by simpa [y] using h0
  have hx_meas : Measurable x := measurable_clockPath_fixed hτ
  by_cases hN : hitTime j y = ⊤
  · have hfall : ∀ k, 1 ≤ k → y k ≠ j := hitTime_top_ne hN
    have heq_t : ∀ t : ℝ≥0, x t = j ↔ (i = j ∧ (t : ℝ≥0∞) < holdingSum α y g 1) := by
      intro t
      rw [clockPath_eq_iff_interval (α := α) (y := y) (g := g) (t := t) (j := j) hτ]
      constructor
      · rintro ⟨k, h1, h2, hk⟩
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · refine ⟨by rw [← h0y, hk], ?_⟩
          simpa [holdingSum] using h2
        · exact absurd hk (hfall k hkpos)
      · rintro ⟨hij, ht1⟩
        refine ⟨0, by simp [holdingSum], ht1, ?_⟩
        exact h0y.trans hij
    have hmain : occLaplace α lam j p = preLaplace α lam i j p := by
      unfold occLaplace preLaplace
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]
        refine lintegral_congr fun t => ?_
        by_cases hc : clockPath α p.1 p.2 t = j
        · have ht1 : (t : ℝ≥0∞) < holdingSum α p.1 p.2 1 := (heq_t t).1 (by simpa [x] using hc) |>.2
          simp [Set.indicator, hc, ht1]
        · have ht1 : ¬ (t : ℝ≥0∞) < holdingSum α p.1 p.2 1 :=
            fun h1 => hc (by simpa [x] using (heq_t t).2 ⟨hij, h1⟩)
          simp [Set.indicator, hc, ht1]
      · simp only [hij, ↓reduceIte]
        have hzero : ∀ t : ℝ≥0, expNegTime lam t *
            ({p' : (ℕ → S) × (ℕ → ℝ) | clockPath α p'.1 p'.2 t = j}.indicator
              (fun _ => (1 : ℝ≥0∞))) p = 0 := by
          intro t
          have hc : ¬ (clockPath α p.1 p.2 t = j) :=
            fun hc => hij ((heq_t t).1 (by simpa [x] using hc)).1
          simp [Set.indicator, hc]
        have hfun : (fun t : ℝ≥0 => expNegTime lam t *
            ({p' : (ℕ → S) × (ℕ → ℝ) | clockPath α p'.1 p'.2 t = j}.indicator
              (fun _ => (1 : ℝ≥0∞))) p) = fun _ => 0 := funext hzero
        rw [hfun]
        simp
    rw [hmain]
    have hNp : hitTime j p.1 = ⊤ := hN
    have hfuture0 : (if hitTime j p.1 = ⊤ then (0 : ℝ≥0∞) else
        expNegENN lam (holdingSum α p.1 p.2 (hitTime j p.1).toNat) *
          occLaplace α lam j (shiftPair (hitTime j p.1).toNat p)) = 0 := by
      simp only [hNp, ↓reduceIte]
    rw [hfuture0, add_zero]
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hN
    have hn' : hitTime j y = (n : ℕ∞) := hn.symm
    have hhit := (Kallenberg.Internal.Markov.hitTime_eq_coe_iff j y n).1 hn'
    have hn1 : 1 ≤ n := hhit.1
    have hyn : y n = j := hhit.2.1
    have hprev : ∀ k, 1 ≤ k → k < n → y k ≠ j := hhit.2.2
    have hne : holdingSum α y g n ≠ ∞ := holdingSum_ne_top_of_hitTime hj0 h0 habs hn'
    let s : ℝ≥0 := (holdingSum α y g n).toNNReal
    have hs_eq : (s : ℝ≥0∞) = holdingSum α y g n := ENNReal.coe_toNNReal hne
    have hcp_at := clockPath_at_hit (α := α) hfin (y := y) (g := g) (n := n) hpos hτ hne
    have hcp_s : x s = j := by
      rw [show x s = y n from hcp_at.1, hyn]
    have hτ_shift : Tendsto (holdingSum α (shiftPath n y) (shiftResidual n 0 g)) atTop (𝓝 ∞) :=
      (tendsto_holdingSum_iff_tsum α (shiftPath n y) (shiftResidual n 0 g)).2
        (clockGood_shiftPair hp habs n).1
    have hx'_meas : Measurable fun u : ℝ≥0 =>
        clockPath α (shiftPath n y) (shiftResidual n 0 g) u := measurable_clockPath_fixed hτ_shift
    let F : ℝ≥0 → ℝ≥0∞ := fun t => expNegTime lam t *
      ({p' : (ℕ → S) × (ℕ → ℝ) | clockPath α p'.1 p'.2 t = j}.indicator
        (fun _ => (1 : ℝ≥0∞))) p
    let F' : ℝ≥0 → ℝ≥0∞ := fun u => expNegTime lam u *
      ({u' : ℝ≥0 | clockPath α (shiftPair n p).1 (shiftPair n p).2 u' = j}.indicator
        (fun _ => (1 : ℝ≥0∞))) u
    have hF_meas : Measurable F := by
      refine (measurable_expNegTime lam).mul (measurable_const.indicator ?_)
      exact hx_meas (measurableSet_singleton j)
    have hF'_meas : Measurable F' := by
      refine (measurable_expNegTime lam).mul (measurable_const.indicator ?_)
      exact hx'_meas (measurableSet_singleton j)
    have hocc_p : occLaplace α lam j p = ∫⁻ t : ℝ≥0, F t ∂lebesgueNNReal := rfl
    have hocc_shift : occLaplace α lam j (shiftPair n p) = ∫⁻ u : ℝ≥0, F' u ∂lebesgueNNReal := by
      unfold occLaplace F'
      refine lintegral_congr fun u => ?_
      by_cases h : clockPath α (shiftPair n p).1 (shiftPair n p).2 u = j
      · simp [Set.indicator, h]
      · simp [Set.indicator, h]
    have hF_shift : ∀ u : ℝ≥0, F (s + u) = expNegTime lam s * F' u := by
      intro u
      have hxeq : x (s + u) =
          clockPath α (shiftPair n p).1 (shiftPair n p).2 u := by
        simpa [x, y, g, shiftPair] using hcp_at.2 u
      have hxeq' : clockPath α p.1 p.2 (s + u) =
          clockPath α (shiftPair n p).1 (shiftPair n p).2 u := by
        simpa [x, y, g] using hxeq
      by_cases h : clockPath α (shiftPair n p).1 (shiftPair n p).2 u = j
      · have hx' : clockPath α p.1 p.2 (s + u) = j := by rw [hxeq']; exact h
        simp [F, F', Set.indicator, hx', h, expNegTime_add]
      · have hx' : ¬ clockPath α p.1 p.2 (s + u) = j := by rw [hxeq']; exact h
        simp [F, F', Set.indicator, hx', h]
    have hsplit := lintegral_add_compl (μ := lebesgueNNReal) (s := Set.Ici s) F measurableSet_Ici
    rw [show (Set.Ici s)ᶜ = Set.Iio s by ext t; simp] at hsplit
    have hsplit' : ∫⁻ t : ℝ≥0, F t ∂lebesgueNNReal =
        (∫⁻ t in Set.Iio s, F t ∂lebesgueNNReal) + (∫⁻ t in Set.Ici s, F t ∂lebesgueNNReal) := by
      rw [← hsplit, add_comm]
    have hpre_part : (∫⁻ t in Set.Iio s, F t ∂lebesgueNNReal) = preLaplace α lam i j p := by
      by_cases hij : i = j
      · let G : ℝ≥0 → ℝ≥0∞ := fun t => expNegTime lam t *
          ({t' : ℝ≥0 | (t' : ℝ≥0∞) < holdingSum α p.1 p.2 1}.indicator
            (fun _ => (1 : ℝ≥0∞))) t
        have h1ltn : 1 < n := by
          rcases lt_or_eq_of_le hn1 with hlt | heq
          · exact hlt
          · exfalso
            have : y 1 = j := by simpa [heq] using hyn
            exact hy1 hij this
        have hlt_sum : holdingSum α y g 1 < holdingSum α y g n :=
          holdingSum_lt_of_lt hfin hpos h1ltn hne
        have hG_zero_out : ∀ t ∉ Set.Iio s, G t = 0 := by
          intro t ht
          have hts : s ≤ t := le_of_not_gt ht
          have hts' : holdingSum α y g n ≤ (t : ℝ≥0∞) := by
            rw [← hs_eq]; exact_mod_cast hts
          have ht1 : ¬ (t : ℝ≥0∞) < holdingSum α p.1 p.2 1 := by
            exact not_lt_of_ge (le_trans (le_of_lt hlt_sum) hts')
          simp [G, Set.indicator, ht1]
        have hFG : (∫⁻ t in Set.Iio s, F t ∂lebesgueNNReal) =
            ∫⁻ t in Set.Iio s, G t ∂lebesgueNNReal := by
          refine setLIntegral_congr_fun measurableSet_Iio fun t ht => ?_
          have htlt : t < s := ht
          have ht_lt_n : (t : ℝ≥0∞) < holdingSum α y g n := by
            rw [← hs_eq]; exact_mod_cast htlt
          have hiff : x t = j ↔ (t : ℝ≥0∞) < holdingSum α y g 1 := by
            rw [clockPath_eq_iff_interval (α := α) (y := y) (g := g) (t := t) (j := j) hτ]
            constructor
            · rintro ⟨k, h1, h2, hk⟩
              have hklt : k < n := by
                by_contra hkn
                have hnk : n ≤ k := le_of_not_gt hkn
                have hmono := holdingSum_mono_synth α y g hnk
                exact (not_lt_of_ge (le_trans hmono h1)) ht_lt_n
              rcases Nat.eq_zero_or_pos k with rfl | hkpos
              · simpa using h2
              · exact absurd hk (hprev k hkpos hklt)
            · intro ht1
              refine ⟨0, by simp [holdingSum], ht1, ?_⟩
              exact h0y.trans hij
          by_cases hc : clockPath α p.1 p.2 t = j
          · have ht1 : (t : ℝ≥0∞) < holdingSum α p.1 p.2 1 :=
              hiff.1 (by simpa [x] using hc)
            simp [F, G, Set.indicator, hc, ht1]
          · have ht1 : ¬ (t : ℝ≥0∞) < holdingSum α p.1 p.2 1 :=
              fun h1 => hc (by simpa [x] using hiff.2 h1)
            simp [F, G, Set.indicator, hc, ht1]
        have hG_all : (∫⁻ t in Set.Iio s, G t ∂lebesgueNNReal) =
            ∫⁻ t : ℝ≥0, G t ∂lebesgueNNReal := by
          rw [← lintegral_indicator measurableSet_Iio]
          refine lintegral_congr fun t => ?_
          by_cases ht : t ∈ Set.Iio s
          · simp [Set.indicator, ht]
          · simp [Set.indicator, ht, hG_zero_out t ht]
        have hpre_eq : preLaplace α lam i j p = ∫⁻ t : ℝ≥0, G t ∂lebesgueNNReal := by
          simp only [preLaplace, hij, ↓reduceIte]
          refine lintegral_congr fun t => ?_
          by_cases ht : (t : ℝ≥0∞) < holdingSum α p.1 p.2 1
          · simp [G, Set.indicator, ht]
          · simp [G, Set.indicator, ht]
        calc
          ∫⁻ t in Set.Iio s, F t ∂lebesgueNNReal = ∫⁻ t in Set.Iio s, G t ∂lebesgueNNReal := hFG
          _ = ∫⁻ t : ℝ≥0, G t ∂lebesgueNNReal := hG_all
          _ = preLaplace α lam i j p := hpre_eq.symm
      · have hpre0 : preLaplace α lam i j p = 0 := by
          unfold preLaplace
          simp [hij]
        rw [hpre0]
        have hF_zero : ∫⁻ t in Set.Iio s, F t ∂lebesgueNNReal =
            ∫⁻ t in Set.Iio s, (0 : ℝ≥0∞) ∂lebesgueNNReal := by
          refine setLIntegral_congr_fun measurableSet_Iio fun t ht => ?_
          have htlt : t < s := ht
          have ht_lt_n : (t : ℝ≥0∞) < holdingSum α y g n := by
            rw [← hs_eq]; exact_mod_cast htlt
          have hc : clockPath α p.1 p.2 t ≠ j := by
            intro hcj
            obtain ⟨k, h1, h2, hk⟩ :=
              (clockPath_eq_iff_interval (α := α) (y := y) (g := g) (t := t) (j := j) hτ).1
                (by simpa [x] using hcj)
            have hklt : k < n := by
              by_contra hkn
              have hnk : n ≤ k := le_of_not_gt hkn
              have hmono := holdingSum_mono_synth α y g hnk
              exact (not_lt_of_ge (le_trans hmono h1)) ht_lt_n
            rcases Nat.eq_zero_or_pos k with rfl | hkpos
            · exact hij (h0y.symm.trans hk)
            · exact hprev k hkpos hklt hk
          simp [F, Set.indicator, hc]
        rw [hF_zero]
        simp
    have hci_eq : (∫⁻ t in Set.Ici s, F t ∂lebesgueNNReal) = expNegTime lam s * ∫⁻ u : ℝ≥0, F' u ∂lebesgueNNReal := by
      have hbridge : (∫⁻ t in Set.Ici s, F t ∂lebesgueNNReal) =
          ∫⁻ t : ℝ≥0, (if s ≤ t then expNegTime lam s * F' (t - s) else 0) ∂lebesgueNNReal := by
        rw [← lintegral_indicator measurableSet_Ici]
        refine lintegral_congr fun t => ?_
        by_cases ht : s ≤ t
        · have hmem : t ∈ Set.Ici s := ht
          have hadd : s + (t - s) = t := add_tsub_cancel_of_le ht
          rw [Set.indicator_of_mem hmem]
          have hFt : F t = F (s + (t - s)) := by rw [hadd]
          rw [hFt, hF_shift (t - s)]
          simp only [ht, ↓reduceIte]
        · have hmem : t ∉ Set.Ici s := ht
          simp only [Set.indicator_of_notMem hmem, ht, ↓reduceIte]
      rw [hbridge]
      have hmeas_if : Measurable fun t : ℝ≥0 => (if s ≤ t then F' (t - s) else 0) := by
        refine Measurable.ite (measurableSet_le measurable_const measurable_id) ?_ measurable_const
        exact hF'_meas.comp (measurable_id.sub measurable_const)
      have hprod : (fun t : ℝ≥0 => (if s ≤ t then expNegTime lam s * F' (t - s) else 0)) =
          fun t => expNegTime lam s * (if s ≤ t then F' (t - s) else 0) := by
        funext t
        by_cases ht : s ≤ t <;> simp [ht]
      rw [hprod, lintegral_const_mul _ hmeas_if, lintegral_shift_lebesgueNNReal hF'_meas s]
    have hexp_eq : expNegTime lam s = expNegENN lam (holdingSum α y g n) := by
      rw [← expNegENN_coe lam s, hs_eq]
    have hmain : occLaplace α lam j p =
        preLaplace α lam i j p +
          (if hitTime j p.1 = ⊤ then 0 else
            expNegENN lam (holdingSum α p.1 p.2 (hitTime j p.1).toNat) *
              occLaplace α lam j (shiftPair (hitTime j p.1).toNat p)) := by
      have hn_p : hitTime j p.1 = (n : ℕ∞) := hn'
      have hne_top : hitTime j p.1 ≠ ⊤ := by rw [hn_p]; exact ENat.natCast_ne_top n
      have htoNat : (hitTime j p.1).toNat = n := by rw [hn_p]; rfl
      rw [hocc_p, hsplit', hpre_part, hci_eq, hexp_eq, ← hocc_shift]
      rw [show (if hitTime j p.1 = ⊤ then (0 : ℝ≥0∞) else
          expNegENN lam (holdingSum α p.1 p.2 (hitTime j p.1).toNat) *
            occLaplace α lam j (shiftPair (hitTime j p.1).toNat p)) =
          expNegENN lam (holdingSum α p.1 p.2 n) *
            occLaplace α lam j (shiftPair n p) from by
        simp only [hne_top, ↓reduceIte, htoNat]]
    exact hmain

end Kallenberg.Internal.JumpProcess

namespace Kallenberg.Internal.JumpProcess

set_option linter.style.haveILetI false in
private lemma measurable_preLaplace {S : Type*} [MeasurableSpace S] (α : Kernel S S)
    (lam : ℝ) (i j : S) : Measurable (preLaplace α lam i j) := by
  classical
  by_cases hij : i = j
  · haveI : SigmaFinite lebesgueNNReal := sigmaFinite_lebesgueNNReal
    have hjoint : Measurable (Function.uncurry fun p : (ℕ → S) × (ℕ → ℝ) =>
        fun t : ℝ≥0 => expNegTime lam t *
          ({p' : (ℕ → S) × (ℕ → ℝ) | (t : ℝ≥0∞) < holdingSum α p'.1 p'.2 1}.indicator
            (fun _ => (1 : ℝ≥0∞))) p) := by
      have hexp : Measurable fun q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 => expNegTime lam q.2 :=
        (measurable_expNegTime lam).comp measurable_snd
      have ht_meas : Measurable fun q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 => (q.2 : ℝ≥0∞) :=
        ENNReal.continuous_coe.measurable.comp measurable_snd
      have hH : Measurable fun q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 =>
          holdingSum α q.1.1 q.1.2 1 :=
        (measurable_holdingSum_synth α 1).comp measurable_fst
      have hset : MeasurableSet {q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 |
          (q.2 : ℝ≥0∞) < holdingSum α q.1.1 q.1.2 1} :=
        measurableSet_lt ht_meas hH
      have hind : Measurable fun q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 =>
          ({q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 |
            (q.2 : ℝ≥0∞) < holdingSum α q.1.1 q.1.2 1}.indicator
            (fun _ => (1 : ℝ≥0∞))) q :=
        measurable_const.indicator hset
      have hfun : (Function.uncurry fun p : (ℕ → S) × (ℕ → ℝ) =>
          fun t : ℝ≥0 => expNegTime lam t *
            ({p' : (ℕ → S) × (ℕ → ℝ) | (t : ℝ≥0∞) < holdingSum α p'.1 p'.2 1}.indicator
              (fun _ => (1 : ℝ≥0∞))) p) =
          fun q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 => expNegTime lam q.2 *
            ({q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 |
              (q.2 : ℝ≥0∞) < holdingSum α q.1.1 q.1.2 1}.indicator
              (fun _ => (1 : ℝ≥0∞))) q := by
        funext q; rfl
      rw [hfun]
      exact hexp.mul hind
    have hmeas := hjoint.lintegral_prod_right (ν := lebesgueNNReal)
    have hpre : preLaplace α lam i j =
        fun p : (ℕ → S) × (ℕ → ℝ) => ∫⁻ t : ℝ≥0, expNegTime lam t *
          ({p' : (ℕ → S) × (ℕ → ℝ) | (t : ℝ≥0∞) < holdingSum α p'.1 p'.2 1}.indicator
            (fun _ => (1 : ℝ≥0∞))) p ∂lebesgueNNReal := by
      funext p
      simp only [preLaplace, hij, ↓reduceIte]
    rw [hpre]
    simpa using hmeas
  · have h0 : preLaplace α lam i j = fun _ => 0 := by
      funext p
      simp [preLaplace, hij]
    rw [h0]
    exact measurable_const

private lemma lintegral_expNeg_mul_lebesgueNNReal (a : ℝ) (ha : 0 < a) :
    ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-a * (t : ℝ))) ∂lebesgueNNReal
      = ENNReal.ofReal a⁻¹ := by
  have hmeas : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (-a * y)) :=
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id))).ennreal_ofReal
  rw [lintegral_lebesgueNNReal_eq hmeas]
  have hae : (Set.Ici (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.Ioi 0 := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · have hsub : Set.Ici (0 : ℝ) \ Set.Ioi 0 ⊆ {(0 : ℝ)} := by
        intro y hy
        rw [Set.mem_sdiff, Set.mem_Ici, Set.mem_Ioi] at hy
        exact Set.mem_singleton_iff.2 (le_antisymm (le_of_not_gt hy.2) hy.1)
      exact measure_mono_null hsub (by simp)
    · have hempty : Set.Ioi (0 : ℝ) \ Set.Ici 0 = ∅ := by
        ext y; simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ici, Set.mem_empty_iff_false, iff_false]
        exact fun h => h.2 (le_of_lt h.1)
      rw [hempty, measure_empty]
  rw [Measure.restrict_congr_set hae]
  have hint : IntegrableOn (fun y : ℝ => Real.exp (-a * y)) (Set.Ioi 0) := by
    simpa [mul_comm] using exp_neg_integrableOn_Ioi (a := 0) ha
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun y => (Real.exp_pos _).le)]
  congr 1
  have h := integral_exp_mul_Ioi (a := -a) (by linarith) 0
  rw [h]
  simp

set_option linter.style.haveILetI false in
private lemma lintegral_preLaplace_eq {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [MeasurableSingletonClass S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}
    (hQ : IsPureJumpFamily μ Q) (hα : HasRateKernel μ α) {j : S}
    (hj : ¬ IsAbsorbing (Q j) j) (lam : ℝ) (hlam : 0 < lam) :
    ∫⁻ p, preLaplace α lam j j p ∂chainClockLaw α (Measure.dirac j)
      = ENNReal.ofReal (1 / ((holdingRate (Q j)).toReal + lam)) := by
  classical
  haveI : SigmaFinite lebesgueNNReal := sigmaFinite_lebesgueNNReal
  haveI : IsProbabilityMeasure (chainClockLaw α (Measure.dirac j)) := by
    unfold chainClockLaw
    infer_instance
  let P : Measure ((ℕ → S) × (ℕ → ℝ)) := chainClockLaw α (Measure.dirac j)
  have hhc := hasLaw_jumpTime_one hQ hj
  have hcpos : 0 < (holdingRate (Q j)).toReal :=
    ENNReal.toReal_pos hhc.1.ne' hhc.2.1.ne
  -- joint measurability of the integrand
  have hjoint : Measurable (Function.uncurry fun p : (ℕ → S) × (ℕ → ℝ) =>
      fun t : ℝ≥0 => expNegTime lam t *
        ({p' : (ℕ → S) × (ℕ → ℝ) | (t : ℝ≥0∞) < holdingSum α p'.1 p'.2 1}.indicator
          (fun _ => (1 : ℝ≥0∞))) p) := by
    have hexp : Measurable fun q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 => expNegTime lam q.2 :=
      (measurable_expNegTime lam).comp measurable_snd
    have ht_meas : Measurable fun q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 => (q.2 : ℝ≥0∞) :=
      ENNReal.continuous_coe.measurable.comp measurable_snd
    have hH : Measurable fun q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 =>
        holdingSum α q.1.1 q.1.2 1 :=
      (measurable_holdingSum_synth α 1).comp measurable_fst
    have hset : MeasurableSet {q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 |
        (q.2 : ℝ≥0∞) < holdingSum α q.1.1 q.1.2 1} :=
      measurableSet_lt ht_meas hH
    have hind : Measurable fun q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 =>
        ({q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 |
          (q.2 : ℝ≥0∞) < holdingSum α q.1.1 q.1.2 1}.indicator
          (fun _ => (1 : ℝ≥0∞))) q :=
      measurable_const.indicator hset
    have hfun : (Function.uncurry fun p : (ℕ → S) × (ℕ → ℝ) =>
        fun t : ℝ≥0 => expNegTime lam t *
          ({p' : (ℕ → S) × (ℕ → ℝ) | (t : ℝ≥0∞) < holdingSum α p'.1 p'.2 1}.indicator
            (fun _ => (1 : ℝ≥0∞))) p) =
        fun q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 => expNegTime lam q.2 *
          ({q : ((ℕ → S) × (ℕ → ℝ)) × ℝ≥0 |
            (q.2 : ℝ≥0∞) < holdingSum α q.1.1 q.1.2 1}.indicator
            (fun _ => (1 : ℝ≥0∞))) q := by
      funext q; rfl
    rw [hfun]
    exact hexp.mul hind
  have hswap := lintegral_lintegral_swap (μ := P) (ν := lebesgueNNReal) hjoint.aemeasurable
  have hpre : ∫⁻ p, preLaplace α lam j j p ∂P =
      ∫⁻ p, ∫⁻ t : ℝ≥0, expNegTime lam t *
        ({p' : (ℕ → S) × (ℕ → ℝ) | (t : ℝ≥0∞) < holdingSum α p'.1 p'.2 1}.indicator
          (fun _ => (1 : ℝ≥0∞))) p ∂lebesgueNNReal ∂P := by
    simp [preLaplace]
  rw [hpre, hswap]
  have hinner : ∀ t : ℝ≥0, ∫⁻ p, expNegTime lam t *
        ({p' : (ℕ → S) × (ℕ → ℝ) | (t : ℝ≥0∞) < holdingSum α p'.1 p'.2 1}.indicator
          (fun _ => (1 : ℝ≥0∞))) p ∂P =
      expNegTime lam t * ENNReal.ofReal (Real.exp (-((holdingRate (Q j)).toReal) * (t : ℝ))) := by
    intro t
    have hmeas : MeasurableSet {p : (ℕ → S) × (ℕ → ℝ) |
        (t : ℝ≥0∞) < holdingSum α p.1 p.2 1} :=
      measurableSet_lt measurable_const (measurable_holdingSum_synth α 1)
    rw [lintegral_const_mul _ (measurable_const.indicator hmeas)]
    rw [lintegral_indicator_const hmeas (1 : ℝ≥0∞)]
    simp only [one_mul]
    congr 1
    exact measure_holdingSum_one_gt hQ hα hj t
  simp_rw [hinner]
  have hprod : ∀ t : ℝ≥0, expNegTime lam t *
        ENNReal.ofReal (Real.exp (-((holdingRate (Q j)).toReal) * (t : ℝ))) =
      ENNReal.ofReal (Real.exp (-(lam + (holdingRate (Q j)).toReal) * (t : ℝ))) := by
    intro t
    dsimp [expNegTime]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hprod]
  rw [lintegral_expNeg_mul_lebesgueNNReal (lam + (holdingRate (Q j)).toReal) (by linarith)]
  congr 1
  ring

/-! ### Restarting the clock chain at a fixed index -/

private lemma chainClockLaw_dirac_eq_prod {S : Type*} [MeasurableSpace S]
    (α : Kernel S S) (x : S) :
    chainClockLaw α (Measure.dirac x) = (α.jumpKernel.pathKernel x).prod clockExpLaw := by
  rw [chainClockLaw, Measure.dirac_bind (Kernel.measurable _)]
  rfl

private lemma shiftResidual_zero_eq_toSeq (n : ℕ) (g : ℕ → ℝ) :
    shiftResidual n 0 g = toSeq (g n, tailG n g) := by
  funext k
  by_cases hk : k = 0
  · subst hk; simp [shiftResidual, toSeq]
  · simp only [shiftResidual, toSeq, hk, ↓reduceIte, tailG]
    congr 1
    omega

set_option linter.style.haveILetI false in
private lemma lintegral_prefix_mul_shiftPair {S : Type*} [MeasurableSpace S]
    {α : Kernel S S} {ν : Measure S} [IsProbabilityMeasure ν]
    (n : ℕ) {j : S}
    {G' : Past S n → ℝ≥0∞} (hG' : Measurable G')
    (hGzero : ∀ pre : Past S n, lastY n pre.1 ≠ j → G' pre = 0)
    {F : (ℕ → S) × (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, G' (pastOf n p) * F (shiftPair n p) ∂(chainClockLaw α ν)
      = (∫⁻ p, G' (pastOf n p) ∂(chainClockLaw α ν)) *
          ∫⁻ z, F z ∂(chainClockLaw α (Measure.dirac j)) := by
  let Ppath : Measure (ℕ → S) := ν.bind α.jumpKernel.pathKernel
  let P : Measure ((ℕ → S) × (ℕ → ℝ)) := Ppath.prod clockExpLaw
  have hP : chainClockLaw α ν = P := rfl
  let Φ3 : (ℕ → S) × (ℕ → ℝ) → Past S n × ((ℕ → S) × (ℝ × (ℕ → ℝ))) :=
    fun p ↦ (pastOf n p, (shiftPath n p.1, (p.2 n, tailG n p.2)))
  let HΘ : Past S n × ((ℕ → S) × (ℝ × (ℕ → ℝ))) → ℝ≥0∞ :=
    fun q ↦ G' q.1 * F (q.2.1, toSeq q.2.2)
  have hΦ3 : Measurable Φ3 := by
    refine (measurable_pastOf n).prodMk ?_
    have hy : Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦ shiftPath n p.1 :=
      (Measurable.of_eval fun k ↦ measurable_pi_apply (k + n)).comp measurable_fst
    have hcur : Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦ p.2 n :=
      (measurable_pi_apply n).comp measurable_snd
    have htail : Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦ tailG n p.2 :=
      (measurable_tailG n).comp measurable_snd
    exact hy.prodMk (hcur.prodMk htail)
  have hT_meas : Measurable (Prod.map (id : (ℕ → S) → ℕ → S) toSeq) :=
    measurable_id.prodMap measurable_toSeq
  have hHΘ : Measurable HΘ := by
    exact (hG'.comp measurable_fst).mul (hF.comp (hT_meas.comp measurable_snd))
  have hfun : (fun p : (ℕ → S) × (ℕ → ℝ) ↦ G' (pastOf n p) * F (shiftPair n p)) =
      fun p => HΘ (Φ3 p) := by
    funext p
    simp only [HΘ, Φ3, shiftPair, shiftResidual_zero_eq_toSeq]
  have hmap3 : P.map Φ3 = (P.map (pastOf n)) ⊗ₘ future3Kernel α.jumpKernel n := by
    simpa [P, Ppath, Φ3] using (map_future3 (κ := α.jumpKernel) (ν := ν) n)
  have hq_meas : Measurable fun q : (ℕ → S) × (ℝ × (ℕ → ℝ)) ↦ F (q.1, toSeq q.2) :=
    hF.comp hT_meas
  have hinner : ∀ pre : Past S n,
      (∫⁻ q : (ℕ → S) × (ℝ × (ℕ → ℝ)),
          G' pre * F (q.1, toSeq q.2) ∂(future3Kernel α.jumpKernel n pre))
        = G' pre * ∫⁻ z, F z ∂(chainClockLaw α (Measure.dirac j)) := by
    intro pre
    rw [future3Kernel_apply, lintegral_const_mul _ hq_meas]
    by_cases hlj : lastY n pre.1 = j
    · congr 1
      have hmapT : (((tailPreKernel α.jumpKernel n pre.1).prod
          ((expMeasure (1 : ℝ)).prod clockExpLaw)).map
            (Prod.map (id : (ℕ → S) → ℕ → S) toSeq))
          = (tailPreKernel α.jumpKernel n pre.1).prod clockExpLaw := by
        rw [← Measure.map_prod_map _ _ measurable_id measurable_toSeq, Measure.map_id,
          map_toSeq_expLaw]
      calc
        ∫⁻ q : (ℕ → S) × (ℝ × (ℕ → ℝ)), F (q.1, toSeq q.2)
            ∂((tailPreKernel α.jumpKernel n pre.1).prod
              ((expMeasure (1 : ℝ)).prod clockExpLaw))
            = ∫⁻ z : (ℕ → S) × (ℕ → ℝ), F z
                ∂(((tailPreKernel α.jumpKernel n pre.1).prod
                  ((expMeasure (1 : ℝ)).prod clockExpLaw)).map
                    (Prod.map (id : (ℕ → S) → ℕ → S) toSeq)) := by
                exact (lintegral_map (μ := (tailPreKernel α.jumpKernel n pre.1).prod
                  ((expMeasure (1 : ℝ)).prod clockExpLaw)) hF hT_meas).symm
        _ = ∫⁻ z : (ℕ → S) × (ℕ → ℝ), F z
              ∂((tailPreKernel α.jumpKernel n pre.1).prod clockExpLaw) := by rw [hmapT]
        _ = ∫⁻ z : (ℕ → S) × (ℕ → ℝ), F z
              ∂(chainClockLaw α (Measure.dirac j)) := by
                rw [tailPreKernel_apply, hlj, chainClockLaw_dirac_eq_prod]
    · rw [hGzero pre hlj, zero_mul, zero_mul]
  rw [hP]
  rw [hfun, ← lintegral_map hHΘ hΦ3, hmap3, MeasureTheory.Measure.lintegral_compProd hHΘ]
  have hstep : ∀ pre : Past S n,
      (∫⁻ q : (ℕ → S) × (ℝ × (ℕ → ℝ)),
          HΘ (pre, q) ∂(future3Kernel α.jumpKernel n pre))
        = G' pre * ∫⁻ z, F z ∂(chainClockLaw α (Measure.dirac j)) := by
    intro pre
    exact hinner pre
  simp_rw [hstep]
  rw [lintegral_mul_const _ hG', lintegral_map hG' (measurable_pastOf n)]

/-! ### The hitting time read on a finite prefix -/

/-- The condition that the discrete hitting time of `j` equals `n`, read on the prefix up to `n`. -/
private def PastHitTimeEq {S : Type*} [MeasurableSpace S] (j : S) (n : ℕ)
    (pre : Past S n) : Prop :=
  1 ≤ n ∧ lastY n pre.1 = j ∧
    ∀ k : Fin n, 1 ≤ k.1 →
      pre.1 ⟨k.1, Set.mem_Iic.2 (Nat.le_of_lt k.2)⟩ ≠ j

private lemma pastHitTimeEq_pastOf {S : Type*} [MeasurableSpace S] {j : S} (n : ℕ)
    (p : (ℕ → S) × (ℕ → ℝ)) :
    PastHitTimeEq j n (pastOf n p) ↔ hitTime j p.1 = (n : ℕ∞) := by
  rw [Kallenberg.Internal.Markov.hitTime_eq_coe_iff]
  constructor
  · rintro ⟨hn, hlast, hprev⟩
    refine ⟨hn, ?_, ?_⟩
    · simpa [pastOf, lastY, Preorder.restrictLe] using hlast
    · intro k hk1 hkn
      exact hprev ⟨k, hkn⟩ hk1
  · rintro ⟨hn, hnj, hprev⟩
    refine ⟨hn, ?_, ?_⟩
    · simpa [pastOf, lastY, Preorder.restrictLe] using hnj
    · intro k hk1
      exact fun h => hprev k.1 hk1 k.2 (by simpa [pastOf, Preorder.restrictLe] using h)

private lemma measurableSet_pastHitTimeEq {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {j : S} (n : ℕ) :
    MeasurableSet {pre : Past S n | PastHitTimeEq j n pre} := by
  by_cases hn : 1 ≤ n
  · have hlast : MeasurableSet {pre : Past S n | lastY n pre.1 = j} :=
      ((measurable_lastY n).comp measurable_fst) (measurableSet_singleton j)
    have hprev : ∀ k : Fin n, MeasurableSet
        {pre : Past S n | 1 ≤ k.1 →
          pre.1 ⟨k.1, Set.mem_Iic.2 (Nat.le_of_lt k.2)⟩ ≠ j} := by
      intro k
      by_cases hk1 : 1 ≤ k.1
      · have hne : MeasurableSet {pre : Past S n |
            pre.1 ⟨k.1, Set.mem_Iic.2 (Nat.le_of_lt k.2)⟩ ≠ j} := by
          have hpre : Measurable fun pre : Past S n =>
              pre.1 ⟨k.1, Set.mem_Iic.2 (Nat.le_of_lt k.2)⟩ :=
            (measurable_pi_apply _).comp measurable_fst
          rw [show {pre : Past S n | pre.1 ⟨k.1, Set.mem_Iic.2 (Nat.le_of_lt k.2)⟩ ≠ j} =
              (fun pre : Past S n => pre.1 ⟨k.1, Set.mem_Iic.2 (Nat.le_of_lt k.2)⟩) ⁻¹'
                ({j}ᶜ) by ext pre; simp]
          exact (measurableSet_singleton j).compl.preimage hpre
        simpa [hk1] using hne
      · simp [hk1]
    have hset : {pre : Past S n | PastHitTimeEq j n pre} =
        {pre | lastY n pre.1 = j} ∩
          ⋂ k : Fin n, {pre | 1 ≤ k.1 →
            pre.1 ⟨k.1, Set.mem_Iic.2 (Nat.le_of_lt k.2)⟩ ≠ j} := by
      ext pre
      simp [PastHitTimeEq, hn]
    rw [hset]
    exact hlast.inter (MeasurableSet.iInter hprev)
  · have hset : {pre : Past S n | PastHitTimeEq j n pre} = ∅ := by
      ext pre
      simp [PastHitTimeEq, hn]
    rw [hset]
    exact MeasurableSet.empty

open scoped Classical in
/-- The weight `e^{-λ T_n}` on the event `{N = n}`, as a function of the prefix up to `n`. -/
private noncomputable def pastHitWeight {S : Type*} [MeasurableSpace S]
    (α : Kernel S S) (j : S) (lam : ℝ) (n : ℕ) (pre : Past S n) : ℝ≥0∞ :=
  if PastHitTimeEq j n pre then expNegENN lam (pastHoldingSum α n pre) else 0

open scoped Classical in
/-- The weight `e^{-λ T_n}` on the event `{N = n}`, as a function of the full discrete chain. -/
private noncomputable def hitWeight {S : Type*} [MeasurableSpace S]
    (α : Kernel S S) (j : S) (lam : ℝ) (n : ℕ)
    (p : (ℕ → S) × (ℕ → ℝ)) : ℝ≥0∞ :=
  if hitTime j p.1 = (n : ℕ∞) then expNegENN lam (holdingSum α p.1 p.2 n) else 0

private lemma measurable_pastHitWeight {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {α : Kernel S S} {j : S} (lam : ℝ) (n : ℕ) :
    Measurable (pastHitWeight α j lam n) := by
  classical
  unfold pastHitWeight
  have hset := measurableSet_pastHitTimeEq (j := j) n
  have hmeas : Measurable fun pre : Past S n => expNegENN lam (pastHoldingSum α n pre) :=
    (measurable_expNegENN lam).comp (measurable_pastHoldingSum α n)
  exact Measurable.ite hset hmeas measurable_const

private lemma measurableSet_hitTime_eq_coe {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {j : S} (n : ℕ) :
    MeasurableSet {y : ℕ → S | hitTime j y = (n : ℕ∞)} := by
  by_cases hn : 1 ≤ n
  · have hset : {y : ℕ → S | hitTime j y = (n : ℕ∞)} =
        {y | y n = j} ∩ ⋂ k : Fin n, {y | 1 ≤ k.1 → y k ≠ j} := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      rw [Kallenberg.Internal.Markov.hitTime_eq_coe_iff]
      constructor
      · rintro ⟨-, hyn, hprev⟩
        exact ⟨hyn, fun k hk1 => hprev k.1 hk1 k.2⟩
      · rintro ⟨hyn, hprev⟩
        exact ⟨hn, hyn, fun k hk1 hkn => hprev ⟨k, hkn⟩ hk1⟩
    rw [hset]
    refine ((measurable_pi_apply (X := fun _ : ℕ => S) n) (measurableSet_singleton j)).inter
      (MeasurableSet.iInter fun k => ?_)
    by_cases hk1 : 1 ≤ k.1
    · have hne : MeasurableSet {y : ℕ → S | y k.1 ≠ j} := by
        rw [show {y : ℕ → S | y k.1 ≠ j} =
            (fun y : ℕ → S => y k.1) ⁻¹' ({j}ᶜ) by ext y; simp]
        exact (measurableSet_singleton j).compl.preimage (measurable_pi_apply k.1)
      simpa [hk1] using hne
    · simp [hk1]
  · have hset : {y : ℕ → S | hitTime j y = (n : ℕ∞)} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hn ((Kallenberg.Internal.Markov.hitTime_eq_coe_iff j y n).1 h).1
    rw [hset]
    exact MeasurableSet.empty

private lemma measurable_hitTime {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (j : S) :
    Measurable (hitTime j : (ℕ → S) → ℕ∞) :=
  ENat.measurable_iff.2 (measurableSet_hitTime_eq_coe (j := j))

private lemma measurable_hitWeight {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {α : Kernel S S} {j : S} (lam : ℝ) (n : ℕ) :
    Measurable (hitWeight α j lam n) := by
  classical
  unfold hitWeight
  have hhit : Measurable fun p : (ℕ → S) × (ℕ → ℝ) => hitTime j p.1 :=
    (measurable_hitTime j).comp measurable_fst
  have hset : MeasurableSet {p : (ℕ → S) × (ℕ → ℝ) | hitTime j p.1 = (n : ℕ∞)} :=
    hhit (measurableSet_singleton _)
  have hmeas : Measurable fun p : (ℕ → S) × (ℕ → ℝ) =>
      expNegENN lam (holdingSum α p.1 p.2 n) :=
    (measurable_expNegENN lam).comp (measurable_holdingSum_synth α n)
  exact Measurable.ite hset hmeas measurable_const

private lemma pastHitWeight_pastOf {S : Type*} [MeasurableSpace S]
    {α : Kernel S S} {j : S} (lam : ℝ) (n : ℕ) (p : (ℕ → S) × (ℕ → ℝ)) :
    pastHitWeight α j lam n (pastOf n p) = hitWeight α j lam n p := by
  classical
  simp only [pastHitWeight, hitWeight, pastHoldingSum_pastOf, pastHitTimeEq_pastOf]

private lemma pastHitWeight_eq_zero_of_ne {S : Type*} [MeasurableSpace S]
    {α : Kernel S S} {j : S} (lam : ℝ) (n : ℕ) {pre : Past S n}
    (h : lastY n pre.1 ≠ j) : pastHitWeight α j lam n pre = 0 := by
  simp [pastHitWeight, PastHitTimeEq, h]

/-- The prefix-weight identity (step A of the proof of [kallenberg2021], Theorem 13.13): the shifted
pair is independent of the prefix once the prefix ends at `j`. -/
private lemma lintegral_prefix_weight_shiftPair {S : Type*} [MeasurableSpace S]
    [Countable S] [DiscreteMeasurableSpace S]
    {α : Kernel S S} {i j : S} (lam : ℝ) (n : ℕ) :
    ∫⁻ p, hitWeight α j lam n p * occLaplaceMeas α lam j (shiftPair n p)
        ∂(chainClockLaw α (Measure.dirac i))
      = (∫⁻ p, hitWeight α j lam n p ∂(chainClockLaw α (Measure.dirac i))) *
          ∫⁻ z, occLaplaceMeas α lam j z ∂(chainClockLaw α (Measure.dirac j)) := by
  have hG := measurable_pastHitWeight (α := α) (j := j) lam n
  have hF : Measurable (occLaplaceMeas (S := S) α lam j) := measurable_occLaplaceMeas j lam
  have h := lintegral_prefix_mul_shiftPair (α := α) (ν := Measure.dirac i) n (j := j)
    (G' := pastHitWeight α j lam n) hG
    (fun pre hne => pastHitWeight_eq_zero_of_ne lam n hne) hF
  have hleft : (fun p : (ℕ → S) × (ℕ → ℝ) =>
        pastHitWeight α j lam n (pastOf n p) *
          occLaplaceMeas α lam j (shiftPair n p))
      = fun p => hitWeight α j lam n p * occLaplaceMeas α lam j (shiftPair n p) := by
    funext p
    rw [pastHitWeight_pastOf]
  have hright : (fun p : (ℕ → S) × (ℕ → ℝ) =>
        pastHitWeight α j lam n (pastOf n p))
      = fun p => hitWeight α j lam n p := by
    funext p
    rw [pastHitWeight_pastOf]
  rw [hleft, hright] at h
  exact h

/-- The Laplace weight at the hitting time, as a function of the discrete chain and its clocks. -/
private noncomputable def phiLaplace {S : Type*} [MeasurableSpace S]
    (α : Kernel S S) (j : S) (lam : ℝ) (p : (ℕ → S) × (ℕ → ℝ)) : ℝ≥0∞ :=
  if hitTime j p.1 = ⊤ then 0
  else expNegENN lam (holdingSum α p.1 p.2 (hitTime j p.1).toNat)

private lemma holdingSum_eq_tsum_ite {S : Type*} [MeasurableSpace S]
    (α : Kernel S S) (y : ℕ → S) (g : ℕ → ℝ) (n : ℕ) :
    holdingSum α y g n =
      ∑' k : ℕ, if k < n then ENNReal.ofReal (g k) / α (y k) Set.univ else 0 := by
  unfold holdingSum
  symm
  rw [tsum_eq_sum (s := Finset.range n) (fun k hk => by
    simp only [Finset.mem_range, not_lt] at hk
    simp [hk])]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp [Finset.mem_range.1 hk]

private lemma measurable_holdingSum_var {S : Type*} [MeasurableSpace S]
    {Ω : Type*} [MeasurableSpace Ω] (α : Kernel S S)
    {y : Ω → ℕ → S} {g : Ω → ℕ → ℝ} {n : Ω → ℕ}
    (hy : Measurable y) (hg : Measurable g) (hn : Measurable n) :
    Measurable fun ω => holdingSum α (y ω) (g ω) (n ω) := by
  simp_rw [holdingSum_eq_tsum_ite]
  refine Measurable.tsum fun k => ?_
  have hset : MeasurableSet {ω | k < n ω} := measurableSet_lt measurable_const hn
  have hterm : Measurable fun ω => ENNReal.ofReal (g ω k) / α (y ω k) Set.univ := by
    have hg' : Measurable fun ω => ENNReal.ofReal (g ω k) :=
      ((measurable_pi_apply k).comp hg).ennreal_ofReal
    have hy' : Measurable fun ω => α (y ω k) Set.univ :=
      (α.measurable_coe MeasurableSet.univ).comp ((measurable_pi_apply k).comp hy)
    exact hg'.div hy'
  exact Measurable.ite hset hterm measurable_const

private lemma measurable_phiLaplace {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {α : Kernel S S} {j : S} (lam : ℝ) :
    Measurable (phiLaplace α j lam) := by
  classical
  unfold phiLaplace
  have hhit : Measurable fun p : (ℕ → S) × (ℕ → ℝ) => hitTime j p.1 :=
    (measurable_hitTime j).comp measurable_fst
  have hset : MeasurableSet {p : (ℕ → S) × (ℕ → ℝ) | hitTime j p.1 = ⊤} :=
    hhit (measurableSet_singleton ⊤)
  have htoNat : Measurable fun p : (ℕ → S) × (ℕ → ℝ) => (hitTime j p.1).toNat :=
    (Measurable.of_discrete (f := ENat.toNat)).comp hhit
  have hH : Measurable fun p : (ℕ → S) × (ℕ → ℝ) =>
      holdingSum α p.1 p.2 (hitTime j p.1).toNat :=
    measurable_holdingSum_var α measurable_fst measurable_snd htoNat
  have hmeas : Measurable fun p : (ℕ → S) × (ℕ → ℝ) =>
      expNegENN lam (holdingSum α p.1 p.2 (hitTime j p.1).toNat) :=
    (measurable_expNegENN lam).comp hH
  exact Measurable.ite hset measurable_const hmeas

/-- The integral of the measurable Laplace occupation functional against the clock-chain law. -/
private noncomputable def occInt {S : Type*} [MeasurableSpace S]
    (α : Kernel S S) (j : S) (lam : ℝ) (ν : Measure S) : ℝ≥0∞ :=
  ∫⁻ p, occLaplaceMeas α lam j p ∂(chainClockLaw α ν)

/-- Step B of the proof of [kallenberg2021], Theorem 13.13: restarting at the hitting time gives the
renewal factor `φ_i(λ) r_{jj}(λ)`. -/
private lemma lintegral_phiLaplace_mul_occLaplace_shift {S : Type*} [MeasurableSpace S]
    [Countable S] [DiscreteMeasurableSpace S]
    {α : Kernel S S} {i j : S} (lam : ℝ) :
    ∫⁻ p, phiLaplace α j lam p *
        occLaplaceMeas α lam j (shiftPair (hitTime j p.1).toNat p)
        ∂(chainClockLaw α (Measure.dirac i))
      = (∫⁻ p, phiLaplace α j lam p ∂(chainClockLaw α (Measure.dirac i))) *
          occInt α j lam (Measure.dirac j) := by
  classical
  let P : Measure ((ℕ → S) × (ℕ → ℝ)) := chainClockLaw α (Measure.dirac i)
  let f : ℕ → (ℕ → S) × (ℕ → ℝ) → ℝ≥0∞ :=
    fun n p => hitWeight α j lam n p * occLaplaceMeas α lam j (shiftPair n p)
  have hzero_top : ∀ p : (ℕ → S) × (ℕ → ℝ), hitTime j p.1 = ⊤ →
      ∀ n : ℕ, hitWeight α j lam n p = 0 := by
    intro p htop n
    have hne : hitTime j p.1 ≠ (n : ℕ∞) := by rw [htop]; simp
    simp [hitWeight, hne]
  have hsum_phi : ∀ p : (ℕ → S) × (ℕ → ℝ),
      ∑' n : ℕ, hitWeight α j lam n p = phiLaplace α j lam p := by
    intro p
    by_cases htop : hitTime j p.1 = ⊤
    · have hz : ∀ n : ℕ, hitWeight α j lam n p = 0 := hzero_top p htop
      simp [ENNReal.tsum_eq_zero.2 hz, phiLaplace, htop]
    · let n : ℕ := (hitTime j p.1).toNat
      have hcoe : (n : ℕ∞) = hitTime j p.1 := ENat.natCast_toNat htop
      have hsingle : ∀ m : ℕ, m ≠ n → hitWeight α j lam m p = 0 := by
        intro m hm
        have hne : hitTime j p.1 ≠ (m : ℕ∞) := by
          intro h
          apply hm
          rw [show n = (hitTime j p.1).toNat from rfl, h, ENat.toNat_natCast]
        simp [hitWeight, hne]
      rw [tsum_eq_single n hsingle]
      have hn : (hitTime j p.1).toNat = n := rfl
      simp [hitWeight, phiLaplace, htop, hcoe, hn]
  have hpoint : ∀ p : (ℕ → S) × (ℕ → ℝ),
      ∑' n : ℕ, f n p =
        phiLaplace α j lam p *
          occLaplaceMeas α lam j (shiftPair (hitTime j p.1).toNat p) := by
    intro p
    by_cases htop : hitTime j p.1 = ⊤
    · have hz : ∀ n : ℕ, f n p = 0 := by
        intro n
        simp [f, hzero_top p htop n]
      simp [ENNReal.tsum_eq_zero.2 hz, phiLaplace, htop]
    · let n : ℕ := (hitTime j p.1).toNat
      have hcoe : (n : ℕ∞) = hitTime j p.1 := ENat.natCast_toNat htop
      have hsingle : ∀ m : ℕ, m ≠ n → f m p = 0 := by
        intro m hm
        have hne : hitTime j p.1 ≠ (m : ℕ∞) := by
          intro h
          apply hm
          rw [show n = (hitTime j p.1).toNat from rfl, h, ENat.toNat_natCast]
        simp [f, hitWeight, hne]
      rw [tsum_eq_single n hsingle]
      have hn : (hitTime j p.1).toNat = n := rfl
      simp [f, hitWeight, phiLaplace, htop, hcoe, hn]
  have hmeas_f : ∀ n : ℕ, AEMeasurable (f n) P := by
    intro n
    have h1 := measurable_hitWeight (α := α) (j := j) lam n
    have h2 : Measurable fun p : (ℕ → S) × (ℕ → ℝ) =>
        occLaplaceMeas α lam j (shiftPair n p) :=
      (measurable_occLaplaceMeas j lam).comp (measurable_shiftPair n)
    exact (h1.mul h2).aemeasurable
  have hmeas_w : ∀ n : ℕ, AEMeasurable (hitWeight α j lam n) P := fun n =>
    (measurable_hitWeight (α := α) (j := j) lam n).aemeasurable
  calc
    ∫⁻ p, phiLaplace α j lam p *
        occLaplaceMeas α lam j (shiftPair (hitTime j p.1).toNat p) ∂P
        = ∫⁻ p, ∑' n : ℕ, f n p ∂P := by
            refine lintegral_congr fun p => ?_
            exact (hpoint p).symm
    _ = ∑' n : ℕ, ∫⁻ p, f n p ∂P := MeasureTheory.lintegral_tsum hmeas_f
    _ = ∑' n : ℕ, (∫⁻ p, hitWeight α j lam n p ∂P) * occInt α j lam (Measure.dirac j) := by
            refine tsum_congr fun n => ?_
            exact lintegral_prefix_weight_shiftPair (α := α) (i := i) (j := j) lam n
    _ = (∑' n : ℕ, ∫⁻ p, hitWeight α j lam n p ∂P) * occInt α j lam (Measure.dirac j) :=
            ENNReal.tsum_mul_right
    _ = (∫⁻ p, phiLaplace α j lam p ∂P) * occInt α j lam (Measure.dirac j) := by
            congr 1
            symm
            calc
              ∫⁻ p, phiLaplace α j lam p ∂P
                  = ∫⁻ p, ∑' n : ℕ, hitWeight α j lam n p ∂P := by
                      refine lintegral_congr fun p => (hsum_phi p).symm
              _ = ∑' n : ℕ, ∫⁻ p, hitWeight α j lam n p ∂P :=
                      MeasureTheory.lintegral_tsum hmeas_w

/-! ### Absorption of the discrete chain -/

private lemma absorbing_next_ae_of_hasTransitionKernels {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] [Countable S] {α : Kernel S S}
    {P : Measure (ℕ → S)} [IsProbabilityMeasure P]
    (hchain : HasTransitionKernels (fun (n : ℕ) (y : ℕ → S) ↦ y n)
      (Filtration.piLE (X := fun _ : ℕ ↦ S))
      (fun k n : ℕ ↦ α.jumpKernel ^ (n - k)) P) :
    ∀ᵐ y ∂P, ∀ n, α (y n) Set.univ = 0 → y (n + 1) = y n := by
  classical
  let κ : Kernel S S := α.jumpKernel
  let 𝓕 : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → S)) :=
    Filtration.piLE (X := fun _ : ℕ ↦ S)
  have hchain' : HasTransitionKernels (fun (n : ℕ) (y : ℕ → S) ↦ y n) 𝓕
      (fun k n : ℕ ↦ κ ^ (n - k)) P := hchain
  have hstep_y : ∀ (n : ℕ) (y0 : S), α y0 Set.univ = 0 →
      P {y | y n = y0 ∧ y (n + 1) ≠ y0} = 0 := by
    intro n y0 hc0
    let E : Set (ℕ → S) := {y | y n = y0}
    let B : Set S := {y0}ᶜ
    have hEYmeas : MeasurableSet[𝓕 n] E :=
      hchain'.adapted n (measurableSet_singleton y0)
    have hEm : MeasurableSet E := (𝓕.le n) E hEYmeas
    have hBmeas : MeasurableSet B := (measurableSet_singleton y0).compl
    have hBpre : MeasurableSet ((fun y : ℕ → S => y (n + 1)) ⁻¹' B) :=
      (measurable_pi_apply (X := fun _ : ℕ => S) (n + 1)) hBmeas
    have hdirac : κ y0 = Measure.dirac y0 := by
      dsimp [κ]
      change (if α y0 Set.univ = 0 ∨ α y0 Set.univ = ∞ then Measure.dirac y0
        else (α y0 Set.univ)⁻¹ • α y0) = Measure.dirac y0
      exact ite_eq_left (Or.inl hc0)
    let f : (ℕ → S) → ℝ :=
      Set.indicator ((fun y : ℕ → S => y (n + 1)) ⁻¹' B) (fun _ => (1 : ℝ))
    let g : (ℕ → S) → ℝ := condExp (𝓕 n) P f
    have hcond : g =ᵐ[P] fun y => ((κ ^ (n + 1 - n)) (y n)).real B :=
      hchain'.condProb (s := n) (t := n + 1) (by omega) (B := B) hBmeas
    have hdiracreal : (κ y0).real B = 0 := by
      rw [hdirac, Measure.real_def]
      have h0 : Measure.dirac y0 B = 0 := by simp [B, Set.indicator]
      rw [h0, ENNReal.toReal_zero]
    have hcond_zero : ∀ᵐ y ∂P, y ∈ E → g y = 0 := by
      filter_upwards [hcond] with y hy hE
      rw [hy]
      have hpow1 : n + 1 - n = 1 := by omega
      rw [hpow1, pow_one]
      have hEy : y n = y0 := hE
      rw [hEy, hdiracreal]
    have hf : Integrable f P :=
      (integrable_const (1 : ℝ)).indicator hBpre
    have hInt := setIntegral_condExp (μ := P) (m := 𝓕 n) (𝓕.le n) hf hEYmeas
    have hLeftZero : ∫ y in E, g y ∂P = 0 := by
      have hEqRestrict : g =ᵐ[P.restrict E] 0 := by
        rw [Filter.EventuallyEq, ae_restrict_iff' hEm]
        filter_upwards [hcond_zero] with y hy hyE
        exact hy hyE
      calc
        ∫ y in E, g y ∂P = ∫ y in E, (0 : ℝ) ∂P := integral_congr_ae hEqRestrict
        _ = 0 := by simp
    have hRight : ∫ y in E, f y ∂P =
        P.real (E ∩ (fun y : ℕ → S => y (n + 1)) ⁻¹' B) := by
      dsimp [f]
      rw [setIntegral_indicator hBpre, setIntegral_const, smul_eq_mul, mul_one]
    have hRealZero : P.real (E ∩ (fun y : ℕ → S => y (n + 1)) ⁻¹' B) = 0 := by
      rw [← hRight, ← hInt, hLeftZero]
    have hMeasInter : MeasurableSet (E ∩ (fun y : ℕ → S => y (n + 1)) ⁻¹' B) :=
      hEm.inter hBpre
    have hPzero : P (E ∩ (fun y : ℕ → S => y (n + 1)) ⁻¹' B) = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top P _)).1 hRealZero
    have hseteq : E ∩ (fun y : ℕ → S => y (n + 1)) ⁻¹' B =
        {y | y n = y0 ∧ y (n + 1) ≠ y0} := by
      ext y; simp [E, B]
    rw [hseteq] at hPzero
    exact hPzero
  have hsingle : ∀ n : ℕ,
      P {y | α (y n) Set.univ = 0 ∧ y (n + 1) ≠ y n} = 0 := by
    intro n
    let bad : S → Set (ℕ → S) := fun y0 =>
      if α y0 Set.univ = 0 then {y | y n = y0 ∧ y (n + 1) ≠ y0} else ∅
    have hbad : ∀ y0 : S, P (bad y0) = 0 := by
      intro y0
      dsimp [bad]
      split_ifs with hc0
      · exact hstep_y n y0 hc0
      · simp
    have hsubset : {y | α (y n) Set.univ = 0 ∧ y (n + 1) ≠ y n} ⊆
        ⋃ y0 : S, bad y0 := by
      intro y hy
      refine Set.mem_iUnion.2 ⟨y n, ?_⟩
      dsimp [bad]
      rw [ite_eq_left hy.1]
      exact ⟨rfl, hy.2⟩
    have hnull : P (⋃ y0 : S, bad y0) = 0 := measure_iUnion_null hbad
    exact le_antisymm (le_trans (measure_mono hsubset) (le_of_eq hnull)) bot_le
  rw [ae_all_iff]
  intro n
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hsingle n)] with y hy hc0
  by_contra hne
  exact hy ⟨hc0, hne⟩

private lemma ae_absorbing_chainClockLaw {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] [Countable S] {α : Kernel S S} {i : S} :
    ∀ᵐ p ∂chainClockLaw α (Measure.dirac i),
      ∀ k, α (p.1 k) Set.univ = 0 → p.1 (k + 1) = p.1 k := by
  let Ppath : Measure (ℕ → S) := α.jumpKernel.pathKernel i
  have hpath : ∀ᵐ y ∂Ppath, ∀ n, α (y n) Set.univ = 0 → y (n + 1) = y n :=
    absorbing_next_ae_of_hasTransitionKernels
      (Kallenberg.Internal.Markov.isPathLaw_pathKernel (κ := α.jumpKernel) i).hasTransitionKernels
  have hfst : (chainClockLaw α (Measure.dirac i)).map Prod.fst = Ppath := by
    rw [chainClockLaw_dirac_eq_prod α i, Measure.map_fst_prod]
    simp
    rfl
  have hae : ∀ᵐ y ∂((chainClockLaw α (Measure.dirac i)).map Prod.fst),
      ∀ n, α (y n) Set.univ = 0 → y (n + 1) = y n := by
    rw [hfst]
    exact hpath
  exact ae_of_ae_map measurable_fst.aemeasurable hae

/-! ### The renewal equations -/

private lemma shiftResidual_zero_eq_shift (n : ℕ) (g : ℕ → ℝ) :
    shiftResidual n 0 g = fun k => g (n + k) := by
  funext k
  by_cases hk : k = 0 <;> simp [shiftResidual, hk]

private lemma measurable_eval_add {Ω : Type*} [MeasurableSpace Ω] {S : Type*} [MeasurableSpace S]
    {N : Ω → ℕ} (hN : Measurable N) {y : Ω → ℕ → S} (hy : Measurable y) (k : ℕ) :
    Measurable fun ω => y ω (k + N ω) := by
  intro B hB
  rw [show (fun ω => y ω (k + N ω)) ⁻¹' B =
      ⋃ n : ℕ, {ω | N ω = n} ∩ {ω | y ω (k + n) ∈ B} by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨N ω, rfl, h⟩
    · rintro ⟨n, hn, h⟩
      rw [← hn] at h
      exact h]
  exact MeasurableSet.iUnion fun n =>
    (hN (measurableSet_singleton n)).inter (((measurable_pi_apply (k + n)).comp hy) hB)

private lemma measurable_shiftPair_toNat {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {j : S} :
    Measurable fun p : (ℕ → S) × (ℕ → ℝ) =>
      shiftPair (hitTime j p.1).toNat p := by
  have hN : Measurable fun p : (ℕ → S) × (ℕ → ℝ) => (hitTime j p.1).toNat :=
    (Measurable.of_discrete (f := ENat.toNat)).comp
      ((measurable_hitTime j).comp measurable_fst)
  have hy : Measurable fun p : (ℕ → S) × (ℕ → ℝ) => p.1 := measurable_fst
  have hg : Measurable fun p : (ℕ → S) × (ℕ → ℝ) => p.2 := measurable_snd
  have hfirst : Measurable fun p : (ℕ → S) × (ℕ → ℝ) =>
      shiftPath (hitTime j p.1).toNat p.1 := by
    refine measurable_pi_iff.mpr fun k => ?_
    exact measurable_eval_add hN hy k
  have hsecond : Measurable fun p : (ℕ → S) × (ℕ → ℝ) =>
      shiftResidual (hitTime j p.1).toNat 0 p.2 := by
    have hfun : (fun p : (ℕ → S) × (ℕ → ℝ) =>
        shiftResidual (hitTime j p.1).toNat 0 p.2) =
        fun p k => p.2 (k + (hitTime j p.1).toNat) := by
      funext p k
      rw [shiftResidual_zero_eq_shift]
      exact congrArg p.2 (Nat.add_comm _ _)
    rw [hfun]
    exact measurable_pi_iff.mpr fun k => measurable_eval_add hN hg k
  exact hfirst.prodMk hsecond

/-- The integral of the Laplace weight at the hitting time. -/
private noncomputable def phiInt {S : Type*} [MeasurableSpace S]
    (α : Kernel S S) (j : S) (lam : ℝ) (ν : Measure S) : ℝ≥0∞ :=
  ∫⁻ p, phiLaplace α j lam p ∂(chainClockLaw α ν)

open scoped Classical in
/-- Step C of the proof of [kallenberg2021], Theorem 13.13: the Laplace occupation integrals satisfy
the renewal equations. -/
private lemma lintegral_occLaplace_decomp {S : Type*} [MeasurableSpace S]
    [Countable S] [DiscreteMeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}
    (hQ : IsPureJumpFamily μ Q) (hα : HasRateKernel μ α) {i j : S}
    (hj : ¬ IsAbsorbing (Q j) j) {lam : ℝ} (hlam : 0 < lam) :
    occInt α j lam (Measure.dirac i) =
      (if i = j then ENNReal.ofReal (1 / ((holdingRate (Q j)).toReal + lam)) else 0)
        + phiInt α j lam (Measure.dirac i) * occInt α j lam (Measure.dirac j) := by
  classical
  let P : Measure ((ℕ → S) × (ℕ → ℝ)) := chainClockLaw α (Measure.dirac i)
  have hprops := HasRateKernel_properties hα
  have hfin : α.IsPointwiseFinite := hprops.1
  have hself : ∀ x, α x {x} = 0 := hprops.2.1
  have hspec := HasRateKernel_jumpKernel_spec hα hQ j
  have hαuniv : α j Set.univ = holdingRate (Q j) := hspec.1
  have hhc := hasLaw_jumpTime_one hQ hj
  have hcpos : 0 < holdingRate (Q j) := hhc.1
  have hctop : holdingRate (Q j) < ∞ := hhc.2.1
  have hj0 : α j Set.univ ≠ 0 := by rw [hαuniv]; exact ne_of_gt hcpos
  have hκjj : α.jumpKernel j {j} = 0 := by
    have hjump : α.jumpKernel j = (α j Set.univ)⁻¹ • α j := by
      dsimp [Kernel.jumpKernel]
      simp [hαuniv, ne_of_gt hcpos, ne_of_lt hctop]
    rw [hjump, Measure.smul_apply, smul_eq_mul, hself j, mul_zero]
  have hy1_ae : ∀ᵐ p ∂P, i = j → p.1 1 ≠ j := by
    by_cases hij : i = j
    · subst hij
      filter_upwards [ae_chainClockLaw_fst_one_ne α hκjj] with p hp _
      exact hp
    · exact ae_of_all _ fun p hij' => absurd hij' hij
  have hgood : ∀ᵐ p ∂P, p ∈ clockGood α ∧ p.1 0 = i ∧
      (∀ k, α (p.1 k) Set.univ = 0 → p.1 (k + 1) = p.1 k) := by
    filter_upwards [ae_clockGood_prob ⟨μ, hα⟩ (ν := Measure.dirac i),
      ae_chainClockLaw_fst_zero α i, ae_absorbing_chainClockLaw (α := α) (i := i)]
      with p hp0 hp1 hp2
    exact ⟨hp0, hp1, hp2⟩
  have hdecomp_ae : ∀ᵐ p ∂P,
      occLaplaceMeas α lam j p =
        preLaplace α lam i j p +
          phiLaplace α j lam p *
            occLaplaceMeas α lam j (shiftPair (hitTime j p.1).toNat p) := by
    filter_upwards [hgood, hy1_ae] with p hg hy1
    obtain ⟨hcg, h0, habs⟩ := hg
    have hdec := occLaplace_decomp_of_good hfin hj0 lam hcg habs h0 hy1
    have hleft := occLaplace_eq_occLaplaceMeas_of_good (α := α) (j := j) (lam := lam) hcg
    have hshift_good : shiftPair (hitTime j p.1).toNat p ∈ clockGood α :=
      clockGood_shiftPair hcg habs _
    have hright_shift := occLaplace_eq_occLaplaceMeas_of_good (α := α) (j := j) (lam := lam) hshift_good
    rw [hleft] at hdec
    have hif : (if hitTime j p.1 = ⊤ then (0 : ℝ≥0∞) else
        expNegENN lam (holdingSum α p.1 p.2 (hitTime j p.1).toNat) *
          occLaplace α lam j (shiftPair (hitTime j p.1).toNat p))
        = phiLaplace α j lam p *
          occLaplaceMeas α lam j (shiftPair (hitTime j p.1).toNat p) := by
      by_cases htop : hitTime j p.1 = ⊤
      · simp [phiLaplace, htop]
      · simp [phiLaplace, htop, hright_shift]
    rw [hif] at hdec
    exact hdec
  have hsecond_meas : Measurable fun p : (ℕ → S) × (ℕ → ℝ) =>
      phiLaplace α j lam p *
        occLaplaceMeas α lam j (shiftPair (hitTime j p.1).toNat p) :=
    (measurable_phiLaplace lam).mul
      ((measurable_occLaplaceMeas j lam).comp measurable_shiftPair_toNat)
  have hpre_meas : Measurable (preLaplace α lam i j) := measurable_preLaplace α lam i j
  rw [occInt]
  calc
    ∫⁻ p, occLaplaceMeas α lam j p ∂P
        = ∫⁻ p, (preLaplace α lam i j p +
            phiLaplace α j lam p *
              occLaplaceMeas α lam j (shiftPair (hitTime j p.1).toNat p)) ∂P := by
            refine lintegral_congr_ae hdecomp_ae
    _ = ∫⁻ p, preLaplace α lam i j p ∂P +
          ∫⁻ p, phiLaplace α j lam p *
            occLaplaceMeas α lam j (shiftPair (hitTime j p.1).toNat p) ∂P :=
            lintegral_add_left hpre_meas _
    _ = (if i = j then ENNReal.ofReal (1 / ((holdingRate (Q j)).toReal + lam)) else 0)
          + phiInt α j lam (Measure.dirac i) * occInt α j lam (Measure.dirac j) := by
          congr 1
          · by_cases hij : i = j
            · subst hij
              simpa [P] using lintegral_preLaplace_eq hQ hα hj lam hlam
            · have hzero : (fun p : (ℕ → S) × (ℕ → ℝ) => preLaplace α lam i j p) =
                  fun _ => 0 := by
                funext p
                simp [preLaplace, hij]
              rw [hzero]
              simp [hij]
          · exact lintegral_phiLaplace_mul_occLaplace_shift (α := α) (i := i) (j := j) lam

/-! ### The return time read through the jump times -/

private lemma exitTime_eq_zero_of_ne {S : Type*} {x : ℝ≥0 → S} (hx : IsPureJumpPath x)
    {j : S} (h0 : x 0 ≠ j) : exitTime j x = 0 := by
  let T : Set (WithTop ℝ≥0) :=
    (fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t : ℝ≥0 | 0 < t ∧ x t ≠ j}
  have hbdd : BddBelow T := ⟨0, by rintro _ ⟨t, _, rfl⟩; exact bot_le⟩
  apply le_antisymm
  · by_contra hle
    have hpos : (0 : WithTop ℝ≥0) < exitTime j x := lt_of_not_ge hle
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hx.eventually_right 0)
    have hupos : 0 < u := hu
    have hmemsmall : ((u / 2 : ℝ≥0) : WithTop ℝ≥0) ∈ T := by
      refine ⟨u / 2, ⟨by positivity, ?_⟩, rfl⟩
      rw [hsub ⟨by positivity, half_lt_self hupos⟩]
      exact h0
    have hexit_le_small : exitTime j x ≤ ((u / 2 : ℝ≥0) : WithTop ℝ≥0) :=
      csInf_le hbdd hmemsmall
    have hexit_ne : exitTime j x ≠ ⊤ :=
      ne_top_of_le_ne_top (by exact WithTop.coe_ne_top) hexit_le_small
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hexit_ne
    have hrpos : 0 < r := by
      rw [← hr] at hpos
      exact WithTop.coe_lt_coe.1 hpos
    let t : ℝ≥0 := min (u / 2) (r / 2)
    have htpos : 0 < t := lt_min (by positivity) (half_pos hrpos)
    have ht_lt_u : t < u := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hupos)
    have ht_ne : x t ≠ j := by
      rw [hsub ⟨htpos, ht_lt_u⟩]
      exact h0
    have htmem : ((t : ℝ≥0) : WithTop ℝ≥0) ∈ T := ⟨t, ⟨htpos, ht_ne⟩, rfl⟩
    have ht_lt_r : t < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrpos)
    have hle' : exitTime j x ≤ (t : WithTop ℝ≥0) := csInf_le hbdd htmem
    rw [← hr] at hle'
    exact absurd (WithTop.coe_le_coe.1 hle') (not_le.2 ht_lt_r)
  · exact bot_le

private lemma exitTime_eq_jumpTime_one_of_eq {S : Type*} {x : ℝ≥0 → S}
    (_hx : IsPureJumpPath x) {j : S} (h0 : x 0 = j) : exitTime j x = jumpTime x 1 := by
  rw [jumpTime_one]
  unfold exitTime nextJump
  apply congrArg sInf
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ⟨ht, hne⟩, rfl⟩
    exact ⟨t, ⟨ht, by simpa [h0] using hne⟩, rfl⟩
  · rintro ⟨t, ⟨ht, hne⟩, rfl⟩
    exact ⟨t, ⟨ht, by simpa [h0] using hne⟩, rfl⟩

/-- The state at the `n`-th jump time, read at time `0` if the jump time is infinite. -/
private noncomputable def jumpValue {S : Type*} [MeasurableSpace S]
    (y : PureJumpPath S) (n : ℕ) : S :=
  y.1 ((jumpTime y.1 n).untopD 0)

open scoped Classical in
/-- The candidate value `τ_n` for the return time, or `⊤` when the `n`-th jump time is not a
return after the exit time. -/
private noncomputable def returnCand {S : Type*} [MeasurableSpace S] (j : S)
    (y : PureJumpPath S) (n : ℕ) :
    WithTop ℝ≥0 :=
  if ((y.1 0 ≠ j ∧ 1 ≤ n) ∨ 2 ≤ n) ∧ jumpValue y n = j then jumpTime y.1 n else ⊤

private lemma measurable_jumpValue {S : Type*} [MeasurableSpace S] [MeasurableEq S] (n : ℕ) :
    Measurable fun y : PureJumpPath S => jumpValue y n := by
  exact measurable_apply_jumpTime n 0

private lemma measurable_returnCand {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    (j : S) (n : ℕ) :
    Measurable fun y : PureJumpPath S => returnCand j y n := by
  classical
  unfold returnCand
  have h0 : Measurable fun y : PureJumpPath S => y.1 0 := measurable_pureJumpPath_apply 0
  have hne : MeasurableSet {y : PureJumpPath S | y.1 0 ≠ j} := by
    rw [show {y : PureJumpPath S | y.1 0 ≠ j} =
        (fun y : PureJumpPath S => y.1 0) ⁻¹' ({j}ᶜ) by ext y; simp]
    exact (measurableSet_singleton j).compl.preimage h0
  have hval : MeasurableSet {y : PureJumpPath S | jumpValue y n = j} :=
    (measurable_jumpValue n) (measurableSet_singleton j)
  have hset : MeasurableSet {y : PureJumpPath S |
      ((y.1 0 ≠ j ∧ 1 ≤ n) ∨ 2 ≤ n) ∧ jumpValue y n = j} := by
    by_cases h2 : 2 ≤ n
    · have hset' : {y : PureJumpPath S |
          ((y.1 0 ≠ j ∧ 1 ≤ n) ∨ 2 ≤ n) ∧ jumpValue y n = j} =
          {y : PureJumpPath S | jumpValue y n = j} := by
        ext y
        simp [h2]
      rw [hset']
      exact hval
    · by_cases h1 : 1 ≤ n
      · have hset' : {y : PureJumpPath S |
            ((y.1 0 ≠ j ∧ 1 ≤ n) ∨ 2 ≤ n) ∧ jumpValue y n = j} =
            {y : PureJumpPath S | y.1 0 ≠ j} ∩ {y : PureJumpPath S | jumpValue y n = j} := by
          ext y
          simp [h2, h1]
        rw [hset']
        exact hne.inter hval
      · have hset' : {y : PureJumpPath S |
            ((y.1 0 ≠ j ∧ 1 ≤ n) ∨ 2 ≤ n) ∧ jumpValue y n = j} = ∅ := by
          ext y
          simp [h2, h1]
        rw [hset']
        exact MeasurableSet.empty
  exact Measurable.ite hset (measurable_jumpTime n) measurable_const

private lemma jumpTime_one_ne_of_eq {S : Type*} {x : ℝ≥0 → S} (hx : IsPureJumpPath x)
    {j : S} (h0 : x 0 = j) {s : ℝ≥0} (hs : jumpTime x 1 = (s : WithTop ℝ≥0)) :
    x s ≠ j := by
  have h := (jumpTime_succ_eq_coe_iff hx 0 s).1 (by simpa using hs)
  obtain ⟨r, hr0, _, hne, _⟩ := h
  have hr : r = 0 := by
    exact WithTop.coe_eq_coe.1 (by simpa using hr0.symm)
  subst hr
  rwa [h0] at hne

private lemma jumpTime_pos {S : Type*} {x : ℝ≥0 → S} (hx : IsPureJumpPath x)
    {n : ℕ} {s : ℝ≥0} (hn : 1 ≤ n) (hs : jumpTime x n = (s : WithTop ℝ≥0)) : 0 < s := by
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hmono : jumpTime x m ≤ jumpTime x (m + 1) := jumpTime_mono x (Nat.le_succ m)
  rw [hs] at hmono
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top (by exact WithTop.coe_ne_top : ((s : ℝ≥0) : WithTop ℝ≥0) ≠ ⊤) hmono)
  have hlt : (r : WithTop ℝ≥0) < jumpTime x (m + 1) :=
    lt_jumpTime_succ hx (n := m) hr.symm
  rw [hs] at hlt
  exact lt_of_le_of_lt bot_le (WithTop.coe_lt_coe.1 hlt)

private lemma jumpTime_one_lt_of_two_le {S : Type*} {x : ℝ≥0 → S} (hx : IsPureJumpPath x)
    {n : ℕ} {s : ℝ≥0} (hn : 2 ≤ n) (hs : jumpTime x n = (s : WithTop ℝ≥0)) :
    jumpTime x 1 < (s : WithTop ℝ≥0) := by
  have h1le : jumpTime x 1 ≤ jumpTime x n := jumpTime_mono x (by omega)
  rw [hs] at h1le
  have h1ne : jumpTime x 1 ≠ ⊤ := ne_top_of_le_ne_top (by exact WithTop.coe_ne_top : ((s : ℝ≥0) : WithTop ℝ≥0) ≠ ⊤) h1le
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 h1ne
  have h2le : jumpTime x 2 ≤ jumpTime x n := jumpTime_mono x hn
  rw [hs] at h2le
  have hlt : jumpTime x 1 < jumpTime x 2 := by
    have h := lt_jumpTime_succ hx (n := 1) hr.symm
    rw [hr] at h
    simpa using h
  exact lt_of_lt_of_le hlt h2le

private lemma returnTime_eq_iInf_cand {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    {j : S} (y : PureJumpPath S) :
    returnTime j y.1 = ⨅ n : ℕ, returnCand j y n := by
  classical
  let x : ℝ≥0 → S := y.1
  have hx : IsPureJumpPath x := y.2
  let T : Set (WithTop ℝ≥0) :=
    (fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t : ℝ≥0 | exitTime j x < t ∧ x t = j}
  change sInf T = ⨅ n : ℕ, returnCand j y n
  have hle_inf : sInf T ≤ ⨅ n : ℕ, returnCand j y n := by
    refine le_iInf fun n => ?_
    by_cases hP : ((x 0 ≠ j ∧ 1 ≤ n) ∨ 2 ≤ n) ∧ jumpValue y n = j
    · rw [returnCand, ite_eq_left hP]
      cases hn : jumpTime x n with
      | top => exact le_top
      | coe s =>
        have hxn : x s = j := by
          have hval := hP.2
          simp only [jumpValue, x, hn, WithTop.untopD_coe] at hval
          exact hval
        have hexit_lt : exitTime j x < (s : WithTop ℝ≥0) := by
          by_cases h0 : x 0 = j
          · rw [exitTime_eq_jumpTime_one_of_eq hx h0]
            have h2 : 2 ≤ n := by
              rcases hP.1 with ⟨hne, _⟩ | h2
              · exact absurd h0 hne
              · exact h2
            exact jumpTime_one_lt_of_two_le hx h2 hn
          · rw [exitTime_eq_zero_of_ne hx h0]
            have h1 : 1 ≤ n := by
              rcases hP.1 with ⟨_, h1⟩ | h2
              · exact h1
              · omega
            have hpos : 0 < s := jumpTime_pos hx h1 hn
            exact WithTop.coe_lt_coe.2 hpos
        exact csInf_le ⟨0, by rintro _ ⟨t, _, rfl⟩; exact bot_le⟩ ⟨s, ⟨hexit_lt, hxn⟩, rfl⟩
    · rw [returnCand, ite_eq_right hP]
      exact le_top
  have hle_sInf : ⨅ n : ℕ, returnCand j y n ≤ sInf T := by
    by_cases hne : T.Nonempty
    · refine le_csInf hne ?_
      rintro a ⟨t, ⟨htexit, hxt⟩, rfl⟩
      obtain ⟨m, s, hm, hst, hlt, hxs⟩ := exists_jumpTime_eq_coe hx t
      have hxsj : x s = j := hxs.symm.trans hxt
      have hxm : jumpValue y m = j := by
        simp only [jumpValue, x, hm, WithTop.untopD_coe]
        exact hxsj
      have hcond : (x 0 ≠ j ∧ 1 ≤ m) ∨ 2 ≤ m := by
        by_cases h0 : x 0 = j
        · right
          by_contra hm2
          have hm_le : m ≤ 1 := by omega
          interval_cases m
          · -- m = 0
            have hlt1 : (t : WithTop ℝ≥0) < jumpTime x 1 := by simpa using hlt
            have hexit := exitTime_eq_jumpTime_one_of_eq hx h0
            rw [hexit] at htexit
            exact (not_lt_of_ge htexit.le) hlt1
          · -- m = 1
            exact jumpTime_one_ne_of_eq hx h0 hm hxsj
        · left
          refine ⟨h0, ?_⟩
          by_contra hm1
          have hm0 : m = 0 := by omega
          have hs0 : s = 0 := by
            have h := hm
            rw [hm0] at h
            exact (WithTop.coe_eq_coe.1 h).symm
          rw [hs0] at hxsj
          exact h0 hxsj
      have hP : ((x 0 ≠ j ∧ 1 ≤ m) ∨ 2 ≤ m) ∧ jumpValue y m = j := ⟨hcond, hxm⟩
      have hle : returnCand j y m ≤ (t : WithTop ℝ≥0) := by
        rw [returnCand, ite_eq_left hP, hm]
        exact WithTop.coe_le_coe.2 hst
      exact (iInf_le (fun n => returnCand j y n) m).trans hle
    · have hempty : T = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
      rw [hempty]
      simp
  exact le_antisymm hle_inf hle_sInf

private lemma measurable_timeToENNReal : Measurable timeToENNReal := by
  refine WithTop.measurable_of_measurable_comp_coe ?_
  change Measurable fun p : ℝ≥0 => (p : ℝ≥0∞)
  exact ENNReal.continuous_coe.measurable

private lemma measurable_returnTime_process {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    (j : S) : Measurable fun y : PureJumpPath S => returnTime j y.1 := by
  have h : (fun y : PureJumpPath S => returnTime j y.1) =
      fun y => ⨅ n : ℕ, returnCand j y n := by
    funext y
    exact returnTime_eq_iInf_cand y
  rw [h]
  exact Measurable.iInf fun n => measurable_returnCand j n

/-! ### Transporting between the path law and the clock-chain law -/

private noncomputable def constPureJump {S : Type*} (x0 : S) : PureJumpPath S :=
  ⟨fun _ => x0, ⟨fun _ => .of_forall fun _ => rfl, fun _ => ⟨x0, .of_forall fun _ => rfl⟩⟩⟩

open scoped Classical in
private noncomputable def clockPathPure {S : Type*} [MeasurableSpace S]
    (α : Kernel S S) (hfin : α.IsPointwiseFinite) (x0 : S)
    (p : (ℕ → S) × (ℕ → ℝ)) : PureJumpPath S :=
  if hp : p ∈ clockGood α then
    ⟨fun t : ℝ≥0 => clockPath α p.1 p.2 t,
      clockPath_isPureJumpPath_of_good α hfin p.1 p.2 hp.2
        ((tendsto_holdingSum_iff_tsum α p.1 p.2).2 hp.1)⟩
  else constPureJump x0

private lemma measurable_clockPath_as_function {S : Type*} [MeasurableSpace S]
    (α : Kernel S S) :
    Measurable fun p : (ℕ → S) × (ℕ → ℝ) => (fun t : ℝ≥0 => clockPath α p.1 p.2 t) :=
  measurable_pi_iff.2 fun t => measurable_clockPath_coord_synth α t

private lemma measurable_clockPathPure {S : Type*} [MeasurableSpace S]
    {α : Kernel S S} (hfin : α.IsPointwiseFinite) (x0 : S) :
    Measurable (clockPathPure α hfin x0) := by
  classical
  intro s hs
  have hs' : MeasurableSet[MeasurableSpace.comap
      (Subtype.val : PureJumpPath S → ℝ≥0 → S) inferInstance] s := hs
  obtain ⟨B, hB, hBs⟩ := (MeasurableSpace.measurableSet_comap
    (f := (Subtype.val : PureJumpPath S → ℝ≥0 → S))).mp hs'
  have hclock_meas : Measurable fun p : (ℕ → S) × (ℕ → ℝ) =>
      (fun t : ℝ≥0 => clockPath α p.1 p.2 t) := measurable_clockPath_as_function α
  have hgood_meas : MeasurableSet (clockGood α) := measurableSet_clockGood α
  have hpre : (clockPathPure α hfin x0) ⁻¹' s =
      (clockGood α ∩ ((fun p : (ℕ → S) × (ℕ → ℝ) =>
          (fun t : ℝ≥0 => clockPath α p.1 p.2 t)) ⁻¹' B)) ∪
        ((clockGood α)ᶜ ∩ (if ((constPureJump x0 : PureJumpPath S).1 ∈ B) then
          (Set.univ : Set ((ℕ → S) × (ℕ → ℝ))) else ∅)) := by
    ext p
    have hmem_iff : clockPathPure α hfin x0 p ∈ s ↔ (clockPathPure α hfin x0 p).1 ∈ B := by
      rw [← hBs]
      rfl
    by_cases hp : p ∈ clockGood α
    · have hval : (clockPathPure α hfin x0 p).1 =
          fun t : ℝ≥0 => clockPath α p.1 p.2 t := by
        rw [clockPathPure, dite_eq_left hp]
      rw [Set.mem_preimage, hmem_iff, hval]
      by_cases hmem : ((constPureJump x0 : PureJumpPath S).1 ∈ B) <;>
        simp [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff, hp, hmem]
    · have hval : (clockPathPure α hfin x0 p).1 =
          (constPureJump x0 : PureJumpPath S).1 := by
        rw [clockPathPure, dite_eq_right hp]
      rw [Set.mem_preimage, hmem_iff, hval]
      by_cases hmem : ((constPureJump x0 : PureJumpPath S).1 ∈ B) <;>
        simp [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff, hp, hmem]
  rw [hpre]
  have hpart1 : MeasurableSet (clockGood α ∩
      ((fun p : (ℕ → S) × (ℕ → ℝ) => (fun t : ℝ≥0 => clockPath α p.1 p.2 t)) ⁻¹' B)) :=
    hgood_meas.inter (hclock_meas hB)
  have hpart2 : MeasurableSet ((clockGood α)ᶜ ∩
      (if ((constPureJump x0 : PureJumpPath S).1 ∈ B) then
        (Set.univ : Set ((ℕ → S) × (ℕ → ℝ))) else ∅)) := by
    by_cases hmem : ((constPureJump x0 : PureJumpPath S).1 ∈ B)
    · simpa [hmem] using hgood_meas.compl
    · simp [hmem]
  exact hpart1.union hpart2

private lemma map_clockPathPure_eq_Q {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    {α : Kernel S S} (hQ : IsPureJumpFamily μ Q) (hα : HasRateKernel μ α) (i x0 : S) :
    (chainClockLaw α (Measure.dirac i)).map (clockPathPure α (HasRateKernel_properties hα).1 x0)
      = Q i := by
  classical
  let hfin : α.IsPointwiseFinite := (HasRateKernel_properties hα).1
  let P : Measure ((ℕ → S) × (ℕ → ℝ)) := chainClockLaw α (Measure.dirac i)
  have _ : IsProbabilityMeasure P := by
    unfold P chainClockLaw
    infer_instance
  have hpure_meas : Measurable (clockPathPure α hfin x0) := measurable_clockPathPure hfin x0
  have hclock_meas : Measurable fun p : (ℕ → S) × (ℕ → ℝ) =>
      (fun t : ℝ≥0 => clockPath α p.1 p.2 t) := measurable_clockPath_as_function α
  refine Measure.ext fun s hs => ?_
  have hs' : MeasurableSet[MeasurableSpace.comap
      (Subtype.val : PureJumpPath S → ℝ≥0 → S) inferInstance] s := hs
  obtain ⟨B, hB, hBs⟩ := (MeasurableSpace.measurableSet_comap
    (f := (Subtype.val : PureJumpPath S → ℝ≥0 → S))).mp hs'
  have heq : (clockPathPure α hfin x0 ⁻¹' (Subtype.val ⁻¹' B)) =ᵐ[P]
      ((fun p : (ℕ → S) × (ℕ → ℝ) => (fun t : ℝ≥0 => clockPath α p.1 p.2 t)) ⁻¹' B) := by
    filter_upwards [ae_clockGood_prob ⟨μ, hα⟩ (ν := Measure.dirac i)] with p hp
    have hval : (clockPathPure α hfin x0 p).1 =
        fun t : ℝ≥0 => clockPath α p.1 p.2 t := by
      rw [clockPathPure, dite_eq_left hp]
    simp only [Set.mem_preimage, hval]
  calc
    (P.map (clockPathPure α hfin x0)) s
        = P (clockPathPure α hfin x0 ⁻¹' s) := Measure.map_apply hpure_meas hs
    _ = P (clockPathPure α hfin x0 ⁻¹' (Subtype.val ⁻¹' B)) := by rw [hBs]
    _ = P ((fun p : (ℕ → S) × (ℕ → ℝ) => (fun t : ℝ≥0 => clockPath α p.1 p.2 t)) ⁻¹' B) :=
        measure_congr heq
    _ = (P.map (fun p : (ℕ → S) × (ℕ → ℝ) => (fun t : ℝ≥0 => clockPath α p.1 p.2 t))) B :=
        (Measure.map_apply hclock_meas hB).symm
    _ = ((Q i).map Subtype.val) B := by rw [map_clockPath_eq_Q hQ hα i]
    _ = Q i (Subtype.val ⁻¹' B) :=
        Measure.map_apply (f := (Subtype.val : PureJumpPath S → ℝ≥0 → S))
          measurable_subtype_coe hB
    _ = Q i s := by rw [hBs]

private lemma measure_returnTime_eq_hitTime {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    {α : Kernel S S} (hQ : IsPureJumpFamily μ Q) (hα : HasRateKernel μ α) {i j : S}
    (hj : ¬ IsAbsorbing (Q j) j) :
    Q i {y : PureJumpPath S | returnTime j y.1 < ⊤}
      = (chainClockLaw α (Measure.dirac i)) {p | hitTime j p.1 < ⊤} := by
  classical
  let hfin : α.IsPointwiseFinite := (HasRateKernel_properties hα).1
  let P : Measure ((ℕ → S) × (ℕ → ℝ)) := chainClockLaw α (Measure.dirac i)
  have _ : IsProbabilityMeasure P := by
    unfold P chainClockLaw
    infer_instance
  have hspec := HasRateKernel_jumpKernel_spec hα hQ j
  have hαuniv : α j Set.univ = holdingRate (Q j) := hspec.1
  have hhc := hasLaw_jumpTime_one hQ hj
  have hj0 : α j Set.univ ≠ 0 := by rw [hαuniv]; exact ne_of_gt hhc.1
  have hself : ∀ x, α x {x} = 0 := (HasRateKernel_properties hα).2.1
  have hκjj : α.jumpKernel j {j} = 0 := by
    have hjump : α.jumpKernel j = (α j Set.univ)⁻¹ • α j := by
      dsimp [Kernel.jumpKernel]
      simp [hαuniv, ne_of_gt hhc.1, ne_of_lt hhc.2.1]
    rw [hjump, Measure.smul_apply, smul_eq_mul, hself j, mul_zero]
  have hgood_base : ∀ᵐ p ∂P, p ∈ clockGood α ∧ p.1 0 = i ∧
      (∀ k, α (p.1 k) Set.univ = 0 → p.1 (k + 1) = p.1 k) := by
    filter_upwards [ae_clockGood_prob ⟨μ, hα⟩ (ν := Measure.dirac i),
      ae_chainClockLaw_fst_zero α i, ae_absorbing_chainClockLaw (α := α) (i := i)]
      with p hp0 hp1 hp2
    exact ⟨hp0, hp1, hp2⟩
  have hgood : ∀ᵐ p ∂P, p ∈ clockGood α ∧ p.1 0 = i ∧
      (i = j → p.1 1 ≠ j) ∧
      (∀ k, α (p.1 k) Set.univ = 0 → p.1 (k + 1) = p.1 k) := by
    by_cases hij : i = j
    · subst hij
      filter_upwards [hgood_base, ae_chainClockLaw_fst_one_ne α hκjj] with p hp hp1
      exact ⟨hp.1, hp.2.1, fun _ => hp1, hp.2.2⟩
    · filter_upwards [hgood_base] with p hp
      exact ⟨hp.1, hp.2.1, fun h => absurd h hij, hp.2.2⟩
  have hmap := map_clockPathPure_eq_Q hQ hα i j
  have hset_meas : MeasurableSet {y : PureJumpPath S | returnTime j y.1 < ⊤} := by
    have hH : Measurable fun y : PureJumpPath S => returnTime j y.1 :=
      measurable_returnTime_process j
    have hIio : MeasurableSet {x : WithTop ℝ≥0 | x < ⊤} := by
      have hset : {x : WithTop ℝ≥0 | x < ⊤} = ({⊤} : Set (WithTop ℝ≥0))ᶜ := by
        ext x
        simp [lt_top_iff_ne_top]
      rw [hset]
      exact (measurableSet_singleton ⊤).compl
    exact hH hIio
  have hpure_meas : Measurable (clockPathPure α hfin j) := measurable_clockPathPure hfin j
  have heq : {p : (ℕ → S) × (ℕ → ℝ) | returnTime j (clockPathPure α hfin j p).1 < ⊤} =ᵐ[P]
      {p : (ℕ → S) × (ℕ → ℝ) | hitTime j p.1 < ⊤} := by
    filter_upwards [hgood] with p hg
    obtain ⟨hcg, h0, hy1, habs⟩ := hg
    have hτ : Tendsto (holdingSum α p.1 p.2) atTop (𝓝 ∞) :=
      (tendsto_holdingSum_iff_tsum α p.1 p.2).2 hcg.1
    have hcp : (clockPathPure α hfin j p).1 = fun t : ℝ≥0 => clockPath α p.1 p.2 t := by
      rw [clockPathPure, dite_eq_left hcg]
    rw [hcp]
    apply propext
    constructor
    · intro hlt
      by_contra htop
      have hN : hitTime j p.1 = ⊤ := by simpa using htop
      have hrt := returnTime_clockPath_top hfin hj0 h0 hcg.2 hτ hy1 hN
      rw [hrt] at hlt
      exact lt_irrefl _ hlt
    · intro hlt
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_of_lt hlt)
      have hrt := returnTime_clockPath_finite hfin hj0 h0 hcg.2 hτ habs hy1 hn.symm
      rw [hrt]
      exact WithTop.coe_lt_top _
  calc
    Q i {y : PureJumpPath S | returnTime j y.1 < ⊤}
        = P ((clockPathPure α hfin j) ⁻¹' {y : PureJumpPath S | returnTime j y.1 < ⊤}) := by
            rw [← hmap, Measure.map_apply hpure_meas hset_meas]
    _ = P {p | returnTime j (clockPathPure α hfin j p).1 < ⊤} := rfl
    _ = P {p | hitTime j p.1 < ⊤} := measure_congr heq

private lemma lintegral_returnTime_eq_clockPath {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    {α : Kernel S S} (hQ : IsPureJumpFamily μ Q) (hα : HasRateKernel μ α) {j : S}
    (_hj : ¬ IsAbsorbing (Q j) j) :
    ∫⁻ y : PureJumpPath S, timeToENNReal (returnTime j y.1) ∂(Q j)
      = ∫⁻ p : (ℕ → S) × (ℕ → ℝ),
          timeToENNReal (returnTime j (fun t : ℝ≥0 => clockPath α p.1 p.2 t))
            ∂(chainClockLaw α (Measure.dirac j)) := by
  classical
  let hfin : α.IsPointwiseFinite := (HasRateKernel_properties hα).1
  let P : Measure ((ℕ → S) × (ℕ → ℝ)) := chainClockLaw α (Measure.dirac j)
  have _ : IsProbabilityMeasure P := by
    unfold P chainClockLaw
    infer_instance
  have hpur : Measurable (clockPathPure α hfin j) := measurable_clockPathPure hfin j
  have hH : Measurable fun y : PureJumpPath S => timeToENNReal (returnTime j y.1) :=
    measurable_timeToENNReal.comp (measurable_returnTime_process j)
  have hmap := map_clockPathPure_eq_Q hQ hα j j
  have hgood_ae : ∀ᵐ p ∂P, p ∈ clockGood α :=
    ae_clockGood_prob ⟨μ, hα⟩ (ν := Measure.dirac j)
  calc
    ∫⁻ y, timeToENNReal (returnTime j y.1) ∂(Q j)
        = ∫⁻ y, timeToENNReal (returnTime j y.1) ∂(P.map (clockPathPure α hfin j)) := by rw [hmap]
    _ = ∫⁻ p, timeToENNReal (returnTime j (clockPathPure α hfin j p).1) ∂P := by
          rw [lintegral_map hH hpur]
    _ = ∫⁻ p, timeToENNReal (returnTime j (fun t : ℝ≥0 => clockPath α p.1 p.2 t)) ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hgood_ae] with p hp
          have hcp : (clockPathPure α hfin j p).1 = fun t : ℝ≥0 => clockPath α p.1 p.2 t := by
            rw [clockPathPure, dite_eq_left hp]
          rw [hcp]

/-! ### Limits as the Laplace parameter tends to zero -/

private noncomputable def lamSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma lamSeq_pos (n : ℕ) : 0 < lamSeq n := by
  unfold lamSeq
  positivity

private lemma lamSeq_antitone : Antitone lamSeq := by
  intro m n hmn
  unfold lamSeq
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right hmn 1

private lemma lamSeq_tendsto_zero : Tendsto lamSeq atTop (𝓝 0) := by
  unfold lamSeq
  exact tendsto_one_div_add_atTop_nhds_zero_nat

private lemma lamSeq_tendsto_nhdsGT : Tendsto lamSeq atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨lamSeq_tendsto_zero, Eventually.of_forall lamSeq_pos⟩

private lemma expNegENN_le_one {lam : ℝ} (hlam : 0 < lam) (a : ℝ≥0∞) :
    expNegENN lam a ≤ 1 := by
  classical
  unfold expNegENN
  split_ifs with ha
  · exact zero_le
  · rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_one_iff]
    have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
    nlinarith

private lemma phiLaplace_le_one {S : Type*} [MeasurableSpace S] {α : Kernel S S} {j : S}
    {lam : ℝ} (hlam : 0 < lam) (p : (ℕ → S) × (ℕ → ℝ)) :
    phiLaplace α j lam p ≤ 1 := by
  classical
  unfold phiLaplace
  split_ifs with htop
  · exact zero_le
  · exact expNegENN_le_one hlam _

private lemma tendsto_phiLaplace_lamSeq {S : Type*} [MeasurableSpace S]
    {α : Kernel S S} {j : S} {p : (ℕ → S) × (ℕ → ℝ)}
    (hfinT : hitTime j p.1 < ⊤ → holdingSum α p.1 p.2 (hitTime j p.1).toNat ≠ ∞) :
    Tendsto (fun n : ℕ => phiLaplace α j (lamSeq n) p) atTop
      (𝓝 (if hitTime j p.1 < ⊤ then (1 : ℝ≥0∞) else 0)) := by
  classical
  by_cases htop : hitTime j p.1 = ⊤
  · have hnot : ¬ hitTime j p.1 < ⊤ := by rw [htop]; simp
    simp only [phiLaplace, htop, ↓reduceIte]
    exact tendsto_const_nhds
  · have hlt : hitTime j p.1 < ⊤ := lt_of_le_of_ne le_top htop
    have hne_top := hfinT hlt
    let a : ℝ≥0∞ := holdingSum α p.1 p.2 (hitTime j p.1).toNat
    have hfun : (fun n : ℕ => phiLaplace α j (lamSeq n) p) =
        fun n => ENNReal.ofReal (Real.exp (-(lamSeq n) * a.toReal)) := by
      funext n
      simp [phiLaplace, htop, expNegENN, a, hne_top]
    rw [hfun]
    simp only [hlt, ↓reduceIte]
    have hc : Tendsto (fun n : ℕ => Real.exp (-(lamSeq n) * a.toReal)) atTop (𝓝 1) := by
      have harg : Tendsto (fun n : ℕ => -(lamSeq n) * a.toReal) atTop (𝓝 0) := by
        simpa using (lamSeq_tendsto_zero.neg.mul_const a.toReal)
      have h := (Real.continuous_exp.tendsto 0).comp harg
      simpa [Function.comp_def] using h
    have hof : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-(lamSeq n) * a.toReal)))
        atTop (𝓝 (ENNReal.ofReal 1)) :=
      (ENNReal.continuous_ofReal.tendsto 1).comp hc
    simpa using hof

private lemma tendsto_phiInt_lamSeq {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    {α : Kernel S S} (hQ : IsPureJumpFamily μ Q) (hα : HasRateKernel μ α) {i j : S}
    (hj : ¬ IsAbsorbing (Q j) j) :
    Tendsto (fun n : ℕ => phiInt α j (lamSeq n) (Measure.dirac i)) atTop
      (𝓝 ((chainClockLaw α (Measure.dirac i)) {p | hitTime j p.1 < ⊤})) := by
  classical
  let P : Measure ((ℕ → S) × (ℕ → ℝ)) := chainClockLaw α (Measure.dirac i)
  have _ : IsProbabilityMeasure P := by
    unfold P chainClockLaw
    infer_instance
  have hspec := HasRateKernel_jumpKernel_spec hα hQ j
  have hαuniv : α j Set.univ = holdingRate (Q j) := hspec.1
  have hhc := hasLaw_jumpTime_one hQ hj
  have hj0 : α j Set.univ ≠ 0 := by rw [hαuniv]; exact ne_of_gt hhc.1
  have hself : ∀ x, α x {x} = 0 := (HasRateKernel_properties hα).2.1
  have hκjj : α.jumpKernel j {j} = 0 := by
    have hjump : α.jumpKernel j = (α j Set.univ)⁻¹ • α j := by
      dsimp [Kernel.jumpKernel]
      simp [hαuniv, ne_of_gt hhc.1, ne_of_lt hhc.2.1]
    rw [hjump, Measure.smul_apply, smul_eq_mul, hself j, mul_zero]
  have hgood_base : ∀ᵐ p ∂P, p ∈ clockGood α ∧ p.1 0 = i ∧
      (∀ k, α (p.1 k) Set.univ = 0 → p.1 (k + 1) = p.1 k) := by
    filter_upwards [ae_clockGood_prob ⟨μ, hα⟩ (ν := Measure.dirac i),
      ae_chainClockLaw_fst_zero α i, ae_absorbing_chainClockLaw (α := α) (i := i)]
      with p hp0 hp1 hp2
    exact ⟨hp0, hp1, hp2⟩
  have hgood : ∀ᵐ p ∂P, p ∈ clockGood α ∧ p.1 0 = i ∧
      (i = j → p.1 1 ≠ j) ∧
      (∀ k, α (p.1 k) Set.univ = 0 → p.1 (k + 1) = p.1 k) := by
    by_cases hij : i = j
    · subst hij
      filter_upwards [hgood_base, ae_chainClockLaw_fst_one_ne α hκjj] with p hp hp1
      exact ⟨hp.1, hp.2.1, fun _ => hp1, hp.2.2⟩
    · filter_upwards [hgood_base] with p hp
      exact ⟨hp.1, hp.2.1, fun h => absurd h hij, hp.2.2⟩
  have hmono : ∀ᵐ p ∂P, Monotone fun n : ℕ => phiLaplace α j (lamSeq n) p := by
    filter_upwards [hgood] with p hp
    obtain ⟨hcg, h0, _, habs⟩ := hp
    by_cases htop : hitTime j p.1 = ⊤
    · have hz : ∀ k : ℕ, phiLaplace α j (lamSeq k) p = 0 := by
        intro k; simp [phiLaplace, htop]
      intro m n hmn
      change phiLaplace α j (lamSeq m) p ≤ phiLaplace α j (lamSeq n) p
      rw [hz m, hz n]
    · let a : ℝ≥0∞ := holdingSum α p.1 p.2 (hitTime j p.1).toNat
      have hne : a ≠ ∞ := by
        have hlt : hitTime j p.1 < ⊤ := lt_of_le_of_ne le_top htop
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_of_lt hlt)
        have hm' : (hitTime j p.1).toNat = m := by
          rw [← hm, ENat.toNat_natCast]
        have h := holdingSum_ne_top_of_hitTime (g := p.2) hj0 h0 habs hm.symm
        simpa [a, hm'] using h
      have hfun : ∀ k : ℕ, phiLaplace α j (lamSeq k) p =
          ENNReal.ofReal (Real.exp (-(lamSeq k) * a.toReal)) := by
        intro k
        simp [phiLaplace, htop, expNegENN, a, hne]
      intro m n hmn
      change phiLaplace α j (lamSeq m) p ≤ phiLaplace α j (lamSeq n) p
      rw [hfun m, hfun n]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hle : lamSeq n ≤ lamSeq m := lamSeq_antitone hmn
      have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
      nlinarith
  have htend : ∀ᵐ p ∂P, Tendsto (fun n : ℕ => phiLaplace α j (lamSeq n) p) atTop
      (𝓝 (if hitTime j p.1 < ⊤ then (1 : ℝ≥0∞) else 0)) := by
    filter_upwards [hgood] with p hp
    obtain ⟨hcg, h0, _, habs⟩ := hp
    have hfinT : hitTime j p.1 < ⊤ →
        holdingSum α p.1 p.2 (hitTime j p.1).toNat ≠ ∞ := by
      intro hlt
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_of_lt hlt)
      have hm' : (hitTime j p.1).toNat = m := by
        rw [← hm, ENat.toNat_natCast]
      have h := holdingSum_ne_top_of_hitTime (g := p.2) hj0 h0 habs hm.symm
      simpa [hm'] using h
    exact tendsto_phiLaplace_lamSeq hfinT
  have hlim := MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone
    (μ := P) (f := fun n p => phiLaplace α j (lamSeq n) p)
    (F := fun p => if hitTime j p.1 < ⊤ then (1 : ℝ≥0∞) else 0)
    (fun n => (measurable_phiLaplace (lamSeq n)).aemeasurable) hmono htend
  have hset : MeasurableSet {p : (ℕ → S) × (ℕ → ℝ) | hitTime j p.1 < ⊤} := by
    have hH : Measurable fun p : (ℕ → S) × (ℕ → ℝ) => hitTime j p.1 :=
      (measurable_hitTime j).comp measurable_fst
    have hIio : MeasurableSet {x : ℕ∞ | x < ⊤} := by
      have hset' : {x : ℕ∞ | x < ⊤} = ({⊤} : Set ℕ∞)ᶜ := by
        ext x; simp [lt_top_iff_ne_top]
      rw [hset']
      exact (measurableSet_singleton ⊤).compl
    exact hH hIio
  have hFint : ∫⁻ p, (if hitTime j p.1 < ⊤ then (1 : ℝ≥0∞) else 0) ∂P =
      P {p | hitTime j p.1 < ⊤} := by
    have hfun : (fun p : (ℕ → S) × (ℕ → ℝ) =>
        if hitTime j p.1 < ⊤ then (1 : ℝ≥0∞) else 0) =
        ({p | hitTime j p.1 < ⊤}.indicator (fun _ => (1 : ℝ≥0∞))) := by
      funext p
      by_cases h : hitTime j p.1 < ⊤ <;> simp [Set.indicator, h]
    rw [hfun, lintegral_indicator_const hset (1 : ℝ≥0∞)]
    simp
  rw [← hFint]
  exact hlim

/-! ### The renormalized return-time weights -/

private lemma expNegTime_le_one {lam : ℝ} (hlam : 0 < lam) (t : ℝ≥0) :
    expNegTime lam t ≤ 1 := by
  unfold expNegTime
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_one_iff]
  have ht : 0 ≤ (t : ℝ) := t.coe_nonneg
  nlinarith

private lemma expNegReturn_le_one {lam : ℝ} (hlam : 0 < lam) (τ : WithTop ℝ≥0) :
    expNegReturn lam τ ≤ 1 := by
  classical
  unfold expNegReturn
  split_ifs with htop
  · exact zero_le
  · exact expNegTime_le_one hlam _

private noncomputable def retWeight (lam : ℝ) (τ : WithTop ℝ≥0) : ℝ≥0∞ :=
  (1 - expNegReturn lam τ) / ENNReal.ofReal lam

private lemma retWeight_top {lam : ℝ} (hlam : 0 < lam) :
    retWeight lam ⊤ = ENNReal.ofReal (1 / lam) := by
  classical
  unfold retWeight expNegReturn
  simp only [↓reduceIte, tsub_zero]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos hlam]

private lemma retWeight_coe {lam : ℝ} (hlam : 0 < lam) (t : ℝ≥0) :
    retWeight lam (t : WithTop ℝ≥0) = ENNReal.ofReal ((1 - Real.exp (-lam * (t : ℝ))) / lam) := by
  classical
  unfold retWeight expNegReturn expNegTime
  simp only [WithTop.coe_ne_top, ↓reduceIte, WithTop.untopD_coe]
  rw [← ENNReal.ofReal_one]
  rw [← ENNReal.ofReal_sub 1 (le_of_lt (Real.exp_pos _))]
  rw [← ENNReal.ofReal_div_of_pos hlam]

private lemma one_sub_exp_neg_div_antitone {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hyx : y ≤ x) :
    (1 - Real.exp (-x)) / x ≤ (1 - Real.exp (-y)) / y := by
  rw [div_le_div_iff₀ hx hy]
  have h_exp_y : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
  have h1 : y * Real.exp (-y) ≤ 1 - Real.exp (-y) := by
    have h := mul_le_mul_of_nonneg_right h_exp_y (le_of_lt (Real.exp_pos (-y)))
    have h' : (y + 1) * Real.exp (-y) ≤ 1 := by
      simpa [← Real.exp_add] using h
    nlinarith
  have h2 : Real.exp (-y) - Real.exp (-x) ≤ (x - y) * Real.exp (-y) := by
    have hle : 1 - Real.exp (-(x - y)) ≤ x - y := by
      have := Real.one_sub_le_exp_neg (x - y)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos (-y)))
    have heq : Real.exp (-y) * (1 - Real.exp (-(x - y))) = Real.exp (-y) - Real.exp (-x) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2
      ring
    rw [mul_comm (1 - Real.exp (-(x - y))) (Real.exp (-y))] at hmul
    rwa [heq] at hmul
  have h3 : 0 ≤ (x - y) * (1 - Real.exp (-y)) - y * (Real.exp (-y) - Real.exp (-x)) := by
    have hxy : 0 ≤ x - y := sub_nonneg.2 hyx
    have hmul1 : (x - y) * (y * Real.exp (-y)) ≤ (x - y) * (1 - Real.exp (-y)) :=
      mul_le_mul_of_nonneg_left h1 hxy
    have hmul2 : y * (Real.exp (-y) - Real.exp (-x)) ≤ y * ((x - y) * Real.exp (-y)) :=
      mul_le_mul_of_nonneg_left h2 (le_of_lt hy)
    nlinarith
  nlinarith

private lemma one_sub_exp_neg_mul_div_monotone {c lam1 lam2 : ℝ} (hc : 0 ≤ c)
    (hl1 : 0 < lam1) (hl2 : 0 < lam2) (hle : lam2 ≤ lam1) :
    (1 - Real.exp (-lam1 * c)) / lam1 ≤ (1 - Real.exp (-lam2 * c)) / lam2 := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp
  · have hx : 0 < lam1 * c := mul_pos hl1 hcpos
    have hy : 0 < lam2 * c := mul_pos hl2 hcpos
    have hyx : lam2 * c ≤ lam1 * c := mul_le_mul_of_nonneg_right hle hcpos.le
    have h := one_sub_exp_neg_div_antitone hx hy hyx
    have h' := mul_le_mul_of_nonneg_left h hcpos.le
    have e1 : c * ((1 - Real.exp (-(lam1 * c))) / (lam1 * c)) =
        (1 - Real.exp (-lam1 * c)) / lam1 := by
      field_simp [hl1.ne', hcpos.ne']
    have e2 : c * ((1 - Real.exp (-(lam2 * c))) / (lam2 * c)) =
        (1 - Real.exp (-lam2 * c)) / lam2 := by
      field_simp [hl2.ne', hcpos.ne']
    rw [e1, e2] at h'
    exact h'

private lemma tendsto_one_sub_exp_neg_div_lamSeq {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (1 - Real.exp (-lamSeq n * t)) / lamSeq n) atTop (𝓝 t) := by
  rcases ht.eq_or_lt with rfl | htpos
  · have hz : (fun n : ℕ => (1 - Real.exp (-lamSeq n * (0 : ℝ))) / lamSeq n) = fun _ => 0 := by
      funext n
      simp
    rw [hz]
    exact tendsto_const_nhds
  · have hlin : HasDerivAt (fun s : ℝ => (-t) * s) (-t) (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-t)
    have hcomp : HasDerivAt (fun s : ℝ => Real.exp ((-t) * s))
        (Real.exp ((-t) * 0) * (-t)) (0 : ℝ) :=
      (Real.hasDerivAt_exp ((-t) * 0)).comp (0 : ℝ) hlin
    have hslope := hcomp.tendsto_slope_zero_right
    have hslope' : Tendsto (fun s : ℝ => (Real.exp ((-t) * s) - 1) / s)
        (𝓝[>] 0) (𝓝 (-t)) := by
      simpa [slope, div_eq_mul_inv, mul_comm] using hslope
    have hneg : Tendsto (fun s : ℝ => -((Real.exp ((-t) * s) - 1) / s)) (𝓝[>] 0) (𝓝 t) := by
      have := hslope'.neg
      simpa using this
    have hmain : Tendsto (fun s : ℝ => (1 - Real.exp (-s * t)) / s) (𝓝[>] 0) (𝓝 t) := by
      have hev : (fun s : ℝ => -((Real.exp ((-t) * s) - 1) / s)) =ᶠ[𝓝[>] 0]
          fun s : ℝ => (1 - Real.exp (-s * t)) / s := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hsne : s ≠ 0 := hs.ne'
        have harg : (-t) * s = -s * t := by ring
        rw [harg]
        field_simp [hsne]
        ring
      exact hneg.congr' hev
    exact hmain.comp lamSeq_tendsto_nhdsGT

private lemma monotone_retWeight_lamSeq (τ : WithTop ℝ≥0) :
    Monotone fun n : ℕ => retWeight (lamSeq n) τ := by
  cases τ with
  | top =>
    intro m n hmn
    change retWeight (lamSeq m) ⊤ ≤ retWeight (lamSeq n) ⊤
    rw [retWeight_top (lamSeq_pos m), retWeight_top (lamSeq_pos n)]
    apply ENNReal.ofReal_le_ofReal
    exact one_div_le_one_div_of_le (lamSeq_pos n) (lamSeq_antitone hmn)
  | coe t =>
    intro m n hmn
    change retWeight (lamSeq m) (t : WithTop ℝ≥0) ≤ retWeight (lamSeq n) (t : WithTop ℝ≥0)
    rw [retWeight_coe (lamSeq_pos m), retWeight_coe (lamSeq_pos n)]
    apply ENNReal.ofReal_le_ofReal
    exact one_sub_exp_neg_mul_div_monotone t.coe_nonneg (lamSeq_pos m) (lamSeq_pos n)
      (lamSeq_antitone hmn)

private lemma tendsto_retWeight_lamSeq (τ : WithTop ℝ≥0) :
    Tendsto (fun n : ℕ => retWeight (lamSeq n) τ) atTop (𝓝 (timeToENNReal τ)) := by
  cases τ with
  | top =>
    have heq : ∀ n : ℕ, retWeight (lamSeq n) ⊤ = ENNReal.ofReal ((n : ℝ) + 1) := by
      intro n
      rw [retWeight_top (lamSeq_pos n)]
      congr 1
      unfold lamSeq
      field_simp
    have harg : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
      refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
      linarith
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ) + 1)) atTop (𝓝 ∞) :=
      ENNReal.tendsto_ofReal_atTop.comp harg
    rw [show timeToENNReal (⊤ : WithTop ℝ≥0) = ∞ from rfl]
    simpa [heq] using hlim
  | coe t =>
    have heq : ∀ n : ℕ, retWeight (lamSeq n) (t : WithTop ℝ≥0) =
        ENNReal.ofReal ((1 - Real.exp (-lamSeq n * (t : ℝ))) / lamSeq n) :=
      fun n => retWeight_coe (lamSeq_pos n) t
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 - Real.exp (-lamSeq n * (t : ℝ))) / lamSeq n))
        atTop (𝓝 (ENNReal.ofReal (t : ℝ))) :=
      (ENNReal.continuous_ofReal.tendsto (t : ℝ)).comp (tendsto_one_sub_exp_neg_div_lamSeq t.coe_nonneg)
    have htarget : timeToENNReal (t : WithTop ℝ≥0) = ENNReal.ofReal (t : ℝ) := by
      change (t : ℝ≥0∞) = ENNReal.ofReal (t : ℝ)
      rw [ENNReal.ofReal_coe_nnreal]
    rw [htarget]
    refine hlim.congr' ?_
    exact Eventually.of_forall fun n => (heq n).symm

private lemma one_sub_phiLaplace_div_eq_retWeight {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {α : Kernel S S} {j i : S}
    (hj0 : α j Set.univ ≠ 0) (hfin : α.IsPointwiseFinite) {p : (ℕ → S) × (ℕ → ℝ)}
    (hcg : p ∈ clockGood α) (h0 : p.1 0 = i)
    (habs : ∀ k, α (p.1 k) Set.univ = 0 → p.1 (k + 1) = p.1 k)
    (hy1 : i = j → p.1 1 ≠ j) (lam : ℝ) :
    (1 - phiLaplace α j lam p) / ENNReal.ofReal lam
      = retWeight lam (returnTime j (fun t : ℝ≥0 => clockPath α p.1 p.2 t)) := by
  classical
  have hτ : Tendsto (holdingSum α p.1 p.2) atTop (𝓝 ∞) :=
    (tendsto_holdingSum_iff_tsum α p.1 p.2).2 hcg.1
  by_cases htop : hitTime j p.1 = ⊤
  · have hrt := returnTime_clockPath_top hfin hj0 h0 hcg.2 hτ hy1 htop
    simp [phiLaplace, retWeight, expNegReturn, htop, hrt]
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
    let a : ℝ≥0∞ := holdingSum α p.1 p.2 n
    have hne : a ≠ ∞ := by
      have h := holdingSum_ne_top_of_hitTime (g := p.2) hj0 h0 habs hn.symm
      simpa [a] using h
    have hrt := returnTime_clockPath_finite hfin hj0 h0 hcg.2 hτ habs hy1 hn.symm
    have hn' : (hitTime j p.1).toNat = n := by
      rw [← hn, ENat.toNat_natCast]
    have hphi : phiLaplace α j lam p = expNegENN lam a := by
      simp [phiLaplace, htop, a, hn']
    have her : expNegReturn lam (returnTime j (fun t : ℝ≥0 => clockPath α p.1 p.2 t)) =
        expNegENN lam a := by
      rw [hrt]
      change expNegReturn lam ((a.toNNReal : ℝ≥0) : WithTop ℝ≥0) = expNegENN lam a
      simp only [expNegReturn, WithTop.coe_ne_top, ↓reduceIte, WithTop.untopD_coe,
        expNegENN, expNegTime, hne]
      rfl
    rw [hphi, retWeight, her]

private lemma tendsto_one_sub_phiInt_div_lamSeq {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    {α : Kernel S S} (hQ : IsPureJumpFamily μ Q) (hα : HasRateKernel μ α) {j : S}
    (hj : ¬ IsAbsorbing (Q j) j) :
    Tendsto (fun n : ℕ => (1 - phiInt α j (lamSeq n) (Measure.dirac j)) /
        ENNReal.ofReal (lamSeq n)) atTop
      (𝓝 (∫⁻ p : (ℕ → S) × (ℕ → ℝ),
        timeToENNReal (returnTime j (fun t : ℝ≥0 => clockPath α p.1 p.2 t))
          ∂(chainClockLaw α (Measure.dirac j)))) := by
  classical
  let hfin : α.IsPointwiseFinite := (HasRateKernel_properties hα).1
  let P : Measure ((ℕ → S) × (ℕ → ℝ)) := chainClockLaw α (Measure.dirac j)
  have _ : IsProbabilityMeasure P := by
    unfold P chainClockLaw
    infer_instance
  have hspec := HasRateKernel_jumpKernel_spec hα hQ j
  have hαuniv : α j Set.univ = holdingRate (Q j) := hspec.1
  have hhc := hasLaw_jumpTime_one hQ hj
  have hj0 : α j Set.univ ≠ 0 := by rw [hαuniv]; exact ne_of_gt hhc.1
  have hself : ∀ x, α x {x} = 0 := (HasRateKernel_properties hα).2.1
  have hκjj : α.jumpKernel j {j} = 0 := by
    have hjump : α.jumpKernel j = (α j Set.univ)⁻¹ • α j := by
      dsimp [Kernel.jumpKernel]
      simp [hαuniv, ne_of_gt hhc.1, ne_of_lt hhc.2.1]
    rw [hjump, Measure.smul_apply, smul_eq_mul, hself j, mul_zero]
  have hgood : ∀ᵐ p ∂P, p ∈ clockGood α ∧ p.1 0 = j ∧ p.1 1 ≠ j ∧
      (∀ k, α (p.1 k) Set.univ = 0 → p.1 (k + 1) = p.1 k) := by
    filter_upwards [ae_clockGood_prob ⟨μ, hα⟩ (ν := Measure.dirac j),
      ae_chainClockLaw_fst_zero α j, ae_chainClockLaw_fst_one_ne α hκjj,
      ae_absorbing_chainClockLaw (α := α) (i := j)] with p hp0 hp1 hp2 hp3
    exact ⟨hp0, hp1, hp2, hp3⟩
  let f : ℕ → (ℕ → S) × (ℕ → ℝ) → ℝ≥0∞ :=
    fun n p => (1 - phiLaplace α j (lamSeq n) p) / ENNReal.ofReal (lamSeq n)
  have hf_meas : ∀ n : ℕ, Measurable (f n) := by
    intro n
    have h2 : Measurable fun p : (ℕ → S) × (ℕ → ℝ) =>
        (1 - phiLaplace α j (lamSeq n) p) / ENNReal.ofReal (lamSeq n) :=
      ((measurable_const (a := (1 : ℝ≥0∞))).sub
        (measurable_phiLaplace (S := S) (α := α) (j := j) (lam := lamSeq n))).div_const _
    simpa [f] using h2
  have hdiv : ∀ n : ℕ,
      (1 - phiInt α j (lamSeq n) (Measure.dirac j)) / ENNReal.ofReal (lamSeq n)
        = ∫⁻ p, f n p ∂P := by
    intro n
    have hphi_meas := measurable_phiLaplace (S := S) (α := α) (j := j) (lam := lamSeq n)
    have hphi_le : ∫⁻ p, phiLaplace α j (lamSeq n) p ∂P ≤ 1 := by
      calc ∫⁻ p, phiLaplace α j (lamSeq n) p ∂P
          ≤ ∫⁻ p, (1 : ℝ≥0∞) ∂P := lintegral_mono fun p => phiLaplace_le_one (lamSeq_pos n) p
        _ = 1 := by simp
    have hphi_fin : ∫⁻ p, phiLaplace α j (lamSeq n) p ∂P ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top hphi_le
    have hsub := lintegral_sub (μ := P) (f := fun _ => (1 : ℝ≥0∞))
      (g := fun p => phiLaplace α j (lamSeq n) p) hphi_meas hphi_fin
      (ae_of_all _ fun p => phiLaplace_le_one (lamSeq_pos n) p)
    have hsub' : ∫⁻ p, (1 - phiLaplace α j (lamSeq n) p) ∂P =
        1 - phiInt α j (lamSeq n) (Measure.dirac j) := by
      simpa [phiInt, P] using hsub
    have hf_sub : Measurable fun p : (ℕ → S) × (ℕ → ℝ) =>
        (1 - phiLaplace α j (lamSeq n) p) := measurable_const.sub hphi_meas
    calc
      (1 - phiInt α j (lamSeq n) (Measure.dirac j)) / ENNReal.ofReal (lamSeq n)
          = (∫⁻ p, (1 - phiLaplace α j (lamSeq n) p) ∂P) *
              (ENNReal.ofReal (lamSeq n))⁻¹ := by rw [hsub', div_eq_mul_inv]
      _ = ∫⁻ p, (1 - phiLaplace α j (lamSeq n) p) *
              (ENNReal.ofReal (lamSeq n))⁻¹ ∂P :=
            (lintegral_mul_const _ hf_sub).symm
      _ = ∫⁻ p, f n p ∂P := by
            simp [f, div_eq_mul_inv]
  have hmono : ∀ᵐ p ∂P, Monotone fun n : ℕ => f n p := by
    filter_upwards [hgood] with p hp
    obtain ⟨hcg, h0, hy1, habs⟩ := hp
    intro m n hmn
    change (1 - phiLaplace α j (lamSeq m) p) / ENNReal.ofReal (lamSeq m) ≤
      (1 - phiLaplace α j (lamSeq n) p) / ENNReal.ofReal (lamSeq n)
    rw [one_sub_phiLaplace_div_eq_retWeight hj0 hfin hcg h0 habs (fun _ => hy1) (lamSeq m),
        one_sub_phiLaplace_div_eq_retWeight hj0 hfin hcg h0 habs (fun _ => hy1) (lamSeq n)]
    exact monotone_retWeight_lamSeq (returnTime j (fun t : ℝ≥0 => clockPath α p.1 p.2 t)) hmn
  have htend : ∀ᵐ p ∂P, Tendsto (fun n : ℕ => f n p) atTop
      (𝓝 (timeToENNReal (returnTime j (fun t : ℝ≥0 => clockPath α p.1 p.2 t)))) := by
    filter_upwards [hgood] with p hp
    obtain ⟨hcg, h0, hy1, habs⟩ := hp
    have heq : (fun n : ℕ => f n p) = fun n : ℕ =>
        retWeight (lamSeq n) (returnTime j (fun t : ℝ≥0 => clockPath α p.1 p.2 t)) := by
      funext n
      exact one_sub_phiLaplace_div_eq_retWeight hj0 hfin hcg h0 habs (fun _ => hy1) (lamSeq n)
    rw [heq]
    exact tendsto_retWeight_lamSeq _
  have hlim := MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone
    (μ := P) (f := f)
    (F := fun p : (ℕ → S) × (ℕ → ℝ) =>
      timeToENNReal (returnTime j (fun t : ℝ≥0 => clockPath α p.1 p.2 t)))
    (fun n => (hf_meas n).aemeasurable) hmono htend
  refine hlim.congr' ?_
  exact Eventually.of_forall fun n => (hdiv n).symm

private lemma occInt_eq_expNeg_mu {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    {α : Kernel S S} (hQ : IsPureJumpFamily μ Q) (hα : HasRateKernel μ α) (i j : S) (lam : ℝ) :
    occInt α j lam (Measure.dirac i) =
      ∫⁻ t : ℝ≥0, expNegTime lam t * μ t i {j} ∂lebesgueNNReal := by
  classical
  let P : Measure ((ℕ → S) × (ℕ → ℝ)) := chainClockLaw α (Measure.dirac i)
  have _ : IsProbabilityMeasure P := by
    unfold P chainClockLaw
    infer_instance
  calc
    occInt α j lam (Measure.dirac i)
        = ∫⁻ p, occLaplace α lam j p ∂P := by
            unfold occInt
            refine lintegral_congr_ae ?_
            filter_upwards [ae_clockGood_prob ⟨μ, hα⟩ (ν := Measure.dirac i)] with p hp
            exact (occLaplace_eq_occLaplaceMeas_of_good (α := α) (j := j) (lam := lam) hp).symm
    _ = ∫⁻ t : ℝ≥0, expNegTime lam t * μ t i {j} ∂lebesgueNNReal :=
          occLaplace_lintegral_eq hQ hα i j lam

set_option linter.style.haveILetI false in
private lemma occInt_le_inv {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    {α : Kernel S S} (hQ : IsPureJumpFamily μ Q) (hα : HasRateKernel μ α) (i j : S)
    {lam : ℝ} (hlam : 0 < lam) :
    occInt α j lam (Measure.dirac i) ≤ ENNReal.ofReal lam⁻¹ := by
  rw [occInt_eq_expNeg_mu hQ hα i j lam]
  have hle : ∀ t : ℝ≥0, expNegTime lam t * μ t i {j} ≤ expNegTime lam t := by
    intro t
    haveI : IsMarkovKernel (μ t) := by
      have h := (hQ.isPathLaw i).hasTransitionKernels.isMarkovKernel (show (0 : ℝ≥0) ≤ t from zero_le)
      simpa using h
    have hμ : μ t i {j} ≤ 1 := by
      calc μ t i {j} ≤ μ t i Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := by rw [measure_univ]
    calc expNegTime lam t * μ t i {j} ≤ expNegTime lam t * 1 := by gcongr
      _ = expNegTime lam t := mul_one _
  calc
    ∫⁻ t : ℝ≥0, expNegTime lam t * μ t i {j} ∂lebesgueNNReal
        ≤ ∫⁻ t : ℝ≥0, expNegTime lam t ∂lebesgueNNReal := lintegral_mono hle
    _ = ENNReal.ofReal lam⁻¹ := by
          simpa [expNegTime] using lintegral_expNeg_mul_lebesgueNNReal lam hlam

private lemma phiInt_le_one {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {α : Kernel S S} {j : S} {lam : ℝ} (hlam : 0 < lam) (i : S) :
    phiInt α j lam (Measure.dirac i) ≤ 1 := by
  have _ : IsProbabilityMeasure (chainClockLaw α (Measure.dirac i)) := by
    unfold chainClockLaw
    infer_instance
  calc
    phiInt α j lam (Measure.dirac i)
        = ∫⁻ p, phiLaplace α j lam p ∂(chainClockLaw α (Measure.dirac i)) := rfl
    _ ≤ ∫⁻ p, (1 : ℝ≥0∞) ∂(chainClockLaw α (Measure.dirac i)) :=
          lintegral_mono fun p => phiLaplace_le_one hlam p
    _ = 1 := by simp

private lemma phiInt_le_hitTimeMeasure {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {α : Kernel S S} {j i : S} {lam : ℝ} (hlam : 0 < lam) :
    phiInt α j lam (Measure.dirac i)
      ≤ (chainClockLaw α (Measure.dirac i)) {p | hitTime j p.1 < ⊤} := by
  classical
  let P : Measure ((ℕ → S) × (ℕ → ℝ)) := chainClockLaw α (Measure.dirac i)
  have _ : IsProbabilityMeasure P := by
    unfold P chainClockLaw
    infer_instance
  have hmeas : Measurable fun p : (ℕ → S) × (ℕ → ℝ) => phiLaplace α j lam p :=
    measurable_phiLaplace lam
  have hset : MeasurableSet {p : (ℕ → S) × (ℕ → ℝ) | hitTime j p.1 < ⊤} := by
    have hH : Measurable fun p : (ℕ → S) × (ℕ → ℝ) => hitTime j p.1 :=
      (measurable_hitTime j).comp measurable_fst
    have hIio : MeasurableSet {x : ℕ∞ | x < ⊤} := by
      have hset' : {x : ℕ∞ | x < ⊤} = ({⊤} : Set ℕ∞)ᶜ := by
        ext x; simp [lt_top_iff_ne_top]
      rw [hset']
      exact (measurableSet_singleton ⊤).compl
    exact hH hIio
  calc
    phiInt α j lam (Measure.dirac i)
        = ∫⁻ p, phiLaplace α j lam p ∂P := rfl
    _ ≤ ∫⁻ p, ({p | hitTime j p.1 < ⊤}.indicator (fun _ => (1 : ℝ≥0∞))) p ∂P := by
          refine lintegral_mono fun p => ?_
          by_cases h : hitTime j p.1 < ⊤
          · rw [Set.indicator_of_mem (show p ∈ {p : (ℕ → S) × (ℕ → ℝ) | hitTime j p.1 < ⊤} from h)]
            exact phiLaplace_le_one hlam p
          · have htop : hitTime j p.1 = ⊤ := by
              by_contra hne
              exact h (lt_of_le_of_ne le_top hne)
            rw [Set.indicator_of_notMem (show p ∉ {p : (ℕ → S) × (ℕ → ℝ) | hitTime j p.1 < ⊤} from h)]
            simp [phiLaplace, htop]
    _ = P {p | hitTime j p.1 < ⊤} := by
          rw [lintegral_indicator_const hset (1 : ℝ≥0∞)]
          simp

private lemma tendsto_phiInt_toReal {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    {α : Kernel S S} (hQ : IsPureJumpFamily μ Q) (hα : HasRateKernel μ α) {i j : S}
    (hj : ¬ IsAbsorbing (Q j) j) :
    Tendsto (fun n : ℕ => (phiInt α j (lamSeq n) (Measure.dirac i)).toReal) atTop
      (𝓝 ((chainClockLaw α (Measure.dirac i)) {p | hitTime j p.1 < ⊤}).toReal) := by
  have _ : IsProbabilityMeasure (chainClockLaw α (Measure.dirac i)) := by
    unfold chainClockLaw
    infer_instance
  have hval : ∀ n : ℕ, phiInt α j (lamSeq n) (Measure.dirac i) ≠ ⊤ :=
    fun n => ne_top_of_le_ne_top ENNReal.one_ne_top (phiInt_le_one (lamSeq_pos n) i)
  have htarget : (chainClockLaw α (Measure.dirac i)) {p | hitTime j p.1 < ⊤} ≠ ⊤ := by
    have hle : (chainClockLaw α (Measure.dirac i)) {p | hitTime j p.1 < ⊤}
        ≤ (chainClockLaw α (Measure.dirac i)) Set.univ := measure_mono (Set.subset_univ _)
    rw [measure_univ] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  exact (ENNReal.tendsto_toReal_iff hval htarget).2 (tendsto_phiInt_lamSeq hQ hα hj)

private lemma tendsto_one_sub_phiInt_div_lamSeq_Q {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    {α : Kernel S S} (hQ : IsPureJumpFamily μ Q) (hα : HasRateKernel μ α) {j : S}
    (hj : ¬ IsAbsorbing (Q j) j) :
    Tendsto (fun n : ℕ => (1 - phiInt α j (lamSeq n) (Measure.dirac j)) /
        ENNReal.ofReal (lamSeq n)) atTop
      (𝓝 (∫⁻ y : PureJumpPath S, timeToENNReal (returnTime j y.1) ∂(Q j))) := by
  rw [lintegral_returnTime_eq_clockPath hQ hα hj]
  exact tendsto_one_sub_phiInt_div_lamSeq hQ hα hj

private lemma tendsto_one_div_add_lamSeq {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (c + lamSeq n))) atTop
      (𝓝 (ENNReal.ofReal (1 / c))) := by
  have harg : Tendsto (fun n : ℕ => c + lamSeq n) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).add lamSeq_tendsto_zero
  have hinv : Tendsto (fun n : ℕ => (c + lamSeq n)⁻¹) atTop (𝓝 c⁻¹) :=
    harg.inv₀ hc.ne'
  have hreal : Tendsto (fun n : ℕ => 1 / (c + lamSeq n)) atTop (𝓝 (1 / c)) := by
    simpa [one_div] using hinv
  exact (ENNReal.continuous_ofReal.tendsto _).comp hreal

private lemma renewal_self_rel {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    {α : Kernel S S} (hQ : IsPureJumpFamily μ Q) (hα : HasRateKernel μ α) {j : S}
    (hj : ¬ IsAbsorbing (Q j) j) {lam : ℝ} (hlam : 0 < lam) :
    (occInt α j lam (Measure.dirac j)).toReal =
        (1 / (((holdingRate (Q j)).toReal) + lam)) /
          (1 - (phiInt α j lam (Measure.dirac j)).toReal) ∧
      0 < 1 - (phiInt α j lam (Measure.dirac j)).toReal ∧
      (1 - (phiInt α j lam (Measure.dirac j)).toReal) *
        (occInt α j lam (Measure.dirac j)).toReal =
          1 / (((holdingRate (Q j)).toReal) + lam) := by
  set c : ℝ := (holdingRate (Q j)).toReal
  set φ : ℝ≥0∞ := phiInt α j lam (Measure.dirac j)
  set r : ℝ≥0∞ := occInt α j lam (Measure.dirac j)
  set a : ℝ≥0∞ := ENNReal.ofReal (1 / (c + lam))
  have hcpos : 0 < c := by
    have hhc := hasLaw_jumpTime_one hQ hj
    exact ENNReal.toReal_pos hhc.1.ne' hhc.2.1.ne
  have hc_lam : 0 < c + lam := by linarith
  have haR : 0 < 1 / (c + lam) := one_div_pos.2 hc_lam
  have ha_fin : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hr_le : r ≤ ENNReal.ofReal lam⁻¹ := occInt_le_inv hQ hα j j hlam
  have hr_fin : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hr_le
  have hφ_le : φ ≤ 1 := phiInt_le_one hlam j
  have hC := lintegral_occLaplace_decomp hQ hα hj hlam (i := j)
  have hr_eq : r = a + φ * r := by
    simpa [r, a, φ, c] using hC
  have hφ_ne1 : φ ≠ 1 := by
    intro h1
    have hreal := congrArg ENNReal.toReal hr_eq
    rw [h1, one_mul, ENNReal.toReal_add ha_fin hr_fin,
      ENNReal.toReal_ofReal haR.le] at hreal
    linarith
  have hφ_lt1 : φ < 1 := lt_of_le_of_ne hφ_le hφ_ne1
  have hφ_fin : φ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hφ_le
  have hφr_fin : φ * r ≠ ⊤ := ENNReal.mul_ne_top hφ_fin hr_fin
  have hr_real : r.toReal = a.toReal + φ.toReal * r.toReal := by
    have := congrArg ENNReal.toReal hr_eq
    rw [ENNReal.toReal_add ha_fin hφr_fin, ENNReal.toReal_mul] at this
    exact this
  have ha_toReal : a.toReal = 1 / (c + lam) := by
    change (ENNReal.ofReal (1 / (c + lam))).toReal = 1 / (c + lam)
    exact ENNReal.toReal_ofReal haR.le
  have hr_nonneg : 0 ≤ r.toReal := ENNReal.toReal_nonneg
  have hprod : (1 - φ.toReal) * r.toReal = 1 / (c + lam) := by
    rw [ha_toReal] at hr_real
    linarith
  have hone_pos : 0 < 1 - φ.toReal := by
    by_contra hle
    have hle' : 1 - φ.toReal ≤ 0 := le_of_not_gt hle
    have hnonpos : (1 - φ.toReal) * r.toReal ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle' hr_nonneg
    linarith
  refine ⟨?_, hone_pos, ?_⟩
  · rw [eq_div_iff hone_pos.ne']
    linarith [hprod]
  · exact hprod

private lemma renewal_off_rel {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    {α : Kernel S S} (hQ : IsPureJumpFamily μ Q) (hα : HasRateKernel μ α) {i j : S}
    (hj : ¬ IsAbsorbing (Q j) j) (hij : i ≠ j) {lam : ℝ} (hlam : 0 < lam) :
    (occInt α j lam (Measure.dirac i)).toReal =
      (phiInt α j lam (Measure.dirac i)).toReal * (occInt α j lam (Measure.dirac j)).toReal := by
  have hC := lintegral_occLaplace_decomp hQ hα hj hlam (i := i)
  have hC' : occInt α j lam (Measure.dirac i) =
      phiInt α j lam (Measure.dirac i) * occInt α j lam (Measure.dirac j) := by
    simpa [hij] using hC
  rw [hC', ENNReal.toReal_mul]

private lemma continuous_mu_singleton {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    {α : Kernel S S} (hQ : IsPureJumpFamily μ Q) (hα : HasRateKernel μ α) (i j : S) :
    Continuous fun t : ℝ≥0 => (μ t i {j}).toReal := by
  obtain ⟨C, hC0, hlip⟩ := lipschitz_transition_singleton hQ hα i j
  rw [Metric.continuous_iff]
  intro t ε hε
  refine ⟨ε / (C + 1), div_pos hε (by linarith), fun s hs => ?_⟩
  have hdist : |(s : ℝ) - (t : ℝ)| = dist s t := by
    rw [NNReal.dist_eq, abs_sub_comm]
  have hlip' := hlip t s
  have hlt : |(s : ℝ) - (t : ℝ)| < ε / (C + 1) := by
    rw [hdist]
    exact hs
  have hC1 : 0 < C + 1 := by linarith
  have hstep : C * |(s : ℝ) - (t : ℝ)| < ε := by
    have hcalc : C * (ε / (C + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ hC1]
      nlinarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlt.le hC0) hcalc
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hlip' hstep

set_option linter.style.haveILetI false in
private lemma occInt_toReal_eq_integral {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    {α : Kernel S S} (hQ : IsPureJumpFamily μ Q) (hα : HasRateKernel μ α) (i j : S)
    {lam : ℝ} (_hlam : 0 < lam) :
    (occInt α j lam (Measure.dirac i)).toReal
      = ∫ y in Set.Ioi (0 : ℝ),
          Real.exp (-lam * y) * (μ (Real.toNNReal y) i {j}).toReal ∂volume := by
  classical
  have hcont : Continuous fun t : ℝ≥0 => (μ t i {j}).toReal :=
    continuous_mu_singleton hQ hα i j
  let g : ℝ≥0 → ℝ := fun t => Real.exp (-lam * (t : ℝ)) * (μ t i {j}).toReal
  have hg_meas : Measurable g :=
    ((Real.measurable_exp.comp (measurable_const.mul measurable_subtype_coe)).mul
      hcont.measurable)
  have h_enn : occInt α j lam (Measure.dirac i) =
      ∫⁻ t : ℝ≥0, ENNReal.ofReal (g t) ∂lebesgueNNReal := by
    rw [occInt_eq_expNeg_mu hQ hα i j lam]
    refine lintegral_congr fun t => ?_
    have hμ_fin : μ t i {j} ≠ ⊤ := by
      haveI : IsMarkovKernel (μ t) := by
        have h := (hQ.isPathLaw i).hasTransitionKernels.isMarkovKernel
          (show (0 : ℝ≥0) ≤ t from zero_le)
        simpa using h
      have hle : μ t i {j} ≤ 1 := by
        calc μ t i {j} ≤ μ t i Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := by rw [measure_univ]
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
    calc
      expNegTime lam t * μ t i {j}
          = ENNReal.ofReal (Real.exp (-lam * (t : ℝ))) *
              ENNReal.ofReal (μ t i {j}).toReal := by
              rw [expNegTime, ENNReal.ofReal_toReal hμ_fin]
      _ = ENNReal.ofReal (Real.exp (-lam * (t : ℝ)) * (μ t i {j}).toReal) :=
              (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
      _ = ENNReal.ofReal (g t) := rfl
  have hg_nonneg : 0 ≤ᵐ[lebesgueNNReal] g := by
    filter_upwards with t
    exact mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
  have hint_nn : ∫ t : ℝ≥0, g t ∂lebesgueNNReal = (occInt α j lam (Measure.dirac i)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae hg_nonneg hg_meas.aestronglyMeasurable, h_enn]
  let G : ℝ → ℝ := fun y => Real.exp (-lam * y) * (μ (Real.toNNReal y) i {j}).toReal
  have hG_meas : Measurable G := by
    have htoNN : Measurable (Real.toNNReal : ℝ → ℝ≥0) := measurable_toNNReal_real
    have h1 : Measurable fun y : ℝ => (μ (Real.toNNReal y) i {j}).toReal :=
      hcont.measurable.comp htoNN
    have h2 : Measurable fun y : ℝ => Real.exp (-lam * y) :=
      Real.measurable_exp.comp (measurable_const.mul measurable_id)
    exact h2.mul h1
  have hG_nonneg : ∀ y ∈ Set.Ici (0 : ℝ), 0 ≤ G y := by
    intro y _
    exact mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
  have hg_eq : ∀ t : ℝ≥0, g t = G (t : ℝ) := by
    intro t
    simp [g, G]
  have hint_real : ∫ t : ℝ≥0, g t ∂lebesgueNNReal =
      ∫ y in Set.Ici (0 : ℝ), G y ∂volume := by
    have h1 := integral_lebesgueNNReal_eq (g := G) hG_meas hG_nonneg
    simpa [hg_eq] using h1
  calc
    (occInt α j lam (Measure.dirac i)).toReal
        = ∫ t : ℝ≥0, g t ∂lebesgueNNReal := hint_nn.symm
    _ = ∫ y in Set.Ici (0 : ℝ), G y ∂volume := hint_real
    _ = ∫ y in Set.Ioi (0 : ℝ), G y ∂volume := integral_Ici_eq_integral_Ioi

private lemma tendsto_toReal_atTop_of_tendsto_ennreal_atTop {f : ℕ → ℝ≥0∞}
    (hf : ∀ n, f n ≠ ⊤) (hlim : Tendsto f atTop (𝓝 ⊤)) :
    Tendsto (fun n : ℕ => (f n).toReal) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  by_cases hM : M ≤ 0
  · exact Eventually.of_forall fun n => le_trans hM ENNReal.toReal_nonneg
  · have hMpos : 0 < M := lt_of_not_ge hM
    have hA : (ENNReal.ofReal M : ℝ≥0∞) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hMto : (ENNReal.ofReal M).toReal = M := ENNReal.toReal_ofReal hMpos.le
    have hev : ∀ᶠ n in atTop, ENNReal.ofReal M < f n :=
      hlim.eventually (Ioi_mem_nhds ENNReal.ofReal_lt_top)
    filter_upwards [hev] with n hn
    have := (ENNReal.toReal_lt_toReal hA (hf n)).2 hn
    simpa [hMto] using le_of_lt this

private lemma tendsto_one_div_add_lamSeq_real {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => 1 / (c + lamSeq n)) atTop (𝓝 (1 / c)) := by
  have harg : Tendsto (fun n : ℕ => c + lamSeq n) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).add lamSeq_tendsto_zero
  have hinv : Tendsto (fun n : ℕ => (c + lamSeq n)⁻¹) atTop (𝓝 c⁻¹) :=
    harg.inv₀ hc.ne'
  simpa [one_div] using hinv

set_option linter.style.haveILetI false in
theorem tendsto_transition {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hQ : IsPureJumpFamily μ Q) (i : S) {j : S} (hj : ¬ IsAbsorbing (Q j) j) :
    Tendsto (fun t ↦ μ t i {j}) atTop
      (𝓝 (Q i {y | returnTime j y.1 < ⊤} /
        (holdingRate (Q j) * ∫⁻ y, timeToENNReal (returnTime j y.1) ∂Q j))) := by
  classical
  obtain ⟨α, ⟨hα, hfin, hself⟩, _huniq⟩ := existsUnique_hasRateKernel hQ
  have hspec := HasRateKernel_jumpKernel_spec hα hQ j
  have hαuniv : α j Set.univ = holdingRate (Q j) := hspec.1
  have hhc := hasLaw_jumpTime_one hQ hj
  have hcpos : 0 < (holdingRate (Q j)).toReal :=
    ENNReal.toReal_pos hhc.1.ne' hhc.2.1.ne
  have hc_ne0 : holdingRate (Q j) ≠ 0 := hhc.1.ne'
  have hc_fin : holdingRate (Q j) ≠ ⊤ := hhc.2.1.ne
  have hj0 : α j Set.univ ≠ 0 := by rw [hαuniv]; exact hc_ne0
  haveI : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have hμ1 : IsMarkovKernel (μ 1) := by
    have h := (hQ.isPathLaw i).hasTransitionKernels.isMarkovKernel
      (show (0 : ℝ≥0) ≤ 1 from zero_le)
    simpa using h
  haveI : IsMarkovKernel (μ 1) := hμ1
  let L : ℝ := ((μ 1).hitProb i j / (μ 1).meanReturnTime j).toReal
  have hskel : Tendsto (fun t : ℝ≥0 => (μ t i {j}).toReal) atTop (𝓝 L) :=
    tendsto_transition_to_skeleton_limit hQ hα (i := i) (j := j)
  have hL0 : 0 ≤ L := ge_of_tendsto hskel (Eventually.of_forall fun t => ENNReal.toReal_nonneg)
  let f : ℝ → ℝ := fun y => (μ (Real.toNNReal y) i {j}).toReal
  have hf_meas : Measurable f :=
    ((continuous_mu_singleton hQ hα i j).comp continuous_real_toNNReal).measurable
  have hf0 : ∀ y ∈ Set.Ici (0 : ℝ), 0 ≤ f y := fun y _ => ENNReal.toReal_nonneg
  have hf1 : ∀ y ∈ Set.Ici (0 : ℝ), f y ≤ 1 := by
    intro y _
    haveI : IsMarkovKernel (μ (Real.toNNReal y)) := by
      have h := (hQ.isPathLaw i).hasTransitionKernels.isMarkovKernel
        (show (0 : ℝ≥0) ≤ Real.toNNReal y from zero_le)
      simpa using h
    have hle : μ (Real.toNNReal y) i {j} ≤ 1 := by
      calc μ (Real.toNNReal y) i {j} ≤ μ (Real.toNNReal y) i Set.univ :=
              measure_mono (Set.subset_univ _)
        _ = 1 := by rw [measure_univ]
    simpa [f] using ENNReal.toReal_mono ENNReal.one_ne_top hle
  have hf_atTop : Tendsto f atTop (𝓝 L) := hskel.comp Real.tendsto_toNNReal_atTop
  have habel := abelian_exp hf_meas hf0 hf1 hf_atTop
  have hq_real : Tendsto (fun n : ℕ => lamSeq n *
      (occInt α j (lamSeq n) (Measure.dirac i)).toReal) atTop (𝓝 L) := by
    have h1 : Tendsto (fun n : ℕ => lamSeq n *
        ∫ y in Set.Ioi (0 : ℝ), Real.exp (-lamSeq n * y) * f y) atTop (𝓝 L) :=
      habel.comp lamSeq_tendsto_nhdsGT
    refine h1.congr' (Eventually.of_forall fun n => ?_)
    rw [← occInt_toReal_eq_integral hQ hα i j (lamSeq_pos n)]
  have hq_fin : ∀ n : ℕ, ENNReal.ofReal (lamSeq n) *
      occInt α j (lamSeq n) (Measure.dirac i) ≠ ⊤ := by
    intro n
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (occInt_le_inv hQ hα i j (lamSeq_pos n)))
  have hq_enn : Tendsto (fun n : ℕ => ENNReal.ofReal (lamSeq n) *
      occInt α j (lamSeq n) (Measure.dirac i)) atTop (𝓝 (ENNReal.ofReal L)) := by
    refine (ENNReal.tendsto_toReal_iff hq_fin ENNReal.ofReal_ne_top).1 ?_
    have hreal : Tendsto (fun n : ℕ => (ENNReal.ofReal (lamSeq n) *
        occInt α j (lamSeq n) (Measure.dirac i)).toReal) atTop (𝓝 L) := by
      refine hq_real.congr' (Eventually.of_forall fun n => ?_)
      change lamSeq n * (occInt α j (lamSeq n) (Measure.dirac i)).toReal =
        (ENNReal.ofReal (lamSeq n) * occInt α j (lamSeq n) (Measure.dirac i)).toReal
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (lamSeq_pos n).le]
    simpa [ENNReal.toReal_ofReal hL0] using hreal
  let D : ℝ≥0∞ := ∫⁻ y : PureJumpPath S, timeToENNReal (returnTime j y.1) ∂Q j
  let d : ℕ → ℝ≥0∞ := fun n =>
    (1 - phiInt α j (lamSeq n) (Measure.dirac j)) / ENNReal.ofReal (lamSeq n)
  have hd_enn : Tendsto d atTop (𝓝 D) := tendsto_one_sub_phiInt_div_lamSeq_Q hQ hα hj
  have hd_fin : ∀ n : ℕ, d n ≠ ⊤ := by
    intro n
    exact ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
      (ENNReal.ofReal_pos.mpr (lamSeq_pos n)).ne'
  have hphi_le : ∀ n : ℕ, phiInt α j (lamSeq n) (Measure.dirac j) ≤ 1 :=
    fun n => phiInt_le_one (lamSeq_pos n) j
  have hd_toReal : ∀ n : ℕ, (d n).toReal =
      (1 - (phiInt α j (lamSeq n) (Measure.dirac j)).toReal) / lamSeq n := by
    intro n
    simp only [d, ENNReal.toReal_div,
      ENNReal.toReal_sub_of_le (hphi_le n) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_ofReal (lamSeq_pos n).le]
  have hformula_jj : ∀ n : ℕ,
      lamSeq n * (occInt α j (lamSeq n) (Measure.dirac j)).toReal =
        1 / (((holdingRate (Q j)).toReal + lamSeq n)) / (d n).toReal := by
    intro n
    have hrel := renewal_self_rel hQ hα hj (lamSeq_pos n)
    have hc_lam_pos : 0 < ((holdingRate (Q j)).toReal + lamSeq n) := by
      linarith [hcpos, lamSeq_pos n]
    rw [hd_toReal n, hrel.1]
    field_simp [hrel.2.1.ne', (lamSeq_pos n).ne', hc_lam_pos.ne']
  have hnum_real : Tendsto (fun n : ℕ => 1 / (((holdingRate (Q j)).toReal + lamSeq n)))
      atTop (𝓝 (1 / (holdingRate (Q j)).toReal)) := tendsto_one_div_add_lamSeq_real hcpos
  have hreal_eq : ∀ n : ℕ, (occInt α j (lamSeq n) (Measure.dirac j)).toReal ≤ (lamSeq n)⁻¹ := by
    intro n
    have h := occInt_le_inv hQ hα j j (lamSeq_pos n)
    have hto := ENNReal.toReal_mono (a := occInt α j (lamSeq n) (Measure.dirac j))
      (b := ENNReal.ofReal (lamSeq n)⁻¹) ENNReal.ofReal_ne_top h
    rwa [ENNReal.toReal_ofReal (inv_nonneg.2 (lamSeq_pos n).le)] at hto
  have hlow : ∀ n : ℕ,
      1 / (((holdingRate (Q j)).toReal + lamSeq n)) ≤ (d n).toReal := by
    intro n
    have hrel := renewal_self_rel hQ hα hj (lamSeq_pos n)
    have hc_lam_pos : 0 < ((holdingRate (Q j)).toReal + lamSeq n) := by
      linarith [hcpos, lamSeq_pos n]
    rw [hd_toReal n]
    calc
      1 / (((holdingRate (Q j)).toReal + lamSeq n))
          = (1 - (phiInt α j (lamSeq n) (Measure.dirac j)).toReal) *
              (occInt α j (lamSeq n) (Measure.dirac j)).toReal := hrel.2.2.symm
      _ ≤ (1 - (phiInt α j (lamSeq n) (Measure.dirac j)).toReal) * (lamSeq n)⁻¹ :=
            mul_le_mul_of_nonneg_left (hreal_eq n) (le_of_lt hrel.2.1)
      _ = (1 - (phiInt α j (lamSeq n) (Measure.dirac j)).toReal) / lamSeq n := by ring
  have hN_set : ∀ k : S, Q k {y : PureJumpPath S | returnTime j y.1 < ⊤} =
      (chainClockLaw α (Measure.dirac k)) {p | hitTime j p.1 < ⊤} :=
    fun k => measure_returnTime_eq_hitTime hQ hα hj (i := k)
  have hphi_tendsto : ∀ k : S, Tendsto (fun n : ℕ =>
      (phiInt α j (lamSeq n) (Measure.dirac k)).toReal) atTop
      (𝓝 ((chainClockLaw α (Measure.dirac k)) {p | hitTime j p.1 < ⊤}).toReal) :=
    fun k => tendsto_phiInt_toReal hQ hα hj (i := k)
  have hmain : L = if i = j then (1 / (holdingRate (Q j)).toReal) / D.toReal
      else ((chainClockLaw α (Measure.dirac i)) {p | hitTime j p.1 < ⊤}).toReal *
        ((1 / (holdingRate (Q j)).toReal) / D.toReal) := by
    by_cases hDtop : D = ⊤
    · have hd_atTop : Tendsto (fun n : ℕ => (d n).toReal) atTop atTop := by
        apply tendsto_toReal_atTop_of_tendsto_ennreal_atTop hd_fin
        simpa [hDtop] using hd_enn
      have hjj_zero : Tendsto (fun n : ℕ =>
          lamSeq n * (occInt α j (lamSeq n) (Measure.dirac j)).toReal) atTop (𝓝 0) := by
        have hquot : Tendsto (fun n : ℕ =>
            1 / (((holdingRate (Q j)).toReal + lamSeq n)) / (d n).toReal) atTop (𝓝 0) :=
          hnum_real.div_atTop hd_atTop
        refine hquot.congr' (Eventually.of_forall fun n => ?_)
        exact (hformula_jj n).symm
      have hzero_i : Tendsto (fun n : ℕ =>
          lamSeq n * (occInt α j (lamSeq n) (Measure.dirac i)).toReal) atTop (𝓝 0) := by
        by_cases hij : i = j
        · subst i
          exact hjj_zero
        · have hoff : ∀ n : ℕ, lamSeq n * (occInt α j (lamSeq n) (Measure.dirac i)).toReal =
              (phiInt α j (lamSeq n) (Measure.dirac i)).toReal *
                (lamSeq n * (occInt α j (lamSeq n) (Measure.dirac j)).toReal) := by
            intro n
            rw [renewal_off_rel hQ hα hj hij (lamSeq_pos n)]
            ring
          have hprod := (hphi_tendsto i).mul hjj_zero
          have hzero : Tendsto (fun n : ℕ =>
              (phiInt α j (lamSeq n) (Measure.dirac i)).toReal *
                (lamSeq n * (occInt α j (lamSeq n) (Measure.dirac j)).toReal)) atTop (𝓝 0) := by
            simpa using hprod
          refine hzero.congr' (Eventually.of_forall fun n => (hoff n).symm)
      have hL0 : L = 0 := tendsto_nhds_unique hq_real hzero_i
      rw [hL0]
      by_cases hij : i = j
      · subst i
        simp [hDtop]
      · simp [hij, hDtop]
    · have hd_real : Tendsto (fun n : ℕ => (d n).toReal) atTop (𝓝 D.toReal) :=
        (ENNReal.tendsto_toReal_iff hd_fin hDtop).2 hd_enn
      have hD_pos : 0 < D.toReal := by
        have hhalf : ∀ᶠ n in atTop, (1 / (2 * (holdingRate (Q j)).toReal)) ≤ (d n).toReal := by
          have hhalflt : 1 / (2 * (holdingRate (Q j)).toReal) < 1 / (holdingRate (Q j)).toReal := by
            have hc2 : 0 < 2 * (holdingRate (Q j)).toReal := by positivity
            field_simp [hc2.ne', hcpos.ne']
            linarith [hcpos]
          have hev := (tendsto_order.1 hnum_real).1 _ hhalflt
          filter_upwards [hev] with n hn
          exact le_trans hn.le (hlow n)
        have hge : (1 / (2 * (holdingRate (Q j)).toReal)) ≤ D.toReal :=
          ge_of_tendsto hd_real hhalf
        have hpos2 : 0 < 1 / (2 * (holdingRate (Q j)).toReal) := by positivity
        linarith
      have hD_ne0 : D ≠ 0 := by
        intro h; rw [h] at hD_pos; simp at hD_pos
      have hjj_limit : Tendsto (fun n : ℕ =>
          lamSeq n * (occInt α j (lamSeq n) (Measure.dirac j)).toReal) atTop
          (𝓝 ((1 / (holdingRate (Q j)).toReal) / D.toReal)) := by
        have hquot : Tendsto (fun n : ℕ =>
            1 / (((holdingRate (Q j)).toReal + lamSeq n)) / (d n).toReal) atTop
            (𝓝 ((1 / (holdingRate (Q j)).toReal) / D.toReal)) :=
          hnum_real.div hd_real hD_pos.ne'
        refine hquot.congr' (Eventually.of_forall fun n => ?_)
        exact (hformula_jj n).symm
      have hNj_one : Q j {y : PureJumpPath S | returnTime j y.1 < ⊤} = 1 := by
        let N : ℝ≥0∞ := (chainClockLaw α (Measure.dirac j)) {p | hitTime j p.1 < ⊤}
        have hN_eq : Q j {y : PureJumpPath S | returnTime j y.1 < ⊤} = N := hN_set j
        have hN_le1 : N ≤ 1 := by
          haveI : IsProbabilityMeasure (chainClockLaw α (Measure.dirac j)) := by
            unfold chainClockLaw; infer_instance
          calc N ≤ (chainClockLaw α (Measure.dirac j)) Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := by rw [measure_univ]
        have hN_fin : N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hN_le1
        by_contra hne1'
        have hN_ne1 : N ≠ 1 := by
          intro h; apply hne1'; rw [hN_eq, h]
        have hN_lt : N < 1 := lt_of_le_of_ne hN_le1 hN_ne1
        have hN_toReal_lt : N.toReal < 1 := by
          have := ENNReal.toReal_lt_toReal hN_fin ENNReal.one_ne_top
          rw [ENNReal.toReal_one] at this
          exact this.2 hN_lt
        let del : ℝ := 1 - N.toReal
        have hdelpos : 0 < del := sub_pos.2 hN_toReal_lt
        have hd_atTop : Tendsto (fun n : ℕ => (d n).toReal) atTop atTop := by
          have hlow_del : ∀ n : ℕ, del * ((n : ℝ) + 1) ≤ (d n).toReal := by
            intro n
            have hphiN : (phiInt α j (lamSeq n) (Measure.dirac j)).toReal ≤ N.toReal :=
              ENNReal.toReal_mono hN_fin (phiInt_le_hitTimeMeasure (lamSeq_pos n))
            have h1 : del ≤ 1 - (phiInt α j (lamSeq n) (Measure.dirac j)).toReal := by
              dsimp [del]; linarith
            have h2 : del / lamSeq n ≤ (1 - (phiInt α j (lamSeq n) (Measure.dirac j)).toReal) /
                lamSeq n := div_le_div_of_nonneg_right h1 (lamSeq_pos n).le
            have h3 : del * ((n : ℝ) + 1) = del / lamSeq n := by
              unfold lamSeq
              field_simp
            rw [hd_toReal n, h3]
            exact h2
          have hbase : Tendsto (fun n : ℕ => del * ((n : ℝ) + 1)) atTop atTop := by
            have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
              refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
              linarith
            simpa [mul_comm] using (hnat.atTop_mul_pos hdelpos tendsto_const_nhds)
          exact tendsto_atTop_mono hlow_del hbase
        have hev1 : ∀ᶠ n in atTop, (d n).toReal < D.toReal + 1 :=
          hd_real.eventually (Iio_mem_nhds (by linarith))
        have hev2 : ∀ᶠ n in atTop, D.toReal + 1 ≤ (d n).toReal :=
          Filter.tendsto_atTop.1 hd_atTop (D.toReal + 1)
        obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
        linarith
      by_cases hij : i = j
      · subst i
        have heq := tendsto_nhds_unique hq_real hjj_limit
        simp only [↓reduceIte]
        exact heq
      · have hN_i_mul : ∀ n : ℕ, lamSeq n *
            (occInt α j (lamSeq n) (Measure.dirac i)).toReal =
            (phiInt α j (lamSeq n) (Measure.dirac i)).toReal *
              (lamSeq n * (occInt α j (lamSeq n) (Measure.dirac j)).toReal) := by
          intro n
          rw [renewal_off_rel hQ hα hj hij (lamSeq_pos n)]
          ring
        have hphi_i := hphi_tendsto i
        have hprod := hphi_i.mul hjj_limit
        have hlim_i : Tendsto (fun n : ℕ => lamSeq n *
            (occInt α j (lamSeq n) (Measure.dirac i)).toReal) atTop
            (𝓝 (((chainClockLaw α (Measure.dirac i)) {p | hitTime j p.1 < ⊤}).toReal *
              ((1 / (holdingRate (Q j)).toReal) / D.toReal))) := by
          refine hprod.congr' (Eventually.of_forall fun n => (hN_i_mul n).symm)
        have heq := tendsto_nhds_unique hq_real hlim_i
        simpa [hij] using heq
  let R : ℝ≥0∞ := Q i {y : PureJumpPath S | returnTime j y.1 < ⊤} / (holdingRate (Q j) * D)
  have hR_fin : R ≠ ⊤ := by
    by_cases hDtop : D = ⊤
    · have hR0 : R = 0 := by
        simp [R, D, hDtop, ENNReal.mul_top hc_ne0]
      rw [hR0]; exact ENNReal.zero_ne_top
    · have hnum_le1 : Q i {y : PureJumpPath S | returnTime j y.1 < ⊤} ≤ 1 := by
        calc Q i {y : PureJumpPath S | returnTime j y.1 < ⊤} ≤ Q i Set.univ :=
              measure_mono (Set.subset_univ _)
          _ = 1 := by rw [measure_univ]
      have hD_pos : 0 < D.toReal := by
        have hd_real : Tendsto (fun n : ℕ => (d n).toReal) atTop (𝓝 D.toReal) :=
          (ENNReal.tendsto_toReal_iff hd_fin hDtop).2 hd_enn
        have hhalf : ∀ᶠ n in atTop, (1 / (2 * (holdingRate (Q j)).toReal)) ≤ (d n).toReal := by
          have hhalflt : 1 / (2 * (holdingRate (Q j)).toReal) < 1 / (holdingRate (Q j)).toReal := by
            have hc2 : 0 < 2 * (holdingRate (Q j)).toReal := by positivity
            field_simp [hc2.ne', hcpos.ne']
            linarith [hcpos]
          have hev := (tendsto_order.1 hnum_real).1 _ hhalflt
          filter_upwards [hev] with n hn
          exact le_trans hn.le (hlow n)
        have hge : (1 / (2 * (holdingRate (Q j)).toReal)) ≤ D.toReal :=
          ge_of_tendsto hd_real hhalf
        have hpos2 : 0 < 1 / (2 * (holdingRate (Q j)).toReal) := by positivity
        linarith
      have hD_ne0 : D ≠ 0 := by
        intro h; rw [h] at hD_pos; simp at hD_pos
      have hden_ne0 : holdingRate (Q j) * D ≠ 0 := (ENNReal.mul_pos hc_ne0 hD_ne0).ne'
      exact ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hnum_le1) hden_ne0
  have hR_toReal : R.toReal = L := by
    by_cases hDtop : D = ⊤
    · have hR0 : R = 0 := by simp [R, D, hDtop, ENNReal.mul_top hc_ne0]
      have hL0' : L = 0 := by
        -- reuse main in top case
        have := hmain
        rw [hDtop] at this
        by_cases hij : i = j
        · simp [hij] at this; exact this
        · simp [hij] at this; exact this
      rw [hR0, hL0']; simp
    · have hD_pos : 0 < D.toReal := by
        have hd_real : Tendsto (fun n : ℕ => (d n).toReal) atTop (𝓝 D.toReal) :=
          (ENNReal.tendsto_toReal_iff hd_fin hDtop).2 hd_enn
        have hhalf : ∀ᶠ n in atTop, (1 / (2 * (holdingRate (Q j)).toReal)) ≤ (d n).toReal := by
          have hhalflt : 1 / (2 * (holdingRate (Q j)).toReal) < 1 / (holdingRate (Q j)).toReal := by
            have hc2 : 0 < 2 * (holdingRate (Q j)).toReal := by positivity
            field_simp [hc2.ne', hcpos.ne']
            linarith [hcpos]
          have hev := (tendsto_order.1 hnum_real).1 _ hhalflt
          filter_upwards [hev] with n hn
          exact le_trans hn.le (hlow n)
        have hge : (1 / (2 * (holdingRate (Q j)).toReal)) ≤ D.toReal := ge_of_tendsto hd_real hhalf
        have hpos2 : 0 < 1 / (2 * (holdingRate (Q j)).toReal) := by positivity
        linarith
      have hden_ne0 : holdingRate (Q j) * D ≠ 0 := by
        have hD_ne0 : D ≠ 0 := by intro h; rw [h] at hD_pos; simp at hD_pos
        exact (ENNReal.mul_pos hc_ne0 hD_ne0).ne'
      have hnum_le1 : Q i {y : PureJumpPath S | returnTime j y.1 < ⊤} ≤ 1 := by
        calc Q i {y : PureJumpPath S | returnTime j y.1 < ⊤} ≤ Q i Set.univ :=
              measure_mono (Set.subset_univ _)
          _ = 1 := by rw [measure_univ]
      have hR_tr : R.toReal = (Q i {y : PureJumpPath S | returnTime j y.1 < ⊤}).toReal /
          (holdingRate (Q j) * D).toReal := by
        simp [R, ENNReal.toReal_div]
      have hden_tr : (holdingRate (Q j) * D).toReal = (holdingRate (Q j)).toReal * D.toReal := by
        simp [ENNReal.toReal_mul]
      rw [hR_tr, hden_tr, hmain]
      by_cases hij : i = j
      · subst i
        simp only [↓reduceIte]
        have hNj_one : Q j {y : PureJumpPath S | returnTime j y.1 < ⊤} = 1 := by
          by_contra hne1
          have hN_le1 : (chainClockLaw α (Measure.dirac j)) {p | hitTime j p.1 < ⊤} ≤ 1 := by
            haveI : IsProbabilityMeasure (chainClockLaw α (Measure.dirac j)) := by
              unfold chainClockLaw; infer_instance
            calc (chainClockLaw α (Measure.dirac j)) {p | hitTime j p.1 < ⊤}
                ≤ (chainClockLaw α (Measure.dirac j)) Set.univ := measure_mono (Set.subset_univ _)
              _ = 1 := by rw [measure_univ]
          have hN_eq : Q j {y : PureJumpPath S | returnTime j y.1 < ⊤} =
              (chainClockLaw α (Measure.dirac j)) {p | hitTime j p.1 < ⊤} := hN_set j
          have hN_ne1 : (chainClockLaw α (Measure.dirac j)) {p | hitTime j p.1 < ⊤} ≠ 1 := by
            intro h; apply hne1; rw [hN_eq, h]
          have hN_lt : (chainClockLaw α (Measure.dirac j)) {p | hitTime j p.1 < ⊤} < 1 :=
            lt_of_le_of_ne hN_le1 hN_ne1
          have hN_fin : (chainClockLaw α (Measure.dirac j)) {p | hitTime j p.1 < ⊤} ≠ ⊤ :=
            ne_top_of_le_ne_top ENNReal.one_ne_top hN_le1
          have hN_toReal_lt : ((chainClockLaw α (Measure.dirac j)) {p | hitTime j p.1 < ⊤}).toReal < 1 := by
            have := (ENNReal.toReal_lt_toReal hN_fin ENNReal.one_ne_top).2 hN_lt
            simpa using this
          let del : ℝ := 1 - ((chainClockLaw α (Measure.dirac j)) {p | hitTime j p.1 < ⊤}).toReal
          have hdelpos : 0 < del := sub_pos.2 hN_toReal_lt
          have hd_atTop : Tendsto (fun n : ℕ => (d n).toReal) atTop atTop := by
            have hlow_del : ∀ n : ℕ, del * ((n : ℝ) + 1) ≤ (d n).toReal := by
              intro n
              have hphiN : (phiInt α j (lamSeq n) (Measure.dirac j)).toReal ≤
                  ((chainClockLaw α (Measure.dirac j)) {p | hitTime j p.1 < ⊤}).toReal :=
                ENNReal.toReal_mono hN_fin (phiInt_le_hitTimeMeasure (lamSeq_pos n))
              have h1 : del ≤ 1 - (phiInt α j (lamSeq n) (Measure.dirac j)).toReal := by
                dsimp [del]; linarith
              have h2 : del / lamSeq n ≤ (1 - (phiInt α j (lamSeq n) (Measure.dirac j)).toReal) /
                  lamSeq n := div_le_div_of_nonneg_right h1 (lamSeq_pos n).le
              have h3 : del * ((n : ℝ) + 1) = del / lamSeq n := by
                unfold lamSeq
                field_simp
              rw [hd_toReal n, h3]
              exact h2
            have hbase : Tendsto (fun n : ℕ => del * ((n : ℝ) + 1)) atTop atTop := by
              have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
                refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
                linarith
              simpa [mul_comm] using (hnat.atTop_mul_pos hdelpos tendsto_const_nhds)
            exact tendsto_atTop_mono hlow_del hbase
          have hd_real : Tendsto (fun n : ℕ => (d n).toReal) atTop (𝓝 D.toReal) :=
            (ENNReal.tendsto_toReal_iff hd_fin hDtop).2 hd_enn
          have hev1 : ∀ᶠ n in atTop, (d n).toReal < D.toReal + 1 :=
            hd_real.eventually (Iio_mem_nhds (by linarith))
          have hev2 : ∀ᶠ n in atTop, D.toReal + 1 ≤ (d n).toReal :=
            Filter.tendsto_atTop.1 hd_atTop (D.toReal + 1)
          obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
          linarith
        rw [hNj_one]
        simp only [ENNReal.toReal_one]
        field_simp [hcpos.ne', hD_pos.ne']
      · have hN_eq : Q i {y : PureJumpPath S | returnTime j y.1 < ⊤} =
            (chainClockLaw α (Measure.dirac i)) {p | hitTime j p.1 < ⊤} := hN_set i
        simp [hij]
        rw [hN_eq]
        field_simp [hcpos.ne', hD_pos.ne']
  have hR_eq : R = ENNReal.ofReal L := by
    rw [← ENNReal.ofReal_toReal hR_fin, hR_toReal]
  have hμ_fin : ∀ t : ℝ≥0, μ t i {j} ≠ ⊤ := by
    intro t
    haveI : IsMarkovKernel (μ t) := by
      have h := (hQ.isPathLaw i).hasTransitionKernels.isMarkovKernel
        (show (0 : ℝ≥0) ≤ t from zero_le)
      simpa using h
    have hle : μ t i {j} ≤ 1 := by
      calc μ t i {j} ≤ μ t i Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := by rw [measure_univ]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hfin : R ≠ ⊤ := hR_fin
  rw [show (Q i {y : PureJumpPath S | returnTime j y.1 < ⊤} /
      (holdingRate (Q j) * ∫⁻ y, timeToENNReal (returnTime j y.1) ∂Q j)) = R from rfl,
    hR_eq]
  refine (ENNReal.tendsto_toReal_iff hμ_fin ENNReal.ofReal_ne_top).1 ?_
  simpa [ENNReal.toReal_ofReal hL0] using hskel

end Kallenberg.Internal.JumpProcess
