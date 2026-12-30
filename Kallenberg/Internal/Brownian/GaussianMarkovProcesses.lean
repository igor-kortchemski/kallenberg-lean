/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.Definitions
import Kallenberg.Internal.Conditioning.ConditionalIndependence
import Kallenberg.Internal.Conditioning.ConditionalIndependenceProperties
import Kallenberg.Internal.Markov.MarkovProperty
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-! # Auxiliary results ([kallenberg2021], 14.7)

Results of Chapter 14 that proofs of Chapters 11 to 13 use. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.Conditioning Kallenberg.Internal.Markov
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Brownian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### The Markov property by conditional probabilities -/

/-- Check of `IsMarkovProcess`: for an adapted process, the Markov property says that
`P(X u ∈ A | 𝓕 t) = P(X u ∈ A | X t)` a.s. for `t ≤ u` and measurable `A`. -/
theorem isMarkovProcess_iff_condExp {ι S : Type*} [Preorder ι] [mS : MeasurableSpace S]
    {𝓕 : Filtration ι mΩ} {X : ι → Ω → S} :
    IsMarkovProcess X 𝓕 P ↔
      Adapted 𝓕 X ∧ ∀ t u, t ≤ u → ∀ A : Set S, MeasurableSet A →
        P⟦X u ⁻¹' A | 𝓕 t⟧ =ᵐ[P] P⟦X u ⁻¹' A | mS.comap (X t)⟧ := by
  have key (hX : Adapted 𝓕 X) (t u : ι) :
      CondIndepField (mS.comap (X t)) (𝓕 t) (mS.comap (X u)) P ↔
        ∀ A : Set S, MeasurableSet A →
          P⟦X u ⁻¹' A | 𝓕 t⟧ =ᵐ[P] P⟦X u ⁻¹' A | mS.comap (X t)⟧ := by
    rw [condIndepField_iff_of_le (hX t).comap_le (𝓕.le t) ((hX u).comap_le.trans (𝓕.le u))]
    constructor
    · exact fun h A hA ↦ h _ ⟨A, hA, rfl⟩
    · rintro h _ ⟨A, hA, rfl⟩
      exact h A hA
  constructor
  · exact fun h ↦ ⟨h.adapted, fun t u htu ↦ (key h.adapted t u).1 (h.condIndep htu)⟩
  · exact fun h ↦ ⟨h.1, fun t u htu ↦ (key h.1 t u).2 (h.2 t u htu)⟩

/-! ### Regression residuals -/

/-- If the residual `V - a Y` is independent of `Y`, where `Y` is `𝓕`-measurable, then `𝓕` and `V`
are conditionally independent given `Y` iff the residual is independent of `𝓕`. -/
theorem condIndepField_iff_indep_residual {Ω : Type*} {𝓕 : MeasurableSpace Ω}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (h𝓕 : 𝓕 ≤ mΩ) {Y V : Ω → ℝ}
    (hY : Measurable[𝓕] Y) (hV : Measurable V) {a : ℝ}
    (hind : IndepFun (fun ω ↦ V ω - a * Y ω) Y P) :
    CondIndepField (MeasurableSpace.comap Y inferInstance) 𝓕
        (MeasurableSpace.comap V inferInstance) P ↔
      Indep (MeasurableSpace.comap (fun ω ↦ V ω - a * Y ω) inferInstance) 𝓕 P := by
  have hYm : Measurable Y := hY.mono h𝓕 le_rfl
  set Z : Ω → ℝ := fun ω ↦ V ω - a * Y ω with hZdef
  have hZ : Measurable Z := hV.sub (hYm.const_mul a)
  have h𝓖 : MeasurableSpace.comap Y inferInstance ≤ 𝓕 := hY.comap_le
  have hsup : (MeasurableSpace.comap Y inferInstance ⊔ MeasurableSpace.comap V inferInstance :
      MeasurableSpace Ω) =
        MeasurableSpace.comap Y inferInstance ⊔ MeasurableSpace.comap Z inferInstance := by
    apply le_antisymm
    · refine sup_le le_sup_left (Measurable.comap_le ?_)
      have h1 : Measurable[MeasurableSpace.comap Y inferInstance ⊔
          MeasurableSpace.comap Z inferInstance] Y := (comap_measurable Y).mono le_sup_left le_rfl
      have h2 : Measurable[MeasurableSpace.comap Y inferInstance ⊔
          MeasurableSpace.comap Z inferInstance] Z := (comap_measurable Z).mono le_sup_right le_rfl
      have h3 : V = fun ω ↦ Z ω + a * Y ω := by ext ω; simp [hZdef]
      rw [h3]
      exact h2.add (h1.const_mul a)
    · refine sup_le le_sup_left (Measurable.comap_le ?_)
      have h1 : Measurable[MeasurableSpace.comap Y inferInstance ⊔
          MeasurableSpace.comap V inferInstance] Y := (comap_measurable Y).mono le_sup_left le_rfl
      have h2 : Measurable[MeasurableSpace.comap Y inferInstance ⊔
          MeasurableSpace.comap V inferInstance] V := (comap_measurable V).mono le_sup_right le_rfl
      exact h2.sub (h1.const_mul a)
  rw [condIndepField_iff_sup_right h𝓕 (h𝓖.trans h𝓕) hV.comap_le, hsup,
    ← condIndepField_iff_sup_right h𝓕 (h𝓖.trans h𝓕) hZ.comap_le,
    condIndepField_iff_of_le h𝓖 h𝓕 hZ.comap_le]
  have hconst {𝓚 : MeasurableSpace Ω} (h𝓚 : 𝓚 ≤ mΩ)
      (hi : Indep (MeasurableSpace.comap Z inferInstance) 𝓚 P) {A : Set Ω}
      (hA : MeasurableSet[MeasurableSpace.comap Z inferInstance] A) :
      P⟦A | 𝓚⟧ =ᵐ[P] fun _ ↦ P.real A := by
    refine (condExp_indep_eq hZ.comap_le h𝓚
      (stronglyMeasurable_const.indicator hA) hi).trans (.of_forall fun _ ↦ ?_)
    exact integral_indicator_one (hZ.comap_le A hA)
  have hindY := (IndepFun_iff_Indep _ _ _).1 hind
  constructor
  · refine fun h ↦ (Indep_iff _ _ _).2 fun A B hA hB ↦ ?_
    have hAm : MeasurableSet A := hZ.comap_le A hA
    have h1 : P⟦A | 𝓕⟧ =ᵐ[P] fun _ ↦ P.real A := (h A hA).trans (hconst (h𝓖.trans h𝓕) hindY hA)
    have h2 := setIntegral_condExp h𝓕 (integrable_indicator_one (P := P) hAm) hB
    rw [setIntegral_congr_ae (h𝓕 B hB) (h1.mono fun ω hω _ ↦ hω), setIntegral_const,
      setIntegral_indicator hAm, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one,
      Set.inter_comm] at h2
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul, mul_comm]
    exact h2.symm
  · exact fun h A hA ↦ (hconst h𝓕 h hA).trans (hconst (h𝓖.trans h𝓕) hindY hA).symm

/-! ### 14.7: the Markov property by covariances -/

/-- [kallenberg2021], Proposition 14.7, first assertion: a Gaussian process with covariance function
`r` is Markov, for its induced filtration, iff `r s u = r s t * r t u / r t t` for `s ≤ t ≤ u`,
where `0 / 0 = 0`. The index set is any linear order. -/
theorem isMarkovProcess_iff_covariance {ι : Type*} [LinearOrder ι] {X : ι → Ω → ℝ}
    (hXm : ∀ t, Measurable (X t)) (hX : IsGaussianProcess X P) :
    IsMarkovProcess X (Filtration.natural X fun t ↦ (hXm t).stronglyMeasurable) P ↔
      ∀ s t u, s ≤ t → t ≤ u →
        cov[X s, X u; P] = cov[X s, X t; P] * cov[X t, X u; P] / cov[X t, X t; P] := by
  classical
  set 𝓕 := Filtration.natural X fun t ↦ (hXm t).stronglyMeasurable with h𝓕def
  have hle (s t : ι) (hst : s ≤ t) : MeasurableSpace.comap (X s) inferInstance ≤ 𝓕 t :=
    le_iSup₂ (f := fun s (_ : s ≤ t) ↦ MeasurableSpace.comap (X s) inferInstance) s hst
  have hadapted : Adapted 𝓕 X := fun t ↦ measurable_iff_comap_le.2 (hle t t le_rfl)
  have hL (t : ι) : MemLp (X t) 2 P := (hX.hasGaussianLaw_eval t).memLp_two
  -- the covariances with the residual `Z t u` of `X u` on `X t`
  let a (t u : ι) : ℝ := cov[X t, X u; P] / cov[X t, X t; P]
  let Z (t u : ι) (ω : Ω) : ℝ := X u ω - a t u * X t ω
  have hZm (t u : ι) : Measurable (Z t u) := (hXm u).sub ((hXm t).const_mul _)
  have hZL (t u : ι) : MemLp (Z t u) 2 P := (hL u).sub ((hL t).const_mul _)
  have hcov (s t u : ι) : cov[X s, Z t u; P] =
      cov[X s, X u; P] - cov[X s, X t; P] * cov[X t, X u; P] / cov[X t, X t; P] := by
    change cov[X s, fun ω ↦ X u ω - a t u * X t ω; P] = _
    rw [covariance_fun_sub_right (hL s) (hL u) ((hL t).const_mul _), covariance_const_mul_right]
    simp only [a]
    ring
  have hcov0 (t u : ι) : cov[X t, Z t u; P] = 0 := by
    rw [hcov]
    by_cases h0 : cov[X t, X t; P] = 0
    · have h1 : ∀ᵐ ω ∂P, X t ω = P[X t] :=
        ae_eq_integral_of_variance_eq_zero (hL t) (by rwa [← covariance_self (hXm t).aemeasurable])
      have h2 : cov[X t, X u; P] = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [h1] with ω hω
        simp [hω]
      simp [h2]
    · rw [mul_div_cancel_left₀ _ h0, sub_self]
  -- the residual and the process are jointly Gaussian
  have hjoint (t u : ι) (I : Set ι) :
      IsGaussianProcess (Sum.elim (fun (s : I) ↦ X s) (fun _ : Unit ↦ Z t u)) P := by
    refine hX.of_isGaussianProcess ?_
    rintro (s | _)
    · exact ⟨{s.1}, ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : ({s.1} : Finset ι) ↦ ℝ) ⟨s.1, by simp⟩, fun ω ↦ rfl⟩
    · exact ⟨{t, u}, ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : ({t, u} : Finset ι) ↦ ℝ) ⟨u, by simp⟩ -
        a t u • ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : ({t, u} : Finset ι) ↦ ℝ) ⟨t, by simp⟩, fun ω ↦ rfl⟩
  have hindep (t u : ι) (I : Set ι) (h : ∀ s ∈ I, cov[X s, Z t u; P] = 0) :
      IndepFun (Z t u) (fun ω (s : I) ↦ X s ω) P :=
    (((hjoint t u I).indepFun_of_covariance_eq_zero (fun s ↦ (hXm s).aemeasurable)
      (fun _ ↦ (hZm t u).aemeasurable) fun s _ ↦ h s s.2).comp measurable_id
        (measurable_pi_apply ())).symm
  have hindt (t u : ι) : IndepFun (Z t u) (X t) P :=
    (hindep t u {t} (by rintro s rfl; exact hcov0 s u)).comp measurable_id
      (measurable_pi_apply (⟨t, rfl⟩ : ({t} : Set ι)))
  have hiff (t u : ι) := condIndepField_iff_indep_residual (𝓕.le t) (hadapted t) (hXm u) (hindt t u)
  constructor
  · intro h s t u hst htu
    have h1 : IndepFun (Z t u) (X s) P :=
      (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right ((hiff t u).1 (h.condIndep htu))
        (hle s t hst))
    have h2 := h1.symm.covariance_eq_zero (hL s) (hZL t u)
    rw [hcov] at h2
    exact sub_eq_zero.1 h2
  · refine fun h ↦ ⟨hadapted, fun t u htu ↦ (hiff t u).2 ?_⟩
    have h1 := hindep t u (Set.Iic t) fun s hs ↦ by rw [hcov, h s t u hs htu, sub_self]
    refine indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).1 h1) (iSup₂_le fun s hs ↦ ?_)
    exact ((measurable_pi_apply (⟨s, hs⟩ : Set.Iic t)).comp
      (comap_measurable fun ω (s : Set.Iic t) ↦ X s ω)).comap_le

/-- [kallenberg2021], after Proposition 14.10, as a check of `IsMarkovProcess`: a Brownian motion is
a Markov process for its induced filtration. -/
theorem isMarkovProcess_of_isBrownianReal {B : ℝ≥0 → Ω → ℝ} (hBm : ∀ t, Measurable (B t))
    (hB : IsBrownianReal B P) :
    IsMarkovProcess B (Filtration.natural B fun t ↦ (hBm t).stronglyMeasurable) P := by
  refine (isMarkovProcess_iff_covariance hBm hB.isGaussianProcess).2 fun s t u hst htu ↦ ?_
  simp only [hB.covariance_eval, min_eq_left hst, min_eq_left htu, min_eq_left (hst.trans htu),
    min_self]
  rcases eq_or_ne t 0 with rfl | ht
  · simp [nonpos_iff_eq_zero.1 hst]
  · rw [mul_div_cancel_right₀ _ (NNReal.coe_ne_zero.2 ht)]

/-! ### 14.7: stationary processes -/

/-- A function on `[0, ∞)` with values at most `1` and `ρ (s + t) = ρ s * ρ t` is `e^{-b t}` for
some `b ≥ 0`, or vanishes on `(0, ∞)`. No regularity is assumed. -/
theorem exists_eq_exp_or_eq_zero_of_mul {ρ : ℝ → ℝ} (hle : ∀ t, 0 ≤ t → ρ t ≤ 1) (h0 : ρ 0 = 1)
    (hmul : ∀ s t, 0 ≤ s → 0 ≤ t → ρ (s + t) = ρ s * ρ t) :
    (∃ b : ℝ, 0 ≤ b ∧ ∀ t, 0 ≤ t → ρ t = Real.exp (-b * t)) ∨ ∀ t, 0 < t → ρ t = 0 := by
  have hnn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ ρ t := by
    rw [← add_halves t, hmul _ _ (by positivity) (by positivity)]
    exact mul_self_nonneg _
  have hanti (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : ρ t ≤ ρ s := by
    rw [← add_sub_cancel s t, hmul _ _ hs (sub_nonneg.2 hst)]
    exact mul_le_of_le_one_right (hnn s hs) (hle _ (sub_nonneg.2 hst))
  have hpow (t : ℝ) (ht : 0 ≤ t) (n : ℕ) : ρ (n * t) = ρ t ^ n := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [Nat.cast_succ, add_one_mul, hmul _ _ (by positivity) ht, ih, pow_succ]
  have hnat (n : ℕ) : ρ n = ρ 1 ^ n := by simpa using hpow 1 zero_le_one n
  rcases (hnn 1 zero_le_one).eq_or_lt with h1 | h1
  · refine .inr fun t ht ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (1 / t)
    have h2 : ρ t ^ n ≤ 0 := by
      rw [← hpow t ht.le n, h1]
      exact hanti _ _ zero_le_one ((div_le_iff₀ ht).1 hn)
    exact eq_zero_of_pow_eq_zero (h2.antisymm (pow_nonneg (hnn t ht.le) n))
  · refine .inl ⟨-Real.log (ρ 1), neg_nonneg.2 (Real.log_nonpos h1.le (hle 1 zero_le_one)),
      fun t ht ↦ ?_⟩
    have hpos : 0 < ρ t := by
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact (pow_pos h1 n).trans_le (hnat n ▸ hanti t n ht hn)
    have hlog : Real.log (ρ 1) ≤ 0 := Real.log_nonpos h1.le (hle 1 zero_le_one)
    have hbound (n : ℕ) :
        n * |Real.log (ρ t) - t * Real.log (ρ 1)| ≤ -Real.log (ρ 1) := by
      have hnt : 0 ≤ (n : ℝ) * t := by positivity
      have hk1 := Nat.floor_le hnt
      have hk2 := (Nat.lt_floor_add_one ((n : ℝ) * t)).le
      set k := ⌊(n : ℝ) * t⌋₊
      have h2 : n * Real.log (ρ t) ≤ k * Real.log (ρ 1) := by
        rw [← Real.log_pow, ← Real.log_pow, ← hpow t ht, ← hnat]
        refine Real.log_le_log ?_ (hanti _ _ (by positivity) hk1)
        rw [hpow t ht]
        exact pow_pos hpos n
      have h3 : (k + 1) * Real.log (ρ 1) ≤ n * Real.log (ρ t) := by
        have h4 : ρ 1 ^ (k + 1) ≤ ρ t ^ n := by
          rw [← hpow t ht, ← hnat]
          exact hanti _ _ hnt (by push_cast; exact hk2)
        have h5 := Real.log_le_log (pow_pos h1 _) h4
        rw [Real.log_pow, Real.log_pow] at h5
        exact_mod_cast h5
      have h6 := mul_le_mul_of_nonpos_right hk1 hlog
      have h7 := mul_le_mul_of_nonpos_right hk2 hlog
      rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul, abs_le]
      constructor <;> linarith
    have hzero : Real.log (ρ t) - t * Real.log (ρ 1) = 0 := by
      by_contra hne
      obtain ⟨n, hn⟩ := exists_nat_gt (-Real.log (ρ 1) / |Real.log (ρ t) - t * Real.log (ρ 1)|)
      exact absurd (hbound n) (not_le.2 ((div_lt_iff₀ (abs_pos.2 hne)).1 hn))
    rw [neg_neg, mul_comm, ← sub_eq_zero.1 hzero, Real.exp_log hpos]

/-- [kallenberg2021], Proposition 14.7, second assertion: the covariance function of a stationary
Gaussian Markov process on `ℝ` is `a e^{-b |s - t|}` with `a ≥ 0` and `b ∈ [0, ∞]`. The second
alternative is the case `b = ∞`, where `e^{-b |s - t|}` is `1` for `s = t` and `0` otherwise. -/
theorem exists_covariance_eq_exp_of_stationary {X : ℝ → Ω → ℝ} (hXm : ∀ t, Measurable (X t))
    (hX : IsGaussianProcess X P)
    (hMarkov : IsMarkovProcess X (Filtration.natural X fun t ↦ (hXm t).stronglyMeasurable) P)
    (hstat : ∀ h : ℝ, IdentDistrib (fun ω t ↦ X (t + h) ω) (fun ω t ↦ X t ω) P P) :
    ∃ a : ℝ, 0 ≤ a ∧
      ((∃ b : ℝ, 0 ≤ b ∧ ∀ s t, cov[X s, X t; P] = a * Real.exp (-b * |s - t|)) ∨
        ∀ s t, cov[X s, X t; P] = if s = t then a else 0) := by
  have hr := (isMarkovProcess_iff_covariance hXm hX).1 hMarkov
  have hL (t : ℝ) : MemLp (X t) 2 P := (hX.hasGaussianLaw_eval t).memLp_two
  have hshift (h s t : ℝ) : cov[X (s + h), X (t + h); P] = cov[X s, X t; P] := by
    have h1 := (hstat h).map_eq
    have hm (Y : ℝ → Ω → ℝ) (hY : ∀ t, Measurable (Y t)) :
        cov[fun x : ℝ → ℝ ↦ x s, fun x ↦ x t; P.map fun ω t ↦ Y t ω] = cov[Y s, Y t; P] :=
      covariance_map_fun (measurable_pi_apply s).aestronglyMeasurable
        (measurable_pi_apply t).aestronglyMeasurable (Measurable.of_eval hY).aemeasurable
    rw [← hm X hXm, ← h1, hm (fun t ↦ X (t + h)) fun t ↦ hXm _]
  let c (h : ℝ) : ℝ := cov[X 0, X h; P]
  have hc (s t : ℝ) : cov[X s, X t; P] = c |s - t| := by
    have h1 (s t : ℝ) (hst : s ≤ t) : cov[X s, X t; P] = c |s - t| := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
      simpa using hshift s 0 (t - s)
    rcases le_total s t with hst | hst
    · exact h1 s t hst
    · rw [covariance_comm, h1 t s hst, abs_sub_comm]
  have hvar (t : ℝ) : Var[X t; P] = c 0 := by
    rw [← covariance_self (hXm t).aemeasurable, hc, sub_self, abs_zero]
  have ha : 0 ≤ c 0 := hvar 0 ▸ variance_nonneg _ _
  have hle (t : ℝ) : c t ≤ c 0 := by
    have h1 := variance_nonneg (X 0 - X t) P
    rw [variance_sub (hL 0) (hL t), hvar, hvar] at h1
    change 0 ≤ c 0 - 2 * c t + c 0 at h1
    linarith
  have hmul (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : c (s + t) = c s * c t / c 0 := by
    have h1 := hr 0 s (s + t) hs (le_add_of_nonneg_right ht)
    rw [hc s (s + t), hc s s, sub_self, abs_zero, sub_add_cancel_left, abs_neg,
      abs_of_nonneg ht] at h1
    exact h1
  refine ⟨c 0, ha, ?_⟩
  rcases ha.eq_or_lt with h0 | h0
  · refine .inr fun s t ↦ ?_
    have h1 := hmul 0 |s - t| le_rfl (abs_nonneg _)
    rw [zero_add, ← h0, div_zero] at h1
    rw [hc, h1, ← h0, ite_self]
  · rcases exists_eq_exp_or_eq_zero_of_mul (ρ := fun t ↦ c t / c 0)
      (fun t _ ↦ (div_le_one h0).2 (hle t)) (div_self h0.ne')
      (fun s t hs ht ↦ by simp only [hmul s t hs ht]; field_simp) with ⟨b, hb, h⟩ | h
    · refine .inl ⟨b, hb, fun s t ↦ ?_⟩
      rw [hc, ← h _ (abs_nonneg _), mul_div_cancel₀ _ h0.ne']
    · refine .inr fun s t ↦ ?_
      split_ifs with hst
      · rw [hc, hst, sub_self, abs_zero]
      · rw [hc]
        exact (div_eq_zero_iff.1 (h _ (abs_pos.2 (sub_ne_zero.2 hst)))).resolve_right h0.ne'

end Kallenberg.Internal.Brownian
