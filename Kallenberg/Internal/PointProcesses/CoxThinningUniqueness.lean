/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.Internal.PointProcesses.DissectingSemiring
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.Laplace
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.RandomMeasureDefinitions
public import Kallenberg.Internal.PointProcesses.PoissonKernelExistence
public import Kallenberg.Internal.PointProcesses.TransformKernelConstruction
public import Kallenberg.Internal.PointProcesses.KernelTransformChecks
public import Kallenberg.Internal.PointProcesses.ConditionalLaplaceTransforms
public import Kallenberg.Internal.PointProcesses.LaplaceFunctionalUniqueness

/-! # Auxiliary results ([kallenberg2021], 15.7)

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.CoxAndThinning`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.PointProcesses

/-! ### Conditional laws and kernels -/

/-- The second marginal of a conditional law is the law of the second variable composed with
the kernel. -/
private lemma map_eq_comp_of_hasCondDistrib {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} [SFinite P] {Xf : Ω → X} {Yf : Ω → Y}
    {κ : Kernel X Y} [IsSFiniteKernel κ] (h : HasCondDistrib Yf Xf κ P) :
    P.map Yf = κ ∘ₘ (P.map Xf) := by
  have hmap := h.map_eq
  have h1 : (P.map (fun ω => (Xf ω, Yf ω))).snd = P.map Yf :=
    Measure.snd_map_prodMk₀ h.aemeasurable_fst h.aemeasurable_snd
  rw [hmap, Measure.snd_compProd] at h1
  exact h1.symm

/-! ### Cox processes -/

/-- For a Cox process, the Laplace functional of the directing measure at a nonnegative test `g ≤ 1`
agrees with that of the process at the logarithmic transform of `g`. -/
private lemma integral_expNeg_eq_of_isCoxProcess {Ω Ω' S : Type*} {m : MeasurableSpace Ω}
    {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {ξ η : Ω → Measure S} {ξ' η' : Ω' → Measure S}
    (hξ : IsCoxProcess ξ η P) (hξ' : IsCoxProcess ξ' η' P') (hident : IdentDistrib ξ ξ' P P')
    {g : S → ℝ≥0} (hg : Measurable g) (hg1 : ∀ s, g s ≤ 1) :
    ∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂η ω) ∂P =
      ∫ ω', ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂η' ω') ∂P' := by
  classical
  let φ : S → ℝ≥0∞ := fun s => ENNReal.negLog (1 - (g s : ℝ))
  have hg_real : Measurable fun s : S => (g s : ℝ) := measurable_subtype_coe.comp hg
  have hφ : Measurable φ := measurable_negLog.comp (measurable_const.sub hg_real)
  have hg_rep : ∀ s : S, ENNReal.ofReal (1 - ENNReal.expNeg (φ s)) = (g s : ℝ≥0∞) := by
    intro s
    have h0 : (0 : ℝ) ≤ (g s : ℝ) := (g s).2
    have h1 : (g s : ℝ) ≤ 1 := by exact_mod_cast hg1 s
    have hy : (1 - (g s : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hexp : ENNReal.expNeg (φ s) = 1 - (g s : ℝ) :=
      (negLog_expNeg_and_expNeg_negLog).2 (1 - (g s : ℝ)) hy
    rw [hexp, show 1 - (1 - (g s : ℝ)) = (g s : ℝ) by ring, ENNReal.ofReal_coe_nnreal]
  have hgy : (fun s => ENNReal.ofReal (1 - ENNReal.expNeg (φ s))) = fun s => (g s : ℝ≥0∞) :=
    funext hg_rep
  have hcondξ := condExp_expNeg_of_isCoxProcess hξ hφ
  have hcondξ' := condExp_expNeg_of_isCoxProcess hξ' hφ
  have hξ_int : ∫ ω, ENNReal.expNeg (∫⁻ s, φ s ∂ξ ω) ∂P =
      ∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂η ω) ∂P := by
    have h := integral_expNeg_eq_of_condExp hξ.directing.measurable hcondξ
    simpa [hgy] using h
  have hξ'_int : ∫ ω', ENNReal.expNeg (∫⁻ s, φ s ∂ξ' ω') ∂P' =
      ∫ ω', ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂η' ω') ∂P' := by
    have h := integral_expNeg_eq_of_condExp hξ'.directing.measurable hcondξ'
    simpa [hgy] using h
  let F : Measure S → ℝ := fun μ => ENNReal.expNeg (∫⁻ s, φ s ∂μ)
  have hF : Measurable F := measurable_expNeg.comp (Measure.measurable_lintegral hφ)
  have hsame : ∫ ω, ENNReal.expNeg (∫⁻ s, φ s ∂ξ ω) ∂P =
      ∫ ω', ENNReal.expNeg (∫⁻ s, φ s ∂ξ' ω') ∂P' := by
    have hcomp := hident.comp hF
    have h := hcomp.integral_eq
    simpa [F, Function.comp_def] using h
  exact hξ_int.symm.trans (hsame.trans hξ'_int)

/-- [kallenberg2021], Lemma 15.7, for Cox processes: two Cox processes have the same law iff
their directing measures have the same law. The two processes may be defined on different
probability spaces. -/
theorem identDistrib_iff_of_isCoxProcess {Ω Ω' S : Type*} {m : MeasurableSpace Ω}
    {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {ξ η : Ω → Measure S} {ξ' η' : Ω' → Measure S} (hξ : IsCoxProcess ξ η P)
    (hξ' : IsCoxProcess ξ' η' P') : IdentDistrib ξ ξ' P P' ↔ IdentDistrib η η' P P' := by
  constructor
  · intro hident
    refine identDistrib_of_integral_expNeg_eq_simple_le_one hξ.directing hξ'.directing
      isDissectingSemiring_boundedMeasurable ?_
    intro g hg hg1
    have hg_meas : Measurable g :=
      (isSimpleOver_spec isDissectingSemiring_boundedMeasurable).1 g hg |>.1
    exact integral_expNeg_eq_of_isCoxProcess hξ hξ' hident hg_meas hg1
  · intro hident
    have : IsMarkovKernel (poissonKernel S) :=
      (isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel
    have hmapξ : P.map ξ = (poissonKernel S) ∘ₘ (P.map η) :=
      map_eq_comp_of_hasCondDistrib hξ.hasCondDistrib
    have hmapξ' : P'.map ξ' = (poissonKernel S) ∘ₘ (P'.map η') :=
      map_eq_comp_of_hasCondDistrib hξ'.hasCondDistrib
    refine ⟨hξ.measurable.aemeasurable, hξ'.measurable.aemeasurable, ?_⟩
    rw [hmapξ, hmapξ', hident.map_eq]

/-! ### Thinnings -/

private lemma measurable_smul_restrict {S : Type*} [MeasurableSpace S]
    (c : ℝ≥0∞) (A : Set S) (hA : MeasurableSet A) :
    Measurable fun μ : Measure S => c • μ.restrict A :=
  (measurable_smul_measure c).comp (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hA)

private lemma isBoundedlyFinite_smul_restrict {S : Type*} [MeasurableSpace S]
    [Bornology S] (c : ℝ≥0∞) (hc : c ≠ ∞) (A : Set S) (μ : Measure S) [μ.IsBoundedlyFinite] :
    (c • μ.restrict A).IsBoundedlyFinite := by
  refine ⟨fun B hB => ?_⟩
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc)
    (Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded (μ := μ.restrict A) hB)

/-- Solving the logarithmic equation of Lemma 15.2 (iv) for a small test carried by the set where
`p ≥ 1 / n`. -/
private lemma integral_expNeg_eq_of_isThinning_small {Ω Ω' S : Type*} {m : MeasurableSpace Ω}
    {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    [StandardBorelSpace S] {ξ η : Ω → Measure S} {ξ' η' : Ω' → Measure S} {p : S → I}
    (hp : ∀ s, 0 < p s) (hξ : IsThinning ξ η p P) (hξ' : IsThinning ξ' η' p P')
    (hident : IdentDistrib ξ ξ' P P')
    {h : S → ℝ≥0∞} (hh : Measurable h) {n : ℕ} (hn : 1 ≤ n)
    (hsmall : ∀ s, h s ≤ ENNReal.ofReal (1 / (2 * (n : ℝ))))
    (hsupp : ∀ s, h s ≠ 0 → (1 : ℝ) / (n : ℝ) ≤ (p s : ℝ)) :
    ∫ ω, ENNReal.expNeg (∫⁻ s, h s ∂η ω) ∂P =
      ∫ ω', ENNReal.expNeg (∫⁻ s, h s ∂η' ω') ∂P' := by
  classical
  let pR : S → ℝ := fun s => (p s : ℝ)
  have hpR_meas : Measurable pR := measurable_subtype_coe.comp hξ.measurable_retention
  have hp_pos : ∀ s, 0 < pR s := by
    intro s
    exact hp s
  let f : S → ℝ≥0∞ := fun s => ENNReal.negLog (1 - (1 - ENNReal.expNeg (h s)) / pR s)
  have hnum : Measurable fun s : S => 1 - ENNReal.expNeg (h s) :=
    measurable_const.sub (measurable_expNeg.comp hh)
  have hratio : Measurable fun s : S => (1 - ENNReal.expNeg (h s)) / pR s :=
    hnum.div hpR_meas
  have hf : Measurable f := measurable_negLog.comp (measurable_const.sub hratio)
  have hf_eq : ∀ s : S, ENNReal.negLog (1 - pR s * (1 - ENNReal.expNeg (f s))) = h s := by
    intro s
    have hps : 0 < pR s := hp_pos s
    have hps_ne : pR s ≠ 0 := ne_of_gt hps
    have hexp0 : 0 ≤ ENNReal.expNeg (h s) := expNeg_nonneg _
    have hexp1 : ENNReal.expNeg (h s) ≤ 1 := expNeg_le_one _
    have hle_p : 1 - ENNReal.expNeg (h s) ≤ pR s := by
      by_cases hzero : h s = 0
      · rw [hzero]
        have he0 : ENNReal.expNeg (0 : ℝ≥0∞) = 1 := by simp [ENNReal.expNeg]
        rw [he0]
        linarith
      · have hpge : (1 : ℝ) / (n : ℝ) ≤ pR s := hsupp s hzero
        have hne_top : h s ≠ ∞ := by
          intro htop
          have hle := hsmall s
          rw [htop] at hle
          exact (not_le_of_gt ENNReal.ofReal_lt_top) hle
        have hh_le : (h s).toReal ≤ 1 / (2 * (n : ℝ)) := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsmall s)
          simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (2 * (n : ℝ)))] using this
        have hexp_formula : ENNReal.expNeg (h s) = Real.exp (-(h s).toReal) := by
          rw [ENNReal.expNeg, ite_eq_right hne_top]
        have hsub_le : 1 - ENNReal.expNeg (h s) ≤ (h s).toReal := by
          rw [hexp_formula]
          have h := Real.add_one_le_exp (-(h s).toReal)
          linarith
        have hnpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
        have h2 : 1 / (2 * (n : ℝ)) ≤ 1 / (n : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hnpos]
          nlinarith
        linarith
    have hy0 : 0 ≤ 1 - (1 - ENNReal.expNeg (h s)) / pR s := by
      have hdiv : (1 - ENNReal.expNeg (h s)) / pR s ≤ 1 := by
        rw [div_le_one hps]
        exact hle_p
      linarith
    have hy1 : 1 - (1 - ENNReal.expNeg (h s)) / pR s ≤ 1 := by
      have hnonneg : 0 ≤ (1 - ENNReal.expNeg (h s)) / pR s :=
        div_nonneg (by linarith) (le_of_lt hps)
      linarith
    have hy : 1 - (1 - ENNReal.expNeg (h s)) / pR s ∈ Set.Icc (0 : ℝ) 1 := ⟨hy0, hy1⟩
    have hexp_f : ENNReal.expNeg (f s) = 1 - (1 - ENNReal.expNeg (h s)) / pR s :=
      (negLog_expNeg_and_expNeg_negLog).2 _ hy
    have harg : 1 - pR s * (1 - ENNReal.expNeg (f s)) = ENNReal.expNeg (h s) := by
      rw [hexp_f]
      field_simp [hps_ne]
      ring
    rw [harg, negLog_expNeg_and_expNeg_negLog.1 (h s)]
  have hneg : (fun s : S => ENNReal.negLog (1 - (p s : ℝ) * (1 - ENNReal.expNeg (f s)))) = h := by
    funext s
    exact hf_eq s
  have hcondξ := condExp_expNeg_of_isThinning hξ hf
  have hcondξ' := condExp_expNeg_of_isThinning hξ' hf
  have hcondξ_h : P[fun ω ↦ ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) |
      MeasurableSpace.comap η inferInstance] =ᵐ[P]
      fun ω ↦ ENNReal.expNeg (∫⁻ s, h s ∂η ω) := by
    have h := hcondξ
    simp_rw [hneg] at h
    exact h
  have hcondξ'_h : P'[fun ω ↦ ENNReal.expNeg (∫⁻ s, f s ∂ξ' ω) |
      MeasurableSpace.comap η' inferInstance] =ᵐ[P']
      fun ω ↦ ENNReal.expNeg (∫⁻ s, h s ∂η' ω) := by
    have h := hcondξ'
    simp_rw [hneg] at h
    exact h
  have hξ_int : ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) ∂P =
      ∫ ω, ENNReal.expNeg (∫⁻ s, h s ∂η ω) ∂P :=
    integral_expNeg_eq_of_condExp hξ.source.measurable hcondξ_h
  have hξ'_int : ∫ ω', ENNReal.expNeg (∫⁻ s, f s ∂ξ' ω') ∂P' =
      ∫ ω', ENNReal.expNeg (∫⁻ s, h s ∂η' ω') ∂P' :=
    integral_expNeg_eq_of_condExp hξ'.source.measurable hcondξ'_h
  let F : Measure S → ℝ := fun μ => ENNReal.expNeg (∫⁻ s, f s ∂μ)
  have hF : Measurable F := measurable_expNeg.comp (Measure.measurable_lintegral hf)
  have hsame : ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) ∂P =
      ∫ ω', ENNReal.expNeg (∫⁻ s, f s ∂ξ' ω') ∂P' := by
    have hcomp := hident.comp hF
    have h := hcomp.integral_eq
    simpa [F, Function.comp_def] using h
  exact hξ_int.symm.trans (hsame.trans hξ'_int)

/-- Monotone convergence of integrals over the restrictions to an increasing measurable cover. -/
private lemma lintegral_restrict_tendsto_of_monotone_cover {S : Type*} [MeasurableSpace S]
    {A : ℕ → Set S} (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A)
    (hcov : ∀ s, ∃ n, s ∈ A n) {μ : Measure S} {f : S → ℝ≥0∞} (hf : Measurable f) :
    Tendsto (fun n => ∫⁻ s, f s ∂(μ.restrict (A n))) atTop (𝓝 (∫⁻ s, f s ∂μ)) := by
  let fn : ℕ → S → ℝ≥0∞ := fun n s => (A n).indicator f s
  have hfn_meas : ∀ n, Measurable (fn n) := fun n => hf.indicator (hA n)
  have hfn_mono : Monotone fn := by
    intro m n hmn s
    unfold fn
    by_cases hs : s ∈ A m
    · have hs' : s ∈ A n := hmono hmn hs
      simp [Set.indicator, hs, hs']
    · by_cases hs' : s ∈ A n <;> simp [Set.indicator, hs, hs']
  have hfn_tendsto : ∀ s, Tendsto (fun n => fn n s) atTop (𝓝 (f s)) := by
    intro s
    obtain ⟨N, hN⟩ := hcov s
    have hconst : ∀ n ≥ N, fn n s = f s := by
      intro n hn
      have hs : s ∈ A n := hmono hn hN
      simp [fn, Set.indicator, hs]
    refine (show Tendsto (fun _ : ℕ => f s) atTop (𝓝 (f s)) from tendsto_const_nhds).congr' ?_
    filter_upwards [Filter.eventually_atTop.mpr ⟨N, hconst⟩] with n hn
    exact hn.symm
  have hint : ∀ n, ∫⁻ s, f s ∂(μ.restrict (A n)) = ∫⁻ s, fn n s ∂μ := by
    intro n
    exact (lintegral_indicator (hA n) f).symm
  simp_rw [hint]
  have hfn_mono' : ∀ x : S, Monotone fun n => fn n x :=
    fun x m n hmn => hfn_mono hmn x
  exact lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
    (fun n => (hfn_meas n).aemeasurable)
    (Filter.Eventually.of_forall hfn_mono') (Filter.Eventually.of_forall hfn_tendsto)

/-- [kallenberg2021], Lemma 15.7, for thinnings: for a fixed `p` with values in `(0, 1]`, two
`p`-thinnings have the same law iff the original point processes have the same law. The book
takes `p` constant; here `p` is a measurable function. -/
theorem identDistrib_iff_of_isThinning {Ω Ω' S : Type*} {m : MeasurableSpace Ω}
    {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    [StandardBorelSpace S] {ξ η : Ω → Measure S} {ξ' η' : Ω' → Measure S} {p : S → I}
    (hp : ∀ s, 0 < p s) (hξ : IsThinning ξ η p P) (hξ' : IsThinning ξ' η' p P') :
    IdentDistrib ξ ξ' P P' ↔ IdentDistrib η η' P P' := by
  classical
  constructor
  · intro hident
    -- Dissecting semiring of bounded measurable sets
    have hC := isDissectingSemiring_boundedMeasurable (S := S)
    -- Measurable retention function and sets `A n = {1 / (n + 1) ≤ p}`
    have hpR_meas : Measurable fun s : S => (p s : ℝ) :=
      measurable_subtype_coe.comp hξ.measurable_retention
    let A : ℕ → Set S := fun n => {s | (1 : ℝ) / ((n : ℝ) + 1) ≤ (p s : ℝ)}
    have hA_meas : ∀ n, MeasurableSet (A n) := fun n =>
      measurableSet_le measurable_const hpR_meas
    have hA_mono : Monotone A := by
      intro m n hmn s hs
      have hmnR : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hmnR
      exact le_trans hle hs
    have hA_cov : ∀ s, ∃ n, s ∈ A n := by
      intro s
      have hps : 0 < (p s : ℝ) := hp s
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (p s : ℝ))
      refine ⟨N, ?_⟩
      change (1 : ℝ) / ((N : ℝ) + 1) ≤ (p s : ℝ)
      have hpinv_lt : 1 / (p s : ℝ) < (N : ℝ) + 1 := by linarith
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      rw [div_lt_iff₀ hps] at hpinv_lt
      linarith
    let c : ℕ → ℝ≥0 := fun n => (((2 * (n + 1) : ℕ) : ℝ≥0))⁻¹
    have hc_real : ∀ n, (c n : ℝ) = 1 / (2 * ((n : ℝ) + 1)) := by
      intro n
      simp only [c, NNReal.coe_inv, NNReal.coe_natCast]
      push_cast
      rw [one_div]
    have hcE : ∀ n, (c n : ℝ≥0∞) = ENNReal.ofReal (1 / (2 * ((n : ℝ) + 1))) := by
      intro n
      rw [← ENNReal.ofReal_coe_nnreal, hc_real n]
    have hc_ne0 : ∀ n, (c n : ℝ≥0∞) ≠ 0 := by
      intro n
      have hpos : 0 < c n := by
        dsimp [c]
        exact inv_pos.mpr (by positivity)
      exact_mod_cast (ne_of_gt hpos)
    have hη_meas : Measurable η := hξ.source.measurable
    have hη'_meas : Measurable η' := hξ'.source.measurable
    have hη_fin : ∀ᵐ ω ∂P, (η ω).IsBoundedlyFinite := hξ.source.ae_isBoundedlyFinite
    have hη'_fin : ∀ᵐ ω' ∂P', (η' ω').IsBoundedlyFinite := hξ'.source.ae_isBoundedlyFinite
    -- Equality of the laws of the restrictions to `A n`
    have hrestrict_ident : ∀ n : ℕ, IdentDistrib (fun ω => (η ω).restrict (A n))
        (fun ω' => (η' ω').restrict (A n)) P P' := by
      intro n
      let ηn : Ω → Measure S := fun ω => (c n : ℝ≥0∞) • (η ω).restrict (A n)
      let η'n : Ω' → Measure S := fun ω' => (c n : ℝ≥0∞) • (η' ω').restrict (A n)
      have hηn_meas : Measurable ηn :=
        (measurable_smul_restrict (c n : ℝ≥0∞) (A n) (hA_meas n)).comp hη_meas
      have hηn_fin : ∀ᵐ ω ∂P, (ηn ω).IsBoundedlyFinite := by
        filter_upwards [hη_fin] with ω hω
        exact isBoundedlyFinite_smul_restrict (c n : ℝ≥0∞) ENNReal.coe_ne_top (A n) (η ω)
      have hη'n_meas : Measurable η'n :=
        (measurable_smul_restrict (c n : ℝ≥0∞) (A n) (hA_meas n)).comp hη'_meas
      have hη'n_fin : ∀ᵐ ω' ∂P', (η'n ω').IsBoundedlyFinite := by
        filter_upwards [hη'_fin] with ω' hω'
        exact isBoundedlyFinite_smul_restrict (c n : ℝ≥0∞) ENNReal.coe_ne_top (A n) (η' ω')
      have hrandηn : IsRandomMeasure ηn P := ⟨hηn_meas, hηn_fin⟩
      have hrandη'n : IsRandomMeasure η'n P' := ⟨hη'n_meas, hη'n_fin⟩
      have hident_n : IdentDistrib ηn η'n P P' := by
        refine identDistrib_of_integral_expNeg_eq_simple_le_one hrandηn hrandη'n hC ?_
        intro k hk hk1
        have hk_meas : Measurable k := (isSimpleOver_spec hC).1 k hk |>.1
        let hkE : S → ℝ≥0∞ := fun s => (c n : ℝ≥0∞) *
          (A n).indicator (fun s => (k s : ℝ≥0∞)) s
        have hkE_meas : Measurable hkE := by
          have hk_meas' : Measurable fun s : S => (k s : ℝ≥0∞) :=
            measurable_coe_nnreal_ennreal.comp hk_meas
          exact measurable_const.mul (hk_meas'.indicator (hA_meas n))
        have hpoint_η : ∀ ω : Ω, ∫⁻ s, (k s : ℝ≥0∞) ∂ηn ω = ∫⁻ s, hkE s ∂η ω := by
          intro ω
          dsimp [ηn, hkE]
          calc
            ∫⁻ s, (k s : ℝ≥0∞) ∂((c n : ℝ≥0∞) • (η ω).restrict (A n))
                = (c n : ℝ≥0∞) * ∫⁻ s, (k s : ℝ≥0∞) ∂((η ω).restrict (A n)) := by
                  rw [lintegral_smul_measure, smul_eq_mul]
            _ = (c n : ℝ≥0∞) * ∫⁻ s,
                  (A n).indicator (fun s => (k s : ℝ≥0∞)) s ∂η ω := by
                  rw [← lintegral_indicator (hA_meas n) (fun s => (k s : ℝ≥0∞))]
            _ = ∫⁻ s, (c n : ℝ≥0∞) *
                  (A n).indicator (fun s => (k s : ℝ≥0∞)) s ∂η ω := by
                  have hfn_meas : Measurable
                      (fun s : S => (A n).indicator (fun s => (k s : ℝ≥0∞)) s) :=
                    (measurable_coe_nnreal_ennreal.comp hk_meas).indicator (hA_meas n)
                  rw [lintegral_const_mul (c n : ℝ≥0∞) hfn_meas]
        have hpoint_η' : ∀ ω' : Ω', ∫⁻ s, (k s : ℝ≥0∞) ∂η'n ω' = ∫⁻ s, hkE s ∂η' ω' := by
          intro ω'
          dsimp [η'n, hkE]
          calc
            ∫⁻ s, (k s : ℝ≥0∞) ∂((c n : ℝ≥0∞) • (η' ω').restrict (A n))
                = (c n : ℝ≥0∞) * ∫⁻ s, (k s : ℝ≥0∞) ∂((η' ω').restrict (A n)) := by
                  rw [lintegral_smul_measure, smul_eq_mul]
            _ = (c n : ℝ≥0∞) * ∫⁻ s,
                  (A n).indicator (fun s => (k s : ℝ≥0∞)) s ∂η' ω' := by
                  rw [← lintegral_indicator (hA_meas n) (fun s => (k s : ℝ≥0∞))]
            _ = ∫⁻ s, (c n : ℝ≥0∞) *
                  (A n).indicator (fun s => (k s : ℝ≥0∞)) s ∂η' ω' := by
                  have hfn_meas : Measurable
                      (fun s : S => (A n).indicator (fun s => (k s : ℝ≥0∞)) s) :=
                    (measurable_coe_nnreal_ennreal.comp hk_meas).indicator (hA_meas n)
                  rw [lintegral_const_mul (c n : ℝ≥0∞) hfn_meas]
        have hsmall : ∀ s, hkE s ≤ ENNReal.ofReal (1 / (2 * (((n + 1 : ℕ) : ℝ)))) := by
          intro s
          have hle1 : (A n).indicator (fun s => (k s : ℝ≥0∞)) s ≤ 1 := by
            by_cases hs : s ∈ A n
            · simp only [Set.indicator_of_mem hs]
              have hk1' : (k s : ℝ≥0∞) ≤ 1 := by
                have : (k s : ℝ) ≤ 1 := by exact_mod_cast hk1 s
                exact_mod_cast this
              exact hk1'
            · simp [Set.indicator, hs]
          calc
            hkE s = (c n : ℝ≥0∞) * (A n).indicator (fun s => (k s : ℝ≥0∞)) s := rfl
            _ ≤ (c n : ℝ≥0∞) * 1 := by gcongr
            _ = (c n : ℝ≥0∞) := mul_one _
            _ = ENNReal.ofReal (1 / (2 * ((n : ℝ) + 1))) := hcE n
            _ = ENNReal.ofReal (1 / (2 * (((n + 1 : ℕ) : ℝ)))) := by push_cast; ring_nf
        have hsupp : ∀ s, hkE s ≠ 0 → (1 : ℝ) / (((n + 1 : ℕ) : ℝ)) ≤ (p s : ℝ) := by
          intro s hs
          have hsA : s ∈ A n := by
            by_contra hnot
            apply hs
            dsimp [hkE]
            simp [Set.indicator, hnot]
          simpa [A, Nat.cast_add, Nat.cast_one] using hsA
        have hsmall_eq := integral_expNeg_eq_of_isThinning_small hp hξ hξ' hident
          hkE_meas (n := n + 1) (by omega) hsmall hsupp
        simp_rw [hpoint_η, hpoint_η']
        exact hsmall_eq
      let cInv : ℝ≥0∞ := (c n : ℝ≥0∞)⁻¹
      have hscale : IdentDistrib (fun ω => cInv • ηn ω) (fun ω' => cInv • η'n ω') P P' :=
        hident_n.comp (measurable_smul_measure cInv)
      have hcancel : cInv * (c n : ℝ≥0∞) = 1 :=
        ENNReal.inv_mul_cancel (hc_ne0 n) ENNReal.coe_ne_top
      have hcancel_mul : (c n : ℝ≥0∞)⁻¹ * (c n : ℝ≥0∞) = 1 := hcancel
      have hsmul_cancel : ∀ μ : Measure S, cInv • ((c n : ℝ≥0∞) • μ) = μ := by
        intro μ
        ext B hB
        rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
          ← mul_assoc, hcancel_mul, one_mul]
      have hsimp : (fun ω => cInv • ηn ω) = fun ω => (η ω).restrict (A n) := by
        funext ω
        exact hsmul_cancel _
      have hsimp' : (fun ω' => cInv • η'n ω') = fun ω' => (η' ω').restrict (A n) := by
        funext ω'
        exact hsmul_cancel _
      simpa [hsimp, hsimp'] using hscale
    -- Equality of Laplace functionals for a simple test bounded by one
    refine identDistrib_of_integral_expNeg_eq_simple_le_one
      (⟨hη_meas, hη_fin⟩ : IsRandomMeasure η P)
      (⟨hη'_meas, hη'_fin⟩ : IsRandomMeasure η' P') hC ?_
    intro g hg hg1
    have hg_meas : Measurable g := (isSimpleOver_spec hC).1 g hg |>.1
    have hgE_meas : Measurable fun s : S => (g s : ℝ≥0∞) :=
      measurable_coe_nnreal_ennreal.comp hg_meas
    let F : Measure S → ℝ := fun μ => ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂μ)
    have hF : Measurable F := measurable_expNeg.comp (Measure.measurable_lintegral hgE_meas)
    have hrestrict_eq : ∀ n : ℕ,
        ∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂((η ω).restrict (A n))) ∂P =
          ∫ ω', ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂((η' ω').restrict (A n))) ∂P' := by
      intro n
      have hcomp := (hrestrict_ident n).comp hF
      have h := hcomp.integral_eq
      simpa [F, Function.comp_def] using h
    have hlimη : Tendsto
        (fun n => ∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂((η ω).restrict (A n))) ∂P)
        atTop (𝓝 (∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂η ω) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (bound := fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
      · intro n
        have hmeas : Measurable fun ω : Ω =>
            ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂((η ω).restrict (A n))) :=
          (measurable_expNeg.comp (Measure.measurable_lintegral hgE_meas)).comp
            ((Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (hA_meas n)).comp hη_meas)
        exact hmeas.aestronglyMeasurable
      · exact integrable_const 1
      · intro n
        filter_upwards with ω
        rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
        exact expNeg_le_one _
      · filter_upwards with ω
        apply (continuous_expNeg.tendsto _).comp
        exact lintegral_restrict_tendsto_of_monotone_cover hA_meas hA_mono hA_cov hgE_meas
    have hlimη' : Tendsto
        (fun n => ∫ ω', ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂((η' ω').restrict (A n))) ∂P')
        atTop (𝓝 (∫ ω', ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂η' ω') ∂P')) := by
      refine tendsto_integral_of_dominated_convergence (bound := fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
      · intro n
        have hmeas : Measurable fun ω' : Ω' =>
            ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂((η' ω').restrict (A n))) :=
          (measurable_expNeg.comp (Measure.measurable_lintegral hgE_meas)).comp
            ((Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (hA_meas n)).comp hη'_meas)
        exact hmeas.aestronglyMeasurable
      · exact integrable_const 1
      · intro n
        filter_upwards with ω'
        rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
        exact expNeg_le_one _
      · filter_upwards with ω'
        apply (continuous_expNeg.tendsto _).comp
        exact lintegral_restrict_tendsto_of_monotone_cover hA_meas hA_mono hA_cov hgE_meas
    have hseq_fun :
        (fun n => ∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂((η ω).restrict (A n))) ∂P) =
          fun n => ∫ ω', ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂((η' ω').restrict (A n))) ∂P' :=
      funext hrestrict_eq
    exact tendsto_nhds_unique hlimη (by rw [hseq_fun]; exact hlimη')
  · intro hident
    have : IsMarkovKernel (thinningKernel p) :=
      isMarkovKernel_thinningKernel hξ.measurable_retention
    have hmapξ : P.map ξ = (thinningKernel p) ∘ₘ (P.map η) :=
      map_eq_comp_of_hasCondDistrib hξ.hasCondDistrib
    have hmapξ' : P'.map ξ' = (thinningKernel p) ∘ₘ (P'.map η') :=
      map_eq_comp_of_hasCondDistrib hξ'.hasCondDistrib
    refine ⟨hξ.measurable.aemeasurable, hξ'.measurable.aemeasurable, ?_⟩
    rw [hmapξ, hmapξ', hident.map_eq]

end Kallenberg.Internal.PointProcesses
