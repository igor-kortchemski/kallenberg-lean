/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.Brownian.BrownianMotion
public import Kallenberg.Internal.Brownian.Reflection
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Checks of the classes of processes, of the stable measures and of the randomized clock

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.DefinitionChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- A Brownian motion is almost everywhere measurable as a map into the path space. -/
private theorem aemeasurable_path_of_isBrownianReal [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) : AEMeasurable (fun ω (t : ℝ≥0) ↦ B t ω) P := by
  obtain ⟨Y, hYm, -, -, hYB⟩ := Kallenberg.Internal.Brownian.exists_continuous_modification hB
  refine ⟨fun ω t ↦ Y t ω, measurable_pi_iff.2 hYm, ?_⟩
  filter_upwards [hYB] with ω hω
  funext t
  exact (hω t).symm

/-- Check of `IsStrictlyStable`: a Brownian motion is strictly `2`-stable. The process `t` is
strictly `1`-stable. -/
theorem isStrictlyStable_two_of_isBrownianReal [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    IsStrictlyStable B 2 P ∧ IsStrictlyStable (fun t (_ : Ω) ↦ (t : ℝ)) 1 P := by
  constructor
  · intro r hr
    let B' : ℝ≥0 → Ω → ℝ := fun t ω ↦ (√(r : ℝ))⁻¹ * B (r * t) ω
    have hB' : IsBrownianReal B' P := hB.smul hr.ne'
    have hAe' : AEMeasurable (fun ω (t : ℝ≥0) ↦ B' t ω) P :=
      aemeasurable_path_of_isBrownianReal hB'
    have hAe : AEMeasurable (fun ω (t : ℝ≥0) ↦ B t ω) P :=
      aemeasurable_path_of_isBrownianReal hB
    have hmap : Measure.map (fun ω (t : ℝ≥0) ↦ B' t ω) P =
        Measure.map (fun ω (t : ℝ≥0) ↦ B t ω) P :=
      Kallenberg.Internal.Brownian.map_path_eq_of_isPreBrownianReal hB'.toIsPreBrownianReal
        hB.toIsPreBrownianReal hAe' hAe
    let u : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) := fun f t ↦ √(r : ℝ) * f t
    have hu : Measurable u := by
      refine measurable_pi_iff.2 fun t ↦ ?_
      exact measurable_const.mul (measurable_pi_apply t)
    have hmap_comp : Measure.map (u ∘ fun ω t ↦ B' t ω) P =
        Measure.map (u ∘ fun ω t ↦ B t ω) P := by
      calc
        Measure.map (u ∘ fun ω t ↦ B' t ω) P
            = (Measure.map (fun ω t ↦ B' t ω) P).map u :=
                (AEMeasurable.map_map_of_aemeasurable hu.aemeasurable hAe').symm
        _ = (Measure.map (fun ω t ↦ B t ω) P).map u := by rw [hmap]
        _ = Measure.map (u ∘ fun ω t ↦ B t ω) P :=
                AEMeasurable.map_map_of_aemeasurable hu.aemeasurable hAe
    have hcomp : IdentDistrib (u ∘ fun ω t ↦ B' t ω) (u ∘ fun ω t ↦ B t ω) P P :=
      ⟨hu.comp_aemeasurable hAe', hu.comp_aemeasurable hAe, hmap_comp⟩
    have hsqrt_ne : √(r : ℝ) ≠ 0 := by
      exact (Real.sqrt_pos.2 (by exact_mod_cast hr)).ne'
    have hsqrt_pow : √(r : ℝ) = (r : ℝ) ^ (2 : ℝ)⁻¹ := by
      rw [Real.sqrt_eq_rpow]
      congr 1
      norm_num
    have heq1 : (fun ω (t : ℝ≥0) ↦ B (r * t) ω) = u ∘ fun ω t ↦ B' t ω := by
      ext ω t
      simp only [Function.comp_apply, u, B']
      rw [← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
    have heq2 : (fun ω (t : ℝ≥0) ↦ (r : ℝ) ^ (2 : ℝ)⁻¹ * B t ω) = u ∘ fun ω t ↦ B t ω := by
      ext ω t
      simp only [Function.comp_apply, u, hsqrt_pow]
    rw [heq1, heq2]
    exact hcomp
  · intro r _
    have hfun : (fun (ω : Ω) (t : ℝ≥0) ↦ ((r * t : ℝ≥0) : ℝ)) =
        (fun (ω : Ω) (t : ℝ≥0) ↦ (r : ℝ) ^ (1 : ℝ)⁻¹ * (t : ℝ)) := by
      ext ω t
      rw [NNReal.coe_mul]
      norm_num
    rw [hfun]
    exact IdentDistrib.refl aemeasurable_const

/-- Check of `IsExtendedSubordinator`: a subordinator with almost surely non-decreasing,
right-continuous paths is an extended subordinator, with killing rate `0`. -/
theorem isExtendedSubordinator_of_isSubordinator [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ} (hY : IsSubordinator Y P)
    (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ Y t ω) (hright : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Y t ω) :
    IsExtendedSubordinator (fun t ω ↦ ENNReal.ofReal (Y t ω)) P := by
  refine ⟨Y, fun _ ↦ ∞, 0, ?_⟩
  refine ⟨hY, hmono, hright, aemeasurable_const, ?_, ?_, ?_⟩
  · intro t
    have hset : {ω : Ω | (t : ℝ≥0∞) < (∞ : ℝ≥0∞)} = Set.univ := by simp
    rw [hset, measure_univ]
    simp
  · exact indepFun_const_left (μ := P) (∞ : ℝ≥0∞) (fun ω t ↦ Y t ω)
  · filter_upwards with ω
    intro t
    constructor
    · intro _
      rfl
    · intro h
      exact (not_le_of_gt ENNReal.coe_lt_top h).elim

/-- Check of `IsContinuousGaussianAdditive`: a linear image of a Brownian motion is a continuous,
centered Gaussian process with independent increments. -/
theorem isContinuousGaussianAdditive_of_isBrownianVec [IsProbabilityMeasure P] {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsBrownianVec B P) (σ' : Matrix (Fin d) (Fin d) ℝ) :
    IsContinuousGaussianAdditive (fun t ω ↦ Matrix.toEuclideanLin σ' (B t ω)) P := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Matrix.toEuclideanLin σ').toContinuousLinearMap
  have hmap : (fun t ω ↦ Matrix.toEuclideanLin σ' (B t ω)) = fun t ω ↦ L (B t ω) := rfl
  rw [hmap]
  obtain ⟨hindep, hlaw, hcont⟩ := Kallenberg.Internal.Brownian.isBrownianVec_iff.mp hB
  have h0 : ∀ᵐ ω ∂P, B 0 ω = 0 := by
    refine HasLaw.ae_eq_of_dirac ?_
    have := hlaw 0
    simpa [multivariateGaussian] using this
  have hG : IsGaussianProcess B P :=
    hindep.isGaussianProcess (fun t ↦ (hlaw t).hasGaussianLaw) h0
  have hGL : IsGaussianProcess (fun t ω ↦ L (B t ω)) P :=
    hG.comp_left fun _ ↦ L
  have hint_zero : ∀ t, ∫ ω, L (B t ω) ∂P = 0 := by
    intro t
    have hBint : Integrable (B t) P := (hlaw t).integrable IsGaussian.integrable_id
    rw [L.integral_comp_comm hBint]
    have hmean : ∫ ω, B t ω ∂P = 0 := by
      rw [(hlaw t).integral_eq, integral_id_multivariateGaussian]
    rw [hmean, map_zero]
  have hcontL : ∀ᵐ ω ∂P, Continuous fun t ↦ L (B t ω) := by
    filter_upwards [hcont] with ω hω
    exact L.continuous.comp hω
  exact ⟨hGL, hint_zero, hcontL, hindep.map L, by
    filter_upwards [h0] with ω hω
    simp [hω]⟩

/-- Check of `Measure.randomizedClock`: for a measure without atoms it is `μ (0, t]`, for all
weights. For a unit mass at `s` with weight `ρ_s = 1 - u`, it is `0` before `s` and `-log u` from
`s` on. -/
theorem randomizedClock_of_diffuse_and_dirac {μ : Measure ℝ≥0} (hμ : ∀ s, μ {s} = 0) (ρ : ℝ≥0 → ℝ) {s : ℝ≥0} (hs : 0 < s)
    {u : ℝ} (hρ : ρ s = 1 - u) (t : ℝ≥0) :
    Measure.randomizedClock μ ρ t = μ (Set.Ioc 0 t) ∧
      Measure.randomizedClock (Measure.dirac s) ρ t = if s ≤ t then ENNReal.negLog u else 0 := by
  have hnegLog_one : ENNReal.negLog (1 : ℝ) = 0 := by
    simp [ENNReal.negLog]
  constructor
  · have hatoms : μ.atoms = ∅ := by
      ext x
      simp [Measure.atoms, hμ x]
    rw [Measure.randomizedClock, hatoms, Set.sdiff_empty]
    have hsum : (∑' s' : Set.Ioc (0 : ℝ≥0) t,
        ENNReal.negLog (1 - ρ s' * (μ {(s' : ℝ≥0)}).toReal)) = 0 := by
      have hzero : ∀ s' : Set.Ioc (0 : ℝ≥0) t,
          ENNReal.negLog (1 - ρ s' * (μ {(s' : ℝ≥0)}).toReal) = 0 := by
        intro s'
        simp [hμ (s' : ℝ≥0), hnegLog_one]
      simp [hzero]
    rw [hsum, add_zero]
  · have hatoms_dirac : (Measure.dirac s).atoms = {s} := by
      ext x
      simp only [Measure.atoms, Set.mem_ofPred_eq, Measure.dirac_apply, Set.indicator_apply,
        Set.mem_singleton_iff, Pi.one_apply]
      by_cases h : s = x
      · subst h; simp
      · simp [h, Ne.symm h]
    have hdiff : (Measure.dirac s) (Set.Ioc 0 t \ (Measure.dirac s).atoms) = 0 := by
      rw [hatoms_dirac]
      rw [Measure.dirac_apply]
      simp
    rw [Measure.randomizedClock, hdiff, zero_add]
    have hdirac_apply (s' : Set.Ioc (0 : ℝ≥0) t) :
        (Measure.dirac s) {(s' : ℝ≥0)} = if s = (s' : ℝ≥0) then 1 else 0 := by
      rw [Measure.dirac_apply]
      simp [Set.indicator]
    by_cases hst : s ≤ t
    · simp only [hst, ↓reduceIte]
      let s₀ : Set.Ioc (0 : ℝ≥0) t := ⟨s, hs, hst⟩
      rw [tsum_eq_single s₀]
      · have hval : ((s₀ : Set.Ioc (0 : ℝ≥0) t) : ℝ≥0) = s := rfl
        have hdirac : (Measure.dirac s) {(s₀ : ℝ≥0)} = 1 := by
          rw [hdirac_apply]
          simp [hval]
        rw [hdirac]
        simp
        rw [hval, hρ]
        congr 1
        ring
      · intro s' hsne
        have hne : s ≠ (s' : ℝ≥0) := by
          intro heq
          apply hsne
          apply Subtype.ext
          exact heq.symm
        have hdirac : (Measure.dirac s) {(s' : ℝ≥0)} = 0 := by
          rw [hdirac_apply]
          simp [hne]
        rw [hdirac]
        simp [hnegLog_one]
    · simp only [hst, ↓reduceIte]
      have hzero : ∀ s' : Set.Ioc (0 : ℝ≥0) t,
          ENNReal.negLog (1 - ρ s' * ((Measure.dirac s) {(s' : ℝ≥0)}).toReal) = 0 := by
        intro s'
        have hne : s ≠ (s' : ℝ≥0) := by
          intro heq
          apply hst
          exact heq.le.trans s'.2.2
        have hdirac : (Measure.dirac s) {(s' : ℝ≥0)} = 0 := by
          rw [hdirac_apply]
          simp [hne]
        rw [hdirac]
        simp [hnegLog_one]
      have hfun : (fun s' : Set.Ioc (0 : ℝ≥0) t ↦
          ENNReal.negLog (1 - ρ s' * ((Measure.dirac s) {(s' : ℝ≥0)}).toReal)) = fun _ ↦ 0 :=
        funext hzero
      rw [hfun]
      simp

/-- The positive half-line integrand `min (x^2) 1 * c * x^(-p-1)` is integrable for `c > 0`
iff `0 < p < 2`. -/
private lemma integrableOn_Ioi_min_sq_rpow_iff_of_pos {p : ℝ} {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => min (x ^ 2) 1 * (c * x ^ (-p - 1))) (Set.Ioi (0 : ℝ)) ↔
      0 < p ∧ p < 2 := by
  have hIoi : Set.Ioi (0 : ℝ) = Set.Ioo 0 1 ∪ Set.Ici 1 := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
    constructor
    · intro hx
      by_cases hx1 : x < 1
      · exact Or.inl ⟨hx, hx1⟩
      · exact Or.inr (le_of_not_gt hx1)
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · linarith
  have hEqOn : Set.EqOn (fun x : ℝ => min (x ^ 2) 1 * (c * x ^ (-p - 1)))
      (fun x : ℝ => c * x ^ (1 - p)) (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    have hxpos : 0 < x := hx.1
    have hxlt : x < 1 := hx.2
    have hmin : min (x ^ 2) 1 = x ^ 2 := by
      rw [min_eq_left]
      exact le_of_lt (pow_lt_one₀ hxpos.le hxlt (by norm_num : 2 ≠ 0))
    dsimp only
    rw [hmin]
    calc
      x ^ 2 * (c * x ^ (-p - 1)) = c * (x ^ (2 : ℝ) * x ^ (-p - 1)) := by
        rw [← Real.rpow_natCast x 2]
        ring_nf
      _ = c * x ^ ((2 : ℝ) + (-p - 1)) := by rw [Real.rpow_add hxpos]
      _ = c * x ^ (1 - p) := by
        congr 1
        ring_nf
  have hEqOn' : Set.EqOn (fun x : ℝ => min (x ^ 2) 1 * (c * x ^ (-p - 1)))
      (fun x : ℝ => c * x ^ (-p - 1)) (Set.Ioi (1 : ℝ)) := by
    intro x hx
    have hx1 : 1 < x := hx
    have hmin : min (x ^ 2) 1 = 1 := by
      rw [min_eq_right]
      have hsq : 1 ≤ x ^ 2 := by nlinarith
      exact hsq
    dsimp only
    rw [hmin, one_mul]
  have hIoo_iff : IntegrableOn (fun x : ℝ => c * x ^ (1 - p)) (Set.Ioo (0 : ℝ) 1) ↔ p < 2 := by
    rw [IntegrableOn, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc.ne')]
    rw [← IntegrableOn, intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    constructor <;> intro h <;> linarith
  have hIoi_iff : IntegrableOn (fun x : ℝ => c * x ^ (-p - 1)) (Set.Ioi (1 : ℝ)) ↔ 0 < p := by
    rw [IntegrableOn, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc.ne')]
    rw [← IntegrableOn, integrableOn_Ioi_rpow_iff zero_lt_one]
    constructor <;> intro h <;> linarith
  rw [hIoi, integrableOn_union]
  rw [integrableOn_Ici_iff_integrableOn_Ioi (f := fun x : ℝ => min (x ^ 2) 1 * (c * x ^ (-p - 1)))
    (b := 1) (by simp [Real.enorm_eq_ofReal_abs])]
  have h1 : IntegrableOn (fun x : ℝ => min (x ^ 2) 1 * (c * x ^ (-p - 1))) (Set.Ioo (0 : ℝ) 1) ↔
      IntegrableOn (fun x : ℝ => c * x ^ (1 - p)) (Set.Ioo (0 : ℝ) 1) :=
    ⟨fun h => h.congr_fun hEqOn measurableSet_Ioo,
      fun h => h.congr_fun (fun x hx => (hEqOn hx).symm) measurableSet_Ioo⟩
  have h2 : IntegrableOn (fun x : ℝ => min (x ^ 2) 1 * (c * x ^ (-p - 1))) (Set.Ioi (1 : ℝ)) ↔
      IntegrableOn (fun x : ℝ => c * x ^ (-p - 1)) (Set.Ioi (1 : ℝ)) :=
    ⟨fun h => h.congr_fun hEqOn' measurableSet_Ioi,
      fun h => h.congr_fun (fun x hx => (hEqOn' hx).symm) measurableSet_Ioi⟩
  rw [h1, h2, hIoo_iff, hIoi_iff]
  constructor <;> intro h <;> constructor <;> linarith

/-- The positive half-line integrand `min (x^2) 1 * c * x^(-p-1)` is integrable iff `c = 0` or
`0 < p < 2`. -/
private lemma integrableOn_Ioi_min_sq_rpow_iff {p : ℝ} {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun x : ℝ => min (x ^ 2) 1 * (c * x ^ (-p - 1))) (Set.Ioi (0 : ℝ)) ↔
      c = 0 ∨ (0 < p ∧ p < 2) := by
  by_cases hc0 : c = 0
  · subst c
    simp
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hpos := integrableOn_Ioi_min_sq_rpow_iff_of_pos (p := p) hcpos
    simp only [hc0, false_or]
    exact hpos

/-- The negative half-line integrand `min (|x|^2) 1 * c * |x|^(-p-1)` is integrable iff
`c = 0` or `0 < p < 2`. -/
private lemma integrableOn_Iio_min_abs_rpow_iff {p : ℝ} {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun x : ℝ => min (|x| ^ 2) 1 * (c * |x| ^ (-p - 1))) (Set.Iio (0 : ℝ)) ↔
      c = 0 ∨ (0 < p ∧ p < 2) := by
  let G : ℝ → ℝ := fun y => min (y ^ 2) 1 * (c * y ^ (-p - 1))
  have hEqOn : Set.EqOn (fun x : ℝ => min (|x| ^ 2) 1 * (c * |x| ^ (-p - 1)))
      (G ∘ fun x : ℝ => -x) (Set.Iio (0 : ℝ)) := by
    intro x hx
    have hxneg : x < 0 := hx
    simp only [Function.comp_apply, G]
    rw [abs_of_neg hxneg]
  have h1 : IntegrableOn (fun x : ℝ => min (|x| ^ 2) 1 * (c * |x| ^ (-p - 1))) (Set.Iio (0 : ℝ)) ↔
      IntegrableOn (G ∘ fun x : ℝ => -x) (Set.Iio (0 : ℝ)) :=
    ⟨fun h => h.congr_fun hEqOn measurableSet_Iio,
      fun h => h.congr_fun (fun x hx => (hEqOn hx).symm) measurableSet_Iio⟩
  have h2 : IntegrableOn (G ∘ fun x : ℝ => -x) (Set.Iio (0 : ℝ)) ↔
      IntegrableOn G (Set.Ioi (0 : ℝ)) := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext x
      simp
    rw [← hpre]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding
  have h3 : IntegrableOn G (Set.Ioi (0 : ℝ)) ↔ c = 0 ∨ (0 < p ∧ p < 2) :=
    integrableOn_Ioi_min_sq_rpow_iff hc
  exact h1.trans (h2.trans h3)

/-- Check of `stableLevyMeasure`: it is a Lévy measure iff `0 < p < 2`, apart from the zero measure.
-/
theorem isLevyMeasure_stableLevyMeasure_iff (p : ℝ) {cpos cneg : ℝ≥0} (hc : 0 < cpos ∨ 0 < cneg) :
    (stableLevyMeasure p cpos cneg).IsLevyMeasure ↔ 0 < p ∧ p < 2 := by
  let g : ℝ → ℝ≥0∞ := fun x =>
    ENNReal.ofReal ((if 0 < x then (cpos : ℝ) else (cneg : ℝ)) * |x| ^ (-p - 1))
  let m : ℝ → ℝ≥0∞ := fun x => min (‖x‖ₑ ^ 2) 1
  let F : ℝ → ℝ := fun x =>
    min (|x| ^ 2) 1 * ((if 0 < x then (cpos : ℝ) else (cneg : ℝ)) * |x| ^ (-p - 1))
  have hstable : stableLevyMeasure p cpos cneg = volume.withDensity g := rfl
  have hg_meas : Measurable g := by
    refine ENNReal.measurable_ofReal.comp ?_
    have hcoef : Measurable (fun x : ℝ => if 0 < x then (cpos : ℝ) else (cneg : ℝ)) :=
      Measurable.ite measurableSet_Ioi measurable_const measurable_const
    have hpow : Measurable (fun x : ℝ => |x| ^ (-p - 1)) := by fun_prop
    exact hcoef.mul hpow
  have hm_meas : Measurable m := by
    simp only [m]
    refine Measurable.min ?_ measurable_const
    have hnorm : Measurable (fun x : ℝ => ‖x‖ₑ) := by
      simp only [Real.enorm_eq_ofReal_abs]
      exact ENNReal.measurable_ofReal.comp continuous_abs.measurable
    exact hnorm.pow_const 2
  have hF_meas : Measurable F := by
    simp only [F]
    have hmin : Measurable (fun x : ℝ => min (|x| ^ 2) 1) := by fun_prop
    have hcoef : Measurable (fun x : ℝ => if 0 < x then (cpos : ℝ) else (cneg : ℝ)) :=
      Measurable.ite measurableSet_Ioi measurable_const measurable_const
    have hpow : Measurable (fun x : ℝ => |x| ^ (-p - 1)) := by fun_prop
    exact hmin.mul (hcoef.mul hpow)
  have hF_nonneg : 0 ≤ᵐ[volume] F := by
    filter_upwards with x
    simp only [F]
    refine mul_nonneg (le_min (pow_nonneg (abs_nonneg x) 2) zero_le_one) ?_
    refine mul_nonneg ?_ (Real.rpow_nonneg (abs_nonneg x) _)
    split_ifs
    · positivity
    · positivity
  have hpoint (x : ℝ) : (g * m) x = ENNReal.ofReal (F x) := by
    simp only [Pi.mul_apply, g, m, F]
    rw [Real.enorm_eq_ofReal_abs x]
    rw [← ENNReal.ofReal_pow (abs_nonneg x) 2]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_min]
    have hA_nonneg : 0 ≤ (if 0 < x then (cpos : ℝ) else (cneg : ℝ)) * |x| ^ (-p - 1) := by
      refine mul_nonneg ?_ (Real.rpow_nonneg (abs_nonneg x) _)
      split_ifs
      · positivity
      · positivity
    rw [← ENNReal.ofReal_mul hA_nonneg]
    congr 1
    ring
  have hlin : (∫⁻ x, m x ∂(volume.withDensity g)) = ∫⁻ x, ENNReal.ofReal (F x) ∂volume := by
    rw [lintegral_withDensity_eq_lintegral_mul volume hg_meas hm_meas]
    exact lintegral_congr hpoint
  have hlt_top : (∫⁻ x, m x ∂(volume.withDensity g)) < ⊤ ↔ Integrable F volume := by
    rw [hlin, lt_top_iff_ne_top]
    exact lintegral_ofReal_ne_top_iff_integrable hF_meas.aestronglyMeasurable hF_nonneg
  have hEqOn_pos : Set.EqOn F
      (fun x : ℝ => min (x ^ 2) 1 * ((cpos : ℝ) * x ^ (-p - 1))) (Set.Ioi (0 : ℝ)) := by
    intro x hx
    have hxpos : 0 < x := hx
    simp only [F]
    rw [abs_of_pos hxpos]
    simp only [hxpos, ↓reduceIte]
  have hEqOn_neg : Set.EqOn F
      (fun x : ℝ => min (|x| ^ 2) 1 * ((cneg : ℝ) * |x| ^ (-p - 1))) (Set.Iio (0 : ℝ)) := by
    intro x hx
    have hxneg : x < 0 := hx
    have hnot : ¬ (0 < x) := not_lt.mpr hxneg.le
    simp only [F]
    simp only [hnot, ↓reduceIte]
  have hsplit : Integrable F volume ↔
      IntegrableOn F (Set.Ioi 0) ∧ IntegrableOn F (Set.Iio 0) := by
    have hcompl : ({0} : Set ℝ)ᶜ = Set.Ioi 0 ∪ Set.Iio 0 := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_Ioi, Set.mem_Iio]
      constructor
      · intro hx
        rcases lt_or_gt_of_ne (Ne.symm hx) with h | h
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h) <;> linarith
    have hA : Integrable F volume ↔ IntegrableOn F ({0} : Set ℝ)ᶜ volume := by
      rw [IntegrableOn, restrict_compl_singleton]
    rw [hA, hcompl]
    exact integrableOn_union
  have hpos : IntegrableOn F (Set.Ioi 0) ↔
      IntegrableOn (fun x : ℝ => min (x ^ 2) 1 * ((cpos : ℝ) * x ^ (-p - 1))) (Set.Ioi 0) :=
    ⟨fun h => h.congr_fun hEqOn_pos measurableSet_Ioi,
      fun h => h.congr_fun (fun x hx => (hEqOn_pos hx).symm) measurableSet_Ioi⟩
  have hneg : IntegrableOn F (Set.Iio 0) ↔
      IntegrableOn (fun x : ℝ => min (|x| ^ 2) 1 * ((cneg : ℝ) * |x| ^ (-p - 1))) (Set.Iio 0) :=
    ⟨fun h => h.congr_fun hEqOn_neg measurableSet_Iio,
      fun h => h.congr_fun (fun x hx => (hEqOn_neg hx).symm) measurableSet_Iio⟩
  have hInt_iff : Integrable F volume ↔ 0 < p ∧ p < 2 := by
    have hpos_iff :
        IntegrableOn (fun x : ℝ => min (x ^ 2) 1 * ((cpos : ℝ) * x ^ (-p - 1))) (Set.Ioi 0) ↔
          cpos = 0 ∨ (0 < p ∧ p < 2) := by
      rw [integrableOn_Ioi_min_sq_rpow_iff (p := p) (c := (cpos : ℝ)) (by positivity)]
      constructor
      · rintro (h0 | hC)
        · exact Or.inl (NNReal.coe_eq_zero.mp h0)
        · exact Or.inr hC
      · rintro (h0 | hC)
        · exact Or.inl (NNReal.coe_eq_zero.mpr h0)
        · exact Or.inr hC
    have hneg_iff :
        IntegrableOn (fun x : ℝ => min (|x| ^ 2) 1 * ((cneg : ℝ) * |x| ^ (-p - 1))) (Set.Iio 0) ↔
          cneg = 0 ∨ (0 < p ∧ p < 2) := by
      rw [integrableOn_Iio_min_abs_rpow_iff (p := p) (c := (cneg : ℝ)) (by positivity)]
      constructor
      · rintro (h0 | hC)
        · exact Or.inl (NNReal.coe_eq_zero.mp h0)
        · exact Or.inr hC
      · rintro (h0 | hC)
        · exact Or.inl (NNReal.coe_eq_zero.mpr h0)
        · exact Or.inr hC
    rw [hsplit, hpos, hneg, hpos_iff, hneg_iff]
    constructor
    · rintro ⟨hp, hn⟩
      rcases hc with hcpos | hcneg
      · rcases hp with hcp0 | hC
        · exact (hcpos.ne' hcp0).elim
        · exact hC
      · rcases hn with hcn0 | hC
        · exact (hcneg.ne' hcn0).elim
        · exact hC
    · intro hC
      constructor
      · by_cases hcp : cpos = 0
        · exact Or.inl hcp
        · exact Or.inr hC
      · by_cases hcn : cneg = 0
        · exact Or.inl hcn
        · exact Or.inr hC
  have hlin_top_iff : (∫⁻ x, m x ∂(volume.withDensity g)) < ⊤ ↔ 0 < p ∧ p < 2 :=
    hlt_top.trans hInt_iff
  have hzero : (volume.withDensity g) {0} = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton 0)]
    simp
  rw [hstable]
  constructor
  · intro hν
    exact hlin_top_iff.mp hν.lintegral_lt_top
  · intro hp
    exact ⟨hzero, hlin_top_iff.mpr hp⟩

end Kallenberg.Internal.LevyProcesses
