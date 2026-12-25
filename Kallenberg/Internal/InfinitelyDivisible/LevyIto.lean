/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.InfinitelyDivisible.Exponents
public import Kallenberg.Internal.InfinitelyDivisible.PoissonExponential
public import Kallenberg.Internal.InfinitelyDivisible.PoissonExistence
public import Kallenberg.Internal.InfinitelyDivisible.Uniqueness
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.IntegralConvolution

/-! # Auxiliary results ([kallenberg2021], 7.5, sufficiency and realization, and 7.6)

Lemmas for the proofs of the statements of `Kallenberg.InfinitelyDivisible.LevyKhinchin`. -/

@[expose] public section

set_option linter.style.longFile 3300

open Filter MeasureTheory ProbabilityTheory Complex Kallenberg
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Kallenberg.Internal.InfinitelyDivisible

variable {d : ℕ}

/-- The map sending a measure to the Bochner integral of a measurable function is measurable
for the Giry measurable space on measures. -/
theorem measurable_integral_measure {S E : Type*} [MeasurableSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : S → E} (hf : Measurable f) :
    Measurable fun ρ : Measure S ↦ ∫ x, f x ∂ρ := by
  classical
  let s : ℕ → SimpleFunc S E := fun n ↦
    SimpleFunc.approxOn f hf (Set.range f ∪ {0}) 0 (by simp) n
  let g : ℕ → Measure S → E := fun n ρ ↦ (s n).integral ρ
  have hg : ∀ n, Measurable (g n) := by
    intro n
    rw [show g n = fun ρ : Measure S ↦
        ∑ x ∈ (s n).range, (ρ.real ((s n) ⁻¹' {x})) • x by
      funext ρ; exact SimpleFunc.integral_eq ρ (s n) ]
    refine Finset.measurable_fun_sum _ fun x _ ↦ ?_
    exact (ENNReal.measurable_toReal.comp (Measure.measurable_coe ((s n).measurableSet_fiber x))).smul_const x
  let fin : Set (Measure S) := {ρ | ∫⁻ x, ‖f x‖ₑ ∂ρ < ∞}
  have hfin : MeasurableSet fin := by
    exact measurableSet_lt (Measure.measurable_lintegral (measurable_enorm.comp hf)) measurable_const
  let g' : ℕ → Measure S → E := fun n ρ ↦ fin.indicator (g n) ρ
  have hg' : ∀ n, Measurable (g' n) := fun n ↦ (hg n).indicator hfin
  have hlim : Tendsto g' atTop (𝓝 fun ρ : Measure S ↦ ∫ x, f x ∂ρ) := by
    rw [tendsto_pi_nhds]
    intro ρ
    by_cases hρ : ρ ∈ fin
    · have hint : Integrable f ρ := by
        exact ⟨hf.aestronglyMeasurable, by simpa [fin, HasFiniteIntegral] using hρ⟩
      have hg'_eq : ∀ n, g' n ρ = (s n).integral ρ := by
        intro n; simp [g, g', hρ]
      simp_rw [hg'_eq]
      have hseq : Tendsto (fun n ↦ (s n).integral ρ) atTop (𝓝 (∫ x, f x ∂ρ)) := by
        exact tendsto_integral_approxOn_of_measurable_of_range_subset
          (f := f) hf hint (Set.range f ∪ {0}) (by simp)
      simpa only [g'] using hseq
    · have hni : ¬ Integrable f ρ := fun hi ↦ hρ (by simpa [fin, HasFiniteIntegral] using hi.2)
      have h0 : ∫ x, f x ∂ρ = 0 := integral_undef hni
      simp [g', hρ, h0]
  exact measurable_of_tendsto_metrizable hg' hlim

/-- Restriction of a measure to a fixed measurable set is measurable for the Giry measurable
space. -/
theorem measurable_restrict_measure {S : Type*} [MeasurableSpace S] {A : Set S}
    (hA : MeasurableSet A) :
    Measurable fun ρ : Measure S ↦ ρ.restrict A := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have : (fun ρ : Measure S ↦ (ρ.restrict A) B) = fun ρ : Measure S ↦ ρ (A ∩ B) := by
    funext ρ; rw [Measure.restrict_apply hB, Set.inter_comm]
  rw [this]
  exact Measure.measurable_coe (hA.inter hB)

/-- The map `ρ ↦ ∫ x in A, f x ∂ρ` is measurable in `ρ`. -/
theorem measurable_integral_restrict_measure {S E : Type*} [MeasurableSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : S → E} (hf : Measurable f) {A : Set S} (hA : MeasurableSet A) :
    Measurable fun ρ : Measure S ↦ ∫ x in A, f x ∂ρ := by
  exact (measurable_integral_measure hf).comp (measurable_restrict_measure hA)

/-- Independence of the Poisson integrals over disjoint measurable sets, transferred from the
supplier statement on restrictions of the random measure. -/
theorem indepFun_integral_restrict_of_poisson
    (indepFun_restrict_poisson : ∀ {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
      {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
      (_h : IsPoissonProcess η ν P) {A B : Set S} (_hA : MeasurableSet A) (_hB : MeasurableSet B)
      (_hAB : Disjoint A B),
      IndepFun (fun ω ↦ (η ω).restrict A) (fun ω ↦ (η ω).restrict B) P)
    {Ω S E F : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
    (hη : IsPoissonProcess η ν P) {A B : Set S} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) {f : S → E} (hf : Measurable f) {g : S → F} (hg : Measurable g) :
    IndepFun (fun ω ↦ ∫ x in A, f x ∂η ω) (fun ω ↦ ∫ x in B, g x ∂η ω) P := by
  have h := indepFun_restrict_poisson hη hA hB hAB
  have hf' : Measurable fun ρ : Measure S ↦ ∫ x, f x ∂ρ := measurable_integral_measure hf
  have hg' : Measurable fun ρ : Measure S ↦ ∫ x, g x ∂ρ := measurable_integral_measure hg
  exact h.comp hf' hg'

/-- A random variable independent of a Poisson process is independent of any Poisson integral
over a measurable set. -/
theorem indepFun_integral_restrict_of_indepFun
    {Ω S E F : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {X : Ω → E} {η : Ω → Measure S} {P : Measure Ω}
    (hindep : IndepFun X η P) {A : Set S} (hA : MeasurableSet A)
    {f : S → F} (hf : Measurable f) :
    IndepFun X (fun ω ↦ ∫ x in A, f x ∂η ω) P := by
  have hψ : Measurable fun ρ : Measure S ↦ ∫ x in A, f x ∂ρ :=
    measurable_integral_restrict_measure hf hA
  have hcomp := hindep.comp measurable_id hψ
  simpa only [Function.comp_def, id_eq] using hcomp

/-- A positive lower bound for the integrand on a measurable set bounds the measure of that
set. -/
theorem measure_lt_top_of_lintegral_le {S : Type*} [MeasurableSpace S] {ν : Measure S}
    {A : Set S} {f : S → ℝ≥0∞} {c : ℝ≥0∞} (hc : 0 < c) (hA : MeasurableSet A)
    (hcf : ∀ x ∈ A, c ≤ f x) (hfin : ∫⁻ x, f x ∂ν < ∞) : ν A < ∞ := by
  have hle : ∫⁻ x, c ∂(ν.restrict A) ≤ ∫⁻ x, f x ∂(ν.restrict A) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hA] with x hx
    exact hcf x hx
  have hrestrict_le : ∫⁻ x, f x ∂(ν.restrict A) ≤ ∫⁻ x, f x ∂ν :=
    lintegral_mono' Measure.restrict_le_self le_rfl
  have hcalc : c * ν A ≤ ∫⁻ x, f x ∂ν := by
    simpa [lintegral_const, Measure.restrict_apply_univ] using hle.trans hrestrict_le
  have hprod : c * ν A < ∞ := hcalc.trans_lt hfin
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top hc.ne'] at hprod
  exact (lt_irrefl ⊤) hprod

/-- A measure on `ℝ^d` with `ν {0} = 0` and an integrable positive lower bound at zero is
σ-finite. -/
theorem sigmaFinite_of_lintegral_pow_lt_top {d : ℕ} {k : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hzero : ν {0} = 0)
    (hint : ∫⁻ x, min (‖x‖ₑ ^ k) 1 ∂ν < ∞) : SigmaFinite ν := by
  classical
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d))
    | 0 => ({0} : Set _) ∪ {x | (1 : ℝ) ≤ ‖x‖}
    | n + 1 => {x | (1 / ((n : ℝ) + 2)) ≤ ‖x‖}
  have hBmeas : ∀ n, MeasurableSet (B n) := by
    intro n
    cases n with
    | zero =>
      exact (measurableSet_singleton 0).union
        (isClosed_le (continuous_const (y := (1 : ℝ))) (continuous_norm (E := EuclideanSpace ℝ (Fin d)))).measurableSet
    | succ n =>
      exact (isClosed_le (continuous_const (y := (1 / ((n : ℝ) + 2))))
        (continuous_norm (E := EuclideanSpace ℝ (Fin d)))).measurableSet
  have hone_le_pow : ∀ a : ℝ≥0∞, (1 : ℝ≥0∞) ≤ a → (1 : ℝ≥0∞) ≤ a ^ k := by
    intro a ha
    simpa using pow_le_pow_left' ha k
  have hpow_le_self : ∀ a : ℝ≥0∞, a ≤ 1 → a ^ k ≤ 1 := by
    intro a ha
    simpa using pow_le_pow_left' ha k
  have hBfin : ∀ n, ν (B n) < ∞ := by
    intro n
    cases n with
    | zero =>
      have hfin0 : ν ({x : EuclideanSpace ℝ (Fin d) | (1 : ℝ) ≤ ‖x‖}) < ∞ := by
        refine measure_lt_top_of_lintegral_le (c := 1) zero_lt_one ?_ ?_ hint
        · exact (isClosed_le (continuous_const (y := (1 : ℝ))) (continuous_norm)).measurableSet
        · intro x hx
          have hx1 : (1 : ℝ) ≤ ‖x‖ := hx
          have hle1 : (1 : ℝ≥0∞) ≤ ‖x‖ₑ := by
            simpa [ofReal_norm] using ENNReal.ofReal_le_ofReal hx1
          exact le_min (hone_le_pow ‖x‖ₑ hle1) le_rfl
      have hmeasure_union : ν (B 0) ≤ ν {0} + ν ({x : EuclideanSpace ℝ (Fin d) | (1 : ℝ) ≤ ‖x‖}) := by
        simpa [B] using measure_union_le ({0} : Set (EuclideanSpace ℝ (Fin d)))
          {x : EuclideanSpace ℝ (Fin d) | (1 : ℝ) ≤ ‖x‖}
      refine lt_of_le_of_lt hmeasure_union ?_
      simp [hzero, hfin0]
    | succ n =>
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hle1 : (1 / ((n : ℝ) + 2)) ≤ 1 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
        linarith
      have hcpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 2)) :=
        ENNReal.ofReal_pos.mpr hpos
      refine measure_lt_top_of_lintegral_le
        (c := ENNReal.ofReal (1 / ((n : ℝ) + 2)) ^ k) ?_ ?_ ?_ hint
      · exact ENNReal.pow_pos hcpos k
      · exact (isClosed_le (continuous_const (y := (1 / ((n : ℝ) + 2))))
          (continuous_norm (E := EuclideanSpace ℝ (Fin d)))).measurableSet
      · intro x hx
        have hx1 : (1 / ((n : ℝ) + 2)) ≤ ‖x‖ := hx
        have hxpow : ENNReal.ofReal (1 / ((n : ℝ) + 2)) ^ k ≤ ‖x‖ₑ ^ k := by
          have hle : ENNReal.ofReal (1 / ((n : ℝ) + 2)) ≤ ‖x‖ₑ := by
            simpa [ofReal_norm] using ENNReal.ofReal_le_ofReal hx1
          exact pow_le_pow_left' hle k
        have hcpow_le1 : ENNReal.ofReal (1 / ((n : ℝ) + 2)) ^ k ≤ 1 := by
          refine hpow_le_self _ ?_
          simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hle1
        exact le_min hxpow hcpow_le1
  refine Measure.sigmaFinite_of_countable (S := Set.range B) (Set.countable_range B) ?_ ?_
  · rintro s ⟨n, rfl⟩
    exact hBfin n
  · ext x
    simp only [Set.mem_sUnion, Set.mem_range, Set.mem_univ, iff_true]
    by_cases hx : x = 0
    · refine ⟨B 0, ⟨0, rfl⟩, ?_⟩
      simp [B, hx]
    · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      obtain ⟨k, hk'⟩ := exists_nat_gt (1 / ‖x‖)
      refine ⟨B (k + 1), ⟨k + 1, rfl⟩, ?_⟩
      simp only [B, Set.mem_ofPred_eq]
      have hk'' : 1 / ‖x‖ < (k : ℝ) + 1 := by
        have : (k : ℝ) < (k : ℝ) + 1 := by linarith
        linarith
      have hden : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      rw [div_le_iff₀ hden]
      have hmul : (1 / ‖x‖) * ‖x‖ < ((k : ℝ) + 2) * ‖x‖ := by
        apply mul_lt_mul_of_pos_right ?_ hpos
        linarith
      have h1 : (1 / ‖x‖) * ‖x‖ = 1 := by field_simp
      have hmain : (1 : ℝ) < ((k : ℝ) + 2) * ‖x‖ := by linarith
      nlinarith

/-- A Lévy measure in the sense of the definition of this library is σ-finite. -/
theorem sigmaFinite_of_isLevyMeasure {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (h : ν.IsLevyMeasure) : SigmaFinite ν :=
  sigmaFinite_of_lintegral_pow_lt_top (k := 2) h.zero h.lintegral_lt_top

/-- The Lévy measure of an orthant pair is σ-finite. -/
theorem sigmaFinite_of_orthantPair {d : ℕ} (T : OrthantPair d) : SigmaFinite T.levy :=
  sigmaFinite_of_lintegral_pow_lt_top (k := 1) T.levy_zero (by simpa using T.lintegral_lt_top)
/-- The integral over a finite-intensity measurable set has the compound Poisson law with
intensity obtained by pushing forward the restricted intensity. -/
theorem hasLaw_poissonIntegral_compoundPoisson
    (integral_cexp_poisson : ∀ {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {k : ℕ}
      {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
      (_h : IsPoissonProcess η ν P) {A : Set S} (_hA : MeasurableSet A) (_hνA : ν A ≠ ∞)
      {f : S → EuclideanSpace ℝ (Fin k)} (_hf : Measurable f) (u : EuclideanSpace ℝ (Fin k)),
      AEMeasurable (fun ω ↦ ∫ x in A, f x ∂η ω) P ∧ (∀ᵐ ω ∂P, IntegrableOn f A (η ω)) ∧
        ∫ ω, cexp (⟪u, ∫ x in A, f x ∂η ω⟫ * I) ∂P =
          cexp (∫ x in A, (cexp (⟪u, f x⟫ * I) - 1) ∂ν))
    {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {k : ℕ}
    {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
    (hη : IsPoissonProcess η ν P) {A : Set S} (hA : MeasurableSet A) (hνA : ν A ≠ ∞)
    {f : S → EuclideanSpace ℝ (Fin k)} (hf : Measurable f) :
    HasLaw (fun ω ↦ ∫ x in A, f x ∂η ω) (((ν.restrict A).map f).compoundPoisson) P := by
  have hνfin : IsFiniteMeasure (ν.restrict A) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hνA
  have hρfin : IsFiniteMeasure ((ν.restrict A).map f) := inferInstance
  have hprob : IsProbabilityMeasure (((ν.restrict A).map f).compoundPoisson) :=
    isProbabilityMeasure_compoundPoisson ((ν.restrict A).map f)
  have hsupp := integral_cexp_poisson hη hA hνA hf
  refine ⟨(hsupp 0).1, ?_⟩
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  have hY : HasLaw (fun ω ↦ ∫ x in A, f x ∂η ω)
      (P.map fun ω ↦ ∫ x in A, f x ∂η ω) P := hasLaw_map (hsupp u).1
  rw [show charFun (P.map fun ω ↦ ∫ x in A, f x ∂η ω) u =
      ∫ ω, cexp (⟪u, ∫ x in A, f x ∂η ω⟫ * I) ∂P by
    rw [charFun_apply]
    rw [integral_map (hsupp u).1 (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp [real_inner_comm]]
  rw [charFun_compoundPoisson]
  have hInt :
      ∫ y, (cexp (⟪u, y⟫ * I) - 1) ∂((ν.restrict A).map f) =
        ∫ x in A, (cexp (⟪u, f x⟫ * I) - 1) ∂ν := by
    rw [integral_map hf.aemeasurable (by fun_prop)]
  rw [hInt]
  exact (hsupp u).2.2

/-- `MemLp id 2 μ` is equivalent to finiteness of the second moment integral. -/
theorem memLp_id_two_iff_lintegral {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ ↔
      ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ < ∞ := by
  rw [memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable]
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) => ‖(‖x‖ ^ 2 : ℝ)‖ₑ) =
      fun x => ‖x‖ₑ ^ 2 := by
    funext x
    rw [Real.enorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg x), ← ofReal_norm]
  have h : Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2) μ ↔
      ∫⁻ x, ‖(‖x‖ ^ 2 : ℝ)‖ₑ ∂μ < ∞ := by
    constructor
    · intro hf; exact hf.2
    · intro hf
      exact ⟨by fun_prop, hf⟩
  simp only [id_eq]
  rw [h, hfun]

/-- The square of the norm is integrable for a measure in `L²`. -/
theorem integrable_norm_sq_of_memLp_id_two {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (h : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp h

/-- The norm is integrable for a finite measure in `L²`. -/
theorem integrable_norm_of_memLp_id_two {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (h : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖) μ := by
  have hsq := integrable_norm_sq_of_memLp_id_two h
  have hbd : Integrable (fun x : EuclideanSpace ℝ (Fin d) => 1 + ‖x‖ ^ 2) μ :=
    (integrable_const (1 : ℝ)).add hsq
  refine hbd.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
  have : 0 ≤ ‖x‖ := norm_nonneg x
  nlinarith [sq_nonneg (‖x‖ - 1)]

/-- Every coordinate is integrable for a finite measure in `L²`. -/
theorem integrable_coord_of_memLp_id_two {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (h : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ) (i : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => x i) μ := by
  have hnorm := integrable_norm_of_memLp_id_two h
  refine hnorm.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  have hle : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hle

/-- Every coordinate product is integrable for a finite measure in `L²`. -/
theorem integrable_coord_mul_coord_of_memLp_id_two {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (h : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (i j : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => x i * x j) μ := by
  have hsq := integrable_norm_sq_of_memLp_id_two h
  refine hsq.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  have hi : |x i| ≤ ‖x‖ := by
    simpa using PiLp.norm_apply_le x i
  have hj : |x j| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using PiLp.norm_apply_le x j
  calc |x i * x j| = |x i| * |x j| := abs_mul _ _
    _ ≤ ‖x‖ * ‖x‖ := mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
    _ = ‖x‖ ^ 2 := by ring

/-- The identity is integrable for a finite measure in `L²`. -/
theorem integrable_id_of_memLp_id_two {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (h : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ) :
    Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ := by
  have hnorm := integrable_norm_of_memLp_id_two h
  refine hnorm.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  simp

/-- Convolution preserves `L²` integrability of the identity for finite measures. -/
theorem memLp_id_two_conv {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν) :
    MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 (μ ∗ ν) := by
  rw [memLp_id_two_iff_lintegral]
  have hμ2 : ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ < ∞ := (memLp_id_two_iff_lintegral).mp hμ
  have hν2 : ∫⁻ x, ‖x‖ₑ ^ 2 ∂ν < ∞ := (memLp_id_two_iff_lintegral).mp hν
  have hconv := Measure.lintegral_conv (μ := μ) (ν := ν)
    (f := fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ₑ ^ 2) (by fun_prop)
  rw [hconv]
  have hbound : ∫⁻ x, ∫⁻ y, ‖x + y‖ₑ ^ 2 ∂ν ∂μ ≤
      ∫⁻ x, ∫⁻ y, (2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2) ∂ν ∂μ := by
    refine lintegral_mono fun x => lintegral_mono fun y => ?_
    have hreal : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
      have hsum : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
      have hsq_le : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hsum 2
      have h2 : (‖x‖ + ‖y‖) ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
        nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
      exact hsq_le.trans h2
    calc ‖x + y‖ₑ ^ 2 = ENNReal.ofReal (‖x + y‖ ^ 2) := by
          rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      _ ≤ ENNReal.ofReal (2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2) := ENNReal.ofReal_le_ofReal hreal
      _ = 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]
          simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          simp_rw [ENNReal.ofReal_ofNat]
          simp_rw [ENNReal.ofReal_pow (norm_nonneg x), ENNReal.ofReal_pow (norm_nonneg y)]
          rw [← ofReal_norm, ← ofReal_norm]
  refine lt_of_le_of_lt hbound ?_
  have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫⁻ y, (2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2) ∂ν =
        2 * ‖x‖ₑ ^ 2 * ν Set.univ + 2 * (∫⁻ y, ‖y‖ₑ ^ 2 ∂ν) := by
    intro x
    rw [lintegral_add_left (f := fun _ : EuclideanSpace ℝ (Fin d) => 2 * ‖x‖ₑ ^ 2)
      (g := fun y : EuclideanSpace ℝ (Fin d) => 2 * ‖y‖ₑ ^ 2) (by fun_prop)]
    rw [lintegral_const, lintegral_const_mul'' 2 (by fun_prop)]
  simp_rw [hinner]
  rw [lintegral_add_left (f := fun x : EuclideanSpace ℝ (Fin d) => 2 * ‖x‖ₑ ^ 2 * ν Set.univ)
    (g := fun _ : EuclideanSpace ℝ (Fin d) => 2 * (∫⁻ y, ‖y‖ₑ ^ 2 ∂ν)) (by fun_prop)]
  have hfirst : ∫⁻ a : EuclideanSpace ℝ (Fin d), 2 * ‖a‖ₑ ^ 2 * ν Set.univ ∂μ =
      2 * ν Set.univ * (∫⁻ a, ‖a‖ₑ ^ 2 ∂μ) := by
    calc ∫⁻ a : EuclideanSpace ℝ (Fin d), 2 * ‖a‖ₑ ^ 2 * ν Set.univ ∂μ
        = ∫⁻ a, (2 * ν Set.univ) * ‖a‖ₑ ^ 2 ∂μ := by
          congr 1 with a; ring
      _ = 2 * ν Set.univ * ∫⁻ a, ‖a‖ₑ ^ 2 ∂μ :=
          lintegral_const_mul'' (2 * ν Set.univ) (by fun_prop)
  have hsecond : ∫⁻ _a : EuclideanSpace ℝ (Fin d), 2 * (∫⁻ y, ‖y‖ₑ ^ 2 ∂ν) ∂μ =
      2 * (∫⁻ y, ‖y‖ₑ ^ 2 ∂ν) * μ Set.univ := by
    rw [lintegral_const]
  rw [hfirst, hsecond]
  have hμuniv : μ Set.univ ≠ ⊤ := measure_ne_top μ _
  have hνuniv : ν Set.univ ≠ ⊤ := measure_ne_top ν _
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ ?_) hμ2
    · norm_num
    · exact lt_top_iff_ne_top.mpr hνuniv
  · refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ hν2) ?_
    · norm_num
    · exact lt_top_iff_ne_top.mpr hμuniv

/-- Convolution powers of a finite measure retain `L²` integrability of the identity. -/
theorem memLp_id_two_convPower {d : ℕ} {ρ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure ρ]
    (hρ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ρ) (n : ℕ) :
    MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 (ρ.convPower n) := by
  induction n with
  | zero =>
    rw [memLp_id_two_iff_lintegral]
    simp [Measure.convPower]
  | succ n ih =>
    have hfin : IsFiniteMeasure (ρ.convPower n) := isFiniteMeasure_convPower ρ n
    rw [Measure.convPower]
    exact memLp_id_two_conv ih hρ

/-- First coordinate moment of a convolution. -/
theorem integral_conv_coord {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν) (i : Fin d) :
    ∫ z, z i ∂(μ ∗ ν) =
      ν.real Set.univ * (∫ x, x i ∂μ) + μ.real Set.univ * (∫ y, y i ∂ν) := by
  have hμν := memLp_id_two_conv hμ hν
  have hμν_fin : IsFiniteMeasure (μ ∗ ν) := inferInstance
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) => z i) (μ ∗ ν) :=
    integrable_coord_of_memLp_id_two hμν i
  rw [MeasureTheory.integral_conv hint]
  have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ y, (x + y) i ∂ν = x i * ν.real Set.univ + ∫ y, y i ∂ν := by
    intro x
    have hsplit : (fun y : EuclideanSpace ℝ (Fin d) => (x + y) i) =
        fun y => x i + y i := by funext y; simp
    rw [hsplit, integral_add (integrable_const (x i))
      (integrable_coord_of_memLp_id_two hν i), integral_const]
    simp [mul_comm]
  simp_rw [hinner]
  have hterm1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      x i * ν.real Set.univ) μ :=
    (integrable_coord_of_memLp_id_two hμ i).mul_const _
  have hterm2 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) =>
      ∫ y, y i ∂ν) μ := integrable_const _
  rw [integral_add hterm1 hterm2, integral_mul_const, integral_const]
  ring

/-- Second coordinate moment of a convolution. -/
theorem integral_conv_coord_mul_coord {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (i j : Fin d) :
    ∫ z, z i * z j ∂(μ ∗ ν) =
      ν.real Set.univ * (∫ x, x i * x j ∂μ) +
        μ.real Set.univ * (∫ y, y i * y j ∂ν) +
        (∫ x, x i ∂μ) * (∫ y, y j ∂ν) +
        (∫ x, x j ∂μ) * (∫ y, y i ∂ν) := by
  have hμν := memLp_id_two_conv hμ hν
  have hμν_fin : IsFiniteMeasure (μ ∗ ν) := inferInstance
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) => z i * z j) (μ ∗ ν) :=
    integrable_coord_mul_coord_of_memLp_id_two hμν i j
  rw [MeasureTheory.integral_conv hint]
  have hμi := integrable_coord_of_memLp_id_two hμ i
  have hμj := integrable_coord_of_memLp_id_two hμ j
  have hμij := integrable_coord_mul_coord_of_memLp_id_two hμ i j
  have hνi := integrable_coord_of_memLp_id_two hν i
  have hνj := integrable_coord_of_memLp_id_two hν j
  have hνij := integrable_coord_mul_coord_of_memLp_id_two hν i j
  have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ y, (x + y) i * (x + y) j ∂ν =
        x i * x j * ν.real Set.univ + (∫ y, y i * y j ∂ν) +
          x i * (∫ y, y j ∂ν) + x j * (∫ y, y i ∂ν) := by
    intro x
    have hsplit : (fun y : EuclideanSpace ℝ (Fin d) => (x + y) i * (x + y) j) =
        fun y => (x i * x j + y i * y j) + (x i * y j + x j * y i) := by
      funext y; simp; ring
    rw [hsplit]
    have hA : Integrable (fun y : EuclideanSpace ℝ (Fin d) => x i * x j + y i * y j) ν :=
      (integrable_const (x i * x j)).add hνij
    have hB : Integrable (fun y : EuclideanSpace ℝ (Fin d) => x i * y j + x j * y i) ν :=
      (hνj.const_mul (x i)).add (hνi.const_mul (x j))
    rw [integral_add hA hB, integral_add (integrable_const (x i * x j)) hνij,
      integral_add (hνj.const_mul (x i)) (hνi.const_mul (x j)),
      integral_const, integral_const_mul, integral_const_mul]
    ring
  simp_rw [hinner]
  let A : EuclideanSpace ℝ (Fin d) → ℝ := fun x => x i * x j * ν.real Set.univ
  let B : EuclideanSpace ℝ (Fin d) → ℝ := fun _ => ∫ y, y i * y j ∂ν
  let C : EuclideanSpace ℝ (Fin d) → ℝ := fun x => x i * (∫ y, y j ∂ν)
  let D : EuclideanSpace ℝ (Fin d) → ℝ := fun x => x j * (∫ y, y i ∂ν)
  have hAint : Integrable A μ := (hμij.mul_const _)
  have hBint : Integrable B μ := integrable_const _
  have hCint : Integrable C μ := hμi.mul_const _
  have hDint : Integrable D μ := hμj.mul_const _
  have hD' : Integrable (fun x : EuclideanSpace ℝ (Fin d) => x j * (∫ y, y i ∂ν)) μ :=
    hμj.mul_const _
  have hAB : Integrable (fun x : EuclideanSpace ℝ (Fin d) => A x + B x) μ := hAint.add hBint
  have hABC : Integrable (fun x : EuclideanSpace ℝ (Fin d) => A x + B x + C x) μ := hAB.add hCint
  rw [integral_add hABC hDint, integral_add hAB hCint, integral_add hAint hBint,
    integral_mul_const, integral_const, integral_mul_const, integral_mul_const]
  ring

/-- The real total mass of a convolution power. -/
theorem real_univ_convPower {d : ℕ} {ρ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure ρ] (n : ℕ) :
    (ρ.convPower n).real Set.univ = (ρ.real Set.univ) ^ n := by
  rw [measureReal_def, convPower_univ, ENNReal.toReal_pow, measureReal_def]

/-- First coordinate moment of a convolution power. -/
theorem integral_convPower_coord {d : ℕ} {ρ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure ρ]
    (hρ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ρ)
    (n : ℕ) (i : Fin d) :
    ∫ x, x i ∂(ρ.convPower n) =
      (n : ℝ) * (ρ.real Set.univ) ^ (n - 1) * (∫ x, x i ∂ρ) := by
  induction n with
  | zero =>
    simp [Measure.convPower]
  | succ n ih =>
    have hfin_n : IsFiniteMeasure (ρ.convPower n) := isFiniteMeasure_convPower ρ n
    have hmem_n := memLp_id_two_convPower hρ n
    rw [Measure.convPower, integral_conv_coord hmem_n hρ i, ih, real_univ_convPower]
    rcases n with _ | n
    · simp
    · rw [Nat.succ_sub_one, Nat.succ_sub_one, pow_succ (ρ.real Set.univ) n]
      push_cast
      ring

/-- Elementary arithmetic identity in the induction for second moments of convolution powers. -/
lemma convPower_mul_coord_step (m Q Mi Mj : ℝ) (n : ℕ) :
    m * ((n : ℝ) * m ^ (n - 1) * Q + (n : ℝ) * ((n - 1 : ℕ) : ℝ) * m ^ (n - 2) * Mi * Mj) +
        m ^ n * Q + ((n : ℝ) * m ^ (n - 1) * Mi) * Mj +
        ((n : ℝ) * m ^ (n - 1) * Mj) * Mi =
      ((n + 1 : ℕ) : ℝ) * m ^ (n + 1 - 1) * Q +
        (((n + 1 : ℕ) : ℝ) * (((n + 1) - 1 : ℕ) : ℝ) * m ^ (n + 1 - 2) * Mi) * Mj := by
  rcases n with _ | k
  · simp
  · rcases k with _ | l
    · simp; ring
    · have h1 : (l + 2 : ℕ) - 1 = l + 1 := by omega
      have h2 : (l + 2 : ℕ) - 2 = l := by omega
      have h3 : (l + 2 + 1 : ℕ) - 1 = l + 2 := by omega
      have h4 : (l + 2 + 1 : ℕ) - 2 = l + 1 := by omega
      have h5 : l + 2 = l + 1 + 1 := by omega
      rw [h1, h2, h3, h4, h5]
      rw [pow_succ' m (l + 1), pow_succ' m l]
      push_cast
      ring

/-- Second coordinate moment of a convolution power. -/
theorem integral_convPower_coord_mul_coord {d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ρ]
    (hρ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ρ)
    (n : ℕ) (i j : Fin d) :
    ∫ x, x i * x j ∂(ρ.convPower n) =
      (n : ℝ) * (ρ.real Set.univ) ^ (n - 1) * (∫ x, x i * x j ∂ρ) +
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (ρ.real Set.univ) ^ (n - 2) *
          (∫ x, x i ∂ρ) * (∫ x, x j ∂ρ) := by
  induction n with
  | zero =>
    simp [Measure.convPower]
  | succ n ih =>
    have hfin_n : IsFiniteMeasure (ρ.convPower n) := isFiniteMeasure_convPower ρ n
    have hmem_n := memLp_id_two_convPower hρ n
    rw [Measure.convPower, integral_conv_coord_mul_coord hmem_n hρ i j, ih,
      integral_convPower_coord hρ n i, integral_convPower_coord hρ n j,
      real_univ_convPower]
    exact convPower_mul_coord_step (ρ.real Set.univ) (∫ x, x i * x j ∂ρ)
      (∫ x, x i ∂ρ) (∫ x, x j ∂ρ) n

/-- Second-moment estimate for a convolution. -/
theorem lintegral_norm_sq_conv_le {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∫⁻ z, ‖z‖ₑ ^ 2 ∂(μ ∗ ν) ≤
      2 * (∫⁻ x, ‖x‖ₑ ^ 2 ∂μ) * ν Set.univ +
        2 * (∫⁻ y, ‖y‖ₑ ^ 2 ∂ν) * μ Set.univ := by
  have hconv := Measure.lintegral_conv (μ := μ) (ν := ν)
    (f := fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ₑ ^ 2) (by fun_prop)
  rw [hconv]
  have hbound : ∫⁻ x, ∫⁻ y, ‖x + y‖ₑ ^ 2 ∂ν ∂μ ≤
      ∫⁻ x, ∫⁻ y, (2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2) ∂ν ∂μ := by
    refine lintegral_mono fun x => lintegral_mono fun y => ?_
    have hreal : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
      have hsum : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
      have hsq_le : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hsum 2
      have h2 : (‖x‖ + ‖y‖) ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
        nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
      exact hsq_le.trans h2
    calc ‖x + y‖ₑ ^ 2 = ENNReal.ofReal (‖x + y‖ ^ 2) := by
          rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      _ ≤ ENNReal.ofReal (2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2) := ENNReal.ofReal_le_ofReal hreal
      _ = 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]
          simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          simp_rw [ENNReal.ofReal_ofNat]
          simp_rw [ENNReal.ofReal_pow (norm_nonneg x), ENNReal.ofReal_pow (norm_nonneg y)]
          rw [← ofReal_norm, ← ofReal_norm]
  refine hbound.trans_eq ?_
  have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫⁻ y, (2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2) ∂ν =
        2 * ‖x‖ₑ ^ 2 * ν Set.univ + 2 * (∫⁻ y, ‖y‖ₑ ^ 2 ∂ν) := by
    intro x
    rw [lintegral_add_left (f := fun _ : EuclideanSpace ℝ (Fin d) => 2 * ‖x‖ₑ ^ 2)
      (g := fun y : EuclideanSpace ℝ (Fin d) => 2 * ‖y‖ₑ ^ 2) (by fun_prop)]
    rw [lintegral_const, lintegral_const_mul'' 2 (by fun_prop)]
  simp_rw [hinner]
  rw [lintegral_add_left (f := fun x : EuclideanSpace ℝ (Fin d) => 2 * ‖x‖ₑ ^ 2 * ν Set.univ)
    (g := fun _ : EuclideanSpace ℝ (Fin d) => 2 * (∫⁻ y, ‖y‖ₑ ^ 2 ∂ν)) (by fun_prop)]
  have hfirst : ∫⁻ a : EuclideanSpace ℝ (Fin d), 2 * ‖a‖ₑ ^ 2 * ν Set.univ ∂μ =
      2 * (∫⁻ a, ‖a‖ₑ ^ 2 ∂μ) * ν Set.univ := by
    calc ∫⁻ a : EuclideanSpace ℝ (Fin d), 2 * ‖a‖ₑ ^ 2 * ν Set.univ ∂μ
        = ∫⁻ a, (2 * ν Set.univ) * ‖a‖ₑ ^ 2 ∂μ := by
          congr 1 with a; ring
      _ = 2 * ν Set.univ * ∫⁻ a, ‖a‖ₑ ^ 2 ∂μ :=
          lintegral_const_mul'' (2 * ν Set.univ) (by fun_prop)
      _ = 2 * (∫⁻ a, ‖a‖ₑ ^ 2 ∂μ) * ν Set.univ := by ring
  have hsecond : ∫⁻ _a : EuclideanSpace ℝ (Fin d), 2 * (∫⁻ y, ‖y‖ₑ ^ 2 ∂ν) ∂μ =
      2 * (∫⁻ y, ‖y‖ₑ ^ 2 ∂ν) * μ Set.univ := by
    rw [lintegral_const]
  rw [hfirst, hsecond]

/-- Crude exponential bound for the second moment of convolution powers. -/
theorem lintegral_norm_sq_convPower_le {d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ρ] (n : ℕ) :
    ∫⁻ x, ‖x‖ₑ ^ 2 ∂(ρ.convPower n) ≤
      max 1 (∫⁻ x, ‖x‖ₑ ^ 2 ∂ρ) *
        (ENNReal.ofReal (4 * (ρ.real Set.univ + 1))) ^ n := by
  let M2 : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ x, ‖x‖ₑ ^ 2 ∂(ρ.convPower n)
  let E : ℝ≥0∞ := ∫⁻ x, ‖x‖ₑ ^ 2 ∂ρ
  let C : ℝ≥0∞ := max 1 E
  let m : ℝ := ρ.real Set.univ
  let B : ℝ≥0∞ := ENNReal.ofReal (4 * (m + 1))
  have hm_eq : ρ Set.univ = ENNReal.ofReal m := by
    change ρ Set.univ = ENNReal.ofReal (ρ.real Set.univ)
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ρ _)]
  have hm_nonneg : 0 ≤ m := by unfold m; exact measureReal_nonneg
  have hB_eq : B = 4 * (ρ Set.univ + 1) := by
    change ENNReal.ofReal (4 * (ρ.real Set.univ + 1)) = 4 * (ρ Set.univ + 1)
    rw [hm_eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add hm_nonneg zero_le_one]
    have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num [ENNReal.ofReal_ofNat]
    rw [h4, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  have hbase : M2 0 ≤ C * B ^ 0 := by
    simp [M2, C, Measure.convPower]
  have step : ∀ k, M2 k ≤ C * B ^ k → M2 (k + 1) ≤ C * B ^ (k + 1) := by
    intro k ih
    have hfin_k : IsFiniteMeasure (ρ.convPower k) := isFiniteMeasure_convPower ρ k
    have hstep0 : M2 (k + 1) ≤
        2 * (ENNReal.ofReal m * M2 k) + 2 * ((ENNReal.ofReal m) ^ k * E) := by
      have h := lintegral_norm_sq_conv_le (μ := ρ.convPower k) (ν := ρ)
      rw [convPower_univ, hm_eq] at h
      simpa [M2, E, Measure.convPower, mul_assoc, mul_comm, mul_left_comm] using h
    have hE : E ≤ C := le_max_right _ _
    have hmleB : ENNReal.ofReal m ≤ B := by
      refine ENNReal.ofReal_le_ofReal ?_
      have := hm_nonneg
      nlinarith
    have hmCastPow : (ENNReal.ofReal m) ^ k ≤ B ^ k := pow_le_pow_left' hmleB k
    have hstep1 : 2 * (ENNReal.ofReal m * M2 k) + 2 * ((ENNReal.ofReal m) ^ k * E) ≤
        2 * (ENNReal.ofReal m * (C * B ^ k)) + 2 * (C * B ^ k) := by
      have h1 : ENNReal.ofReal m * M2 k ≤ ENNReal.ofReal m * (C * B ^ k) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      have h2 : (ENNReal.ofReal m) ^ k * E ≤ C * B ^ k := by
        calc (ENNReal.ofReal m) ^ k * E ≤ B ^ k * C :=
              mul_le_mul hmCastPow hE (by positivity) (by positivity)
          _ = C * B ^ k := by ring
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
        (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hstep2 : 2 * (ENNReal.ofReal m * (C * B ^ k)) + 2 * (C * B ^ k) ≤
        C * B ^ (k + 1) := by
      have hfactor : 2 * (ENNReal.ofReal m * (C * B ^ k)) + 2 * (C * B ^ k) =
          (2 * ENNReal.ofReal m + 2) * (C * B ^ k) := by ring
      rw [hfactor, pow_succ]
      have hle : 2 * ENNReal.ofReal m + 2 ≤ B := by
        have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num [ENNReal.ofReal_ofNat]
        rw [h2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_add (by positivity) (by norm_num : (0 : ℝ) ≤ 2)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := hm_nonneg
        nlinarith
      calc (2 * ENNReal.ofReal m + 2) * (C * B ^ k) ≤ B * (C * B ^ k) := by gcongr
        _ = C * (B ^ k * B) := by ring
    exact hstep0.trans (hstep1.trans hstep2)
  change M2 n ≤ C * B ^ n
  exact Nat.rec hbase step n
/-- A compound Poisson law with finite second-moment intensity lies in `L²`. -/
theorem memLp_id_two_compoundPoisson {d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ρ]
    (hρ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ρ) :
    MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ρ.compoundPoisson := by
  rw [memLp_id_two_iff_lintegral]
  have hE : ∫⁻ x, ‖x‖ₑ ^ 2 ∂ρ < ∞ := (memLp_id_two_iff_lintegral).mp hρ
  let b : ℝ := 4 * (ρ.real Set.univ + 1)
  let B : ℝ≥0∞ := ENNReal.ofReal b
  let C : ℝ≥0∞ := max 1 (∫⁻ x, ‖x‖ₑ ^ 2 ∂ρ)
  have hb_nonneg : 0 ≤ b := by unfold b; positivity
  have hC : C < ∞ := max_lt ENNReal.one_lt_top hE
  have hB : B < ∞ := ENNReal.ofReal_lt_top
  have hterm : ∀ n : ℕ,
      ∫⁻ x, ‖x‖ₑ ^ 2 ∂(((Nat.factorial n : ℝ≥0∞)⁻¹) • ρ.convPower n) ≤
        C * ENNReal.ofReal (b ^ n / (Nat.factorial n : ℝ)) := by
    intro n
    rw [lintegral_smul_measure, smul_eq_mul]
    have hconv := lintegral_norm_sq_convPower_le (ρ := ρ) n
    rw [← ENNReal.ofReal_pow (show (0 : ℝ) ≤ 4 * (ρ.real Set.univ + 1) by positivity)] at hconv
    change ∫⁻ x, ‖x‖ₑ ^ 2 ∂(ρ.convPower n) ≤
      C * ENNReal.ofReal (b ^ n) at hconv
    calc (Nat.factorial n : ℝ≥0∞)⁻¹ * ∫⁻ x, ‖x‖ₑ ^ 2 ∂(ρ.convPower n)
        ≤ (Nat.factorial n : ℝ≥0∞)⁻¹ * (C * ENNReal.ofReal (b ^ n)) :=
          mul_le_mul_of_nonneg_left hconv (by positivity)
      _ = C * (ENNReal.ofReal ((Nat.factorial n : ℝ)⁻¹) * ENNReal.ofReal (b ^ n)) := by
          have hinv : (Nat.factorial n : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((Nat.factorial n : ℝ)⁻¹) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (Nat.factorial n : ℝ))]
          rw [hinv]
          ring
      _ = C * ENNReal.ofReal ((Nat.factorial n : ℝ)⁻¹ * b ^ n) := by
          rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (Nat.factorial n : ℝ)⁻¹)]
      _ = C * ENNReal.ofReal (b ^ n / (Nat.factorial n : ℝ)) := by
          congr 2
          ring
  have hsum_le : (∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞)⁻¹ *
        ∫⁻ x, ‖x‖ₑ ^ 2 ∂(ρ.convPower n))) ≤
      C * ENNReal.ofReal (Real.exp b) := by
    calc (∑' n : ℕ, (Nat.factorial n : ℝ≥0∞)⁻¹ * ∫⁻ x, ‖x‖ₑ ^ 2 ∂(ρ.convPower n))
        ≤ ∑' n : ℕ, C * ENNReal.ofReal (b ^ n / (Nat.factorial n : ℝ)) := by
          refine ENNReal.tsum_le_tsum fun n => ?_
          simpa [lintegral_smul_measure, smul_eq_mul] using hterm n
      _ = C * ∑' n : ℕ, ENNReal.ofReal (b ^ n / (Nat.factorial n : ℝ)) := by
          rw [ENNReal.tsum_mul_left]
      _ = C * ENNReal.ofReal (Real.exp b) := by
          congr 1
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
            (Real.summable_pow_div_factorial b)]
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [Measure.compoundPoisson, lintegral_smul_measure, lintegral_sum_measure]
  simp only [smul_eq_mul]
  refine ENNReal.mul_lt_top ?_ ?_
  · exact ENNReal.ofReal_lt_top
  · have hle : ∑' n : ℕ, ∫⁻ x, ‖x‖ₑ ^ 2 ∂(((Nat.factorial n : ℝ≥0∞)⁻¹) • ρ.convPower n) ≤
        C * ENNReal.ofReal (Real.exp b) := by
      calc (∑' n : ℕ, ∫⁻ x, ‖x‖ₑ ^ 2 ∂(((Nat.factorial n : ℝ≥0∞)⁻¹) • ρ.convPower n))
          = ∑' n : ℕ, (Nat.factorial n : ℝ≥0∞)⁻¹ * ∫⁻ x, ‖x‖ₑ ^ 2 ∂(ρ.convPower n) := by
            refine tsum_congr fun n => ?_
            rw [lintegral_smul_measure, smul_eq_mul]
        _ ≤ C * ENNReal.ofReal (Real.exp b) := hsum_le
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top)

/-- Exponential series after differentiating once: `∑ n m^(n-1) / n! = exp m`. -/
theorem hasSum_factorial_mul_pow_pred (m : ℝ) :
    HasSum (fun n : ℕ => (Nat.factorial n : ℝ)⁻¹ * ((n : ℝ) * m ^ (n - 1))) (Real.exp m) := by
  let F : ℕ → ℝ := fun n => m ^ n / (Nat.factorial n : ℝ)
  have hFsum : Summable F := Real.summable_pow_div_factorial m
  have hFtsum : ∑' n, F n = Real.exp m := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hF : HasSum F (Real.exp m) := by
    rw [← hFtsum]
    exact hFsum.hasSum
  let G : ℕ → ℝ := fun n =>
    (Nat.factorial n : ℝ)⁻¹ * ((n : ℝ) * m ^ (n - 1))
  have hG1 : HasSum (fun n : ℕ => G (n + 1)) (Real.exp m) := by
    have hfun : (fun n : ℕ => G (n + 1)) = F := by
      funext n
      simp only [G, F]
      rw [Nat.factorial_succ, show n + 1 - 1 = n by omega]
      push_cast
      have hfac : ((Nat.factorial n : ℕ) : ℝ) ≠ 0 := by positivity
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hfun]
    exact hF
  have hG := (hasSum_nat_add_iff (f := G) 1).mp hG1
  have hG0 : G 0 = 0 := by simp [G]
  simpa [hG0] using hG

/-- Exponential series after differentiating twice:
`∑ n(n-1) m^(n-2) / n! = exp m`. -/
theorem hasSum_factorial_mul_pow_pred_two (m : ℝ) :
    HasSum (fun n : ℕ =>
      (Nat.factorial n : ℝ)⁻¹ * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * m ^ (n - 2)))
        (Real.exp m) := by
  let F : ℕ → ℝ := fun n => m ^ n / (Nat.factorial n : ℝ)
  have hFsum : Summable F := Real.summable_pow_div_factorial m
  have hFtsum : ∑' n, F n = Real.exp m := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hF : HasSum F (Real.exp m) := by
    rw [← hFtsum]
    exact hFsum.hasSum
  let G : ℕ → ℝ := fun n =>
    (Nat.factorial n : ℝ)⁻¹ * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * m ^ (n - 2))
  have hG2 : HasSum (fun n : ℕ => G (n + 2)) (Real.exp m) := by
    have hfun : (fun n : ℕ => G (n + 2)) = F := by
      funext n
      simp only [G, F]
      rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega]
      have hfac2 : Nat.factorial (n + 2) = (n + 2) * (n + 1) * Nat.factorial n := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
        ring
      rw [hfac2]
      push_cast
      have hfac : ((Nat.factorial n : ℕ) : ℝ) ≠ 0 := by positivity
      have h1 : (n : ℝ) + 2 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hfun]
    exact hF
  have hG := (hasSum_nat_add_iff (f := G) 2).mp hG2
  have hG0 : G 0 = 0 := by simp [G]
  have hG1 : G 1 = 0 := by simp [G]
  simpa [G, Finset.sum_range_succ, hG0, hG1] using hG

/-- Integrating against a compound Poisson law, for an integrable test function. -/
theorem integral_compoundPoisson_eq {d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ρ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f ρ.compoundPoisson) :
    ∫ x, f x ∂ρ.compoundPoisson =
      Real.exp (-ρ.real Set.univ) *
        ∑' n : ℕ, (Nat.factorial n : ℝ)⁻¹ * (∫ x, f x ∂(ρ.convPower n)) := by
  let a : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-ρ.real Set.univ))
  let μsum : Measure (EuclideanSpace ℝ (Fin d)) :=
    Measure.sum fun n : ℕ => ((Nat.factorial n : ℝ≥0∞)⁻¹) • ρ.convPower n
  have ha0 : a ≠ 0 := by
    simp only [a, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  have hatop : a ≠ ∞ := by simp [a]
  have hf' : Integrable f (a • μsum) := by
    simpa [a, μsum, Measure.compoundPoisson] using hf
  have hf_sum : Integrable f μsum := (integrable_smul_measure ha0 hatop).mp hf'
  have hcomp : ∫ x, f x ∂ρ.compoundPoisson = a.toReal * ∫ x, f x ∂μsum := by
    rw [Measure.compoundPoisson]
    change ∫ x, f x ∂(a • μsum) = a.toReal * ∫ x, f x ∂μsum
    rw [integral_smul_measure, smul_eq_mul]
  rw [hcomp, integral_sum_measure hf_sum]
  have ha_real : a.toReal = Real.exp (-ρ.real Set.univ) := by
    exact ENNReal.toReal_ofReal (Real.exp_nonneg _)
  rw [ha_real]
  congr 1
  refine tsum_congr fun n => ?_
  rw [integral_smul_measure, smul_eq_mul]
  have hcoeff : ((Nat.factorial n : ℝ≥0∞)⁻¹).toReal = (Nat.factorial n : ℝ)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [hcoeff]

/-- The first coordinate moment of a compound Poisson law. -/
theorem integral_compoundPoisson_coord {d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ρ]
    (hρ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ρ) (i : Fin d) :
    ∫ x, x i ∂ρ.compoundPoisson = ∫ x, x i ∂ρ := by
  have hprob : IsProbabilityMeasure ρ.compoundPoisson := isProbabilityMeasure_compoundPoisson ρ
  have hmem := memLp_id_two_compoundPoisson hρ
  have hint := integrable_coord_of_memLp_id_two hmem i
  rw [integral_compoundPoisson_eq hint]
  let M : ℝ := ∫ x, x i ∂ρ
  have hterm : ∀ n : ℕ, (Nat.factorial n : ℝ)⁻¹ * (∫ x, x i ∂(ρ.convPower n)) =
      ((Nat.factorial n : ℝ)⁻¹ * ((n : ℝ) * (ρ.real Set.univ) ^ (n - 1))) * M := by
    intro n
    rw [integral_convPower_coord hρ n i]
    ring
  rw [tsum_congr hterm, tsum_mul_right]
  have hhas := hasSum_factorial_mul_pow_pred (ρ.real Set.univ)
  rw [hhas.tsum_eq]
  have hexp : Real.exp (-ρ.real Set.univ) * Real.exp (ρ.real Set.univ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [← mul_assoc, hexp, one_mul]

/-- The second coordinate moment of a compound Poisson law. -/
theorem integral_compoundPoisson_coord_mul_coord {d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ρ]
    (hρ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ρ)
    (i j : Fin d) :
    ∫ x, x i * x j ∂ρ.compoundPoisson =
      (∫ x, x i * x j ∂ρ) + (∫ x, x i ∂ρ) * (∫ x, x j ∂ρ) := by
  have hprob : IsProbabilityMeasure ρ.compoundPoisson := isProbabilityMeasure_compoundPoisson ρ
  have hmem := memLp_id_two_compoundPoisson hρ
  have hint := integrable_coord_mul_coord_of_memLp_id_two hmem i j
  rw [integral_compoundPoisson_eq hint]
  let Q : ℝ := ∫ x, x i * x j ∂ρ
  let Mi : ℝ := ∫ x, x i ∂ρ
  let Mj : ℝ := ∫ x, x j ∂ρ
  have hterm : ∀ n : ℕ,
      (Nat.factorial n : ℝ)⁻¹ * (∫ x, x i * x j ∂(ρ.convPower n)) =
        ((Nat.factorial n : ℝ)⁻¹ * ((n : ℝ) * (ρ.real Set.univ) ^ (n - 1))) * Q +
          ((Nat.factorial n : ℝ)⁻¹ *
            ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * (ρ.real Set.univ) ^ (n - 2))) * (Mi * Mj) := by
    intro n
    rw [integral_convPower_coord_mul_coord hρ n i j]
    ring
  have h1 : HasSum (fun n : ℕ =>
      ((Nat.factorial n : ℝ)⁻¹ * ((n : ℝ) * (ρ.real Set.univ) ^ (n - 1))) * Q)
      (Real.exp (ρ.real Set.univ) * Q) :=
    (hasSum_factorial_mul_pow_pred (ρ.real Set.univ)).mul_right Q
  have h2 : HasSum (fun n : ℕ =>
      ((Nat.factorial n : ℝ)⁻¹ *
        ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * (ρ.real Set.univ) ^ (n - 2))) * (Mi * Mj))
      (Real.exp (ρ.real Set.univ) * (Mi * Mj)) :=
    (hasSum_factorial_mul_pow_pred_two (ρ.real Set.univ)).mul_right (Mi * Mj)
  have hsum := h1.add h2
  rw [tsum_congr hterm, hsum.tsum_eq]
  have hexp : Real.exp (-ρ.real Set.univ) * Real.exp (ρ.real Set.univ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [mul_add]
  simp_rw [← mul_assoc, hexp, one_mul]
  simp only [Q, Mi, Mj]

/-- Centering removes the mean from the second coordinate moment of a compound Poisson law. -/
theorem integral_compoundPoisson_centered_coord_mul_coord {d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ρ]
    (hρ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ρ)
    (i j : Fin d) :
    ∫ x, (x i - ∫ y, y i ∂ρ) * (x j - ∫ y, y j ∂ρ) ∂ρ.compoundPoisson =
      ∫ y, y i * y j ∂ρ := by
  let Mi : ℝ := ∫ y, y i ∂ρ
  let Mj : ℝ := ∫ y, y j ∂ρ
  have hprob : IsProbabilityMeasure ρ.compoundPoisson := isProbabilityMeasure_compoundPoisson ρ
  have hmem := memLp_id_two_compoundPoisson hρ
  have hint_ij : Integrable (fun x : EuclideanSpace ℝ (Fin d) => x i * x j) ρ.compoundPoisson :=
    integrable_coord_mul_coord_of_memLp_id_two hmem i j
  have hint_i : Integrable (fun x : EuclideanSpace ℝ (Fin d) => x i) ρ.compoundPoisson :=
    integrable_coord_of_memLp_id_two hmem i
  have hint_j : Integrable (fun x : EuclideanSpace ℝ (Fin d) => x j) ρ.compoundPoisson :=
    integrable_coord_of_memLp_id_two hmem j
  have heq : (fun x : EuclideanSpace ℝ (Fin d) => (x i - Mi) * (x j - Mj)) =
      fun x => (x i * x j - x j * Mi - x i * Mj) + (Mi * Mj) := by
    funext x; ring
  rw [heq]
  have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) => x i * x j - x j * Mi) ρ.compoundPoisson :=
    hint_ij.sub (hint_j.mul_const Mi)
  have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      x i * x j - x j * Mi - x i * Mj) ρ.compoundPoisson :=
    h1.sub (hint_i.mul_const Mj)
  rw [integral_add h2 (integrable_const (Mi * Mj)), integral_sub h1 (hint_i.mul_const Mj),
    integral_sub hint_ij (hint_j.mul_const Mi), integral_mul_const, integral_mul_const,
    integral_const, integral_compoundPoisson_coord_mul_coord hρ i j,
    integral_compoundPoisson_coord hρ j, integral_compoundPoisson_coord hρ i]
  have hprob_real : ρ.compoundPoisson.real Set.univ = 1 := by
    rw [measureReal_def, hprob.measure_univ, ENNReal.toReal_one]
  rw [hprob_real]
  simp only [one_smul, Mi, Mj]
  ring

/-- The squared `L²` norm of a centered compound Poisson variable is the second moment of the
intensity. -/
theorem lintegral_norm_sub_mean_compoundPoisson {d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ρ]
    (hρ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ρ)
    (m : EuclideanSpace ℝ (Fin d)) (hm : ∀ i, m i = ∫ y, y i ∂ρ) :
    ∫⁻ y, ‖y - m‖ₑ ^ 2 ∂ρ.compoundPoisson = ENNReal.ofReal (∫ y, ‖y‖ ^ 2 ∂ρ) := by
  have hprob : IsProbabilityMeasure ρ.compoundPoisson := isProbabilityMeasure_compoundPoisson ρ
  have hmem := memLp_id_two_compoundPoisson hρ
  have hcoord : ∀ i : Fin d,
      ∫⁻ y, ‖y i - m i‖ₑ ^ 2 ∂ρ.compoundPoisson =
        ENNReal.ofReal (∫ y, y i * y i ∂ρ) := by
    intro i
    have hint_i := integrable_coord_of_memLp_id_two hmem i
    have hint_ii := integrable_coord_mul_coord_of_memLp_id_two hmem i i
    have hsq_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) => (y i - m i) * (y i - m i))
        ρ.compoundPoisson := by
      have heq : (fun y : EuclideanSpace ℝ (Fin d) => (y i - m i) * (y i - m i)) =
          fun y => y i * y i + (-(2 * m i)) * y i + (m i * m i) := by
        funext y; ring
      rw [heq]
      exact (hint_ii.add (hint_i.const_mul (-(2 * m i)))).add (integrable_const _)
    have hen : (fun y : EuclideanSpace ℝ (Fin d) => ‖y i - m i‖ₑ ^ 2) =
        fun y => ENNReal.ofReal ((y i - m i) * (y i - m i)) := by
      funext y
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, pow_two]
    rw [hen, ← ofReal_integral_eq_lintegral_ofReal hsq_int
      (ae_of_all _ fun y => mul_self_nonneg _)]
    congr 1
    rw [hm i]
    exact integral_compoundPoisson_centered_coord_mul_coord hρ i i
  have hsum_lhs : ∫⁻ y, ‖y - m‖ₑ ^ 2 ∂ρ.compoundPoisson =
      ∑ i : Fin d, ∫⁻ y, ‖y i - m i‖ₑ ^ 2 ∂ρ.compoundPoisson := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) => ‖y - m‖ₑ ^ 2) =
        fun y => ∑ i : Fin d, ‖y i - m i‖ₑ ^ 2 := by
      funext y
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [EuclideanSpace.real_norm_sq_eq]
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      simp [PiLp.sub_apply, pow_two]
    rw [hfun, lintegral_finsetSum _ (fun i _ => by fun_prop)]
  rw [hsum_lhs]
  simp_rw [hcoord]
  have hint_nonneg : ∀ i : Fin d, 0 ≤ ∫ y, y i * y i ∂ρ := fun i =>
    integral_nonneg (f := fun y : EuclideanSpace ℝ (Fin d) => y i * y i)
      (fun y => mul_self_nonneg (y i))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hint_nonneg i)]
  congr 1
  have hnorm_sq_eq : (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2) =
      fun y => ∑ i : Fin d, y i * y i := by
    funext y
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hnorm_sq_eq]
  rw [integral_finsetSum Finset.univ (fun i _ => integrable_coord_mul_coord_of_memLp_id_two hρ i i)]

/-- `eLpNorm` formula for the centered compound Poisson variable. -/
theorem eLpNorm_sub_mean_compoundPoisson {d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ρ]
    (hρ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ρ)
    (m : EuclideanSpace ℝ (Fin d)) (hm : ∀ i, m i = ∫ y, y i ∂ρ) :
    eLpNorm (fun y : EuclideanSpace ℝ (Fin d) => y - m) 2 ρ.compoundPoisson =
      ENNReal.ofReal (Real.sqrt (∫ y, ‖y‖ ^ 2 ∂ρ)) := by
  have hprob : IsProbabilityMeasure ρ.compoundPoisson := isProbabilityMeasure_compoundPoisson ρ
  have hmem := memLp_id_two_compoundPoisson hρ
  have hmeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) => y - m)
      ρ.compoundPoisson := (measurable_id.sub measurable_const).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top hmeas]
  rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num]
  have hI_nonneg : 0 ≤ ∫ y, ‖y‖ ^ 2 ∂ρ :=
    integral_nonneg (f := fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2)
      (fun y => sq_nonneg ‖y‖)
  have hpow : ∫⁻ x, ‖x - m‖ₑ ^ (2 : ℝ) ∂ρ.compoundPoisson =
      ENNReal.ofReal (∫ y, ‖y‖ ^ 2 ∂ρ) := by
    simpa [ENNReal.rpow_two] using lintegral_norm_sub_mean_compoundPoisson hρ m hm
  rw [hpow]
  rw [show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num]
  rw [ENNReal.ofReal_rpow_of_nonneg hI_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
  congr 1
  rw [Real.sqrt_eq_rpow, show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num]

/-- `eLpNorm` of the centered Poisson integral over a finite-intensity set of finite second
moment. -/
theorem eLpNorm_poissonIntegral_sub_mean
    (integral_cexp_poisson : ∀ {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {k : ℕ}
      {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
      (_h : IsPoissonProcess η ν P) {A : Set S} (_hA : MeasurableSet A) (_hνA : ν A ≠ ∞)
      {f : S → EuclideanSpace ℝ (Fin k)} (_hf : Measurable f) (u : EuclideanSpace ℝ (Fin k)),
      AEMeasurable (fun ω ↦ ∫ x in A, f x ∂η ω) P ∧ (∀ᵐ ω ∂P, IntegrableOn f A (η ω)) ∧
        ∫ ω, cexp (⟪u, ∫ x in A, f x ∂η ω⟫ * I) ∂P =
          cexp (∫ x in A, (cexp (⟪u, f x⟫ * I) - 1) ∂ν))
    {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    {η : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    (hη : IsPoissonProcess η ν P) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (hνA : ν A ≠ ∞)
    (hA2 : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 (ν.restrict A)) :
    eLpNorm (fun ω ↦ (∫ x in A, x ∂η ω) - (∫ x in A, x ∂ν)) 2 P =
      ENNReal.ofReal (Real.sqrt (∫ x in A, ‖x‖ ^ 2 ∂ν)) := by
  let ρ : Measure (EuclideanSpace ℝ (Fin d)) := ν.restrict A
  have hρfin : IsFiniteMeasure ρ := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hνA
  have hLaw0 := hasLaw_poissonIntegral_compoundPoisson integral_cexp_poisson hη hA hνA
    (f := id) measurable_id
  have hLaw : HasLaw (fun ω ↦ ∫ x in A, x ∂η ω) ρ.compoundPoisson P := by
    have hmap : (ν.restrict A).map (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        ρ := by
      simp [ρ]
    simpa [hmap] using hLaw0
  let m : EuclideanSpace ℝ (Fin d) := ∫ x in A, x ∂ν
  have hint_id : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ρ :=
    integrable_id_of_memLp_id_two hA2
  have hm : ∀ i : Fin d, m i = ∫ y, y i ∂ρ := by
    intro i
    have h := ContinuousLinearMap.integral_comp_comm (L := EuclideanSpace.proj i) hint_id
    simpa [m, ρ, EuclideanSpace.coe_proj] using h.symm
  have hg : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) => y - m)
      (P.map fun ω ↦ ∫ x in A, x ∂η ω) := by
    exact (measurable_id.sub measurable_const).aestronglyMeasurable
  have hmap_id : Measure.map (fun ω ↦ ∫ x in A, x ∂η ω) P = ρ.compoundPoisson := by
    simpa [ρ] using hLaw.map_eq
  have heLp1 := eLpNorm_map_measure (μ := P) (f := fun ω ↦ ∫ x in A, x ∂η ω)
    (g := fun y : EuclideanSpace ℝ (Fin d) => y - m) (p := 2) hg hLaw.aemeasurable
  have heLp2 := eLpNorm_sub_mean_compoundPoisson hA2 m hm
  rw [hmap_id] at heLp1
  simp only [Function.comp_def] at heLp1
  calc eLpNorm (fun ω ↦ (∫ x in A, x ∂η ω) - (∫ x in A, x ∂ν)) 2 P
      = eLpNorm (fun y : EuclideanSpace ℝ (Fin d) => y - m) 2 ρ.compoundPoisson := by
        rw [← heLp1]
    _ = ENNReal.ofReal (Real.sqrt (∫ y, ‖y‖ ^ 2 ∂ρ)) := heLp2
    _ = ENNReal.ofReal (Real.sqrt (∫ x in A, ‖x‖ ^ 2 ∂ν)) := rfl

/-- A uniform quadratic bound for the compensated exponential on the unit ball. -/
theorem norm_cexp_sub_one_sub_inner_le {d : ℕ}
    (u x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ ≤ 1) :
    ‖cexp ((inner ℝ u x : ℝ) * I) - 1 - ((inner ℝ u x : ℝ) : ℂ) * I‖ ≤
      (‖u‖ + 2) ^ 3 * ‖x‖ ^ 2 := by
  let a : ℝ := inner ℝ u x
  have ha_le : |a| ≤ ‖u‖ * ‖x‖ := abs_real_inner_le_norm u x
  have hu : 0 ≤ ‖u‖ := norm_nonneg u
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  by_cases h : |a| ≤ 1
  · have hnorm : ‖(a : ℂ) * I‖ = |a| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hcomplex := Complex.norm_exp_sub_one_sub_id_le (x := (a : ℂ) * I)
      (by simpa [hnorm] using h)
    rw [hnorm] at hcomplex
    have ha2 : |a| ^ 2 ≤ ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg a) ha_le 2
      nlinarith
    have hC1 : ‖u‖ ^ 2 ≤ (‖u‖ + 2) ^ 3 := by nlinarith [sq_nonneg ‖u‖]
    calc ‖cexp ((inner ℝ u x : ℝ) * I) - 1 - ((inner ℝ u x : ℝ) : ℂ) * I‖
        = ‖cexp ((a : ℂ) * I) - 1 - (a : ℂ) * I‖ := rfl
      _ ≤ |a| ^ 2 := hcomplex
      _ ≤ ‖u‖ ^ 2 * ‖x‖ ^ 2 := ha2
      _ ≤ (‖u‖ + 2) ^ 3 * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hC1 (sq_nonneg ‖x‖)
  · have hlarge : 1 < |a| := lt_of_not_ge h
    have hbound : 2 + |a| ≤ (‖u‖ + 2) ^ 3 * ‖x‖ ^ 2 := by
      have h1 : 1 ≤ ‖u‖ * ‖x‖ := le_trans hlarge.le ha_le
      have h2 : 1 ≤ ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
        have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1) h1 2
        nlinarith
      have hnonneg2 : 0 ≤ ‖u‖ + 2 := by positivity
      have h3 : 2 + ‖u‖ ≤ (‖u‖ + 2) * (‖u‖ ^ 2 * ‖x‖ ^ 2) := by
        have h3' := le_mul_of_one_le_right hnonneg2 h2
        linarith
      have h4 : (‖u‖ + 2) * (‖u‖ ^ 2 * ‖x‖ ^ 2) ≤ (‖u‖ + 2) ^ 3 * ‖x‖ ^ 2 := by
        have hc : (‖u‖ + 2) * ‖u‖ ^ 2 ≤ (‖u‖ + 2) ^ 3 := by
          nlinarith [sq_nonneg (‖u‖ + 2)]
        have hmul := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖x‖)
        calc (‖u‖ + 2) * (‖u‖ ^ 2 * ‖x‖ ^ 2) = ((‖u‖ + 2) * ‖u‖ ^ 2) * ‖x‖ ^ 2 := by ring
          _ ≤ (‖u‖ + 2) ^ 3 * ‖x‖ ^ 2 := hmul
      have hleft : 2 + |a| ≤ 2 + ‖u‖ := by
        have hux : ‖u‖ * ‖x‖ ≤ ‖u‖ := by nlinarith
        linarith
      exact hleft.trans (h3.trans h4)
    have htri : ‖cexp ((a : ℂ) * I) - 1 - (a : ℂ) * I‖ ≤ 2 + |a| := by
      calc ‖cexp ((a : ℂ) * I) - 1 - (a : ℂ) * I‖
          ≤ ‖cexp ((a : ℂ) * I) - 1‖ + ‖(a : ℂ) * I‖ := norm_sub_le _ _
        _ ≤ (‖cexp ((a : ℂ) * I)‖ + ‖(1 : ℂ)‖) + ‖(a : ℂ) * I‖ := by
            gcongr; exact norm_sub_le _ _
        _ = 2 + |a| := by
            have hI : ‖(a : ℂ) * I‖ = |a| := by
              rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
            rw [Complex.norm_exp_ofReal_mul_I, norm_one, hI]
            norm_num
    calc ‖cexp ((inner ℝ u x : ℝ) * I) - 1 - ((inner ℝ u x : ℝ) : ℂ) * I‖
        = ‖cexp ((a : ℂ) * I) - 1 - (a : ℂ) * I‖ := rfl
      _ ≤ 2 + |a| := htri
      _ ≤ (‖u‖ + 2) ^ 3 * ‖x‖ ^ 2 := hbound

/-- The identity is in `L²` under the restriction of a Lévy measure to the unit ball. -/
theorem memLp_id_two_restrict_unit_ball_of_levyMeasure {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν.IsLevyMeasure) :
    MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
      (ν.restrict {x | ‖x‖ ≤ 1}) := by
  rw [memLp_id_two_iff_lintegral]
  let s : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ 1}
  have hs : MeasurableSet s :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hle : ∫⁻ x, ‖x‖ₑ ^ 2 ∂(ν.restrict s) ≤ ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν := by
    rw [← lintegral_indicator hs]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ s
    · have hxn : ‖x‖ ≤ 1 := hx
      have hx1 : ‖x‖ₑ ≤ 1 := by simpa [ofReal_norm] using ENNReal.ofReal_le_ofReal hxn
      have hsq : ‖x‖ₑ ^ 2 ≤ 1 := by
        simpa [pow_two] using mul_le_mul hx1 hx1 (by positivity) (by positivity)
      simp [Set.indicator_of_mem hx, min_eq_left hsq]
    · simp [Set.indicator_of_notMem hx]
  exact lt_of_le_of_lt hle hν.lintegral_lt_top

/-- The Lévy measure of the punctured annular set is finite. -/
theorem levy_measure_annulus_ne_top {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν.IsLevyMeasure)
    {ε : ℝ} (hε : 0 < ε) :
    ν {x | ε < ‖x‖ ∧ ‖x‖ ≤ 1} ≠ ∞ := by
  let r : ℝ := min ε 1
  have hrpos : 0 < r := lt_min hε zero_lt_one
  have hrle : r ≤ 1 := min_le_right _ _
  have hcpos : (0 : ℝ≥0∞) < ENNReal.ofReal (r ^ 2) := ENNReal.ofReal_pos.mpr (by positivity)
  have hlt : ν {x | ε < ‖x‖ ∧ ‖x‖ ≤ 1} < ∞ := by
    refine measure_lt_top_of_lintegral_le (c := ENNReal.ofReal (r ^ 2)) hcpos ?_ ?_ hν.lintegral_lt_top
    · exact (isOpen_lt continuous_const continuous_norm).measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet
    · intro x hx
      have hxε : ε < ‖x‖ := hx.1
      have hx1 : ‖x‖ ≤ 1 := hx.2
      have hxr : r ≤ ‖x‖ := le_trans (min_le_left _ _) hxε.le
      have hle_sq : r ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hrpos.le hxr 2
      have hle_one : r ^ 2 ≤ 1 := by
        have : r ^ 2 ≤ r := by
          have : 0 ≤ r := hrpos.le
          nlinarith
        exact this.trans hrle
      have hle_enorm : ENNReal.ofReal (r ^ 2) ≤ ‖x‖ₑ ^ 2 := by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg x)]
        exact ENNReal.ofReal_le_ofReal hle_sq
      have hle_one' : ENNReal.ofReal (r ^ 2) ≤ 1 := by
        simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hle_one
      exact le_min hle_enorm hle_one'
  exact hlt.ne

/-- The Lévy mass of the set outside the unit ball is finite. -/
theorem levy_measure_gt_one_ne_top {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν.IsLevyMeasure) :
    ν {x | 1 < ‖x‖} ≠ ∞ := by
  have hlt : ν {x | 1 < ‖x‖} < ∞ := by
    refine measure_lt_top_of_lintegral_le (c := 1) zero_lt_one ?_ ?_ hν.lintegral_lt_top
    · exact (isOpen_lt continuous_const continuous_norm).measurableSet
    · intro x hx
      have hx1 : (1 : ℝ) < ‖x‖ := hx
      have hle1 : (1 : ℝ≥0∞) ≤ ‖x‖ₑ := by
        simpa [ENNReal.ofReal_one, ofReal_norm] using ENNReal.ofReal_le_ofReal hx1.le
      have hsq : (1 : ℝ≥0∞) ≤ ‖x‖ₑ ^ 2 := by
        simpa [pow_two] using mul_le_mul hle1 hle1 (by positivity) (by positivity)
      exact le_min hsq le_rfl
  exact hlt.ne

/-- The compensated exponential is integrable against the restriction of a Lévy measure to the
unit ball. -/
theorem integrable_compensated_exp_restrict_unit_ball {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν.IsLevyMeasure)
    (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      cexp ((inner ℝ u x : ℝ) * I) - 1 - ((inner ℝ u x : ℝ) : ℂ) * I)
      (ν.restrict {x | ‖x‖ ≤ 1}) := by
  have hmem := memLp_id_two_restrict_unit_ball_of_levyMeasure hν
  have hsq : Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2)
      (ν.restrict {x | ‖x‖ ≤ 1}) := integrable_norm_sq_of_memLp_id_two hmem
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) => (‖u‖ + 2) ^ 3 * ‖x‖ ^ 2)
      (ν.restrict {x | ‖x‖ ≤ 1}) := hsq.const_mul _
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (isClosed_le continuous_norm continuous_const).measurableSet] with x hx
  exact norm_cexp_sub_one_sub_inner_le u x hx

/-- Dominated convergence for the compensated exponential over shrinking annuli. -/
theorem tendsto_integral_truncated_levy {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν.IsLevyMeasure)
    (u : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun ε : ℝ => ∫ x in {x | ε < ‖x‖ ∧ ‖x‖ ≤ 1},
      (cexp ((inner ℝ u x : ℝ) * I) - 1 - ((inner ℝ u x : ℝ) : ℂ) * I) ∂ν)
      (𝓝[>] 0)
      (𝓝 (∫ x in {x | ‖x‖ ≤ 1},
        (cexp ((inner ℝ u x : ℝ) * I) - 1 - ((inner ℝ u x : ℝ) : ℂ) * I) ∂ν)) := by
  let s : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ 1}
  have hs : MeasurableSet s :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  let A : ℝ → Set (EuclideanSpace ℝ (Fin d)) := fun ε => {x | ε < ‖x‖ ∧ ‖x‖ ≤ 1}
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun x =>
    cexp ((inner ℝ u x : ℝ) * I) - 1 - ((inner ℝ u x : ℝ) : ℂ) * I
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℂ := fun ε x => (A ε).indicator g x
  have hg_int : Integrable g (ν.restrict s) :=
    integrable_compensated_exp_restrict_unit_ball hν u
  have hg_meas : Measurable g := by
    unfold g
    fun_prop
  have hAmeas : ∀ ε, MeasurableSet (A ε) := by
    intro ε
    exact (isOpen_lt continuous_const continuous_norm).measurableSet.inter hs
  have hmeas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F ε) (ν.restrict s) :=
    Eventually.of_forall fun ε => (hg_meas.indicator (hAmeas ε)).aestronglyMeasurable
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂(ν.restrict s), ‖F ε x‖ ≤ ‖g x‖ := by
    refine Eventually.of_forall fun ε => ae_of_all _ fun x => ?_
    by_cases hx : x ∈ A ε
    · simp [F, Set.indicator_of_mem hx]
    · simp [F, Set.indicator_of_notMem hx]
  have hlim : ∀ᵐ x ∂(ν.restrict s), Tendsto (fun ε : ℝ => F ε x) (𝓝[>] 0) (𝓝 (g x)) := by
    filter_upwards [ae_restrict_mem hs] with x hx
    by_cases hx0 : x = 0
    · subst hx0
      have h0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε 0 = 0 := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hnot : (0 : EuclideanSpace ℝ (Fin d)) ∉ A ε := by
          simp only [A, Set.mem_ofPred_eq, norm_zero]
          rintro ⟨hlt, -⟩
          exact (not_lt.mpr hε.le) hlt
        exact Set.indicator_of_notMem hnot g
      have hg0 : g 0 = 0 := by simp [g]
      rw [hg0]
      refine Tendsto.congr' ?_ tendsto_const_nhds
      exact h0.mono fun _ h => h.symm
    · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), x ∈ A ε := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hpos)] with ε hε hlt
        exact ⟨hlt, hx⟩
      have hEq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε x = g x := by
        filter_upwards [hev] with ε hε
        exact Set.indicator_of_mem hε g
      refine Tendsto.congr' ?_ tendsto_const_nhds
      exact hEq.mono fun _ h => h.symm
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (μ := ν.restrict s) (F := F) (f := g) (l := 𝓝[>] (0 : ℝ))
    (fun x => ‖g x‖) hmeas hbound hg_int.norm hlim
  have hEqL : ∀ ε : ℝ, ∫ x, F ε x ∂(ν.restrict s) = ∫ x in A ε, g x ∂ν := by
    intro ε
    have hsub : A ε ⊆ s := fun x hx => hx.2
    calc ∫ x, F ε x ∂(ν.restrict s)
        = ∫ x in s, (A ε).indicator g x ∂ν := rfl
      _ = ∫ x in s ∩ A ε, g x ∂ν :=
          MeasureTheory.setIntegral_indicator (hAmeas ε)
      _ = ∫ x in A ε, g x ∂ν := by rw [Set.inter_eq_right.mpr hsub]
  have hEqR : ∫ x, g x ∂(ν.restrict s) = ∫ x in s, g x ∂ν := rfl
  rw [← hEqR]
  rw [show (fun ε : ℝ => ∫ x in A ε, g x ∂ν) =
      fun ε => ∫ x, F ε x ∂(ν.restrict s) from funext fun ε => (hEqL ε).symm]
  exact hDCT

/-- Characteristic function of a Poisson integral over a finite-intensity set. -/
theorem charFun_poissonIntegral_eq
    (integral_cexp_poisson : ∀ {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {k : ℕ}
      {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
      (_h : IsPoissonProcess η ν P) {A : Set S} (_hA : MeasurableSet A) (_hνA : ν A ≠ ∞)
      {f : S → EuclideanSpace ℝ (Fin k)} (_hf : Measurable f) (u : EuclideanSpace ℝ (Fin k)),
      AEMeasurable (fun ω ↦ ∫ x in A, f x ∂η ω) P ∧ (∀ᵐ ω ∂P, IntegrableOn f A (η ω)) ∧
        ∫ ω, cexp (⟪u, ∫ x in A, f x ∂η ω⟫ * I) ∂P =
          cexp (∫ x in A, (cexp (⟪u, f x⟫ * I) - 1) ∂ν))
    {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {k : ℕ}
    {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
    (hη : IsPoissonProcess η ν P) {A : Set S} (hA : MeasurableSet A) (hνA : ν A ≠ ∞)
    {f : S → EuclideanSpace ℝ (Fin k)} (hf : Measurable f) (u : EuclideanSpace ℝ (Fin k)) :
    charFun (P.map fun ω ↦ ∫ x in A, f x ∂η ω) u =
      cexp (∫ x in A, (cexp (⟪u, f x⟫ * I) - 1) ∂ν) := by
  have hsupp := integral_cexp_poisson hη hA hνA hf u
  rw [charFun_apply, integral_map hsupp.1 (by fun_prop)]
  have hchar : ∫ ω, cexp (⟪(∫ x in A, f x ∂η ω), u⟫ * I) ∂P =
      ∫ ω, cexp (⟪u, ∫ x in A, f x ∂η ω⟫ * I) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp [real_inner_comm]
  rw [hchar]
  exact hsupp.2.2

/-- The matrix quadratic form in the Gaussian characteristic exponent as a double sum. -/
theorem dotProduct_mulVec_eq_sum {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    dotProduct u (Matrix.mulVec M u) = ∑ i, ∑ j, u i * M i j * u j := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Splitting the Lévy–Khinchin integral into the unit ball and its complement. -/
theorem integral_levyExponent_split {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν.IsLevyMeasure)
    (u : EuclideanSpace ℝ (Fin d)) :
    ∫ x, (cexp (⟪u, x⟫ * I) - 1 -
        {x | ‖x‖ ≤ 1}.indicator (fun x ↦ (⟪u, x⟫ : ℂ) * I) x) ∂ν =
      (∫ x in {x | ‖x‖ ≤ 1},
        (cexp ((inner ℝ u x : ℝ) * I) - 1 - ((inner ℝ u x : ℝ) : ℂ) * I) ∂ν) +
      (∫ x in {x | 1 < ‖x‖}, (cexp ((inner ℝ u x : ℝ) * I) - 1) ∂ν) := by
  let s : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ 1}
  let B : Set (EuclideanSpace ℝ (Fin d)) := {x | 1 < ‖x‖}
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun x =>
    cexp ((inner ℝ u x : ℝ) * I) - 1 - ((inner ℝ u x : ℝ) : ℂ) * I
  let h : EuclideanSpace ℝ (Fin d) → ℂ := fun x => cexp ((inner ℝ u x : ℝ) * I) - 1
  have hs : MeasurableSet s := (isClosed_le continuous_norm continuous_const).measurableSet
  have hB : MeasurableSet B := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hg_int : Integrable g (ν.restrict s) := integrable_compensated_exp_restrict_unit_ball hν u
  have hBfin : ν B < ∞ := lt_top_iff_ne_top.mpr (levy_measure_gt_one_ne_top hν)
  have hh_int : Integrable h (ν.restrict B) := by
    have hbounded : Integrable (fun _ : EuclideanSpace ℝ (Fin d) => (2 : ℝ)) (ν.restrict B) := by
      have hfinB : IsFiniteMeasure (ν.restrict B) := ⟨by
        rw [Measure.restrict_apply_univ]; exact hBfin⟩
      exact integrable_const 2
    refine hbounded.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem hB] with x hx
    have hnorm : ‖cexp ((inner ℝ u x : ℝ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have : ‖h x‖ ≤ 2 := by
      unfold h
      calc ‖cexp ((inner ℝ u x : ℝ) * I) - 1‖
          ≤ ‖cexp ((inner ℝ u x : ℝ) * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [hnorm, norm_one]; norm_num
    simpa using this
  have hsplit_point : (fun x : EuclideanSpace ℝ (Fin d) =>
      cexp (⟪u, x⟫ * I) - 1 - s.indicator (fun x ↦ (⟪u, x⟫ : ℂ) * I) x) =
      fun x => s.indicator g x + B.indicator h x := by
    funext x
    by_cases hx : x ∈ s
    · have hxB : x ∉ B := by
        simp only [B, Set.mem_ofPred_eq, not_lt]
        exact hx
      simp [s, g, h, hx, hxB]
    · have hxnorm : 1 < ‖x‖ := lt_of_not_ge (by simpa [s] using hx)
      have hxB : x ∈ B := hxnorm
      simp [s, g, h, hx, hxB]
  rw [hsplit_point]
  have hint_s : Integrable (s.indicator g) ν := (integrable_indicator_iff hs).mpr hg_int
  have hint_B : Integrable (B.indicator h) ν := (integrable_indicator_iff hB).mpr hh_int
  rw [integral_add hint_s hint_B, integral_indicator hs, integral_indicator hB]

/-- Factorization of the characteristic function of the sum of a random vector and two Poisson
integrals over disjoint measurable sets. -/
theorem charFun_add_poissonIntegrals
    (indepFun_restrict_poisson : ∀ {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
      {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
      (_h : IsPoissonProcess η ν P) {A B : Set S} (_hA : MeasurableSet A) (_hB : MeasurableSet B)
      (_hAB : Disjoint A B),
      IndepFun (fun ω ↦ (η ω).restrict A) (fun ω ↦ (η ω).restrict B) P)
    {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    {η : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    (hη : IsPoissonProcess η ν P) {ζ : Ω → EuclideanSpace ℝ (Fin d)}
    (hζ : AEMeasurable ζ P) (hindep : IndepFun ζ η P)
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B)
    (hY : AEMeasurable (fun ω ↦ ∫ x in A, x ∂η ω) P)
    (hL : AEMeasurable (fun ω ↦ ∫ x in B, x ∂η ω) P)
    (u : EuclideanSpace ℝ (Fin d)) :
    charFun (P.map fun ω ↦ ζ ω + (∫ x in A, x ∂η ω) + (∫ x in B, x ∂η ω)) u =
      charFun (P.map ζ) u * charFun (P.map fun ω ↦ ∫ x in A, x ∂η ω) u *
        charFun (P.map fun ω ↦ ∫ x in B, x ∂η ω) u := by
  let Y : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∫ x in A, x ∂η ω
  let L : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∫ x in B, x ∂η ω
  have hYL : IndepFun Y L P :=
    indepFun_integral_restrict_of_poisson indepFun_restrict_poisson hη hA hB hAB
      measurable_id measurable_id
  have hζ_pair : IndepFun ζ (fun ω ↦ ((η ω).restrict A, (η ω).restrict B)) P := by
    have hpair : Measurable fun ρ : Measure (EuclideanSpace ℝ (Fin d)) ↦
        (ρ.restrict A, ρ.restrict B) :=
      (measurable_restrict_measure hA).prodMk (measurable_restrict_measure hB)
    have h := hindep.comp measurable_id hpair
    simpa [Function.comp_def, id_eq] using h
  let ψ : Measure (EuclideanSpace ℝ (Fin d)) × Measure (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) := fun p =>
    (∫ x in A, x ∂p.1) + (∫ x in B, x ∂p.2)
  have hψ : Measurable ψ := by
    have h1 : Measurable fun p : Measure (EuclideanSpace ℝ (Fin d)) ×
        Measure (EuclideanSpace ℝ (Fin d)) => ∫ x in A, x ∂p.1 :=
      (measurable_integral_restrict_measure measurable_id hA).comp measurable_fst
    have h2 : Measurable fun p : Measure (EuclideanSpace ℝ (Fin d)) ×
        Measure (EuclideanSpace ℝ (Fin d)) => ∫ x in B, x ∂p.2 :=
      (measurable_integral_restrict_measure measurable_id hB).comp measurable_snd
    exact h1.add h2
  have hζ_YL0 : IndepFun ζ (fun ω ↦ ψ ((η ω).restrict A, (η ω).restrict B)) P := by
    have h := hζ_pair.comp measurable_id hψ
    simpa [Function.comp_def, id_eq] using h
  have hrestrictA : ∀ ω, ∫ x in A, x ∂(η ω).restrict A = ∫ x in A, x ∂η ω := by
    intro ω
    rw [Measure.restrict_restrict hA, Set.inter_self]
  have hrestrictB : ∀ ω, ∫ x in B, x ∂((η ω).restrict B) = ∫ x in B, x ∂η ω := by
    intro ω
    rw [Measure.restrict_restrict hB, Set.inter_self]
  have hζ_YL : IndepFun ζ (fun ω ↦ Y ω + L ω) P := by
    refine hζ_YL0.congr (ae_of_all _ fun _ => rfl) ?_
    refine ae_of_all _ fun ω => ?_
    simp only [ψ, Y, L, hrestrictA, hrestrictB]
  have hYaddL : AEMeasurable Y P := hY
  have hY_add_L : AEMeasurable (fun ω ↦ Y ω + L ω) P := hYaddL.add hL
  have hchar_ζ_YL := hζ_YL.charFun_map_fun_add_eq_mul hζ hY_add_L
  have hchar_YL := hYL.charFun_map_fun_add_eq_mul hY hL
  have hfun : (fun ω ↦ ζ ω + Y ω + L ω) = fun ω ↦ ζ ω + (Y ω + L ω) := by
    funext ω; rw [add_assoc]
  change charFun (P.map fun ω ↦ ζ ω + Y ω + L ω) u = _
  rw [hfun]
  rw [show charFun (P.map fun ω ↦ ζ ω + (Y ω + L ω)) u =
      charFun (P.map ζ) u * charFun (P.map fun ω ↦ Y ω + L ω) u from by
    exact congrFun hchar_ζ_YL u]
  rw [show charFun (P.map fun ω ↦ Y ω + L ω) u =
      charFun (P.map Y) u * charFun (P.map L) u from by
    exact congrFun hchar_YL u]
  ring

/-- The inner product of a vector integral equals the integral of the inner products. -/
theorem inner_integral_eq_inner {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hint : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ν.restrict A))
    (u : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (∫ x in A, x ∂ν) u = ∫ x in A, inner ℝ x u ∂ν := by
  have h := ContinuousLinearMap.integral_comp_comm (L := innerSL ℝ u) hint
  simpa [real_inner_comm] using h.symm

/-- Complex linearity for the inner product of a vector integral. -/
theorem complex_inner_integral_eq_integral {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hint : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ν.restrict A))
    (u : EuclideanSpace ℝ (Fin d)) :
    ((inner ℝ (∫ x in A, x ∂ν) u : ℝ) : ℂ) * I =
      ∫ x in A, ((inner ℝ x u : ℝ) : ℂ) * I ∂ν := by
  rw [inner_integral_eq_inner hint u]
  rw [← integral_complex_ofReal]
  rw [← integral_mul_const]

/-- Characteristic function after adding a deterministic vector, for an a.e. measurable map. -/
theorem charFun_map_fun_add_const {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {f : Ω → EuclideanSpace ℝ (Fin d)} (hf : AEMeasurable f P)
    (r u : EuclideanSpace ℝ (Fin d)) :
    charFun (P.map fun ω ↦ f ω + r) u =
      charFun (P.map f) u * cexp ((inner ℝ r u : ℝ) * I) := by
  have hfr : AEMeasurable (fun ω ↦ f ω + r) P := hf.add aemeasurable_const
  rw [charFun_apply, charFun_apply, integral_map hfr (by fun_prop),
    integral_map hf (by fun_prop)]
  have hpt : ∀ ω, cexp (⟪f ω + r, u⟫ * I) =
      cexp (⟪f ω, u⟫ * I) * cexp ((inner ℝ r u : ℝ) * I) := by
    intro ω
    rw [← Complex.exp_add]
    congr 1
    rw [inner_add_left]
    simp only [ofReal_add, add_mul]
  simp_rw [hpt]
  rw [integral_mul_const]

/-- Characteristic function of one truncation step of the Lévy–Itô representation. -/
theorem charFun_characteristics_step
    (integral_cexp_poisson : ∀ {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {k : ℕ}
      {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
      (_h : IsPoissonProcess η ν P) {A : Set S} (_hA : MeasurableSet A) (_hνA : ν A ≠ ∞)
      {f : S → EuclideanSpace ℝ (Fin k)} (_hf : Measurable f) (u : EuclideanSpace ℝ (Fin k)),
      AEMeasurable (fun ω ↦ ∫ x in A, f x ∂η ω) P ∧ (∀ᵐ ω ∂P, IntegrableOn f A (η ω)) ∧
        ∫ ω, cexp (⟪u, ∫ x in A, f x ∂η ω⟫ * I) ∂P =
          cexp (∫ x in A, (cexp (⟪u, f x⟫ * I) - 1) ∂ν))
    (indepFun_restrict_poisson : ∀ {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
      {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
      (_h : IsPoissonProcess η ν P) {A B : Set S} (_hA : MeasurableSet A) (_hB : MeasurableSet B)
      (_hAB : Disjoint A B),
      IndepFun (fun ω ↦ (η ω).restrict A) (fun ω ↦ (η ω).restrict B) P)
    {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    {η : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    (hν : ν.IsLevyMeasure) (hη : IsPoissonProcess η ν P)
    {ζ : Ω → EuclideanSpace ℝ (Fin d)} (hζ : AEMeasurable ζ P) (hindep : IndepFun ζ η P)
    {ε : ℝ} (hε : 0 < ε) {drift : EuclideanSpace ℝ (Fin d)}
    (u : EuclideanSpace ℝ (Fin d)) :
    charFun (P.map fun ω ↦ drift + ζ ω +
        ((∫ x in {x | ε < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂η ω) - (∫ x in {x | ε < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂ν)) +
          (∫ x in {x | 1 < ‖x‖}, x ∂η ω)) u =
      charFun (P.map ζ) u *
        cexp ((inner ℝ drift u : ℝ) * I) *
        cexp (∫ x in {x | ε < ‖x‖ ∧ ‖x‖ ≤ 1},
          (cexp ((inner ℝ u x : ℝ) * I) - 1) ∂ν) *
        cexp (∫ x in {x | 1 < ‖x‖},
          (cexp ((inner ℝ u x : ℝ) * I) - 1) ∂ν) *
        cexp (- ∫ x in {x | ε < ‖x‖ ∧ ‖x‖ ≤ 1}, ((inner ℝ u x : ℝ) : ℂ) * I ∂ν) := by
  let A : Set (EuclideanSpace ℝ (Fin d)) := {x | ε < ‖x‖ ∧ ‖x‖ ≤ 1}
  let B : Set (EuclideanSpace ℝ (Fin d)) := {x | 1 < ‖x‖}
  let Y : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∫ x in A, x ∂η ω
  let L : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∫ x in B, x ∂η ω
  let m : EuclideanSpace ℝ (Fin d) := ∫ x in A, x ∂ν
  have hAmeas : MeasurableSet A :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hBmeas : MeasurableSet B := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hAB : Disjoint A B := by
    refine Set.disjoint_left.mpr fun x hxA hxB => ?_
    exact (not_lt_of_ge hxA.2) hxB
  have hνA : ν A ≠ ∞ := levy_measure_annulus_ne_top hν hε
  have hνB : ν B ≠ ∞ := levy_measure_gt_one_ne_top hν
  have hY : AEMeasurable Y P :=
    (integral_cexp_poisson hη hAmeas hνA measurable_id 0).1
  have hL : AEMeasurable L P :=
    (integral_cexp_poisson hη hBmeas hνB measurable_id 0).1
  have hAchar : charFun (P.map Y) u =
      cexp (∫ x in A, (cexp ((inner ℝ u x : ℝ) * I) - 1) ∂ν) :=
    charFun_poissonIntegral_eq integral_cexp_poisson hη hAmeas hνA measurable_id u
  have hBchar : charFun (P.map L) u =
      cexp (∫ x in B, (cexp ((inner ℝ u x : ℝ) * I) - 1) ∂ν) :=
    charFun_poissonIntegral_eq integral_cexp_poisson hη hBmeas hνB measurable_id u
  have hstep1 : charFun (P.map fun ω ↦ ζ ω + Y ω + L ω) u =
      charFun (P.map ζ) u * charFun (P.map Y) u * charFun (P.map L) u :=
    charFun_add_poissonIntegrals indepFun_restrict_poisson hη hζ hindep hAmeas hBmeas hAB
      hY hL u
  have hf : AEMeasurable (fun ω ↦ ζ ω + Y ω + L ω) P := (hζ.add hY).add hL
  have hstep2 := charFun_map_fun_add_const hf (drift - m) u
  have hAfin : IsFiniteMeasure (ν.restrict A) := ⟨by
    rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hνA⟩
  have hint_id : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (ν.restrict A) := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem hAmeas] with x hx
    simpa using hx.2
  have hm_complex : ((inner ℝ m u : ℝ) : ℂ) * I =
      ∫ x in A, ((inner ℝ x u : ℝ) : ℂ) * I ∂ν :=
    complex_inner_integral_eq_integral hint_id u
  have hcomm : ∫ x in A, ((inner ℝ x u : ℝ) : ℂ) * I ∂ν =
      ∫ x in A, ((inner ℝ u x : ℝ) : ℂ) * I ∂ν := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact congrArg (fun r : ℝ => (r : ℂ) * I) (real_inner_comm x u).symm
  have hinner_complex : ((inner ℝ (drift - m) u : ℝ) : ℂ) * I =
      ((inner ℝ drift u : ℝ) : ℂ) * I -
        ∫ x in A, ((inner ℝ u x : ℝ) : ℂ) * I ∂ν := by
    rw [inner_sub_left]
    push_cast
    rw [sub_mul, hm_complex, hcomm]
  have hcexp_shift : cexp (((inner ℝ (drift - m) u : ℝ) : ℂ) * I) =
      cexp (((inner ℝ drift u : ℝ) : ℂ) * I) *
        cexp (- ∫ x in A, ((inner ℝ u x : ℝ) : ℂ) * I ∂ν) := by
    rw [hinner_complex, sub_eq_add_neg, Complex.exp_add]
  have hfun : (fun ω : Ω ↦ drift + ζ ω + (Y ω - m) + L ω) =
      fun ω => (ζ ω + Y ω + L ω) + (drift - m) := by
    funext ω; abel
  rw [hfun, hstep2, hstep1, hAchar, hBchar, hcexp_shift]
  ring

/-- The characteristic function formula at the level of the exponent is a definitional identity. -/
theorem cexp_levyExponent_of_eq_formula {μ : Measure (EuclideanSpace ℝ (Fin d))} {T : LevyTriple d}
    (h : ∀ u, charFun μ u = cexp (levyExponent T u)) (u) :
    charFun μ u = cexp (⟪u, T.drift⟫ * I - (∑ i, ∑ j, u i * T.cov i j * u j : ℝ) / 2 +
      ∫ x, (cexp (⟪u, x⟫ * I) - 1 -
        {x | ‖x‖ ≤ 1}.indicator (fun x ↦ (⟪u, x⟫ : ℂ) * I) x) ∂T.levy) := h u

/-- [kallenberg2021], Corollary 7.6(i): the Lévy–Khinchin formula, conditional on the Poisson
process supplier. -/
theorem charFun_eq_cexp_levyExponent_of
    (integral_cexp_poisson : ∀ {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {k : ℕ}
      {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
      (_h : IsPoissonProcess η ν P) {A : Set S} (_hA : MeasurableSet A) (_hνA : ν A ≠ ∞)
      {f : S → EuclideanSpace ℝ (Fin k)} (_hf : Measurable f) (u : EuclideanSpace ℝ (Fin k)),
      AEMeasurable (fun ω ↦ ∫ x in A, f x ∂η ω) P ∧ (∀ᵐ ω ∂P, IntegrableOn f A (η ω)) ∧
        ∫ ω, cexp (⟪u, ∫ x in A, f x ∂η ω⟫ * I) ∂P =
          cexp (∫ x in A, (cexp (⟪u, f x⟫ * I) - 1) ∂ν))
    (indepFun_restrict_poisson : ∀ {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
      {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
      (_h : IsPoissonProcess η ν P) {A B : Set S} (_hA : MeasurableSet A) (_hB : MeasurableSet B)
      (_hAB : Disjoint A B),
      IndepFun (fun ω ↦ (η ω).restrict A) (fun ω ↦ (η ω).restrict B) P)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {T : LevyTriple d}
    (h : HasCharacteristics μ T) (u : EuclideanSpace ℝ (Fin d)) :
    charFun μ u = cexp (levyExponent T u) := by
  rcases h with ⟨Ω, mΩ, P, ζ, Z, η, hP, hζlaw, hη, hindep, hZcomp, hXlaw⟩
  let A : ℝ → Set (EuclideanSpace ℝ (Fin d)) := fun ε => {x | ε < ‖x‖ ∧ ‖x‖ ≤ 1}
  let B : Set (EuclideanSpace ℝ (Fin d)) := {x | 1 < ‖x‖}
  let Y : ℝ → Ω → EuclideanSpace ℝ (Fin d) := fun ε ω => ∫ x in A ε, x ∂η ω
  let ρ : Measure (EuclideanSpace ℝ (Fin d)) := T.levy
  let m : ℝ → EuclideanSpace ℝ (Fin d) := fun ε => ∫ x in A ε, x ∂ρ
  let L : Ω → EuclideanSpace ℝ (Fin d) := fun ω => ∫ x in B, x ∂η ω
  have hAmeas : ∀ ε : ℝ, MeasurableSet (A ε) := fun ε =>
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hBmeas : MeasurableSet B := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hζ_char : charFun (P.map ζ) u =
      cexp (-(∑ i, ∑ j, u i * T.cov i j * u j : ℝ) / 2) := by
    rw [hζlaw.map_eq, charFun_multivariateGaussian T.posSemidef u]
    rw [show dotProduct u (Matrix.mulVec T.cov u) =
        ∑ i, ∑ j, u i * T.cov i j * u j from dotProduct_mulVec_eq_sum T.cov u]
    congr 1
    simp [inner_zero_right]
    ring
  have hμchar : charFun μ u =
      ∫ ω, cexp ((inner ℝ u (T.drift + ζ ω + Z ω + L ω) : ℝ) * I) ∂P := by
    rw [charFun_apply, ← hXlaw.map_eq, integral_map hXlaw.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    exact congrArg (fun r : ℝ => cexp ((r : ℂ) * I)) (real_inner_comm _ _).symm
  -- Exact formula for the truncation at any ε > 0.
  have hstep_cexp : ∀ ε : ℝ, 0 < ε →
      charFun (P.map fun ω ↦ T.drift + ζ ω + (Y ε ω - m ε) + L ω) u =
        cexp (((inner ℝ T.drift u : ℝ) : ℂ) * I -
          (∑ i, ∑ j, u i * T.cov i j * u j : ℝ) / 2 +
          ∫ x in A ε, (cexp ((inner ℝ u x : ℝ) * I) - 1 -
            ((inner ℝ u x : ℝ) : ℂ) * I) ∂ρ +
          ∫ x in B, (cexp ((inner ℝ u x : ℝ) * I) - 1) ∂ρ) := by
    intro ε hε
    have hAε := hAmeas ε
    have hνA : ρ (A ε) ≠ ∞ := levy_measure_annulus_ne_top T.isLevyMeasure hε
    have hνB : ρ B ≠ ∞ := levy_measure_gt_one_ne_top T.isLevyMeasure
    have hfinA : IsFiniteMeasure (ρ.restrict (A ε)) := ⟨by
      rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hνA⟩
    have hA_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
        cexp ((inner ℝ u x : ℝ) * I) - 1) (ρ.restrict (A ε)) := by
      have hbounded : Integrable (fun _ : EuclideanSpace ℝ (Fin d) => (2 : ℝ)) (ρ.restrict (A ε)) :=
        integrable_const 2
      refine hbounded.mono' (by fun_prop) ?_
      filter_upwards with x
      have hnorm : ‖cexp ((inner ℝ u x : ℝ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      calc ‖cexp ((inner ℝ u x : ℝ) * I) - 1‖
          ≤ ‖cexp ((inner ℝ u x : ℝ) * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [hnorm, norm_one]; norm_num
    have hj_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
        ((inner ℝ u x : ℝ) : ℂ) * I) (ρ.restrict (A ε)) := by
      have hbounded : Integrable (fun _ : EuclideanSpace ℝ (Fin d) => ‖u‖) (ρ.restrict (A ε)) :=
        integrable_const ‖u‖
      refine hbounded.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem hAε] with x hx
      have hle : |inner ℝ u x| ≤ ‖u‖ := by
        have := abs_real_inner_le_norm u x
        simpa using this.trans (mul_le_of_le_one_right (norm_nonneg u) hx.2)
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hle
    have hsplit_sub : ∫ x in A ε, (cexp ((inner ℝ u x : ℝ) * I) - 1 -
        ((inner ℝ u x : ℝ) : ℂ) * I) ∂ρ =
        (∫ x in A ε, (cexp ((inner ℝ u x : ℝ) * I) - 1) ∂ρ) -
          ∫ x in A ε, ((inner ℝ u x : ℝ) : ℂ) * I ∂ρ :=
      integral_sub hA_int hj_int
    have hstep := charFun_characteristics_step integral_cexp_poisson indepFun_restrict_poisson
      T.isLevyMeasure hη hζlaw.aemeasurable hindep hε (drift := T.drift) u
    -- Combine the exponential factors from the step identity.
    have hcombine : cexp (-(∑ i, ∑ j, u i * T.cov i j * u j : ℝ) / 2) *
        cexp (((inner ℝ T.drift u : ℝ) : ℂ) * I) *
        cexp (∫ x in A ε, (cexp ((inner ℝ u x : ℝ) * I) - 1) ∂ρ) *
        cexp (∫ x in B, (cexp ((inner ℝ u x : ℝ) * I) - 1) ∂ρ) *
        cexp (- ∫ x in A ε, ((inner ℝ u x : ℝ) : ℂ) * I ∂ρ) =
        cexp (((inner ℝ T.drift u : ℝ) : ℂ) * I -
          (∑ i, ∑ j, u i * T.cov i j * u j : ℝ) / 2 +
          (∫ x in A ε, (cexp ((inner ℝ u x : ℝ) * I) - 1) ∂ρ -
            ∫ x in A ε, ((inner ℝ u x : ℝ) : ℂ) * I ∂ρ) +
          ∫ x in B, (cexp ((inner ℝ u x : ℝ) * I) - 1) ∂ρ) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    rw [hstep, hζ_char, hsplit_sub, hcombine]
  -- Extract a sequence ε_n ↓ 0 along which the compensated integrals converge a.s.
  let Zε : ℝ → Ω → EuclideanSpace ℝ (Fin d) := fun ε ω => Y ε ω - m ε
  have hZcomp' : Tendsto (fun ε : ℝ => eLpNorm (fun ω => Zε ε ω - Z ω) 2 P) (𝓝[>] 0) (𝓝 0) := by
    simpa [Zε, Y, m, A] using hZcomp.2
  have hZmeas : TendstoInMeasure P Zε (𝓝[>] 0) Z :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hZcomp'
  obtain ⟨ns, hns, hns_ae⟩ := hZmeas.exists_seq_tendsto_ae'
  have hns0 : Tendsto ns atTop (𝓝 (0 : ℝ)) := hns.mono_right nhdsWithin_le_nhds
  have hns_pos : ∀ᶠ i in atTop, 0 < ns i := by
    have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
    exact hns.eventually hmem
  -- DCT along the sequence: charFun of the truncated variables tends to charFun μ.
  let F : ℕ → Ω → ℂ := fun i ω =>
    if h : 0 < ns i then
      cexp ((inner ℝ u (T.drift + ζ ω + Zε (ns i) ω + L ω) : ℝ) * I)
    else 0
  have hFmeas : ∀ i, AEStronglyMeasurable (F i) P := by
    intro i
    by_cases h : 0 < ns i
    · have hAε := hAmeas (ns i)
      have hνA : ρ (A (ns i)) ≠ ∞ := levy_measure_annulus_ne_top T.isLevyMeasure h
      have hY : AEMeasurable (fun ω => Y (ns i) ω) P :=
        (integral_cexp_poisson hη hAε hνA measurable_id 0).1
      have hL : AEMeasurable L P :=
        (integral_cexp_poisson hη hBmeas (levy_measure_gt_one_ne_top T.isLevyMeasure)
          measurable_id 0).1
      have hX : AEMeasurable (fun ω => T.drift + ζ ω + Zε (ns i) ω + L ω) P :=
        (((aemeasurable_const.add hζlaw.aemeasurable).add (hY.sub aemeasurable_const)).add hL)
      have hcont : Measurable fun x : EuclideanSpace ℝ (Fin d) =>
          cexp ((inner ℝ u x : ℝ) * I) := by
        fun_prop
      have hcomp : AEMeasurable (fun ω => cexp ((inner ℝ u (T.drift + ζ ω +
          Zε (ns i) ω + L ω) : ℝ) * I)) P := hcont.comp_aemeasurable hX
      simpa [F, h] using hcomp.aestronglyMeasurable
    · rw [show F i = fun _ => 0 by funext ω; simp [F, h]]
      exact aestronglyMeasurable_const
  have hFbound : ∀ i, ∀ᵐ ω ∂P, ‖F i ω‖ ≤ 1 := by
    intro i
    refine ae_of_all _ fun ω => ?_
    by_cases h : 0 < ns i
    · simp [F, h, Complex.norm_exp_ofReal_mul_I]
    · simp [F, h]
  have hFlim : ∀ᵐ ω ∂P, Tendsto (fun i => F i ω) atTop
      (𝓝 (cexp ((inner ℝ u (T.drift + ζ ω + Z ω + L ω) : ℝ) * I))) := by
    filter_upwards [hns_ae] with ω hω
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) =>
        cexp ((inner ℝ u x : ℝ) * I) := by fun_prop
    have harg : Tendsto (fun i : ℕ => T.drift + ζ ω + Zε (ns i) ω + L ω) atTop
        (𝓝 (T.drift + ζ ω + Z ω + L ω)) := by
      have h1 : Tendsto (fun i : ℕ => Zε (ns i) ω) atTop (𝓝 (Z ω)) := hω
      simpa [add_assoc] using
        ((tendsto_const_nhds.add tendsto_const_nhds).add h1).add tendsto_const_nhds
    have hlim := (hcont.tendsto _).comp harg
    refine hlim.congr' ?_
    filter_upwards [hns_pos] with i hi
    simp [F, hi]
  have hDCT := tendsto_integral_of_dominated_convergence
    (μ := P) (bound := fun _ : Ω => (1 : ℝ)) (F := F)
    (f := fun ω => cexp ((inner ℝ u (T.drift + ζ ω + Z ω + L ω) : ℝ) * I))
    hFmeas (integrable_const 1) hFbound hFlim
  have hF_eq_charFun : ∀ᶠ i in atTop,
      ∫ ω, F i ω ∂P =
        charFun (P.map fun ω => T.drift + ζ ω + (Y (ns i) ω - m (ns i)) + L ω) u := by
    filter_upwards [hns_pos] with i hi
    have hAε := hAmeas (ns i)
    have hνA : ρ (A (ns i)) ≠ ∞ := levy_measure_annulus_ne_top T.isLevyMeasure hi
    have hY : AEMeasurable (fun ω => Y (ns i) ω) P :=
      (integral_cexp_poisson hη hAε hνA measurable_id 0).1
    have hL : AEMeasurable L P :=
      (integral_cexp_poisson hη hBmeas (levy_measure_gt_one_ne_top T.isLevyMeasure)
        measurable_id 0).1
    have hX : AEMeasurable (fun ω => T.drift + ζ ω + (Y (ns i) ω - m (ns i)) + L ω) P :=
      (((aemeasurable_const.add hζlaw.aemeasurable).add (hY.sub aemeasurable_const)).add hL)
    rw [charFun_apply, integral_map hX (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp [F, hi, Zε]
    rw [real_inner_comm]
  have hLHS : Tendsto (fun i => charFun (P.map fun ω =>
      T.drift + ζ ω + (Y (ns i) ω - m (ns i)) + L ω) u) atTop (𝓝 (charFun μ u)) := by
    rw [hμchar]
    refine Tendsto.congr' ?_ hDCT
    exact hF_eq_charFun.mono fun i hi => hi
  -- The right-hand exponentials converge to the Lévy–Khinchin exponent.
  have hRHS : Tendsto (fun i => cexp (((inner ℝ T.drift u : ℝ) : ℂ) * I -
      (∑ i, ∑ j, u i * T.cov i j * u j : ℝ) / 2 +
      ∫ x in A (ns i), (cexp ((inner ℝ u x : ℝ) * I) - 1 -
        ((inner ℝ u x : ℝ) : ℂ) * I) ∂ρ +
      ∫ x in B, (cexp ((inner ℝ u x : ℝ) * I) - 1) ∂ρ)) atTop
      (𝓝 (cexp (levyExponent T u))) := by
    have htrunc := tendsto_integral_truncated_levy T.isLevyMeasure u
    have htrunc_seq : Tendsto (fun i : ℕ => ∫ x in A (ns i),
        (cexp ((inner ℝ u x : ℝ) * I) - 1 - ((inner ℝ u x : ℝ) : ℂ) * I) ∂ρ) atTop
        (𝓝 (∫ x in {x | ‖x‖ ≤ 1},
          (cexp ((inner ℝ u x : ℝ) * I) - 1 - ((inner ℝ u x : ℝ) : ℂ) * I) ∂ρ)) := by
      simpa [A, Function.comp_def, ρ] using htrunc.comp hns
    have hsplit := integral_levyExponent_split T.isLevyMeasure u
    have hexp_eq : ((inner ℝ T.drift u : ℝ) : ℂ) * I -
        (∑ i, ∑ j, u i * T.cov i j * u j : ℝ) / 2 +
        (∫ x in {x | ‖x‖ ≤ 1},
          (cexp ((inner ℝ u x : ℝ) * I) - 1 - ((inner ℝ u x : ℝ) : ℂ) * I) ∂ρ) +
        (∫ x in {x | 1 < ‖x‖}, (cexp ((inner ℝ u x : ℝ) * I) - 1) ∂ρ) =
        levyExponent T u := by
      rw [levyExponent]
      have hdrift_inner : ((⟪u, T.drift⟫ : ℝ) : ℂ) = ((inner ℝ T.drift u : ℝ) : ℂ) := by
        simp [real_inner_comm]
      rw [hdrift_inner]
      rw [integral_levyExponent_split T.isLevyMeasure u]
      simp [ρ, real_inner_comm, add_assoc]
    have harg : Tendsto (fun i : ℕ => ((inner ℝ T.drift u : ℝ) : ℂ) * I -
        (∑ i, ∑ j, u i * T.cov i j * u j : ℝ) / 2 +
        ∫ x in A (ns i), (cexp ((inner ℝ u x : ℝ) * I) - 1 -
          ((inner ℝ u x : ℝ) : ℂ) * I) ∂ρ +
        ∫ x in B, (cexp ((inner ℝ u x : ℝ) * I) - 1) ∂ρ) atTop
        (𝓝 (levyExponent T u)) := by
      rw [← hexp_eq]
      exact (tendsto_const_nhds.add htrunc_seq).add tendsto_const_nhds
    exact (Complex.continuous_exp.tendsto (levyExponent T u)).comp harg
  -- Eventually the two sides agree, and limits are unique.
  have heq_ev : ∀ᶠ i in atTop, charFun (P.map fun ω =>
      T.drift + ζ ω + (Y (ns i) ω - m (ns i)) + L ω) u =
      cexp (((inner ℝ T.drift u : ℝ) : ℂ) * I -
        (∑ i, ∑ j, u i * T.cov i j * u j : ℝ) / 2 +
        ∫ x in A (ns i), (cexp ((inner ℝ u x : ℝ) * I) - 1 -
          ((inner ℝ u x : ℝ) : ℂ) * I) ∂ρ +
        ∫ x in B, (cexp ((inner ℝ u x : ℝ) * I) - 1) ∂ρ) := by
    filter_upwards [hns_pos] with i hi
    exact hstep_cexp (ns i) hi
  have hRHS' : Tendsto (fun i => charFun (P.map fun ω =>
      T.drift + ζ ω + (Y (ns i) ω - m (ns i)) + L ω) u) atTop
      (𝓝 (cexp (levyExponent T u))) :=
    hRHS.congr' (heq_ev.mono fun i hi => hi.symm)
  exact tendsto_nhds_unique hLHS hRHS'

/-- Restriction of the unit-ball `L²` statement to a measurable subset. -/
theorem memLp_id_two_restrict_of_subset_unit {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν.IsLevyMeasure)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : U ⊆ {x | ‖x‖ ≤ 1}) :
    MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 (ν.restrict U) :=
  (memLp_id_two_restrict_unit_ball_of_levyMeasure hν).mono_measure
    (Measure.restrict_mono_set ν hU)

/-- `eLpNorm` of a centered Poisson integral over any subset of the unit ball. -/
theorem eLpNorm_poissonIntegral_sub_mean_of_subset_unit
    (integral_cexp_poisson : ∀ {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {k : ℕ}
      {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
      (_h : IsPoissonProcess η ν P) {A : Set S} (_hA : MeasurableSet A) (_hνA : ν A ≠ ∞)
      {f : S → EuclideanSpace ℝ (Fin k)} (_hf : Measurable f) (u : EuclideanSpace ℝ (Fin k)),
      AEMeasurable (fun ω ↦ ∫ x in A, f x ∂η ω) P ∧ (∀ᵐ ω ∂P, IntegrableOn f A (η ω)) ∧
        ∫ ω, cexp (⟪u, ∫ x in A, f x ∂η ω⟫ * I) ∂P =
          cexp (∫ x in A, (cexp (⟪u, f x⟫ * I) - 1) ∂ν))
    {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    {η : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    (hη : IsPoissonProcess η ν P) (hν : ν.IsLevyMeasure)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hUmeas : MeasurableSet U)
    (hνU : ν U ≠ ∞) (hUunit : U ⊆ {x | ‖x‖ ≤ 1}) :
    eLpNorm (fun ω ↦ (∫ x in U, x ∂η ω) - (∫ x in U, x ∂ν)) 2 P =
      ENNReal.ofReal (Real.sqrt (∫ x in U, ‖x‖ ^ 2 ∂ν)) :=
  eLpNorm_poissonIntegral_sub_mean integral_cexp_poisson hη hUmeas hνU
    (memLp_id_two_restrict_of_subset_unit hν hUunit)

/-- The small-ball second moment tends to zero at the origin. -/
theorem tendsto_integral_norm_sq_le_radius {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν.IsLevyMeasure) :
    Tendsto (fun r : ℝ => ∫ x in {x | ‖x‖ ≤ r}, ‖x‖ ^ 2 ∂ν) (𝓝[>] 0) (𝓝 0) := by
  let s : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ 1}
  have hs : MeasurableSet s := (isClosed_le continuous_norm continuous_const).measurableSet
  have hmem := memLp_id_two_restrict_unit_ball_of_levyMeasure hν
  have hsq_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2) (ν.restrict s) :=
    integrable_norm_sq_of_memLp_id_two hmem
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r x =>
    {x | ‖x‖ ≤ r}.indicator (fun x => ‖x‖ ^ 2) x
  have hmeas : ∀ᶠ r in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F r) (ν.restrict s) := by
    refine Eventually.of_forall fun r => ?_
    have hA : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ r} :=
      (isClosed_le continuous_norm continuous_const).measurableSet
    exact ((continuous_norm.pow 2).measurable.indicator hA).aestronglyMeasurable
  have hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂(ν.restrict s), ‖F r x‖ ≤ ‖x‖ ^ 2 := by
    refine Eventually.of_forall fun r => ae_of_all _ fun x => ?_
    by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ r}
    · have hnn : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
      simp [F, Set.indicator_of_mem hx, Real.norm_of_nonneg hnn]
    · simp [F, Set.indicator_of_notMem hx, sq_nonneg _]
  have hlim : ∀ᵐ x ∂(ν.restrict s), Tendsto (fun r : ℝ => F r x) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [ae_restrict_mem hs] with x hx
    by_cases hx0 : x = 0
    · subst hx0
      have hF0 : ∀ r : ℝ, F r 0 = 0 := by
        intro r; simp [F]
      simp_rw [hF0]
      exact tendsto_const_nhds
    · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
          x ∉ {y : EuclideanSpace ℝ (Fin d) | ‖y‖ ≤ r} := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hpos)] with r hr hlt
        intro hmem
        exact not_lt_of_ge hmem hlt
      have hEq : ∀ᶠ r in 𝓝[>] (0 : ℝ), F r x = 0 := by
        filter_upwards [hev] with r hr
        simp [F, hr]
      refine Tendsto.congr' ?_ tendsto_const_nhds
      exact hEq.mono fun _ h => h.symm
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (μ := ν.restrict s) (F := F) (f := fun _ => (0 : ℝ)) (l := 𝓝[>] (0 : ℝ))
    (fun x => ‖x‖ ^ 2) hmeas hbound hsq_int hlim
  have hEq : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∫ x, F r x ∂(ν.restrict s) = ∫ x in {x | ‖x‖ ≤ r}, ‖x‖ ^ 2 ∂ν := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with r hr
    have hA : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ r} :=
      (isClosed_le continuous_norm continuous_const).measurableSet
    have hsub : {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ r} ⊆ s :=
      fun x hx => le_trans hx hr.le
    have hrestr : (ν.restrict s).restrict {x | ‖x‖ ≤ r} = ν.restrict {x | ‖x‖ ≤ r} := by
      rw [Measure.restrict_restrict hA, Set.inter_eq_left.mpr hsub]
    calc ∫ x, F r x ∂(ν.restrict s)
        = ∫ x in {x | ‖x‖ ≤ r}, ‖x‖ ^ 2 ∂(ν.restrict s) := by
          rw [show (fun x : EuclideanSpace ℝ (Fin d) => F r x) =
              {x | ‖x‖ ≤ r}.indicator (fun x => ‖x‖ ^ 2) by rfl, integral_indicator hA]
      _ = ∫ x in {x | ‖x‖ ≤ r}, ‖x‖ ^ 2 ∂ν := by rw [hrestr]
  have hDCT0 : Tendsto (fun r : ℝ => ∫ x, F r x ∂(ν.restrict s)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hDCT
  exact hDCT0.congr' (hEq.mono fun _ h => h)

/-- Difference of two centered Poisson integrals over nested annuli is the centered integral
over the set difference. -/
theorem eLpNorm_centered_poisson_sub_eq_sdiff
    (integral_cexp_poisson : ∀ {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {k : ℕ}
      {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
      (_h : IsPoissonProcess η ν P) {A : Set S} (_hA : MeasurableSet A) (_hνA : ν A ≠ ∞)
      {f : S → EuclideanSpace ℝ (Fin k)} (_hf : Measurable f) (u : EuclideanSpace ℝ (Fin k)),
      AEMeasurable (fun ω ↦ ∫ x in A, f x ∂η ω) P ∧ (∀ᵐ ω ∂P, IntegrableOn f A (η ω)) ∧
        ∫ ω, cexp (⟪u, ∫ x in A, f x ∂η ω⟫ * I) ∂P =
          cexp (∫ x in A, (cexp (⟪u, f x⟫ * I) - 1) ∂ν))
    {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    {η : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    (hη : IsPoissonProcess η ν P) (hν : ν.IsLevyMeasure) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hεδ : ε ≤ δ) :
    eLpNorm (fun ω ↦ ((∫ x in {x | ε < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂η ω) -
        (∫ x in {x | ε < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂ν)) -
      ((∫ x in {x | δ < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂η ω) -
        (∫ x in {x | δ < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂ν))) 2 P =
      ENNReal.ofReal (Real.sqrt
        (∫ x in ({x | ε < ‖x‖ ∧ ‖x‖ ≤ 1} \ {x | δ < ‖x‖ ∧ ‖x‖ ≤ 1}), ‖x‖ ^ 2 ∂ν)) := by
  let Aε : Set (EuclideanSpace ℝ (Fin d)) := {x | ε < ‖x‖ ∧ ‖x‖ ≤ 1}
  let Aδ : Set (EuclideanSpace ℝ (Fin d)) := {x | δ < ‖x‖ ∧ ‖x‖ ≤ 1}
  let A : Set (EuclideanSpace ℝ (Fin d)) := Aε \ Aδ
  have hAεmeas : MeasurableSet Aε :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hAδmeas : MeasurableSet Aδ :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hAmeas : MeasurableSet A := hAεmeas.diff hAδmeas
  have hsub : Aδ ⊆ Aε := by
    intro x hx
    exact ⟨lt_of_le_of_lt hεδ hx.1, hx.2⟩
  have hνAε : ν Aε ≠ ∞ := levy_measure_annulus_ne_top hν hε
  have hνAδ : ν Aδ ≠ ∞ := levy_measure_annulus_ne_top hν hδ
  have hνA : ν A ≠ ∞ := by
    have hfin : ν A ≤ ν Aε := measure_mono Set.sdiff_subset
    exact (lt_of_le_of_lt hfin (lt_top_iff_ne_top.mpr hνAε)).ne
  have hAunit : A ⊆ {x | ‖x‖ ≤ 1} := fun x hx => hx.1.2
  have hfinAε : IsFiniteMeasure (ν.restrict Aε) := ⟨by
    rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hνAε⟩
  have hint_id_Aε : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (ν.restrict Aε) := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem hAεmeas] with x hx
    simpa using hx.2
  have hdiffν : ∫ x in A, x ∂ν =
      (∫ x in Aε, x ∂ν) - (∫ x in Aδ, x ∂ν) :=
    setIntegral_sdiff hAδmeas hint_id_Aε hsub
  have hae : (fun ω ↦ ((∫ x in Aε, x ∂η ω) - (∫ x in Aε, x ∂ν)) -
      ((∫ x in Aδ, x ∂η ω) - (∫ x in Aδ, x ∂ν))) =ᵐ[P]
      fun ω => (∫ x in A, x ∂η ω) - (∫ x in A, x ∂ν) := by
    have hint1 := integral_cexp_poisson hη hAεmeas hνAε measurable_id 0
    have hint2 := integral_cexp_poisson hη hAδmeas hνAδ measurable_id 0
    filter_upwards [hint1.2.1, hint2.2.1] with ω hω1 hω2
    have hdiffη : ∫ x in A, x ∂η ω = (∫ x in Aε, x ∂η ω) - (∫ x in Aδ, x ∂η ω) :=
      setIntegral_sdiff hAδmeas hω1 hsub
    rw [hdiffη, hdiffν]
    abel
  rw [eLpNorm_congr_ae hae]
  exact eLpNorm_poissonIntegral_sub_mean_of_subset_unit integral_cexp_poisson hη hν hAmeas hνA
    hAunit

/-- Transfer of `HasLaw` along a measure-preserving map. -/
theorem HasLaw.comp_measurePreserving {Ω Ω' α : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] {μ : Measure α} {P : Measure Ω} {P' : Measure Ω'}
    {f : Ω' → Ω} (hf : MeasurePreserving f P' P) {X : Ω → α} (hX : HasLaw X μ P) :
    HasLaw (fun ω ↦ X (f ω)) μ P' := by
  have hX' : AEMeasurable X (P'.map f) := by
    simpa [hf.map_eq] using hX.aemeasurable
  refine ⟨hX'.comp_aemeasurable hf.measurable.aemeasurable, ?_⟩
  calc P'.map (fun ω ↦ X (f ω))
      = P'.map (X ∘ f) := rfl
    _ = (P'.map f).map X :=
        (AEMeasurable.map_map_of_aemeasurable hX' hf.measurable.aemeasurable).symm
    _ = P.map X := by rw [hf.map_eq]
    _ = μ := hX.map_eq

/-- Transfer of `iIndepFun` along a measure-preserving map. -/
theorem iIndepFun.comp_measurePreserving {Ω Ω' ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {β : ι → Type*} {mβ : ∀ i, MeasurableSpace (β i)}
    {P : Measure Ω} {P' : Measure Ω'} {f : Ω' → Ω} (hf : MeasurePreserving f P' P)
    {g : ∀ i, Ω → β i} (hg_meas : ∀ i, Measurable (g i)) (hg : iIndepFun g P) :
    iIndepFun (fun i ω ↦ g i (f ω)) P' := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hg ⊢
  intro S sets hsets
  have hT : MeasurableSet (⋂ i ∈ S, g i ⁻¹' sets i) :=
    Finset.measurableSet_biInter S fun i hi => hg_meas i (hsets i hi)
  have hpre : (⋂ i ∈ S, (fun ω ↦ g i (f ω)) ⁻¹' sets i) =
      f ⁻¹' (⋂ i ∈ S, g i ⁻¹' sets i) := by
    ext ω
    simp [Set.mem_iInter]
  rw [hpre, ← Measure.map_apply hf.measurable hT, hf.map_eq, hg S hsets]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [show P' ((fun ω ↦ g i (f ω)) ⁻¹' sets i) = P' (f ⁻¹' (g i ⁻¹' sets i)) from rfl]
  rw [← hf.map_eq, Measure.map_apply hf.measurable (hg_meas i (hsets i hi))]

/-- Transfer of `IsPoissonProcess` along a measure-preserving map of the probability space. -/
theorem IsPoissonProcess.comp_measurePreserving {Ω Ω' S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace S] {η : Ω → Measure S} {ν : Measure S}
    {P : Measure Ω} {P' : Measure Ω'} {f : Ω' → Ω} (hf : MeasurePreserving f P' P)
    (hη : IsPoissonProcess η ν P) :
    IsPoissonProcess (fun ω ↦ η (f ω)) ν P' where
  measurable := hη.measurable.comp hf.measurable
  sigmaFinite := hη.sigmaFinite
  hasLaw_apply B hB hνB :=
    HasLaw.comp_measurePreserving hf (hη.hasLaw_apply B hB hνB)
  iIndepFun_apply n B hB hνB hdisj := by
    have hg_meas : ∀ i, Measurable fun ω ↦ η ω (B i) := fun i =>
      (Measure.measurable_coe (hB i)).comp hη.measurable
    exact iIndepFun.comp_measurePreserving hf hg_meas (hη.iIndepFun_apply n B hB hνB hdisj)

/-- Existence of the compensated Poisson integral as an `L²` limit. -/
theorem exists_compensatedIntegral
    (integral_cexp_poisson : ∀ {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {k : ℕ}
      {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
      (_h : IsPoissonProcess η ν P) {A : Set S} (_hA : MeasurableSet A) (_hνA : ν A ≠ ∞)
      {f : S → EuclideanSpace ℝ (Fin k)} (_hf : Measurable f) (u : EuclideanSpace ℝ (Fin k)),
      AEMeasurable (fun ω ↦ ∫ x in A, f x ∂η ω) P ∧ (∀ᵐ ω ∂P, IntegrableOn f A (η ω)) ∧
        ∫ ω, cexp (⟪u, ∫ x in A, f x ∂η ω⟫ * I) ∂P =
          cexp (∫ x in A, (cexp (⟪u, f x⟫ * I) - 1) ∂ν))
    {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    {η : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    (hη : IsPoissonProcess η ν P) (hν : ν.IsLevyMeasure) :
    ∃ Z : Ω → EuclideanSpace ℝ (Fin d), IsCompensatedIntegral Z η ν P := by
  let ι : Type := {ε : ℝ // 0 < ε}
  let l : Filter ι := Filter.comap Subtype.val (𝓝[>] (0 : ℝ))
  let A : ι → Set (EuclideanSpace ℝ (Fin d)) := fun e => {x | e.1 < ‖x‖ ∧ ‖x‖ ≤ 1}
  let Y : ι → Ω → EuclideanSpace ℝ (Fin d) := fun e ω =>
    (∫ x in A e, x ∂η ω) - (∫ x in A e, x ∂ν)
  have hAmeas : ∀ e, MeasurableSet (A e) := fun e =>
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hνA : ∀ e, ν (A e) ≠ ∞ := fun e => levy_measure_annulus_ne_top hν e.2
  have hAunit : ∀ e, A e ⊆ {x | ‖x‖ ≤ 1} := fun e x hx => hx.2
  have hY_eLp : ∀ e, eLpNorm (Y e) 2 P =
      ENNReal.ofReal (Real.sqrt (∫ x in A e, ‖x‖ ^ 2 ∂ν)) := fun e =>
    eLpNorm_poissonIntegral_sub_mean_of_subset_unit integral_cexp_poisson hη hν
      (hAmeas e) (hνA e) (hAunit e)
  have hY_mem : ∀ e, MemLp (Y e) 2 P := by
    intro e
    rw [MemLp, hY_eLp e]
    exact ENNReal.ofReal_lt_top
  let G : ι → Lp (EuclideanSpace ℝ (Fin d)) 2 P := fun e => (hY_mem e).toLp (Y e)
  have hne : l.NeBot := by
    rw [Filter.comap_neBot_iff]
    intro t ht
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp ht
    refine ⟨⟨r / 2, by positivity⟩, ?_⟩
    apply hsub
    constructor
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith
    · simp [hr]
  have hcauchy : Cauchy (l.map G) := by
    rw [Metric.cauchy_iff]
    refine ⟨hne.map G, ?_⟩
    intro tol htolpos
    have htol2 : (0 : ℝ) < tol ^ 2 := pow_pos htolpos 2
    have hlim0 := tendsto_integral_norm_sq_le_radius hν
    have hmem_unit := memLp_id_two_restrict_unit_ball_of_levyMeasure hν
    have hev1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), (∫ x in {x | ‖x‖ ≤ r}, ‖x‖ ^ 2 ∂ν) < tol ^ 2 :=
      hlim0.eventually (Iio_mem_nhds htol2)
    have hev2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    have hev3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    obtain ⟨r, hr1, hr2, hr3⟩ := (hev1.and (hev2.and hev3)).exists
    let s : Set ι := {e | e.1 < r}
    have hs : s ∈ l := by
      refine ⟨Set.Iio r, ?_, ?_⟩
      · exact nhdsWithin_le_nhds (Iio_mem_nhds hr3)
      · intro e he
        exact he
    let t : Set (Lp (EuclideanSpace ℝ (Fin d)) 2 P) := G '' s
    have ht : t ∈ l.map G := by
      rw [Filter.mem_map]
      refine mem_of_superset hs fun e he => ?_
      exact ⟨e, he, rfl⟩
    refine ⟨t, ht, ?_⟩
    intro x hx y hy
    rcases hx with ⟨e, he, rfl⟩
    rcases hy with ⟨e', he', rfl⟩
    have hdist_bound : dist (G e) (G e') < tol := by
      have hYdiff : ∀ a b : ι, Y a - Y b = fun ω ↦
          ((∫ x in {x | a.1 < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂η ω) -
            (∫ x in {x | a.1 < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂ν)) -
          ((∫ x in {x | b.1 < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂η ω) -
            (∫ x in {x | b.1 < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂ν)) := by
        intro a b
        funext ω
        simp only [Pi.sub_apply, Y, A]
      rcases le_total e.1 e'.1 with hle | hle
      · have hLp := eLpNorm_centered_poisson_sub_eq_sdiff integral_cexp_poisson hη hν
          e.2 e'.2 hle
        have hdist : dist (G e) (G e') = (eLpNorm (Y e - Y e') 2 P).toReal := by
          rw [Lp.dist_def]
          congr 1
          exact eLpNorm_congr_ae ((hY_mem e).coeFn_toLp.sub (hY_mem e').coeFn_toLp)
        rw [hdist, hYdiff e e']
        rw [hLp]
        let S : Set (EuclideanSpace ℝ (Fin d)) :=
          {x | e.1 < ‖x‖ ∧ ‖x‖ ≤ 1} \ {x | e'.1 < ‖x‖ ∧ ‖x‖ ≤ 1}
        let B : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ r}
        have hSsub : S ⊆ B := by
          intro x hx
          change ‖x‖ ≤ r
          by_contra hnot
          have hrx : r < ‖x‖ := lt_of_not_ge hnot
          exact hx.2 ⟨lt_trans he' hrx, hx.1.2⟩
        have hBsub : B ⊆ {x | ‖x‖ ≤ 1} := fun x hx => le_trans hx hr2.le
        have hBint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2) B ν :=
          integrable_norm_sq_of_memLp_id_two (memLp_id_two_restrict_of_subset_unit hν hBsub)
        have hI_le : ∫ x in S, ‖x‖ ^ 2 ∂ν ≤ ∫ x in B, ‖x‖ ^ 2 ∂ν :=
          setIntegral_mono_set hBint (ae_of_all _ fun x => sq_nonneg ‖x‖)
            (ae_of_all _ fun x hx => hSsub hx)
        have hI_lt : ∫ x in S, ‖x‖ ^ 2 ∂ν < tol ^ 2 := lt_of_le_of_lt hI_le hr1
        have hsqrt_lt : Real.sqrt (∫ x in S, ‖x‖ ^ 2 ∂ν) < tol := by
          rw [Real.sqrt_lt' htolpos]
          simpa [pow_two] using hI_lt
        simpa [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using hsqrt_lt
      · rw [dist_comm]
        have hLp := eLpNorm_centered_poisson_sub_eq_sdiff integral_cexp_poisson hη hν
          e'.2 e.2 hle
        have hdist : dist (G e') (G e) = (eLpNorm (Y e' - Y e) 2 P).toReal := by
          rw [Lp.dist_def]
          congr 1
          exact eLpNorm_congr_ae ((hY_mem e').coeFn_toLp.sub (hY_mem e).coeFn_toLp)
        rw [hdist, hYdiff e' e]
        rw [hLp]
        let S : Set (EuclideanSpace ℝ (Fin d)) :=
          {x | e'.1 < ‖x‖ ∧ ‖x‖ ≤ 1} \ {x | e.1 < ‖x‖ ∧ ‖x‖ ≤ 1}
        let B : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ r}
        have hSsub : S ⊆ B := by
          intro x hx
          change ‖x‖ ≤ r
          by_contra hnot
          have hrx : r < ‖x‖ := lt_of_not_ge hnot
          exact hx.2 ⟨lt_trans he hrx, hx.1.2⟩
        have hBsub : B ⊆ {x | ‖x‖ ≤ 1} := fun x hx => le_trans hx hr2.le
        have hBint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2) B ν :=
          integrable_norm_sq_of_memLp_id_two (memLp_id_two_restrict_of_subset_unit hν hBsub)
        have hI_le : ∫ x in S, ‖x‖ ^ 2 ∂ν ≤ ∫ x in B, ‖x‖ ^ 2 ∂ν :=
          setIntegral_mono_set hBint (ae_of_all _ fun x => sq_nonneg ‖x‖)
            (ae_of_all _ fun x hx => hSsub hx)
        have hI_lt : ∫ x in S, ‖x‖ ^ 2 ∂ν < tol ^ 2 := lt_of_le_of_lt hI_le hr1
        have hsqrt_lt : Real.sqrt (∫ x in S, ‖x‖ ^ 2 ∂ν) < tol := by
          rw [Real.sqrt_lt' htolpos]
          simpa [pow_two] using hI_lt
        simpa [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using hsqrt_lt
    exact hdist_bound
  obtain ⟨Zlp, hZlp⟩ := cauchy_map_iff_exists_tendsto.mp hcauchy
  let Z : Ω → EuclideanSpace ℝ (Fin d) := ⇑Zlp
  have hZmem : MemLp Z 2 P := MeasureTheory.Lp.memLp Zlp
  have hZlp_eq : hZmem.toLp Z = Zlp := Lp.toLp_coeFn Zlp (MeasureTheory.Lp.memLp Zlp)
  have hconv_lp : Tendsto (fun e : ι => eLpNorm (Y e - Z) 2 P) l (𝓝 0) := by
    have hiff := (MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (μ := P)
      (ι := ι) (fi := l) (f := Y) hY_mem Z hZmem)
    rw [hZlp_eq] at hiff
    exact hiff.mp hZlp
  have hYfull_def : ∀ e : ι, Y e = fun ω =>
      (∫ x in {x | e.1 < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂η ω) -
        (∫ x in {x | e.1 < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂ν) := by
    intro e; funext ω; rfl
  have hconv_sub : Tendsto (fun e : ι => eLpNorm (fun ω =>
      ((∫ x in {x | e.1 < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂η ω) -
        (∫ x in {x | e.1 < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂ν)) - Z ω) 2 P) l (𝓝 0) := by
    refine hconv_lp.congr' (Eventually.of_forall fun e => ?_)
    congr 1
  have hconv : Tendsto (fun ε : ℝ => eLpNorm
      (fun ω => ((∫ x in {x | ε < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂η ω) -
        (∫ x in {x | ε < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂ν)) - Z ω) 2 P) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_comap'_iff (m := fun ε : ℝ => eLpNorm
        (fun ω => ((∫ x in {x | ε < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂η ω) -
          (∫ x in {x | ε < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂ν)) - Z ω) 2 P)
      (i := fun e : ι => e.1) (f := 𝓝[>] (0 : ℝ)) (g := 𝓝 (0 : ℝ≥0∞)) ?_).mp ?_
    · have hrange : Set.range (fun e : ι => e.1) = Set.Ioi (0 : ℝ) := by
        ext x
        constructor
        · rintro ⟨e, rfl⟩
          exact e.2
        · intro hx
          exact ⟨⟨x, hx⟩, rfl⟩
      rw [hrange]
      exact self_mem_nhdsWithin
    · simpa [Function.comp_def] using hconv_sub
  exact ⟨Z, hZmem, hconv⟩

/-- [kallenberg2021], Theorem 7.5: every characteristic triple is realized by a probability law. -/
theorem exists_hasCharacteristics (T : LevyTriple d) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ ∧ HasCharacteristics μ T := by
  have hσ : SigmaFinite T.levy := sigmaFinite_of_isLevyMeasure T.isLevyMeasure
  obtain ⟨Ω, mΩ, P, η, hP, hη⟩ := exists_isPoissonProcess T.levy
  let G : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 T.cov
  have hG : IsProbabilityMeasure G := inferInstance
  let P' : Measure (Ω × EuclideanSpace ℝ (Fin d)) := P.prod G
  have hP' : IsProbabilityMeasure P' := inferInstance
  let ζ : Ω × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := Prod.snd
  let η' : Ω × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun ω ↦ η ω.1
  have hη' : IsPoissonProcess η' T.levy P' := by
    have hfst : MeasurePreserving (Prod.fst : Ω × EuclideanSpace ℝ (Fin d) → Ω) P' P :=
      measurePreserving_fst
    have h := IsPoissonProcess.comp_measurePreserving hfst hη
    simpa [η', P'] using h
  have hζlaw : HasLaw ζ G P' := by
    have hsnd : MeasurePreserving (Prod.snd : Ω × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d)) P' G := measurePreserving_snd
    simpa [ζ, P'] using hsnd.hasLaw
  have hindep : IndepFun ζ η' P' := by
    have hfst_snd : IndepFun (fun ω : Ω × EuclideanSpace ℝ (Fin d) => ω.1)
        (fun ω : Ω × EuclideanSpace ℝ (Fin d) => ω.2) P' :=
      indepFun_prod (μ := P) (ν := G) (X := id) (Y := id) measurable_id measurable_id
    have hcomp := hfst_snd.symm.comp measurable_id hη.measurable
    simpa [Function.comp_def, id_eq, ζ, η', P'] using hcomp
  obtain ⟨Z, hZ⟩ := exists_compensatedIntegral integral_cexp_poisson hη' T.isLevyMeasure
  let X : Ω × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun ω =>
    T.drift + ζ ω + Z ω + ∫ x in {x | 1 < ‖x‖}, x ∂η' ω
  have hνB : T.levy {x | 1 < ‖x‖} ≠ ∞ := levy_measure_gt_one_ne_top T.isLevyMeasure
  have hL_meas : AEMeasurable (fun ω : Ω × EuclideanSpace ℝ (Fin d) =>
      ∫ x in {x | 1 < ‖x‖}, x ∂η' ω) P' :=
    (integral_cexp_poisson hη' (isOpen_lt continuous_const continuous_norm).measurableSet hνB
      measurable_id 0).1
  have hX_meas : AEMeasurable X P' :=
    (((aemeasurable_const.add hζlaw.aemeasurable).add hZ.1.aemeasurable).add hL_meas)
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := P'.map X
  have hμprob : IsProbabilityMeasure μ := by
    constructor
    change P'.map X Set.univ = 1
    rw [Measure.map_apply_of_aemeasurable hX_meas MeasurableSet.univ]
    simp [hP'.measure_univ]
  refine ⟨μ, hμprob, ?_⟩
  refine ⟨Ω × EuclideanSpace ℝ (Fin d), inferInstance, P', ζ, Z, η', hP', hζlaw, hη',
    hindep, hZ, ?_⟩
  exact hasLaw_map hX_meas

/-- [kallenberg2021], Corollary 7.6(i): a probability law with the Lévy–Khinchin characteristic
function has the corresponding characteristics. -/
theorem hasCharacteristics_of_charFun_eq {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] {T : LevyTriple d}
    (h : ∀ u, charFun μ u = cexp (levyExponent T u)) :
    HasCharacteristics μ T := by
  obtain ⟨ν, hνprob, hνchar⟩ := exists_hasCharacteristics T
  have hchar : charFun μ = charFun ν := by
    funext u
    rw [h u, charFun_eq_cexp_levyExponent_of integral_cexp_poisson indepFun_restrict_poisson hνchar u]
  have hμν : μ = ν := Measure.ext_of_charFun hchar
  rw [hμν]
  exact hνchar

/-- [kallenberg2021], Corollary 7.6(i), the Lévy–Khinchin formula on `ℝ^d`. -/
theorem charFun_eq_cexp_levyExponent {μ : Measure (EuclideanSpace ℝ (Fin d))} {T : LevyTriple d}
    (h : HasCharacteristics μ T) (u : EuclideanSpace ℝ (Fin d)) :
    charFun μ u = cexp (levyExponent T u) :=
  charFun_eq_cexp_levyExponent_of integral_cexp_poisson indepFun_restrict_poisson h u

private theorem memLp_id_two_of_norm_le {d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ρ]
    {C : ℝ} (hρ : ∀ᵐ x ∂ρ, ‖x‖ ≤ C) :
    MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ρ := by
  rw [memLp_id_two_iff_lintegral]
  have hbound : ∀ᵐ x ∂ρ, ‖x‖ₑ ^ 2 ≤ ENNReal.ofReal (C ^ 2) := by
    filter_upwards [hρ] with x hx
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg x)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg x) hx 2)
  have hle : ∫⁻ x, ‖x‖ₑ ^ 2 ∂ρ ≤ ∫⁻ _x, ENNReal.ofReal (C ^ 2) ∂ρ :=
    lintegral_mono_ae hbound
  rw [lintegral_const] at hle
  exact lt_of_le_of_lt hle
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ρ Set.univ))

private theorem orthant_ito_add {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ nonnegOrthant d) (hy : y ∈ nonnegOrthant d) : x + y ∈ nonnegOrthant d := by
  intro i
  simp only [PiLp.add_apply]
  exact add_nonneg (hx i) (hy i)

private theorem orthant_ito_zero {d : ℕ} : (0 : EuclideanSpace ℝ (Fin d)) ∈ nonnegOrthant d := by
  intro i; simp

private theorem orthant_ito_measurable {d : ℕ} : MeasurableSet (nonnegOrthant d) :=
  Kallenberg.Internal.LimitTheorems.isClosed_nonneg_orthant.measurableSet

private theorem convPower_ito_ae_mem_orthant {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ nonnegOrthant d) (n : ℕ) :
    ∀ᵐ x ∂(ν.convPower n), x ∈ nonnegOrthant d := by
  induction n with
  | zero =>
      rw [Measure.convPower]
      simp [orthant_ito_zero]
  | succ n ih =>
      have hfin_n : IsFiniteMeasure (ν.convPower n) := isFiniteMeasure_convPower ν n
      rw [Measure.convPower, Measure.conv]
      rw [ae_map_iff (f := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 + p.2)
        (μ := (ν.convPower n).prod ν) (by fun_prop) (by simpa using orthant_ito_measurable)]
      rw [Measure.ae_prod_iff_ae_ae
        (orthant_ito_measurable.preimage (by fun_prop : Measurable fun p :
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 + p.2))]
      filter_upwards [ih] with x hx
      filter_upwards [hν] with y hy
      exact orthant_ito_add hx hy

private theorem compoundPoisson_ito_ae_mem_orthant {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ nonnegOrthant d) :
    ∀ᵐ x ∂ν.compoundPoisson, x ∈ nonnegOrthant d := by
  have hA : MeasurableSet (nonnegOrthant d) := orthant_ito_measurable
  have hterm (n : ℕ) : (ν.convPower n) (nonnegOrthant d)ᶜ = 0 := by
    have h := convPower_ito_ae_mem_orthant hν n
    rwa [ae_iff] at h
  have hcompl : ν.compoundPoisson (nonnegOrthant d)ᶜ = 0 := by
    rw [Measure.compoundPoisson, Measure.smul_apply, smul_eq_mul,
      Measure.sum_apply _ hA.compl]
    simp_rw [Measure.smul_apply, smul_eq_mul]
    have hzero : ∀ n : ℕ, (Nat.factorial n : ℝ≥0∞)⁻¹ * (ν.convPower n (nonnegOrthant d)ᶜ) = 0 := by
      intro n; rw [hterm n, mul_zero]
    simp [hzero]
  rwa [ae_iff]

private theorem integral_exp_conv_orthant {d : ℕ}
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (u : EuclideanSpace ℝ (Fin d)) :
    ∫ x, Real.exp (-inner ℝ u x) ∂(μ₁.conv μ₂) =
      (∫ x, Real.exp (-inner ℝ u x) ∂μ₁) * (∫ x, Real.exp (-inner ℝ u x) ∂μ₂) := by
  rw [Measure.conv, integral_map
    (by fun_prop : AEMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      p.1 + p.2) (μ₁.prod μ₂))
    (by fun_prop : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) =>
      Real.exp (-inner ℝ u x))
      (Measure.map (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 + p.2)
        (μ₁.prod μ₂)))]
  have hfactor : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      Real.exp (-inner ℝ u (p.1 + p.2)) =
        Real.exp (-inner ℝ u p.1) * Real.exp (-inner ℝ u p.2) := by
    intro p
    rw [inner_add_right, neg_add, Real.exp_add]
  simp_rw [hfactor]
  exact integral_prod_mul (μ := μ₁) (ν := μ₂)
    (f := fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-inner ℝ u x))
    (g := fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-inner ℝ u y))

private theorem integral_exp_convPower_orthant {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν]
    {u : EuclideanSpace ℝ (Fin d)} (n : ℕ) :
    ∫ x, Real.exp (-inner ℝ u x) ∂(ν.convPower n) =
      (∫ x, Real.exp (-inner ℝ u x) ∂ν) ^ n := by
  induction n with
  | zero =>
      rw [Measure.convPower, integral_dirac, pow_zero]
      simp
  | succ n ih =>
      have hfin_n : IsFiniteMeasure (ν.convPower n) := isFiniteMeasure_convPower ν n
      rw [Measure.convPower, integral_exp_conv_orthant (μ₁ := ν.convPower n) (μ₂ := ν) u, ih,
        pow_succ]

/-- The Laplace transform of a compound Poisson law supported on the nonnegative orthant. -/
theorem laplaceTransform_compoundPoisson_orthant {d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ρ]
    (hρ : ∀ᵐ x ∂ρ, x ∈ nonnegOrthant d) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ nonnegOrthant d) :
    laplaceTransform ρ.compoundPoisson u =
      Real.exp (∫ x, (Real.exp (-inner ℝ u x) - 1) ∂ρ) := by
  have hprob : IsProbabilityMeasure ρ.compoundPoisson := isProbabilityMeasure_compoundPoisson ρ
  have hρcomp : ∀ᵐ x ∂ρ.compoundPoisson, x ∈ nonnegOrthant d :=
    compoundPoisson_ito_ae_mem_orthant hρ
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x => Real.exp (-inner ℝ u x)
  have hf_int : Integrable f ρ.compoundPoisson := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [hρcomp] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (inner_nonneg_of_mem_nonnegOrthant hu hx))
  have hf_rho : Integrable f ρ := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [hρ] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (inner_nonneg_of_mem_nonnegOrthant hu hx))
  set A : ℝ := ∫ x, f x ∂ρ
  rw [laplaceTransform, integral_compoundPoisson_eq hf_int]
  have hterm : ∀ n : ℕ, (Nat.factorial n : ℝ)⁻¹ * (∫ x, f x ∂(ρ.convPower n)) =
      (Nat.factorial n : ℝ)⁻¹ * A ^ n := fun n => by
    rw [integral_exp_convPower_orthant n]
  rw [tsum_congr hterm]
  have hser : ∑' n : ℕ, (Nat.factorial n : ℝ)⁻¹ * A ^ n = Real.exp A := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    refine tsum_congr fun n => ?_
    rw [mul_comm, div_eq_mul_inv]
  rw [hser]
  have hsub : ∫ x, (f x - 1) ∂ρ = A - ρ.real Set.univ := by
    rw [integral_sub hf_rho (integrable_const (1 : ℝ)), integral_const]
    simp [A]
  rw [hsub, ← Real.exp_add]
  congr 1
  ring

private theorem enorm_min_norm_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖min ‖x‖ 1‖ₑ = min ‖x‖ₑ 1 := by
  rw [Real.enorm_eq_ofReal (le_min (norm_nonneg x) zero_le_one)]
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one, ← ofReal_norm]

private theorem integrable_min_norm_one_of_lintegral {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hνint : ∫⁻ x, min ‖x‖ₑ 1 ∂ν < ∞) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => min ‖x‖ 1) ν := by
  refine ⟨(by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) => min ‖x‖ 1).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simpa [enorm_min_norm_one] using hνint

private theorem ae_poisson_apply_eq_zero_of_zero {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω}
    [IsProbabilityMeasure P] (hη : IsPoissonProcess η ν P) {C : Set S}
    (hC : MeasurableSet C) (hνC : ν C = 0) : ∀ᵐ ω ∂P, η ω C = 0 := by
  have hlaw := hη.hasLaw_apply C hC (by simp [hνC])
  have hsum : poissonMeasure ((ν C).toNNReal) = Measure.dirac 0 := by
    rw [hνC, ENNReal.toNNReal_zero]
    ext s hs
    rw [poissonMeasure, Measure.sum_apply _ hs, tsum_eq_single 0]
    · simp
    · intro n hn
      simp [hn]
  have hmap : (poissonMeasure ((ν C).toNNReal)).map (fun n : ℕ => (n : ℝ≥0∞)) = Measure.dirac 0 := by
    rw [hsum]
    simp
  rw [hmap] at hlaw
  have hae : ∀ᵐ ω ∂P, η ω C = 0 := by
    rw [ae_iff]
    have hset : MeasurableSet {x : ℝ≥0∞ | x ≠ 0} := (measurableSet_singleton 0).compl
    have := hlaw.measure_eq hset
    simpa using this
  exact hae

private theorem lintegral_ofReal_poissonIntegral_coord_eq
    {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    {η : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    (hη : IsPoissonProcess η ν P)
    (hηsupp_ae : ∀ᵐ ω ∂P, η ω (nonnegOrthant d)ᶜ = 0)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hνA : ν A ≠ ∞)
    (hAunit : A ⊆ {x | ‖x‖ ≤ 1}) (i : Fin d) :
    ∫⁻ ω, ENNReal.ofReal ((∫ x in A, x ∂η ω) i) ∂P =
      ENNReal.ofReal (∫ x in A, x i ∂ν) := by
  let ρ : Measure (EuclideanSpace ℝ (Fin d)) := ν.restrict A
  have hfinρ : IsFiniteMeasure ρ := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hνA
  have hρmem : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ρ := by
    refine memLp_id_two_of_norm_le (C := 1) ?_
    filter_upwards [ae_restrict_mem hA] with x hx
    exact hAunit hx
  have hLaw0 := hasLaw_poissonIntegral_compoundPoisson integral_cexp_poisson hη hA hνA
    (f := id) measurable_id
  have hLaw : HasLaw (fun ω ↦ ∫ x in A, x ∂η ω) ρ.compoundPoisson P := by
    have hmap : (ν.restrict A).map (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        ρ := by simp [ρ]
    simpa [hmap] using hLaw0
  have hprob_law : IsProbabilityMeasure ρ.compoundPoisson := isProbabilityMeasure_compoundPoisson ρ
  have hcomp_mem := memLp_id_two_compoundPoisson hρmem
  have hint_law_coord : Integrable (fun z : EuclideanSpace ℝ (Fin d) => z i) ρ.compoundPoisson :=
    integrable_coord_of_memLp_id_two hcomp_mem i
  have hint_Y : Integrable (fun ω ↦ (∫ x in A, x ∂η ω) i) P := by
    have h := hLaw.integrable_comp (f := fun z : EuclideanSpace ℝ (Fin d) => z i) hint_law_coord
    simpa [Function.comp_def] using h
  have hsupp := integral_cexp_poisson hη hA hνA measurable_id 0
  have hnonneg : ∀ᵐ ω ∂P, 0 ≤ (∫ x in A, x ∂η ω) i := by
    filter_upwards [hηsupp_ae, hsupp.2.1] with ω hω hInt
    have hωae : ∀ᵐ x ∂η ω, x ∈ nonnegOrthant d := by
      rw [ae_iff]
      convert hω using 2
    have hcoord_eq : (∫ x in A, x ∂η ω) i = ∫ x in A, x i ∂η ω := by
      have h := ContinuousLinearMap.integral_comp_comm (L := EuclideanSpace.proj i) hInt
      simpa [EuclideanSpace.coe_proj] using h.symm
    rw [hcoord_eq]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_of_ae hωae] with x hx
    exact hx i
  have hmean : ∫ ω, (∫ x in A, x ∂η ω) i ∂P = ∫ x in A, x i ∂ν := by
    have h1 := hLaw.integral_comp (μ := ρ.compoundPoisson)
      (f := fun z : EuclideanSpace ℝ (Fin d) => z i)
      (by fun_prop : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) => z i)
        (ρ.compoundPoisson))
    have h2 : ∫ ω, (∫ x in A, x ∂η ω) i ∂P =
        ∫ z, z i ∂(ρ.compoundPoisson) := by
      simpa [Function.comp_def] using h1
    rw [h2, integral_compoundPoisson_coord hρmem i]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Y hnonneg, hmean]

private theorem iSup_indicator_eq_indicator_iUnion {α ι : Type*} [Countable ι]
    (s : ι → Set α) (f : α → ℝ≥0∞) :
    (fun x => ⨆ i, (s i).indicator f x) = (⋃ i, s i).indicator f := by
  funext x
  by_cases hx : x ∈ ⋃ i, s i
  · rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    refine le_antisymm ?_ ?_
    · refine iSup_le fun j => ?_
      by_cases hxj : x ∈ s j
      · rw [Set.indicator_of_mem hxj, Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hxj]; exact bot_le
    · rw [Set.indicator_of_mem hx]
      simpa [Set.indicator_of_mem hi] using (le_iSup (fun j => (s j).indicator f x) i)
  · have hxnot : ∀ i, x ∉ s i := fun i hi => hx (Set.mem_iUnion.mpr ⟨i, hi⟩)
    simp [hx, hxnot]

private theorem enorm_le_sum_coord_enorm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ₑ ≤ ∑ i, ‖x i‖ₑ := by
  have hsum_sq' : ∑ i, x i ^ 2 ≤ (∑ i, |x i|) ^ 2 := by
    have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun i => |x i|) (fun i _ => abs_nonneg (x i))
    simpa only [sq_abs] using h
  have hnorm_sq : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := EuclideanSpace.real_norm_sq_eq x
  have hsum_nonneg : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg (x i)
  have hle : ‖x‖ ≤ ∑ i, |x i| := by
    have h2 : ‖x‖ ^ 2 ≤ (∑ i, |x i|) ^ 2 := by rw [hnorm_sq]; exact hsum_sq'
    nlinarith [norm_nonneg x, hsum_nonneg, h2]
  rw [← ofReal_norm]
  calc ENNReal.ofReal ‖x‖ ≤ ENNReal.ofReal (∑ i, |x i|) := ENNReal.ofReal_le_ofReal hle
    _ = ∑ i, ENNReal.ofReal |x i| :=
        ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg (x i))
    _ = ∑ i, ‖x i‖ₑ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.enorm_eq_ofReal_abs]

private theorem union_annuli_orthant_ito {d : ℕ} :
    (⋃ n : ℕ, {x : EuclideanSpace ℝ (Fin d) | (1 : ℝ) / (n + 1) ≤ ‖x‖ ∧ ‖x‖ ≤ 1}) =
      {x | ‖x‖ ≤ 1} \ {0} := by
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨n, hxn, hx1⟩
    refine ⟨hx1, ?_⟩
    intro hx0
    subst hx0
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    simp at hxn
    linarith
  · rintro ⟨hx1, hx0⟩
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ‖x‖)
    refine Set.mem_iUnion.mpr ⟨k, ?_, hx1⟩
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    have hden : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk' : (1 / ‖x‖) < ((k : ℝ) + 1) := by linarith
    have hmul : (1 / ‖x‖) * ‖x‖ < ((k : ℝ) + 1) * ‖x‖ :=
      mul_lt_mul_of_pos_right hk' hpos
    have h1 : (1 / ‖x‖) * ‖x‖ = 1 := by field_simp
    linarith

private theorem ae_ofReal_integral_coord_eq_lintegral
    {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    {η : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    (hη : IsPoissonProcess η ν P)
    (hηsupp_ae : ∀ᵐ ω ∂P, η ω (nonnegOrthant d)ᶜ = 0)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hνA : ν A ≠ ∞) (i : Fin d) :
    (fun ω => ENNReal.ofReal ((∫ x in A, x ∂η ω) i)) =ᵐ[P]
      fun ω => ∫⁻ x in A, ENNReal.ofReal (x i) ∂η ω := by
  have hsupp := integral_cexp_poisson hη hA hνA measurable_id 0
  filter_upwards [hηsupp_ae, hsupp.2.1] with ω hω hInt
  have hωae : ∀ᵐ x ∂η ω, x ∈ nonnegOrthant d := by
    rw [ae_iff]
    convert hω using 2
  have hcoord : (∫ x in A, x ∂η ω) i = ∫ x in A, x i ∂η ω := by
    have h := ContinuousLinearMap.integral_comp_comm (L := EuclideanSpace.proj i) hInt
    simpa [EuclideanSpace.coe_proj] using h.symm
  rw [hcoord]
  have hInt_coord : Integrable (fun x : EuclideanSpace ℝ (Fin d) => x i) (η ω |>.restrict A) := by
    have h := ContinuousLinearMap.integrable_comp (EuclideanSpace.proj (𝕜 := ℝ) i) hInt
    simpa [Function.comp_def, EuclideanSpace.coe_proj] using h
  have hnonneg : ∀ᵐ x ∂((η ω).restrict A), 0 ≤ x i := by
    filter_upwards [ae_restrict_of_ae hωae] with x hx
    exact hx i
  exact ofReal_integral_eq_lintegral_ofReal hInt_coord hnonneg

private theorem ae_lintegral_small_coord_lt_top
    {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    {η : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    (hη : IsPoissonProcess η ν P)
    (hηsupp_ae : ∀ᵐ ω ∂P, η ω (nonnegOrthant d)ᶜ = 0)
    (hνsupp : ν (nonnegOrthant d)ᶜ = 0)
    (hνint : ∫⁻ x, min ‖x‖ₑ 1 ∂ν < ∞) (i : Fin d) :
    ∀ᵐ ω ∂P, ∫⁻ x in {x | ‖x‖ ≤ 1}, ‖x i‖ₑ ∂η ω < ∞ := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ 1}
  let A : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun n => {x | (1 : ℝ) / (n + 1) ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  have hSmeas : MeasurableSet S :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hAmeas : ∀ n, MeasurableSet (A n) := fun n =>
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hAunit : ∀ n, A n ⊆ S := fun n x hx => hx.2
  have hνA : ∀ n, ν (A n) ≠ ∞ := by
    intro n
    have hcpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (n + 1 : ℝ)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hlt : ν (A n) < ∞ := by
      refine measure_lt_top_of_lintegral_le (c := ENNReal.ofReal (1 / (n + 1 : ℝ))) hcpos
        (hAmeas n) ?_ hνint
      intro x hx
      have hxle : 1 / (n + 1 : ℝ) ≤ 1 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; linarith
      have h1 : ENNReal.ofReal (1 / (n + 1 : ℝ)) ≤ ‖x‖ₑ := by
        simpa [ofReal_norm] using ENNReal.ofReal_le_ofReal hx.1
      have h2 : ENNReal.ofReal (1 / (n + 1 : ℝ)) ≤ 1 := by
        simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hxle
      exact le_min h1 h2
    exact hlt.ne
  have hνsupp_ae : ∀ᵐ x ∂ν, x ∈ nonnegOrthant d := by
    rw [ae_iff]
    convert hνsupp using 2
  have hmin_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) => min ‖x‖ 1) ν :=
    integrable_min_norm_one_of_lintegral hνint
  let C : ℝ := ∫ x, min ‖x‖ 1 ∂ν
  let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x => ENNReal.ofReal (x i)
  let H : ℕ → Ω → ℝ≥0∞ := fun n ω => ∫⁻ x in A n, f x ∂η ω
  have hf_meas : Measurable f := by fun_prop
  have hHmeas : ∀ n, AEMeasurable (H n) P := by
    intro n
    have hlin : Measurable fun ρ : Measure (EuclideanSpace ℝ (Fin d)) =>
        ∫⁻ x, f x ∂(ρ.restrict (A n)) :=
      (Measure.measurable_lintegral hf_meas).comp (measurable_restrict_measure (hAmeas n))
    have hmeas : Measurable fun ω => ∫⁻ x in A n, f x ∂η ω := hlin.comp hη.measurable
    simpa [H] using hmeas.aemeasurable
  have hHmono : ∀ ω, Monotone fun n => H n ω := by
    intro ω n m hnm
    have hAnAm : A n ⊆ A m := by
      intro y hy
      refine ⟨?_, hy.2⟩
      have hle : (1 : ℝ) / (m + 1) ≤ 1 / (n + 1) := by
        refine one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 1) ?_
        exact_mod_cast (Nat.succ_le_succ hnm)
      exact le_trans hle hy.1
    have hle_ind : (A n).indicator f ≤ (A m).indicator f := by
      intro x
      by_cases hx : x ∈ A n
      · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (hAnAm hx)]
      · simp [Set.indicator_of_notMem hx]
    calc ∫⁻ x in A n, f x ∂η ω
        = ∫⁻ x, (A n).indicator f x ∂η ω := (lintegral_indicator (hAmeas n) f).symm
      _ ≤ ∫⁻ x, (A m).indicator f x ∂η ω := lintegral_mono hle_ind
      _ = ∫⁻ x in A m, f x ∂η ω := lintegral_indicator (hAmeas m) f
  have hH_bound : ∀ n, ∫⁻ ω, H n ω ∂P ≤ ENNReal.ofReal C := by
    intro n
    have heq := lintegral_ofReal_poissonIntegral_coord_eq hη hηsupp_ae (hAmeas n) (hνA n)
      (hAunit n) i
    have hFH := ae_ofReal_integral_coord_eq_lintegral hη hηsupp_ae (hAmeas n) (hνA n) i
    have hHeq : ∫⁻ ω, H n ω ∂P =
        ∫⁻ ω, ENNReal.ofReal ((∫ x in A n, x ∂η ω) i) ∂P :=
      (lintegral_congr_ae hFH).symm
    rw [hHeq, heq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hfinA : IsFiniteMeasure (ν.restrict (A n)) := ⟨by
      rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (hνA n)⟩
    have hxi_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => x i) (A n) ν := by
      refine Integrable.of_bound (by fun_prop) 1 ?_
      filter_upwards [ae_restrict_mem (hAmeas n)] with x hx
      have hle : |x i| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using PiLp.norm_apply_le x i
      have hle' : |x i| ≤ 1 := le_trans hle hx.2
      simpa [Real.norm_eq_abs] using hle'
    have hmin_int_A : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => min ‖x‖ 1) (A n) ν :=
      hmin_int.mono_measure Measure.restrict_le_self
    have hpoint : ∀ᵐ x ∂(ν.restrict (A n)), x i ≤ min ‖x‖ 1 := by
      filter_upwards [ae_restrict_of_ae hνsupp_ae, ae_restrict_mem (hAmeas n)] with x hxorth hxA
      have hle_norm : x i ≤ ‖x‖ := by
        have h := PiLp.norm_apply_le x i
        have hxi_nonneg : 0 ≤ x i := hxorth i
        have habs : |x i| ≤ ‖x‖ := by
          simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using h
        exact le_trans (le_abs_self _) habs
      rw [min_eq_left hxA.2]
      exact hle_norm
    have hle1 : ∫ x in A n, x i ∂ν ≤ ∫ x in A n, min ‖x‖ 1 ∂ν :=
      integral_mono_ae hxi_int hmin_int_A hpoint
    have hle2 : ∫ x in A n, min ‖x‖ 1 ∂ν ≤ C :=
      setIntegral_le_integral hmin_int
        (ae_of_all _ fun x => le_min (norm_nonneg x) zero_le_one)
    exact hle1.trans hle2
  have hsup_fin : ∫⁻ ω, (⨆ n, H n ω) ∂P < ∞ := by
    rw [lintegral_iSup' hHmeas (ae_of_all _ hHmono)]
    exact lt_of_le_of_lt (iSup_le hH_bound) ENNReal.ofReal_lt_top
  have hG_eq_ae : ∀ᵐ ω ∂P,
      ∫⁻ x in S, ‖x i‖ₑ ∂η ω = ⨆ n, H n ω := by
    filter_upwards [hηsupp_ae] with ω hω
    have hωae : ∀ᵐ x ∂η ω, x ∈ nonnegOrthant d := by
      rw [ae_iff]
      convert hω using 2
    have hGf : ∫⁻ x in S, ‖x i‖ₑ ∂η ω = ∫⁻ x in S, f x ∂η ω := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hωae] with x hx
      have hxi : 0 ≤ x i := hx i
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hxi]
    rw [hGf]
    have hind2 : ∀ x, (⋃ n, A n).indicator f x = S.indicator f x := by
      intro x
      by_cases hxS : x ∈ S
      · by_cases hx0 : x = 0
        · subst hx0
          have hf0 : f 0 = 0 := by simp [f]
          have hxnot : (0 : EuclideanSpace ℝ (Fin d)) ∉ ⋃ n, A n := by
            rw [union_annuli_orthant_ito]; simp
          rw [Set.indicator_of_notMem hxnot, Set.indicator_of_mem hxS]
          exact hf0.symm
        · have hxmem : x ∈ ⋃ n, A n := by
            rw [union_annuli_orthant_ito]; exact ⟨hxS, hx0⟩
          simp [Set.indicator_of_mem hxmem, Set.indicator_of_mem hxS]
      · have hxnot : x ∉ ⋃ n, A n := by
          rw [union_annuli_orthant_ito]; exact fun h => hxS h.1
        simp [Set.indicator_of_notMem hxnot, Set.indicator_of_notMem hxS]
    have hmonoF : Monotone fun n : ℕ => (A n).indicator f := by
      intro n m hnm x
      have hAnAm : A n ⊆ A m := by
        intro y hy
        refine ⟨?_, hy.2⟩
        have hle : (1 : ℝ) / (m + 1) ≤ 1 / (n + 1) := by
          refine one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 1) ?_
          exact_mod_cast (Nat.succ_le_succ hnm)
        exact le_trans hle hy.1
      by_cases hx : x ∈ A n
      · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (hAnAm hx)]
      · simp [Set.indicator_of_notMem hx]
    have hlin := lintegral_iSup (μ := η ω) (fun n => (hf_meas.indicator (hAmeas n))) hmonoF
    calc ∫⁻ x in S, f x ∂η ω
        = ∫⁻ x, S.indicator f x ∂η ω := (lintegral_indicator hSmeas f).symm
      _ = ∫⁻ x, (⨆ n, (A n).indicator f x) ∂η ω := by
          rw [iSup_indicator_eq_indicator_iUnion A f]
          congr 1; funext x; exact (hind2 x).symm
      _ = ⨆ n, ∫⁻ x, (A n).indicator f x ∂η ω := hlin
      _ = ⨆ n, H n ω := by
          congr 1 with n
          exact lintegral_indicator (hAmeas n) f
  have hGmeas : AEMeasurable (fun ω => ∫⁻ x in S, ‖x i‖ₑ ∂η ω) P := by
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) => ‖x i‖ₑ := by fun_prop
    have hlin : Measurable fun ρ : Measure (EuclideanSpace ℝ (Fin d)) =>
        ∫⁻ x in S, ‖x i‖ₑ ∂ρ :=
      (Measure.measurable_lintegral hcont.measurable).comp (measurable_restrict_measure hSmeas)
    have hmeas : Measurable fun ω => ∫⁻ x in S, ‖x i‖ₑ ∂η ω := hlin.comp hη.measurable
    exact hmeas.aemeasurable
  have hGint_fin : ∫⁻ ω, ∫⁻ x in S, ‖x i‖ₑ ∂η ω ∂P < ∞ := by
    rw [lintegral_congr_ae hG_eq_ae]
    exact hsup_fin
  exact ae_lt_top' hGmeas hGint_fin.ne

private theorem ae_integrable_poissonIntegral_orthant
    {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    {η : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    (hη : IsPoissonProcess η ν P) (hνsupp : ν (nonnegOrthant d)ᶜ = 0)
    (hνint : ∫⁻ x, min ‖x‖ₑ 1 ∂ν < ∞) :
    ∀ᵐ ω ∂P, Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η ω) ∧
      η ω (nonnegOrthant d)ᶜ = 0 ∧ (∫ x, x ∂η ω) ∈ nonnegOrthant d := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ 1}
  let L : Set (EuclideanSpace ℝ (Fin d)) := {x | 1 < ‖x‖}
  have hSmeas : MeasurableSet S :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hLmeas : MeasurableSet L := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hL_eq : L = Sᶜ := by
    ext x
    simp [S, L, not_le]
  have hηsupp_ae : ∀ᵐ ω ∂P, η ω (nonnegOrthant d)ᶜ = 0 :=
    ae_poisson_apply_eq_zero_of_zero hη orthant_ito_measurable.compl hνsupp
  have hνL : ν L ≠ ∞ := by
    have hlt : ν L < ∞ := by
      refine measure_lt_top_of_lintegral_le (c := 1) zero_lt_one hLmeas ?_ hνint
      intro x hx
      have hx1 : (1 : ℝ) < ‖x‖ := hx
      have hle1 : (1 : ℝ≥0∞) ≤ ‖x‖ₑ := by
        simpa [ENNReal.ofReal_one, ofReal_norm] using ENNReal.ofReal_le_ofReal hx1.le
      exact le_min hle1 le_rfl
    exact hlt.ne
  have hsmall_all : ∀ᵐ ω ∂P, ∀ i : Fin d,
      ∫⁻ x in S, ‖x i‖ₑ ∂η ω < ∞ := by
    rw [ae_all_iff]
    intro i
    exact ae_lintegral_small_coord_lt_top hη hηsupp_ae hνsupp hνint i
  have hL_ae : ∀ᵐ ω ∂P, IntegrableOn id L (η ω) :=
    (integral_cexp_poisson hη hLmeas hνL measurable_id 0).2.1
  -- Pointwise bound of the norm lintegral by coordinate lintegrals.
  have hS_norm_le : ∀ ω, ∫⁻ x in S, ‖x‖ₑ ∂η ω ≤ ∑ i, ∫⁻ x in S, ‖x i‖ₑ ∂η ω := by
    intro ω
    calc ∫⁻ x in S, ‖x‖ₑ ∂η ω
        = ∫⁻ x, S.indicator (fun x => ‖x‖ₑ) x ∂η ω := (lintegral_indicator hSmeas _).symm
      _ ≤ ∫⁻ x, S.indicator (fun x => ∑ i, ‖x i‖ₑ) x ∂η ω := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ S
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
            exact enorm_le_sum_coord_enorm x
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      _ = ∫⁻ x, ∑ i, S.indicator (fun x => ‖x i‖ₑ) x ∂η ω := by
          congr 1
          funext x
          by_cases hx : x ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
      _ = ∑ i, ∫⁻ x, S.indicator (fun x => ‖x i‖ₑ) x ∂η ω := by
          refine lintegral_finsetSum Finset.univ fun i _ => ?_
          have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) => ‖x i‖ₑ := by fun_prop
          exact (hcont.measurable.indicator hSmeas)
      _ = ∑ i, ∫⁻ x in S, ‖x i‖ₑ ∂η ω := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact lintegral_indicator hSmeas _
  have hL_norm_le : ∀ ω, ∫⁻ x in L, ‖x‖ₑ ∂η ω ≤ ∑ i, ∫⁻ x in L, ‖x i‖ₑ ∂η ω := by
    intro ω
    calc ∫⁻ x in L, ‖x‖ₑ ∂η ω
        = ∫⁻ x, L.indicator (fun x => ‖x‖ₑ) x ∂η ω := (lintegral_indicator hLmeas _).symm
      _ ≤ ∫⁻ x, L.indicator (fun x => ∑ i, ‖x i‖ₑ) x ∂η ω := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ L
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
            exact enorm_le_sum_coord_enorm x
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      _ = ∫⁻ x, ∑ i, L.indicator (fun x => ‖x i‖ₑ) x ∂η ω := by
          congr 1
          funext x
          by_cases hx : x ∈ L <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
      _ = ∑ i, ∫⁻ x, L.indicator (fun x => ‖x i‖ₑ) x ∂η ω := by
          refine lintegral_finsetSum Finset.univ fun i _ => ?_
          have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) => ‖x i‖ₑ := by fun_prop
          exact (hcont.measurable.indicator hLmeas)
      _ = ∑ i, ∫⁻ x in L, ‖x i‖ₑ ∂η ω := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact lintegral_indicator hLmeas _
  filter_upwards [hηsupp_ae, hsmall_all, hL_ae] with ω hηsuppω hsmallω hLint
  have hωae : ∀ᵐ x ∂η ω, x ∈ nonnegOrthant d := by
    rw [ae_iff]
    convert hηsuppω using 2
  have hL_coord_fin : ∀ i : Fin d, ∫⁻ x in L, ‖x i‖ₑ ∂η ω < ∞ := by
    intro i
    have hInt_coord : Integrable (fun x : EuclideanSpace ℝ (Fin d) => x i) ((η ω).restrict L) := by
      have h := ContinuousLinearMap.integrable_comp (EuclideanSpace.proj (𝕜 := ℝ) i) hLint
      simpa [Function.comp_def, EuclideanSpace.coe_proj] using h
    have hfin := hInt_coord.2
    rw [hasFiniteIntegral_iff_enorm] at hfin
    simpa using hfin
  have hnorm_fin : ∫⁻ x, ‖x‖ₑ ∂η ω < ∞ := by
    have hsplit := lintegral_add_compl (μ := η ω) (s := S) (f := fun x => ‖x‖ₑ) hSmeas
    have hsplit' : ∫⁻ x in S, ‖x‖ₑ ∂η ω + ∫⁻ x in L, ‖x‖ₑ ∂η ω =
        ∫⁻ x, ‖x‖ₑ ∂η ω := by
      rw [← hsplit]
      congr 1
      rw [hL_eq]
    rw [← hsplit']
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · refine lt_of_le_of_lt (hS_norm_le ω) ?_
      exact ENNReal.sum_lt_top.mpr fun i _ => hsmallω i
    · refine lt_of_le_of_lt (hL_norm_le ω) ?_
      exact ENNReal.sum_lt_top.mpr fun i _ => hL_coord_fin i
  have hint_id : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η ω) :=
    ⟨measurable_id.aestronglyMeasurable, hnorm_fin⟩
  have hcoord : ∀ i : Fin d, (∫ x, x ∂η ω) i = ∫ x, x i ∂η ω := by
    intro i
    have h := ContinuousLinearMap.integral_comp_comm
      (L := EuclideanSpace.proj (𝕜 := ℝ) i) hint_id
    simpa [EuclideanSpace.coe_proj] using h.symm
  refine ⟨hint_id, hηsuppω, ?_⟩
  intro i
  rw [hcoord i]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hωae] with x hx
  exact hx i

/-- [kallenberg2021], Theorem 7.5(ii): every characteristic pair is realized by a law supported on
the nonnegative orthant. -/
theorem exists_hasOrthantCharacteristics (T : OrthantPair d) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ ∧
      μ (nonnegOrthant d)ᶜ = 0 ∧ HasOrthantCharacteristics μ T := by
  have hσ : SigmaFinite T.levy := sigmaFinite_of_orthantPair T
  obtain ⟨Ω, mΩ, P, η, hP, hη⟩ := exists_isPoissonProcess T.levy
  have hae := ae_integrable_poissonIntegral_orthant hη T.levy_compl T.lintegral_lt_top
  let I : Ω → EuclideanSpace ℝ (Fin d) := fun ω => ∫ x, x ∂η ω
  have hI_aem : AEMeasurable I P := by
    have hmeas : Measurable fun ρ : Measure (EuclideanSpace ℝ (Fin d)) => ∫ x, x ∂ρ :=
      measurable_integral_measure measurable_id
    exact (hmeas.comp hη.measurable).aemeasurable
  let X : Ω → EuclideanSpace ℝ (Fin d) := fun ω => T.drift + I ω
  have hX_aem : AEMeasurable X P := aemeasurable_const.add hI_aem
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := P.map X
  have hμprob : IsProbabilityMeasure μ := by
    constructor
    change P.map X Set.univ = 1
    rw [Measure.map_apply_of_aemeasurable hX_aem MeasurableSet.univ]
    simp [hP.measure_univ]
  have hsupport : μ (nonnegOrthant d)ᶜ = 0 := by
    have hlaw : HasLaw X μ P := hasLaw_map hX_aem
    have horth : ∀ᵐ ω ∂P, X ω ∈ nonnegOrthant d := by
      filter_upwards [hae] with ω hω
      intro i
      simp only [X, PiLp.add_apply, I]
      exact add_nonneg (T.drift_mem i) (hω.2.2 i)
    have hzero : P {ω | X ω ∈ (nonnegOrthant d)ᶜ} = 0 := by
      have hc : {ω | X ω ∈ (nonnegOrthant d)ᶜ} = {ω | ¬ X ω ∈ nonnegOrthant d} := by
        ext ω; simp
      rw [hc]
      exact ae_iff.mp horth
    have hmm := hlaw.measure_eq
      (p := fun x : EuclideanSpace ℝ (Fin d) => x ∈ (nonnegOrthant d)ᶜ)
      orthant_ito_measurable.compl
    exact hmm.symm.trans hzero
  refine ⟨μ, hμprob, hsupport, ?_⟩
  refine ⟨Ω, mΩ, P, η, hP, hη, ?_⟩
  exact hasLaw_map hX_aem

private theorem abs_exp_neg_sub_one_le (y : ℝ) (hy : 0 ≤ y) :
    |Real.exp (-y) - 1| ≤ 2 * y := by
  by_cases h : y ≤ 1
  · have hhy : |(-y)| ≤ 1 := by
      rw [abs_neg, abs_of_nonneg hy]; exact h
    have hb := Real.abs_exp_sub_one_le hhy
    simpa [abs_neg, abs_of_nonneg hy] using hb
  · have h1 : 1 < y := lt_of_not_ge h
    have hle1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
    have hpos : 0 < Real.exp (-y) := Real.exp_pos _
    rw [abs_of_nonpos (by linarith : Real.exp (-y) - 1 ≤ 0)]
    linarith

private theorem integrable_exp_neg_sub_one_orthant
    {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hνsupp : ν (nonnegOrthant d)ᶜ = 0)
    (hνint : ∫⁻ x, min ‖x‖ₑ 1 ∂ν < ∞) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ nonnegOrthant d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-inner ℝ u x) - 1) ν := by
  have hνsupp_ae : ∀ᵐ x ∂ν, x ∈ nonnegOrthant d := by
    rw [ae_iff]
    convert hνsupp using 2
  have hmin : Integrable (fun x : EuclideanSpace ℝ (Fin d) => min ‖x‖ 1) ν :=
    integrable_min_norm_one_of_lintegral hνint
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      (2 * ‖u‖ + 1) * min ‖x‖ 1) ν := hmin.const_mul _
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [hνsupp_ae] with x hx
  have hin : 0 ≤ inner ℝ u x := inner_nonneg_of_mem_nonnegOrthant hu hx
  have hle1 : |Real.exp (-inner ℝ u x) - 1| ≤ 1 := by
    have hpos : 0 < Real.exp (-inner ℝ u x) := Real.exp_pos _
    have hle : Real.exp (-inner ℝ u x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hin)
    rw [abs_le]
    constructor <;> linarith
  have hle2 : |Real.exp (-inner ℝ u x) - 1| ≤ 2 * (‖u‖ * ‖x‖) := by
    have h := abs_exp_neg_sub_one_le (inner ℝ u x) hin
    have hinner : inner ℝ u x ≤ ‖u‖ * ‖x‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm u x)
    linarith
  have hmin_le : |Real.exp (-inner ℝ u x) - 1| ≤ (2 * ‖u‖ + 1) * min ‖x‖ 1 := by
    by_cases hx1 : ‖x‖ ≤ 1
    · rw [min_eq_left hx1]
      nlinarith [norm_nonneg x, norm_nonneg u]
    · have hx1' : 1 < ‖x‖ := lt_of_not_ge hx1
      rw [min_eq_right hx1'.le]
      nlinarith [norm_nonneg u]
  simpa [Real.norm_eq_abs] using hmin_le

private theorem integral_exp_neg_poissonIntegral_orthant
    {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    {η : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    (hη : IsPoissonProcess η ν P) (hνsupp : ν (nonnegOrthant d)ᶜ = 0)
    (hνzero : ν {0} = 0) (hνint : ∫⁻ x, min ‖x‖ₑ 1 ∂ν < ∞)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ nonnegOrthant d) :
    ∫ ω, Real.exp (-inner ℝ u (∫ x, x ∂η ω)) ∂P =
      Real.exp (-(∫ x, (1 - Real.exp (-inner ℝ u x)) ∂ν)) := by
  let C : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n =>
    ({0} : Set (EuclideanSpace ℝ (Fin d))) ∪ {x | (1 : ℝ) / (n + 1) ≤ ‖x‖}
  have hCmeas : ∀ n, MeasurableSet (C n) := by
    intro n
    exact (measurableSet_singleton 0).union
      (isClosed_le continuous_const continuous_norm).measurableSet
  have hCfin : ∀ n, ν (C n) ≠ ∞ := by
    intro n
    have hcpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (n + 1 : ℝ)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hrange : ν {x : EuclideanSpace ℝ (Fin d) | (1 : ℝ) / (n + 1) ≤ ‖x‖} ≠ ∞ := by
      have hlt : ν {x : EuclideanSpace ℝ (Fin d) | (1 : ℝ) / (n + 1) ≤ ‖x‖} < ∞ := by
        refine measure_lt_top_of_lintegral_le (c := ENNReal.ofReal (1 / (n + 1 : ℝ))) hcpos
          (isClosed_le continuous_const continuous_norm).measurableSet ?_ hνint
        intro x hx
        have hxle : 1 / (n + 1 : ℝ) ≤ 1 := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; linarith
        have h1 : ENNReal.ofReal (1 / (n + 1 : ℝ)) ≤ ‖x‖ₑ := by
          simpa [ofReal_norm] using ENNReal.ofReal_le_ofReal hx
        have h2 : ENNReal.ofReal (1 / (n + 1 : ℝ)) ≤ 1 := by
          simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hxle
        exact le_min h1 h2
      exact hlt.ne
    have hle : ν (C n) ≤ ν {0} + ν {x : EuclideanSpace ℝ (Fin d) | (1 : ℝ) / (n + 1) ≤ ‖x‖} :=
      measure_union_le _ _
    simp only [hνzero, zero_add] at hle
    exact (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hrange)).ne
  have hCmono : Monotone C := by
    intro n m hnm x hx
    rcases hx with hx0 | hx1
    · left; exact hx0
    · right
      have hle : (1 : ℝ) / (m + 1) ≤ 1 / (n + 1) := by
        refine one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 1) ?_
        exact_mod_cast (Nat.succ_le_succ hnm)
      exact le_trans hle hx1
  have hCunion : (⋃ n : ℕ, C n) = Set.univ := by
    ext x
    constructor
    · intro _; exact Set.mem_univ x
    · intro _
      by_cases hx0 : x = 0
      · exact Set.mem_iUnion.mpr ⟨0, Or.inl hx0⟩
      · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / ‖x‖)
        refine Set.mem_iUnion.mpr ⟨k, Or.inr ?_⟩
        change (1 : ℝ) / (k + 1) ≤ ‖x‖
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        have hk' : (1 / ‖x‖) < ((k : ℝ) + 1) := by linarith
        have hmul : (1 / ‖x‖) * ‖x‖ < ((k : ℝ) + 1) * ‖x‖ :=
          mul_lt_mul_of_pos_right hk' hpos
        have h1 : (1 / ‖x‖) * ‖x‖ = 1 := by field_simp
        linarith
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω => ∫ x in C n, x ∂η ω
  have hYlaw : ∀ n, HasLaw (Y n) (ν.restrict (C n)).compoundPoisson P := by
    intro n
    have h := hasLaw_poissonIntegral_compoundPoisson integral_cexp_poisson hη (hCmeas n)
      (hCfin n) measurable_id
    have hmap : (ν.restrict (C n)).map (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        ν.restrict (C n) := by simp
    simpa [Y, hmap] using h
  have hνsupp_ae : ∀ᵐ x ∂ν, x ∈ nonnegOrthant d := by
    rw [ae_iff]
    convert hνsupp using 2
  have hLaplace_n : ∀ n, ∫ ω, Real.exp (-inner ℝ u (Y n ω)) ∂P =
      Real.exp (∫ x in C n, (Real.exp (-inner ℝ u x) - 1) ∂ν) := by
    intro n
    let ρ : Measure (EuclideanSpace ℝ (Fin d)) := ν.restrict (C n)
    have hfinρ : IsFiniteMeasure ρ := ⟨by
      rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (hCfin n)⟩
    have hρsupp : ∀ᵐ x ∂ρ, x ∈ nonnegOrthant d :=
      ae_restrict_of_ae hνsupp_ae
    have hLaw : HasLaw (Y n) ρ.compoundPoisson P := by simpa [ρ] using hYlaw n
    have hcomp := hLaw.integral_comp (μ := ρ.compoundPoisson)
      (f := fun z : EuclideanSpace ℝ (Fin d) => Real.exp (-inner ℝ u z)) (by fun_prop)
    have h1 : ∫ ω, Real.exp (-inner ℝ u (Y n ω)) ∂P =
        ∫ z, Real.exp (-inner ℝ u z) ∂(ρ.compoundPoisson) := by
      simpa [Function.comp_def] using hcomp
    rw [h1, show (∫ z, Real.exp (-inner ℝ u z) ∂ρ.compoundPoisson) =
        laplaceTransform ρ.compoundPoisson u from rfl]
    rw [laplaceTransform_compoundPoisson_orthant hρsupp hu]
  -- LHS convergence via dominated convergence.
  have hF_meas : ∀ n, AEStronglyMeasurable (fun ω => Real.exp (-inner ℝ u (Y n ω))) P := by
    intro n
    have hY_aem : AEMeasurable (Y n) P :=
      (integral_cexp_poisson hη (hCmeas n) (hCfin n) measurable_id 0).1
    have hcont : Continuous fun z : EuclideanSpace ℝ (Fin d) => Real.exp (-inner ℝ u z) := by fun_prop
    exact (hcont.aemeasurable.comp_aemeasurable hY_aem).aestronglyMeasurable
  have hF_bound : ∀ n, ∀ᵐ ω ∂P,
      ‖Real.exp (-inner ℝ u (Y n ω))‖ ≤ (1 : ℝ) := by
    intro n
    have hηsupp_ae : ∀ᵐ ω ∂P, η ω (nonnegOrthant d)ᶜ = 0 :=
      ae_poisson_apply_eq_zero_of_zero hη orthant_ito_measurable.compl hνsupp
    have hInt : ∀ᵐ ω ∂P, IntegrableOn id (C n) (η ω) :=
      (integral_cexp_poisson hη (hCmeas n) (hCfin n) measurable_id 0).2.1
    filter_upwards [hηsupp_ae, hInt] with ω hω hIntω
    have hωae : ∀ᵐ x ∂η ω, x ∈ nonnegOrthant d := by
      rw [ae_iff]
      convert hω using 2
    have hinner_eq : inner ℝ u (Y n ω) = ∫ x in C n, inner ℝ u x ∂η ω := by
      have h := ContinuousLinearMap.integral_comp_comm (L := innerSL ℝ u) hIntω
      simpa [Y, real_inner_comm] using h.symm
    have hnonneg : 0 ≤ inner ℝ u (Y n ω) := by
      rw [hinner_eq]
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_of_ae hωae] with x hx
      exact inner_nonneg_of_mem_nonnegOrthant hu hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnonneg)
  have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun n => Real.exp (-inner ℝ u (Y n ω))) atTop
      (𝓝 (Real.exp (-inner ℝ u (∫ x, x ∂η ω)))) := by
    filter_upwards [ae_integrable_poissonIntegral_orthant hη hνsupp hνint] with ω hω
    have hYlim : Tendsto (fun n => Y n ω) atTop (𝓝 (∫ x, x ∂η ω)) := by
      have hfi : IntegrableOn id (⋃ n, C n) (η ω) := by
        simpa [hCunion] using hω.1
      have hlim := tendsto_setIntegral_of_monotone hCmeas hCmono hfi
      rw [hCunion] at hlim
      simpa [Y] using hlim
    have hcont : Continuous fun z : EuclideanSpace ℝ (Fin d) => Real.exp (-inner ℝ u z) := by fun_prop
    exact (hcont.tendsto _).comp hYlim
  have hDCT := tendsto_integral_of_dominated_convergence
    (μ := P) (bound := fun _ : Ω => (1 : ℝ))
    (F := fun n ω => Real.exp (-inner ℝ u (Y n ω)))
    (f := fun ω => Real.exp (-inner ℝ u (∫ x, x ∂η ω)))
    hF_meas (integrable_const 1) hF_bound hF_lim
  -- RHS convergence of the exponent integrals.
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x => Real.exp (-inner ℝ u x) - 1
  have hg_int : Integrable g ν := integrable_exp_neg_sub_one_orthant hνsupp hνint hu
  have hg_lim : Tendsto (fun n => ∫ x in C n, g x ∂ν) atTop (𝓝 (∫ x, g x ∂ν)) := by
    have hfi : IntegrableOn g (⋃ n, C n) ν := by simpa [hCunion] using hg_int
    simpa [hCunion] using tendsto_setIntegral_of_monotone hCmeas hCmono hfi
  have hExp_lim : Tendsto (fun n => Real.exp (∫ x in C n, g x ∂ν)) atTop
      (𝓝 (Real.exp (∫ x, g x ∂ν))) :=
    (Real.continuous_exp.tendsto _).comp hg_lim
  have hEq : ∀ n, (∫ ω, Real.exp (-inner ℝ u (Y n ω)) ∂P) =
      Real.exp (∫ x in C n, g x ∂ν) := hLaplace_n
  have hLHS : Tendsto (fun n => ∫ ω, Real.exp (-inner ℝ u (Y n ω)) ∂P) atTop
      (𝓝 (Real.exp (∫ x, g x ∂ν))) :=
    hExp_lim.congr' (Eventually.of_forall fun n => (hEq n).symm)
  have hlim_eq : ∫ ω, Real.exp (-inner ℝ u (∫ x, x ∂η ω)) ∂P =
      Real.exp (∫ x, g x ∂ν) := tendsto_nhds_unique hDCT hLHS
  rw [hlim_eq]
  have hgneg : ∫ x, g x ∂ν = -(∫ x, (1 - Real.exp (-inner ℝ u x)) ∂ν) := by
    have hneg : g = fun x : EuclideanSpace ℝ (Fin d) => -(1 - Real.exp (-inner ℝ u x)) := by
      funext x; simp [g]
    rw [hneg, integral_neg]
  rw [hgneg]

/-- [kallenberg2021], Corollary 7.6(ii): the Laplace transform formula on the nonnegative
orthant. -/
theorem laplaceTransform_eq_exp_neg_orthantExponent {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {T : OrthantPair d} (h : HasOrthantCharacteristics μ T) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ nonnegOrthant d) :
    laplaceTransform μ u = Real.exp (-orthantExponent T u) := by
  rcases h with ⟨Ω, mΩ, P, η, hP, hη, hLaw⟩
  let X : Ω → EuclideanSpace ℝ (Fin d) := fun ω => T.drift + ∫ x, x ∂η ω
  have hHas : HasLaw X μ P := by simpa [X] using hLaw
  rw [laplaceTransform, ← hHas.map_eq, integral_map hHas.aemeasurable (by fun_prop)]
  have hfactor : (fun ω => Real.exp (-inner ℝ u (X ω))) =
      fun ω => Real.exp (-inner ℝ u T.drift) *
        Real.exp (-inner ℝ u (∫ x, x ∂η ω)) := by
    funext ω
    simp [X, inner_add_right, Real.exp_add]
    ring
  rw [hfactor, integral_const_mul]
  rw [integral_exp_neg_poissonIntegral_orthant hη T.levy_compl T.levy_zero
    T.lintegral_lt_top hu]
  rw [orthantExponent, ← Real.exp_add]
  congr 1
  ring

/-- A law with characteristics `(a, ν)` on the nonnegative orthant is supported by the orthant. -/
theorem measure_compl_nonnegOrthant_of_hasOrthantCharacteristics {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {T : OrthantPair d} (h : HasOrthantCharacteristics μ T) : μ (nonnegOrthant d)ᶜ = 0 := by
  rcases h with ⟨Ω, mΩ, P, η, hP, hη, hLaw⟩
  have hae := ae_integrable_poissonIntegral_orthant hη T.levy_compl T.lintegral_lt_top
  have hX : ∀ᵐ ω ∂P, T.drift + ∫ x, x ∂η ω ∈ nonnegOrthant d := by
    filter_upwards [hae] with ω hω i
    simpa using add_nonneg (T.drift_mem i) (hω.2.2 i)
  rw [← hLaw.map_eq, Measure.map_apply_of_aemeasurable hLaw.aemeasurable
    orthant_ito_measurable.compl]
  exact hX

end Kallenberg.Internal.InfinitelyDivisible
