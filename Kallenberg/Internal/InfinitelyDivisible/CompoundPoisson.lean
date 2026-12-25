/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.InfinitelyDivisible.Exponents
public import Kallenberg.Internal.InfinitelyDivisible.PoissonExistence
public import Kallenberg.Internal.InfinitelyDivisible.PoissonExponential
public import Kallenberg.Internal.InfinitelyDivisible.Uniqueness

/-! # Auxiliary results ([kallenberg2021], 7.1)

Lemmas for the proofs of the statements of `Kallenberg.InfinitelyDivisible.Basic`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex
open scoped Topology ENNReal NNReal RealInnerProductSpace Nat

namespace Kallenberg.Internal.InfinitelyDivisible

variable {d : ℕ}

/-- Symmetry of the real inner product on `ℝ^d`, oriented to rewrite `⟪x, y⟫` to `⟪y, x⟫`. -/
private lemma compoundPoisson_inner_comm (x y : EuclideanSpace ℝ (Fin d)) :
    (⟪x, y⟫ : ℝ) = ⟪y, x⟫ := real_inner_comm y x

/-- A finite sum over `Finset.range (k x)` of measurable functions into a Euclidean space is
measurable. -/
private lemma compoundPoisson_measurable_sum_range {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → EuclideanSpace ℝ (Fin d)} (hf : ∀ i, Measurable (f i))
    {k : α → ℕ} (hk : Measurable k) :
    Measurable (fun x : α ↦ ∑ i ∈ Finset.range (k x), f i x) := by
  have hterm : ∀ i : ℕ, Measurable (fun x : α ↦ if i < k x then f i x else 0) := by
    intro i
    exact Measurable.ite (measurableSet_Ioi.preimage hk) (hf i) measurable_const
  have h := Measurable.tsum (L := SummationFilter.unconditional ℕ) hterm
  rw [show (fun x : α ↦ ∑ i ∈ Finset.range (k x), f i x) =
      fun x : α ↦ ∑' i : ℕ, (if i < k x then f i x else 0) from by
    funext x
    rw [sum_range_eq_tsum_ite]]
  exact h

/-- The map `x ↦ cexp (⟪u, x⟫ * I)` is measurable. -/
private lemma compoundPoisson_measurable_cexp_inner_left (u : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ cexp (⟪u, x⟫ * I)) := by
  have hinner : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x⟫) :=
    (continuous_const.inner continuous_id).measurable
  exact Complex.continuous_exp.measurable.comp
    ((Complex.ofRealCLM.continuous.measurable.comp hinner).mul measurable_const)

/-- The map `x ↦ cexp (⟪x, u⟫ * I)` is measurable. -/
private lemma compoundPoisson_measurable_cexp_inner_right (u : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ cexp (⟪x, u⟫ * I)) := by
  have hinner : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫) :=
    (continuous_id.inner continuous_const).measurable
  exact Complex.continuous_exp.measurable.comp
    ((Complex.ofRealCLM.continuous.measurable.comp hinner).mul measurable_const)

/-- The integral of `cexp (⟪u, x⟫ * I)` is the characteristic function. -/
private lemma compoundPoisson_integral_cexp_eq_charFun (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) :
    ∫ x, cexp (⟪u, x⟫ * I) ∂ρ = charFun ρ u := by
  rw [charFun_apply]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [compoundPoisson_inner_comm]

/-- Integrating against a finite nonzero measure equals its total mass times the integral against
its normalized probability measure. -/
private lemma compoundPoisson_integral_finProbNonzero (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure ν] (hν : ν ≠ 0) (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    ∫ x, f x ∂ν = (ν.real Set.univ : ℂ) * ∫ x, f x ∂(finProbNonzero ν) := by
  have h0 : ν Set.univ ≠ 0 := measure_univ_ne_zero_of_ne_zero ν hν
  have htop : ν Set.univ ≠ ∞ := measure_ne_top ν _
  have hνeq : ν = (ν Set.univ) • finProbNonzero ν := by
    symm
    unfold finProbNonzero
    calc
      (ν Set.univ) • ((ν Set.univ)⁻¹ • ν) = ((ν Set.univ) * (ν Set.univ)⁻¹) • ν := by
        rw [smul_smul]
      _ = (1 : ℝ≥0∞) • ν := by rw [ENNReal.mul_inv_cancel h0 htop]
      _ = ν := one_smul _ _
  conv_lhs => rw [hνeq]
  rw [integral_smul_measure]
  simp [Complex.real_smul, measureReal_def]

/-- The integral of an exponential of a finite sum of independent coordinates under an infinite
product measure is a power of the characteristic function. -/
private lemma compoundPoisson_integral_cexp_sum_range_infinitePi
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ] (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ∫ y : ℕ → EuclideanSpace ℝ (Fin d),
        cexp (⟪u, ∑ k ∈ Finset.range n, y k⟫ * I) ∂
          (Measure.infinitePi (fun _ : ℕ ↦ ρ))
      = (charFun ρ u) ^ n := by
  let f : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ cexp (⟪u, x⟫ * I)
  have hf : Measurable f := compoundPoisson_measurable_cexp_inner_left u
  have hpoint : ∀ y : ℕ → EuclideanSpace ℝ (Fin d),
      cexp (⟪u, ∑ k ∈ Finset.range n, y k⟫ * I)
        = ∏ k ∈ Finset.range n, f (y k) := by
    intro y
    simp only [f]
    rw [inner_sum]
    push_cast
    rw [Finset.sum_mul, Complex.exp_sum]
  calc
    ∫ y : ℕ → EuclideanSpace ℝ (Fin d),
        cexp (⟪u, ∑ k ∈ Finset.range n, y k⟫ * I) ∂(Measure.infinitePi (fun _ : ℕ ↦ ρ))
        = ∫ y, ∏ k ∈ Finset.range n, f (y k) ∂(Measure.infinitePi (fun _ : ℕ ↦ ρ)) := by
          congr 1
          funext y
          exact hpoint y
    _ = (∫ x, f x ∂ρ) ^ n := integral_prod_range_infinitePi (μ := ρ) (f := f) hf n
    _ = (charFun ρ u) ^ n := by rw [show ∫ x, f x ∂ρ = charFun ρ u from
          compoundPoisson_integral_cexp_eq_charFun ρ u]

/-- If a random vector has law `μ` and its characteristic function integral equals the compound
Poisson exponent, then `μ` has that characteristic function. -/
private lemma compoundPoisson_charFun_eq_of_integral_cexp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {S : Ω → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d)}
    (hlaw : HasLaw S μ P)
    (hInt : ∫ ω, cexp (⟪u, S ω⟫ * I) ∂P =
      cexp (∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν)) :
    charFun μ u = cexp (∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν) := by
  rw [← hlaw.map_eq, charFun_apply]
  rw [integral_map hlaw.aemeasurable
    (compoundPoisson_measurable_cexp_inner_right u).aestronglyMeasurable]
  rw [show ∫ ω, cexp (⟪S ω, u⟫ * I) ∂P = ∫ ω, cexp (⟪u, S ω⟫ * I) ∂P from by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [compoundPoisson_inner_comm]]
  exact hInt

/-- Conversely, if a random vector has the characteristic function integral of the compound Poisson
law, then `μ` is its law. -/
private lemma compoundPoisson_hasLaw_of_integral_cexp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {S : Ω → EuclideanSpace ℝ (Fin d)}
    (hS_ae : AEMeasurable S P)
    (hInt : ∀ u, ∫ ω, cexp (⟪u, S ω⟫ * I) ∂P =
      cexp (∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν))
    (h4 : ∀ u, charFun μ u = cexp (∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν)) :
    HasLaw S μ P := by
  refine ⟨hS_ae, ?_⟩
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_apply, integral_map hS_ae
    (compoundPoisson_measurable_cexp_inner_right u).aestronglyMeasurable]
  rw [show ∫ ω, cexp (⟪S ω, u⟫ * I) ∂P = ∫ ω, cexp (⟪u, S ω⟫ * I) ∂P from by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [compoundPoisson_inner_comm]]
  rw [hInt u, h4 u]

/-- The characteristic function integral of a finite compound Poisson model. -/
private lemma compoundPoisson_integral_cexp_sum_model
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν] (hν : ν ≠ 0)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {κ : Ω → ℕ}
    (hX_law : ∀ k : ℕ, HasLaw (X k) ((ν Set.univ)⁻¹ • ν) P)
    (hX_indep : iIndepFun X P)
    (hκ_law : HasLaw κ (poissonMeasure (ν Set.univ).toNNReal) P)
    (hκX : IndepFun κ (fun ω k ↦ X k ω) P)
    (u : EuclideanSpace ℝ (Fin d)) :
    AEMeasurable (fun ω ↦ ∑ k ∈ Finset.range (κ ω), X k ω) P ∧
      ∫ ω, cexp (⟪u, ∑ k ∈ Finset.range (κ ω), X k ω⟫ * I) ∂P =
        cexp (∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν) := by
  let ρ : Measure (EuclideanSpace ℝ (Fin d)) := finProbNonzero ν
  let r : ℝ≥0 := (ν Set.univ).toNNReal
  let Y : Ω → (ℕ → EuclideanSpace ℝ (Fin d)) := fun ω k ↦ X k ω
  let S : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∑ k ∈ Finset.range (κ ω), X k ω
  let M : Ω → ℕ × (ℕ → EuclideanSpace ℝ (Fin d)) := fun ω ↦ (κ ω, Y ω)
  let hsum_fun : ℕ × (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ ∑ k ∈ Finset.range p.1, p.2 k
  let g : ℕ × (ℕ → EuclideanSpace ℝ (Fin d)) → ℂ :=
    fun p ↦ cexp (⟪u, hsum_fun p⟫ * I)
  have hρprob : IsProbabilityMeasure ρ := isProbabilityMeasure_finProbNonzero ν hν
  have hY_ae : AEMeasurable Y P := by
    rw [aemeasurable_pi_iff]
    intro k
    exact (hX_law k).aemeasurable
  have hmapY : P.map Y = Measure.infinitePi (fun _ : ℕ ↦ ρ) := by
    have h1 : P.map Y = Measure.infinitePi (fun k : ℕ ↦ P.map (X k)) :=
      hX_indep.map_fun_eq_infinitePi_map₀' (fun k ↦ (hX_law k).aemeasurable)
    rw [h1]
    congr 1
    funext k
    exact (hX_law k).map_eq
  have hM_ae : AEMeasurable M P := hκ_law.aemeasurable.prodMk hY_ae
  have hprod : P.map M = (poissonMeasure r).prod (Measure.infinitePi (fun _ : ℕ ↦ ρ)) := by
    have h := hκX.map_prod_eq_prod_map_map hκ_law.aemeasurable hY_ae
    rw [hκ_law.map_eq, hmapY] at h
    exact h
  have hsum_meas : Measurable hsum_fun := by
    refine compoundPoisson_measurable_sum_range (α := ℕ × (ℕ → EuclideanSpace ℝ (Fin d)))
      (f := fun (k : ℕ) (p : ℕ × (ℕ → EuclideanSpace ℝ (Fin d))) ↦ p.2 k)
      ?_ measurable_fst
    intro k
    exact (measurable_pi_apply k).comp measurable_snd
  have hg_meas : Measurable g := by
    refine Complex.continuous_exp.measurable.comp ?_
    have hinner : Measurable (fun p : ℕ × (ℕ → EuclideanSpace ℝ (Fin d)) ↦ ⟪u, hsum_fun p⟫) :=
      ((continuous_const.inner continuous_id).measurable).comp hsum_meas
    exact (Complex.ofRealCLM.continuous.measurable.comp hinner).mul measurable_const
  have hQprob : IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ ρ)) :=
    @Measure.instIsProbabilityMeasureForallInfinitePi _ _ _
      (fun _ : ℕ ↦ ρ) (fun _ ↦ hρprob)
  have hprod_prob : IsProbabilityMeasure
      ((poissonMeasure r).prod (Measure.infinitePi (fun _ : ℕ ↦ ρ))) :=
    @Measure.prod.instIsProbabilityMeasure _ _ _ _ (poissonMeasure r)
      (Measure.infinitePi (fun _ : ℕ ↦ ρ)) inferInstance hQprob
  have hg_int : Integrable g
      ((poissonMeasure r).prod (Measure.infinitePi (fun _ : ℕ ↦ ρ))) := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
    simp only [g]
    exact le_of_eq (Complex.norm_exp_ofReal_mul_I (⟪u, hsum_fun p⟫))
  have hS_ae : AEMeasurable S P := by
    exact hsum_meas.aemeasurable.comp_aemeasurable hM_ae
  have h1 : ∫ ω, cexp (⟪u, S ω⟫ * I) ∂P = ∫ p, g p ∂(P.map M) := by
    rw [← integral_map hM_ae (f := g) hg_meas.aestronglyMeasurable]
  have hinner : ∀ n : ℕ,
      ∫ y : ℕ → EuclideanSpace ℝ (Fin d),
          g (n, y) ∂(Measure.infinitePi (fun _ : ℕ ↦ ρ)) = (charFun ρ u) ^ n := by
    intro n
    simpa [g, hsum_fun] using
      (compoundPoisson_integral_cexp_sum_range_infinitePi (d := d) ρ n u)
  have hintdiff : ∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ρ = charFun ρ u - 1 := by
    have hfint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ cexp (⟪u, x⟫ * I)) ρ :=
      Integrable.of_bound (compoundPoisson_measurable_cexp_inner_left u).aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ le_of_eq (Complex.norm_exp_ofReal_mul_I (⟪u, x⟫)))
    have h1int : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ)) ρ := integrable_const 1
    rw [integral_sub hfint h1int, compoundPoisson_integral_cexp_eq_charFun ρ u, integral_const]
    simp [measureReal_def, hρprob.measure_univ]
  have hreal : ν.real Set.univ = (r : ℝ) :=
    measureReal_eq_toNNReal (μ := ν) Set.univ
  have hrel : (r : ℂ) * (charFun ρ u - 1) = ∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν := by
    have hrC : (r : ℂ) = (ν.real Set.univ : ℂ) := by rw [hreal]
    rw [hrC, ← hintdiff, ← compoundPoisson_integral_finProbNonzero ν hν
      (fun x : EuclideanSpace ℝ (Fin d) ↦ cexp (⟪u, x⟫ * I) - 1)]
  refine ⟨hS_ae, ?_⟩
  calc
    ∫ ω, cexp (⟪u, S ω⟫ * I) ∂P
        = ∫ p, g p ∂(P.map M) := h1
    _ = ∫ p, g p ∂((poissonMeasure r).prod (Measure.infinitePi (fun _ : ℕ ↦ ρ))) := by
          rw [hprod]
    _ = ∫ n : ℕ, ∫ y : ℕ → EuclideanSpace ℝ (Fin d),
          g (n, y) ∂(Measure.infinitePi (fun _ : ℕ ↦ ρ)) ∂(poissonMeasure r) :=
          integral_prod g hg_int
    _ = ∫ n : ℕ, (charFun ρ u) ^ n ∂(poissonMeasure r) := by
          simp_rw [hinner]
    _ = cexp ((r : ℂ) * (charFun ρ u - 1)) :=
          integral_pow_poissonMeasure_complex r (charFun ρ u)
    _ = cexp (∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν) := by rw [hrel]

/-- The integral of the indicator of the unit ball against `(⟪u, x⟫ : ℂ) * I` is the inner
product with the truncated first moment. -/
private lemma compoundPoisson_integral_indicator_inner (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure ν] (u : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ({x | ‖x‖ ≤ 1}.indicator (fun x ↦ (⟪u, x⟫ : ℂ) * I)) x ∂ν =
      (⟪u, ∫ x in {x | ‖x‖ ≤ 1}, x ∂ν⟫ : ℂ) * I := by
  have hS_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  rw [integral_indicator hS_meas, integral_mul_const I (fun x ↦ (⟪u, x⟫ : ℂ))]
  have hof : ∫ x in {x | ‖x‖ ≤ 1}, (⟪u, x⟫ : ℂ) ∂ν =
      ((∫ x in {x | ‖x‖ ≤ 1}, ⟪u, x⟫ ∂ν : ℝ) : ℂ) := integral_ofReal
  rw [hof]
  have hinteg : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x)
      (ν.restrict {x | ‖x‖ ≤ 1}) := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem hS_meas] with x hx
    simpa using hx
  rw [integral_inner (𝕜 := ℝ) hinteg u]

/-- The Lévy triple of a finite characteristic measure without mass at `0`: zero covariance,
drift equal to the truncated first moment, and the characteristic measure itself as Lévy
measure. -/
private noncomputable def compoundPoisson_levyTriple (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure ν] (hν0 : ν {0} = 0) : LevyTriple d where
  cov := 0
  drift := ∫ x in {x | ‖x‖ ≤ 1}, x ∂ν
  levy := ν
  posSemidef := Matrix.PosSemidef.zero
  isLevyMeasure := by
    refine ⟨hν0, ?_⟩
    calc
      ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν ≤ ∫⁻ x, (1 : ℝ≥0∞) ∂ν :=
        lintegral_mono fun x ↦ min_le_right _ _
      _ = ν Set.univ := by simp
      _ < ∞ := measure_lt_top ν _

/-- The Lévy–Khinchin exponent of the triple of a finite characteristic measure is the
compound Poisson exponent. -/
private lemma compoundPoisson_levyExponent_levyTriple (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure ν] (hν0 : ν {0} = 0) (u : EuclideanSpace ℝ (Fin d)) :
    levyExponent (compoundPoisson_levyTriple ν hν0) u =
      ∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν := by
  unfold levyExponent
  change ⟪u, (∫ x in {x | ‖x‖ ≤ 1}, x ∂ν)⟫ * I -
      (∑ i : Fin d, ∑ j : Fin d, u i * (0 : Matrix (Fin d) (Fin d) ℝ) i j * u j : ℝ) / 2 +
      ∫ x, (cexp (⟪u, x⟫ * I) - 1 -
        {x | ‖x‖ ≤ 1}.indicator (fun x ↦ (⟪u, x⟫ : ℂ) * I) x) ∂ν =
      ∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν
  have hquad : (∑ i : Fin d, ∑ j : Fin d,
      u i * (0 : Matrix (Fin d) (Fin d) ℝ) i j * u j : ℝ) = 0 := by simp
  have hf_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ cexp (⟪u, x⟫ * I) - 1) ν := by
    refine Integrable.of_bound ?_ 2 (ae_of_all _ fun x ↦ ?_)
    · exact ((compoundPoisson_measurable_cexp_inner_left u).sub measurable_const).aestronglyMeasurable
    · calc ‖cexp (⟪u, x⟫ * I) - 1‖ ≤ ‖cexp (⟪u, x⟫ * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I]; norm_num
  have hS_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hind_meas : Measurable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (⟪u, x⟫ : ℂ) * I) := by
    have hinner : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x⟫) :=
      (continuous_const.inner continuous_id).measurable
    exact (Complex.ofRealCLM.continuous.measurable.comp hinner).mul measurable_const
  have hind_int : Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        ({x | ‖x‖ ≤ 1}.indicator (fun x ↦ (⟪u, x⟫ : ℂ) * I)) x) ν := by
    refine Integrable.of_bound (hind_meas.indicator hS_meas).aestronglyMeasurable ‖u‖ ?_
    filter_upwards with x
    by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1}
    · rw [Set.indicator_of_mem hx, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one]
      calc
        |⟪u, x⟫| ≤ ‖u‖ * ‖x‖ := abs_real_inner_le_norm u x
        _ ≤ ‖u‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg u)
        _ = ‖u‖ := mul_one _
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact norm_nonneg u
  rw [hquad]
  simp only [Complex.ofReal_zero, zero_div, sub_zero]
  rw [integral_sub hf_int hind_int, compoundPoisson_integral_indicator_inner ν u]
  ring

/-- [kallenberg2021], Lemma 7.1: for a finite nonzero measure `ν` without mass at `0`, the
compound Poisson law, the law of a random walk with steps `ν / ‖ν‖` at an independent Poisson time
of mean `‖ν‖`, the law of `∫ x η(dx)` for a Poisson process `η` of intensity `ν`, and the law with
characteristic function `exp ∫ (e^{iux} - 1) ν(dx)` are the same. -/
theorem compoundPoisson_tfae (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    (hν : ν ≠ 0) (hν0 : ν {0} = 0) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] :
    [μ = ν.compoundPoisson,
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
        (κ : Ω → ℕ), IsProbabilityMeasure P ∧ (∀ k, HasLaw (X k) ((ν Set.univ)⁻¹ • ν) P) ∧
          iIndepFun X P ∧ HasLaw κ (poissonMeasure (ν Set.univ).toNNReal) P ∧
          IndepFun κ (fun ω k ↦ X k ω) P ∧
          HasLaw (fun ω ↦ ∑ k ∈ Finset.range (κ ω), X k ω) μ P,
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (η : Ω → Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure P ∧
          IsPoissonProcess η ν P ∧ HasLaw (fun ω ↦ ∫ x, x ∂η ω) μ P,
      ∀ u, charFun μ u = cexp (∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν)].TFAE := by
  have _ := hν0
  have hprob : IsProbabilityMeasure ν.compoundPoisson := isProbabilityMeasure_compoundPoisson ν
  tfae_have 1 ↔ 4 := by
    constructor
    · intro h u
      rw [h, charFun_compoundPoisson]
    · intro h
      apply Measure.ext_of_charFun
      funext u
      rw [h u, charFun_compoundPoisson]
  tfae_have 2 → 4 := by
    rintro ⟨Ω, mΩ, P, X, κ, hP, hXlaw, hXindep, hκlaw, hκX, hlaw⟩ u
    have hPprob : IsProbabilityMeasure P := hP
    exact compoundPoisson_charFun_eq_of_integral_cexp hlaw
      (compoundPoisson_integral_cexp_sum_model ν hν hXlaw hXindep hκlaw hκX u).2
  tfae_have 3 → 4 := by
    rintro ⟨Ω, mΩ, P, η, hP, hη, hlaw⟩ u
    have hPprob : IsProbabilityMeasure P := hP
    have hpois := integral_cexp_poisson (k := d) (S := EuclideanSpace ℝ (Fin d))
      (f := id) hη (A := Set.univ) MeasurableSet.univ (measure_ne_top ν _) measurable_id u
    refine compoundPoisson_charFun_eq_of_integral_cexp hlaw ?_
    simpa using hpois.2.2
  tfae_have 4 → 2 := by
    intro h4
    obtain ⟨P, X, κ, hP, hXlaw, hXindep, hκlaw, hκX⟩ := exists_finite_count_model ν hν
    have hPprob : IsProbabilityMeasure P := hP
    let S : (ℕ → EuclideanSpace ℝ (Fin d)) × ℕ → EuclideanSpace ℝ (Fin d) :=
      fun ω ↦ ∑ k ∈ Finset.range (κ ω), X k ω
    have hS_ae : AEMeasurable S P :=
      (compoundPoisson_integral_cexp_sum_model ν hν hXlaw hXindep hκlaw hκX 0).1
    have hInt : ∀ u, ∫ ω, cexp (⟪u, S ω⟫ * I) ∂P =
        cexp (∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν) :=
      fun u ↦ (compoundPoisson_integral_cexp_sum_model ν hν hXlaw hXindep hκlaw hκX u).2
    have hLaw : HasLaw S μ P := compoundPoisson_hasLaw_of_integral_cexp hS_ae hInt h4
    exact ⟨(ℕ → EuclideanSpace ℝ (Fin d)) × ℕ, inferInstance, P, X, κ, hP, hXlaw, hXindep,
      hκlaw, hκX, hLaw⟩
  tfae_have 4 → 3 := by
    intro h4
    obtain ⟨Ω, mΩ, P, η, hP, hη⟩ := exists_isPoissonProcess (S := EuclideanSpace ℝ (Fin d)) ν
    have hPprob : IsProbabilityMeasure P := hP
    let S : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∫ x, x ∂η ω
    have hpois := fun u ↦ integral_cexp_poisson (k := d) (S := EuclideanSpace ℝ (Fin d))
      (f := id) hη (A := Set.univ) MeasurableSet.univ (measure_ne_top ν _) measurable_id u
    have hS_ae : AEMeasurable S P := by
      simpa [S] using (hpois 0).1
    have hInt : ∀ u, ∫ ω, cexp (⟪u, S ω⟫ * I) ∂P =
        cexp (∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν) := by
      intro u
      simpa [S] using (hpois u).2.2
    have hLaw : HasLaw S μ P := compoundPoisson_hasLaw_of_integral_cexp hS_ae hInt h4
    exact ⟨Ω, mΩ, P, η, hP, hη, hLaw⟩
  tfae_finish

/-- [kallenberg2021], Lemma 7.1, uniqueness: a compound Poisson law determines its characteristic
measure off `0`. -/
theorem compoundPoisson_injective (ν ν' : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    [IsFiniteMeasure ν'] (hν : ν {0} = 0) (hν' : ν' {0} = 0)
    (h : ν.compoundPoisson = ν'.compoundPoisson) : ν = ν' := by
  have hTν : ∀ u, levyExponent (compoundPoisson_levyTriple ν hν) u =
      ∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν := fun u ↦ compoundPoisson_levyExponent_levyTriple ν hν u
  have hTν' : ∀ u, levyExponent (compoundPoisson_levyTriple ν' hν') u =
      ∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν' := fun u ↦
    compoundPoisson_levyExponent_levyTriple ν' hν' u
  have hcexp : ∀ u, cexp (levyExponent (compoundPoisson_levyTriple ν hν) u) =
      cexp (levyExponent (compoundPoisson_levyTriple ν' hν') u) := by
    intro u
    rw [hTν u, hTν' u, ← charFun_compoundPoisson ν u, ← charFun_compoundPoisson ν' u, h]
  have hT := levyTriple_eq_of_cexp_levyExponent_eq hcexp
  exact congrArg LevyTriple.levy hT

end Kallenberg.Internal.InfinitelyDivisible
