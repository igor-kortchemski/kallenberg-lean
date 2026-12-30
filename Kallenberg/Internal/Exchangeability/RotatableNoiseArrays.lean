/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi

/-! # The canonical Gaussian-series array

The three independent Gaussian arrays of the representation of separately rotatable arrays, on one
product space, and the array of the limits of the Gaussian series with given coefficients. Used for
the Gaussian representations of rotatable arrays ([kallenberg2021], Chapter 28). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.Exchangeability

/-- Constant square-summable coefficients and a standard Gaussian family form a separate Gaussian
system. -/
lemma isSeparateGaussianSystem_const {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ η ζ : ℕ → ℕ → Ω → ℝ}
    (hG : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P)
    (s : ℝ) (c : ℕ → ℝ) [IsZeroOrProbabilityMeasure P] (hc : Summable fun k ↦ c k ^ 2) :
    IsSeparateGaussianSystem (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ P where
  measurable_noise := measurable_const
  measurable_coefficient := fun _ ↦ measurable_const
  isStandardGaussianFamily := hG
  indepFun_coefficients := by
    have h : (fun _ : Ω ↦ (s, fun k ↦ c k)) ⟂ᵢ[P]
        (fun ω ↦ (fun t : ℕ × ℕ ↦ ξ t.1 t.2 ω,
          fun t : ℕ × ℕ ↦ η t.1 t.2 ω, fun t : ℕ × ℕ ↦ ζ t.1 t.2 ω)) :=
      indepFun_const_left (μ := P) (s, fun k ↦ c k)
        (fun ω ↦ (fun t : ℕ × ℕ ↦ ξ t.1 t.2 ω,
          fun t : ℕ × ℕ ↦ η t.1 t.2 ω, fun t : ℕ × ℕ ↦ ζ t.1 t.2 ω))
    simpa [Function.comp_def] using h
  ae_summable := Eventually.of_forall fun _ ↦ hc

/-- The indices of the row, column and cell Gaussian arrays `ξ`, `η`, `ζ`. -/
abbrev GaussianNoiseIndex : Type := (ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ))

/-- The law of the three independent Gaussian arrays `ξ`, `η`, `ζ`. -/
noncomputable abbrev fullGaussianNoiseMeasure : Measure (GaussianNoiseIndex → ℝ) :=
  Measure.infinitePi fun _ ↦ gaussianReal 0 1

/-- The coordinates of the three Gaussian arrays are a standard Gaussian family under
`fullGaussianNoiseMeasure`. -/
lemma isStandardGaussianFamily_fullGaussian :
    IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ fun n : GaussianNoiseIndex → ℝ ↦ n (Sum.inl t))
        (Sum.elim (fun t : ℕ × ℕ ↦ fun n : GaussianNoiseIndex → ℝ ↦ n (Sum.inr (Sum.inl t)))
          fun t : ℕ × ℕ ↦ fun n : GaussianNoiseIndex → ℝ ↦ n (Sum.inr (Sum.inr t))))
      fullGaussianNoiseMeasure := by
  have hfun : (Sum.elim (fun t : ℕ × ℕ ↦ fun n : GaussianNoiseIndex → ℝ ↦ n (Sum.inl t))
      (Sum.elim (fun t : ℕ × ℕ ↦ fun n : GaussianNoiseIndex → ℝ ↦ n (Sum.inr (Sum.inl t)))
        fun t : ℕ × ℕ ↦ fun n : GaussianNoiseIndex → ℝ ↦ n (Sum.inr (Sum.inr t)))) =
      (fun t : GaussianNoiseIndex ↦ fun n : GaussianNoiseIndex → ℝ ↦ n t) := by
    funext t
    rcases t with t | (t | t) <;> rfl
  rw [hfun]
  refine ⟨fun t ↦ measurable_pi_apply t, fun t ↦ ?_, ?_⟩
  · exact measurePreserving_eval_infinitePi (fun _ : GaussianNoiseIndex ↦ gaussianReal 0 1) t |>.hasLaw
  · exact iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id

/-- The canonical Gaussian-series array with deterministic coefficients and all its noises on one
product space. -/
noncomputable def fullLimitArray (a : ℝ × (ℕ → ℝ)) (n : GaussianNoiseIndex → ℝ) :
    ℕ → ℕ → ℝ := fun i j ↦ limUnder atTop fun N ↦
  a.1 * n (Sum.inr (Sum.inr (i, j))) +
    ∑ k ∈ Finset.range N, a.2 k * n (Sum.inl (k, i)) * n (Sum.inr (Sum.inl (k, j)))

/-- Joint measurability of the canonical Gaussian-series array. -/
lemma measurable_fullLimitArray_uncurry :
    Measurable (fun z : (ℝ × (ℕ → ℝ)) × (GaussianNoiseIndex → ℝ) ↦
      fun t : ℕ × ℕ ↦ fullLimitArray z.1 z.2 t.1 t.2) := by
  refine measurable_pi_iff.2 fun t ↦ ?_
  exact (StronglyMeasurable.limUnder fun N ↦ by fun_prop).measurable

/-- The canonical array agrees with the Gaussian-series limit on an arbitrary Gaussian family. -/
lemma fullLimitArray_eq_limit {Ω' : Type v} {a : ℝ × (ℕ → ℝ)}
    {ξ η ζ : ℕ → ℕ → Ω' → ℝ} (ω : Ω') (i j : ℕ) :
    fullLimitArray a (fun t ↦
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2) t ω)) i j =
      limUnder atTop fun n ↦ separateGaussianSum (fun _ : Ω' ↦ a.1) (fun k _ ↦ a.2 k)
        ξ η ζ n i j ω := by
  rfl

/-- The canonical array agrees with the Gaussian-series limit on its own noise space. -/
lemma fullLimitArray_eq_canonical_limit (a : ℝ × (ℕ → ℝ))
    (n : GaussianNoiseIndex → ℝ) (i j : ℕ) :
    fullLimitArray a n i j = limUnder atTop fun N ↦
      separateGaussianSum (fun _ : GaussianNoiseIndex → ℝ ↦ a.1) (fun k _ ↦ a.2 k)
        (fun k i n ↦ n (Sum.inl (k, i))) (fun k j n ↦ n (Sum.inr (Sum.inl (k, j))))
        (fun i j n ↦ n (Sum.inr (Sum.inr (i, j)))) N i j n := by
  rfl

/-- The joint law of the coefficients and the complete Gaussian noise family. -/
lemma map_coefficients_fullNoise {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {σ : Ω → ℝ} {α : ℕ → Ω → ℝ}
    {ξ η ζ : ℕ → ℕ → Ω → ℝ} (hsys : IsSeparateGaussianSystem σ α ξ η ζ P) :
    P.map (fun ω ↦ ((σ ω, fun k ↦ α k ω),
      fun t : GaussianNoiseIndex ↦
        (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
          (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2) t ω))) =
      (P.map (fun ω ↦ (σ ω, fun k ↦ α k ω))).prod fullGaussianNoiseMeasure := by
  let gauss : GaussianNoiseIndex → Ω → ℝ :=
    Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
      (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)
  let A : Ω → ℝ × (ℕ → ℝ) := fun ω ↦ (σ ω, fun k ↦ α k ω)
  let N : Ω → GaussianNoiseIndex → ℝ := fun ω t ↦ gauss t ω
  have hA : Measurable A := hsys.measurable_noise.prodMk (measurable_pi_iff.2 hsys.measurable_coefficient)
  have hN : Measurable N := measurable_pi_iff.2 hsys.isStandardGaussianFamily.measurable
  have hNlaw : P.map N = fullGaussianNoiseMeasure := by
    dsimp only [N, fullGaussianNoiseMeasure]
    rw [hsys.isStandardGaussianFamily.iIndepFun.map_fun_eq_infinitePi_map
      hsys.isStandardGaussianFamily.measurable]
    congr 1
    funext t
    exact (hsys.isStandardGaussianFamily.hasLaw t).map_eq
  have hind : IndepFun A N P := by
    have hreshape : Measurable (fun z : (ℕ × ℕ → ℝ) × ((ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ)) ↦
        fun (t : GaussianNoiseIndex) ↦
          (Sum.elim z.1 (Sum.elim z.2.1 z.2.2) t)) := by
      refine measurable_pi_iff.2 fun t ↦ ?_
      rcases t with t | (t | t) <;>
        simp only [Sum.elim_inl, Sum.elim_inr] <;>
        fun_prop
    have h := hsys.indepFun_coefficients.comp measurable_id hreshape
    refine h.congr (.of_forall fun _ ↦ rfl) (.of_forall fun ω ↦ ?_)
    funext t
    rcases t with t | (t | t) <;> rfl
  have h := hind.map_prod_eq_prod_map_map hA.aemeasurable hN.aemeasurable
  change P.map (fun ω ↦ (A ω, N ω)) = (P.map A).prod fullGaussianNoiseMeasure
  rw [h, hNlaw]

/-- The coefficient law almost surely has a finite extended-real sum of squared coefficients. -/
lemma ae_tsum_ofReal_sq_coefficients {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} {σ : Ω → ℝ} {α : ℕ → Ω → ℝ} {ξ η ζ : ℕ → ℕ → Ω → ℝ}
    (hsys : IsSeparateGaussianSystem σ α ξ η ζ P) :
    ∀ᵐ a ∂P.map (fun ω ↦ (σ ω, fun k ↦ α k ω)), (∑' k, ENNReal.ofReal (a.2 k ^ 2)) < ∞ := by
  let A : Ω → ℝ × (ℕ → ℝ) := fun ω ↦ (σ ω, fun k ↦ α k ω)
  have hA : Measurable A := hsys.measurable_noise.prodMk (measurable_pi_iff.2 hsys.measurable_coefficient)
  have hmeas : Measurable (fun a : ℝ × (ℕ → ℝ) ↦ ∑' k, ENNReal.ofReal (a.2 k ^ 2)) :=
    Measurable.tsum fun k ↦ ENNReal.measurable_ofReal.comp
      ((measurable_pi_apply k).comp measurable_snd |>.pow_const 2)
  change ∀ᵐ a ∂P.map A, (∑' k, ENNReal.ofReal (a.2 k ^ 2)) < ∞
  rw [ae_map_iff hA.aemeasurable (measurableSet_lt hmeas measurable_const)]
  filter_upwards [hsys.ae_summable] with ω hω
  exact hω.tsum_ofReal_lt_top

end Kallenberg.Internal.Exchangeability
