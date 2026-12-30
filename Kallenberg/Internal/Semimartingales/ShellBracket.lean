/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsTangential
public import Kallenberg.Internal.Semimartingales.EnergyStops
public import Kallenberg.Internal.Semimartingales.ContinuousMartingalePart
-- `import all` for the private `isL2BoundedMartingale_and_totalSup_sq_le_of_compensator`, `pathJump_stoppedProcess_apply_eq`
import all Kallenberg.Internal.Semimartingales.ContinuousMartingalePart
import Kallenberg.Internal.Semimartingales.ShellSums
-- `import all` for the private `isPredictableProcess_sub`
import all Kallenberg.Internal.Semimartingales.QuasimartingaleDecomposition
import Kallenberg.Internal.Semimartingales.AtomLevels
import Kallenberg.Semimartingales.OptionalCovariation
import Kallenberg.Semimartingales.SubstitutionRule
import Kallenberg.Internal.Semimartingales.LocalMartingaleIntegralClosure
import Kallenberg.Internal.Semimartingales.FiniteVariationJumps
import Kallenberg.Internal.Semimartingales.PredictableJumps
import Kallenberg.Internal.Semimartingales.PredictableIntegralMeasurability
import Kallenberg.Internal.LevyProcesses.JumpMeasureMeasurability
import Kallenberg.Internal.Semimartingales.SemimartingaleIntegralExistence
import Kallenberg.Internal.Semimartingales.JumpSums
import Kallenberg.Internal.PointProcesses.MarkedMeasureSeries
import Kallenberg.Internal.Semimartingales.LocallyIntegrableVariation
import Kallenberg.Semimartingales.SemimartingaleIntegral

/-! # Auxiliary results: Covariation and maximal square estimate

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.LocalCharacteristics`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales.ShellBracket

open Kallenberg.Internal.StochasticCalculus Kallenberg.Internal.Semimartingales Kallenberg.Internal.LevyProcesses
open Kallenberg.Internal.Semimartingales.EnergyStops

noncomputable section

variable {d : ℕ}
local notation "𝐄" => EuclideanSpace ℝ (Fin d)
local notation "𝐉" => ℝ≥0 × JumpVector 𝐄

/-- The total mass of the marked measure at a single time is the mass of the fibre. -/
private lemma marksOver_singleton_univ {S : Type*} [MeasurableSpace S]
    {μ : Measure (ℝ≥0 × S)} (t : ℝ≥0) :
    μ.marksOver {t} Set.univ = μ ({t} ×ˢ Set.univ) := by
  rw [Measure.marksOver, Measure.snd, Measure.map_apply measurable_snd MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]

/-- A bounded measurable function integrated against a finite measure of total mass at most one
is bounded by its bound. -/
private lemma abs_integral_le_of_measure_univ_le_one {S : Type*} [MeasurableSpace S]
    {m : Measure S} {f : S → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ z, |f z| ≤ b)
    (hm : m Set.univ ≤ 1) : |∫ z, f z ∂m| ≤ b := by
  have : IsFiniteMeasure m := ⟨lt_of_le_of_lt hm (by simp)⟩
  have h1 : ‖∫ z, f z ∂m‖ ≤ b * m.real Set.univ := by
    refine norm_integral_le_of_norm_le_const (C := b) ?_
    exact .of_forall fun z ↦ by simpa [Real.norm_eq_abs] using h z
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ?_
  have hreal : m.real Set.univ = (m Set.univ).toReal := rfl
  rw [hreal]
  refine mul_le_of_le_one_right hb ?_
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hm)

/-- The jump of a marked integral of a bounded function of the mark is bounded by the bound
times the mass at the jump time. -/
private lemma abs_pathJump_markedIntegral_le {Ω : Type*} {S : Type*} [MeasurableSpace S]
    {μ : Ω → Measure (ℝ≥0 × S)} {f : S → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ z, |f z| ≤ b)
    {ω : Ω} {t : ℝ≥0} (hm : (μ ω).marksOver {t} Set.univ ≤ 1)
    (hJ : pathJump (fun s ↦ markedIntegral (fun _ _ z ↦ f z) μ s ω) t =
      ∫ z, f z ∂(μ ω).marksOver {t}) :
    |pathJump (fun s ↦ markedIntegral (fun _ _ z ↦ f z) μ s ω) t| ≤ b := by
  rw [hJ]
  exact abs_integral_le_of_measure_univ_le_one hb h hm

/-- The difference of the marked integrals of a bounded function against a marked point process
and its compensator is a local `L²`-martingale. -/
private lemma isLocalL2Martingale_markedIntegral_diff {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {ξ ν : Ω → Measure 𝐉} (hf : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ν)
    (hp : IsMarkedPointProcess ξ P) {f : JumpVector 𝐄 → ℝ} (hm : Measurable f)
    (hb : Bornology.IsBounded (Function.support f)) {b : ℝ} (h : ∀ z, |f z| ≤ b) :
    let L := fun (μ : Ω → Measure 𝐉) ↦ markedIntegral (fun _ _ z ↦ f z) μ
    IsLocalL2Martingale 𝓕 P (fun t ω ↦ L ξ t ω - L ν t ω) := by
  intro L
  let b' : ℝ := max b 0
  have hb' : 0 ≤ b' := le_max_right _ _
  have hf' : ∀ z, |f z| ≤ b' := fun z ↦ (h z).trans (le_max_left _ _)
  obtain ⟨-, -, hLsc, -, hLjump⟩ :=
    Kallenberg.Internal.Semimartingales.ShellSums.band hf hc hm hb hf'
  have hξ_le : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (ξ ω).marksOver {t} Set.univ ≤ 1 := by
    filter_upwards [hp.ae_le_one] with ω hω t
    simpa [marksOver_singleton_univ] using hω t
  have hν_le : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (ν ω).marksOver {t} Set.univ ≤ 1 := by
    filter_upwards [(Kallenberg.Internal.Semimartingales.AtomLevels.times hf hc hp).2] with ω hω t
    simpa [marksOver_singleton_univ] using hω t
  have hξj : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |pathJump (fun s ↦ L ξ s ω) t| ≤ b' := by
    filter_upwards [hξ_le] with ω hω t
    exact abs_pathJump_markedIntegral_le hb' hf' (hω t) (hLjump ξ (by simp) ω t)
  have hνj : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |pathJump (fun s ↦ L ν s ω) t| ≤ b' := by
    filter_upwards [hν_le] with ω hω t
    exact abs_pathJump_markedIntegral_le hb' hf' (hω t) (hLjump ν (by simp) ω t)
  have hLξcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ L ξ t ω := hLsc.isCadlag
  have hLνcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ L ν t ω := hLsc.isCadlag_compensator
  have hDcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ L ξ t ω - L ν t ω := by
    filter_upwards [hLξcad, hLνcad] with ω h1 h2
    exact h1.fun_sub h2
  have hDjump : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |pathJump (fun s ↦ L ξ s ω - L ν s ω) t| ≤ 2 * b' := by
    filter_upwards [hLξcad, hLνcad, hξj, hνj] with ω h1 h2 h3 h4 t
    rw [pathJump_sub_of_isCadlag h1 h2 t]
    refine (abs_sub _ _).trans ?_
    exact (add_le_add (h3 t) (h4 t)).trans_eq (by ring)
  have hsub : IsLocalL2Martingale 𝓕 P
      (fun t ω ↦ (L ξ t ω - L ν t ω) - (L ξ 0 ω - L ν 0 ω)) :=
    Kallenberg.Internal.Semimartingales.isLocalL2Martingale_sub_initial_of_abs_pathJump_le
      hf hLsc.isLocalMartingale hDcad hDjump
  have hD0 : ∀ᵐ ω ∂P, (L ξ 0 ω - L ν 0 ω) = 0 := by
    filter_upwards [hLsc.zero] with ω hω
    have h0 : L ξ 0 ω = 0 := by
      change markedIntegral (fun _ _ z ↦ f z) ξ 0 ω = 0
      simp [markedIntegral]
    have hν0 : L ν 0 ω = 0 := hω
    rw [h0, hν0, sub_self]
  have hcongr : Indistinguishable P
      (fun t ω ↦ (L ξ t ω - L ν t ω) - (L ξ 0 ω - L ν 0 ω))
      (fun t ω ↦ L ξ t ω - L ν t ω) := by
    filter_upwards [hD0] with ω hω t
    rw [hω, sub_zero]
  exact Kallenberg.Internal.Semimartingales.isLocalL2Martingale_congr hf hsub hcongr

/-- The sum of the products of the jumps of a càdlàg path and a càdlàg path of locally finite
variation is the Stieltjes integral of the former's jump process against the latter. -/
private lemma tsum_pathJump_eq_finiteVariationIntegral {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {A B : ℝ≥0 → Ω → ℝ}
    (hAcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω)
    (hBcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ B t ω)
    (hBfv : HasLocallyFiniteVariation P B)
    (hV : IsLocallyBoundedPredictable 𝓕 P (fun t ω ↦ pathJump (fun s ↦ A s ω) t)) :
    Indistinguishable P
      (fun t ω ↦ ∑' s : Set.Iic t, pathJump (fun r ↦ A r ω) s.val * pathJump (fun r ↦ B r ω) s.val)
      (finiteVariationIntegral (fun t ω ↦ pathJump (fun s ↦ A s ω) t) B) := by
  filter_upwards [hAcad, hBcad, hBfv,
    ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hV] with ω hAc hBc hBv hInt
  intro t
  rw [finiteVariationIntegral]
  exact (pathIntegral_eq_tsum_of_countable_support hBv hBc.isRightContinuous
    (hInt _ hBv hBc.isRightContinuous t)
    (countable_setOf_pathJump_ne_zero hAc)).symm

/-- For a predictable process `A` of locally finite variation and a semimartingale `X`, the sum of
the products of the jumps is the optional covariation of `A` and `X`, and is a local martingale
when `X` is one. -/
private lemma isOptionalCovariation_tsum_of_predictable_finiteVariation {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {A X : ℝ≥0 → Ω → ℝ} (hA : IsPredictableProcess 𝓕 P A)
    (hAcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω) (hAfv : HasLocallyFiniteVariation P A)
    (hXsemi : IsSemimartingale 𝓕 P X) :
    IsOptionalCovariation 𝓕 P A X
        (fun t ω ↦ ∑' s : Set.Iic t, pathJump (fun r ↦ A r ω) s.val * pathJump (fun r ↦ X r ω) s.val) ∧
      (IsLocalMartingale 𝓕 P X →
        IsLocalMartingale 𝓕 P
          (fun t ω ↦ ∑' s : Set.Iic t, pathJump (fun r ↦ A r ω) s.val * pathJump (fun r ↦ X r ω) s.val)) := by
  have hV : IsLocallyBoundedPredictable 𝓕 P (fun t ω ↦ pathJump (fun s ↦ A s ω) t) :=
    isLocallyBoundedPredictable_pathJump h𝓕 hA hAcad
  obtain ⟨J, hJ⟩ := (exists_isPredictableIntegral_and_unique h𝓕 hXsemi hV).1
  obtain ⟨hiffcov, hifftsum⟩ := isPredictableIntegral_pathJump h𝓕 hXsemi hA hAcad hAfv J
  have hJcov : IsOptionalCovariation 𝓕 P A X J := hiffcov.1 hJ
  have hJtsum : Indistinguishable P J
      (fun t ω ↦ ∑' s : Set.Iic t, pathJump (fun r ↦ A r ω) s.val * pathJump (fun r ↦ X r ω) s.val) :=
    hifftsum.1 hJ
  refine ⟨IsOptionalCovariation.congr h𝓕 hJcov (.refl P A) (.refl P X) hJtsum, fun hXlm ↦ ?_⟩
  have hJlm : IsLocalMartingale 𝓕 P J := isLocalMartingale_predictableIntegral h𝓕 hXlm hJ
  exact IsLocalMartingale.congr_indistinguishable h𝓕 hJlm hJtsum

private lemma eVariationOn_tsum_Iic_le {a : ℝ≥0 → ℝ}
    (ha : ∀ t : ℝ≥0, Summable fun s : Set.Iic t => |a (s : ℝ≥0)|) :
    eVariationOn (fun t : ℝ≥0 => ∑' s : Set.Iic t, a (s : ℝ≥0)) Set.univ ≤
      ∑' s : ℝ≥0, ENNReal.ofReal |a s| := by
  rw [eVariationOn]
  refine iSup_le ?_
  rintro ⟨n, u, hu, hus⟩
  let r : ℝ≥0 → ℝ := fun t => ∑' s : Set.Iic t, a (s : ℝ≥0)
  have hstep : ∀ i : ℕ, edist (r (u (i + 1))) (r (u i)) ≤
      ∑' s : Set.Ioc (u i) (u (i + 1)), ENNReal.ofReal |a (s : ℝ≥0)| := by
    intro i
    have huv : u i ≤ u (i + 1) := hu (Nat.le_succ i)
    have hsum_v : Summable fun s : Set.Iic (u (i + 1)) => a (s : ℝ≥0) :=
      Summable.of_abs (ha (u (i + 1)))
    have hdiff : r (u (i + 1)) - r (u i) = ∑' s : Set.Ioc (u i) (u (i + 1)), a (s : ℝ≥0) :=
      tsum_Iic_sub_Iic huv hsum_v
    have hsum_Ioc_abs : Summable fun s : Set.Ioc (u i) (u (i + 1)) => |a (s : ℝ≥0)| := by
      let inc : Set.Ioc (u i) (u (i + 1)) → Set.Iic (u (i + 1)) :=
        fun s => ⟨s.1, s.2.2⟩
      have hinc : Function.Injective inc := by
        intro x y hxy
        apply Subtype.ext
        exact congrArg (fun z : Set.Iic (u (i + 1)) => (z : ℝ≥0)) hxy
      have h := (ha (u (i + 1))).comp_injective hinc
      exact h.congr fun s => rfl
    have habs : |∑' s : Set.Ioc (u i) (u (i + 1)), a (s : ℝ≥0)| ≤
        ∑' s : Set.Ioc (u i) (u (i + 1)), |a (s : ℝ≥0)| := by
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (f := fun s : Set.Ioc (u i) (u (i + 1)) => a (s : ℝ≥0)) hsum_Ioc_abs
    rw [edist_dist, Real.dist_eq, hdiff]
    refine ENNReal.ofReal_le_ofReal habs |>.trans ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun s => abs_nonneg _) hsum_Ioc_abs]
  let β : Fin n → Type _ := fun i => Set.Ioc (u (i : ℕ)) (u ((i : ℕ) + 1))
  have hsigma : (∑' x : Σ i : Fin n, β i, ENNReal.ofReal |a (x.2 : ℝ≥0)|) =
      ∑ i : Fin n, ∑' s : β i, ENNReal.ofReal |a (s : ℝ≥0)| := by
    rw [ENNReal.tsum_sigma (β := β) (fun i s => ENNReal.ofReal |a (s : ℝ≥0)|), tsum_fintype]
  calc ∑ i ∈ Finset.range n, edist (r (u (i + 1))) (r (u i))
      ≤ ∑ i ∈ Finset.range n, ∑' s : Set.Ioc (u i) (u (i + 1)), ENNReal.ofReal |a (s : ℝ≥0)| :=
        Finset.sum_le_sum fun i _ => hstep i
    _ = ∑ i : Fin n, ∑' s : β i, ENNReal.ofReal |a (s : ℝ≥0)| := by
        symm
        exact Fin.sum_univ_eq_sum_range
          (fun i => ∑' s : Set.Ioc (u i) (u (i + 1)), ENNReal.ofReal |a (s : ℝ≥0)|) n
    _ = ∑' x : Σ i : Fin n, β i, ENNReal.ofReal |a (x.2 : ℝ≥0)| :=
        hsigma.symm
    _ ≤ ∑' s : ℝ≥0, ENNReal.ofReal |a s| := by
        refine Summable.tsum_le_tsum_of_inj
          (f := fun x : Σ i : Fin n, β i => ENNReal.ofReal |a (x.2 : ℝ≥0)|)
          (g := fun s : ℝ≥0 => ENNReal.ofReal |a s|) (fun x => (x.2 : ℝ≥0)) ?_ (fun s _ => zero_le)
          (fun x => le_rfl) ENNReal.summable ENNReal.summable
        intro x y hxy
        have hx1 : u x.1 < (x.2 : ℝ≥0) := x.2.2.1
        have hx2 : (x.2 : ℝ≥0) ≤ u (x.1 + 1) := x.2.2.2
        have hy1 : u y.1 < (y.2 : ℝ≥0) := y.2.2.1
        have hy2 : (y.2 : ℝ≥0) ≤ u (y.1 + 1) := y.2.2.2
        have hval : (x.2 : ℝ≥0) = (y.2 : ℝ≥0) := hxy
        rcases lt_trichotomy (x.1 : ℕ) (y.1 : ℕ) with hlt | heq | hgt
        · have hle : u (x.1 + 1) ≤ u y.1 := hu (Nat.succ_le_of_lt hlt)
          have hlt' : (x.2 : ℝ≥0) < (y.2 : ℝ≥0) := lt_of_le_of_lt (hx2.trans hle) hy1
          exfalso
          exact (ne_of_lt hlt') hval
        · rcases x with ⟨xi, xs⟩
          rcases y with ⟨yi, ys⟩
          simp only at heq
          have hfin : xi = yi := Fin.ext heq
          subst hfin
          have hval' : xs = ys := Subtype.ext hxy
          rw [hval']
        · have hle : u (y.1 + 1) ≤ u x.1 := hu (Nat.succ_le_of_lt hgt)
          have hlt' : (y.2 : ℝ≥0) < (x.2 : ℝ≥0) := lt_of_le_of_lt (hy2.trans hle) hx1
          exfalso
          exact (ne_of_lt hlt') hval.symm

private lemma stoppedProcess_tsum_Iic {Ω : Type*} (a : ℝ≥0 → ℝ) (τ : Ω → WithTop ℝ≥0)
    (t : ℝ≥0) (ω : Ω) :
    stoppedProcess (fun t (_ : Ω) => ∑' s : Set.Iic t, a (s : ℝ≥0)) τ t ω =
      ∑' s : Set.Iic t, if ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω then a (s : ℝ≥0) else 0 := by
  simp only [stoppedProcess]
  exact (tsum_Iic_ite_le t (τ ω) a).symm

private lemma eVariationOn_stopped_tsum_Iic_le {Ω : Type*} {a : ℝ≥0 → ℝ}
    (ha : ∀ t : ℝ≥0, Summable fun s : Set.Iic t => |a (s : ℝ≥0)|)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    eVariationOn (fun t : ℝ≥0 =>
        stoppedProcess (fun t (_ : Ω) => ∑' s : Set.Iic t, a (s : ℝ≥0)) τ t ω) Set.univ ≤
      ∑' s : ℝ≥0,
        if ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω then ENNReal.ofReal |a s| else 0 := by
  let a' : ℝ≥0 → ℝ := fun s => if (s : WithTop ℝ≥0) ≤ τ ω then a s else 0
  have ha' : ∀ t : ℝ≥0, Summable fun s : Set.Iic t => |a' (s : ℝ≥0)| := by
    intro t
    refine Summable.of_nonneg_of_le (fun s => abs_nonneg _) (fun s => ?_) (ha t)
    simp only [a']
    split_ifs with h <;> simp
  have hfun : (fun t : ℝ≥0 => stoppedProcess (fun t (_ : Ω) => ∑' s : Set.Iic t, a (s : ℝ≥0)) τ t ω) =
      fun t : ℝ≥0 => ∑' s : Set.Iic t, a' (s : ℝ≥0) := by
    funext t
    rw [stoppedProcess_tsum_Iic a τ t ω]
  rw [hfun]
  refine (eVariationOn_tsum_Iic_le ha').trans_eq ?_
  refine tsum_congr fun s => ?_
  simp only [a']
  by_cases h : ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h]
    simp

/-- The marked measure at a single time of a Dirac mass at a pair. -/
private lemma dirac_marksOver {S : Type*} [MeasurableSpace S]
    (a : ℝ≥0) (x : S) (s : ℝ≥0) :
    (Measure.dirac ((a, x) : ℝ≥0 × S)).marksOver {s} = if a = s then Measure.dirac x else 0 := by
  ext C hC
  rw [Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable _ hC]
  by_cases h : a = s
  · subst h
    rw [Measure.dirac_apply' _ ((MeasurableSet.singleton a).prod hC)]
    by_cases hx : x ∈ C <;> simp [Set.indicator, Set.mem_prod, hx, hC]
  · have hset : MeasurableSet ({s} ×ˢ C : Set (ℝ≥0 × S)) :=
      (MeasurableSet.singleton s).prod hC
    rw [Measure.dirac_apply' _ hset]
    simp [h, Set.mem_prod]

/-- For a boundedly finite point measure on `ℝ≥0 × S`, the integral of a nonnegative measurable
function is the sum over times of the integrals over the fibres. -/
private lemma lintegral_pointMeasure_eq_tsum_marksOver {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {μ : Measure (ℝ≥0 × S)} (hbf : μ.IsBoundedlyFinite) (hpt : μ.IsPointMeasure)
    {g : ℝ≥0 → S → ℝ≥0∞} (hg : Measurable fun p : ℝ≥0 × S => g p.1 p.2) :
    ∫⁻ p, g p.1 p.2 ∂μ = ∑' s : ℝ≥0, ∫⁻ z, g s z ∂(μ.marksOver {s}) := by
  classical
  obtain ⟨ι, hι, x, hx⟩ := Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hbf hpt
  have hL : ∫⁻ p, g p.1 p.2 ∂μ = ∑' i, g (x i).1 (x i).2 := by
    rw [← hx, lintegral_sum_measure]
    exact tsum_congr fun i => by rw [lintegral_dirac' _ hg]
  have hmarks : ∀ s : ℝ≥0,
      μ.marksOver {s} = Measure.sum (fun i => (Measure.dirac (x i)).marksOver {s}) := by
    intro s
    rw [← hx]
    exact Kallenberg.Internal.PointProcesses.marksOver_sum _ (MeasurableSet.singleton s)
  have hinner : ∀ s : ℝ≥0, ∫⁻ z, g s z ∂(μ.marksOver {s}) =
      ∑' i, if (x i).1 = s then g s (x i).2 else 0 := by
    intro s
    rw [hmarks s, lintegral_sum_measure]
    refine tsum_congr fun i => ?_
    rw [dirac_marksOver]
    by_cases h : (x i).1 = s
    · simp [h]
    · simp [h]
  calc ∫⁻ p, g p.1 p.2 ∂μ
      = ∑' i, g (x i).1 (x i).2 := hL
    _ = ∑' i, ∑' s : ℝ≥0, if (x i).1 = s then g s (x i).2 else 0 := by
        refine tsum_congr fun i => ?_
        rw [tsum_eq_single (x i).1]
        · simp
        · intro b hb
          rw [ite_eq_right (Ne.symm hb)]
    _ = ∑' s : ℝ≥0, ∑' i, if (x i).1 = s then g s (x i).2 else 0 := ENNReal.tsum_comm
    _ = ∑' s : ℝ≥0, ∫⁻ z, g s z ∂(μ.marksOver {s}) := tsum_congr fun s => (hinner s).symm

/-- A bounded function with bounded support is integrable for the marked measure at a fixed time
of a boundedly finite measure. -/
private lemma integrable_marksOver_of_support {S : Type*} [MeasurableSpace S] [Bornology S]
    {μ : Measure (ℝ≥0 × S)} (hbf : μ.IsBoundedlyFinite)
    {V : S → ℝ} (hVm : Measurable V) (hVb : Bornology.IsBounded (Function.support V))
    {M : ℝ} (hM : ∀ z, |V z| ≤ max M 0) (s : ℝ≥0) :
    Integrable V (μ.marksOver {s}) := by
  let B : Set S := Function.support V
  have hB : MeasurableSet B := measurableSet_support hVm
  have hmass : μ.marksOver {s} B < ∞ := by
    rw [Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable _ hB]
    exact hbf.measure_lt_top_of_isBounded ((Bornology.isBounded_singleton (x := s)).prod hVb)
  have h1 : IntegrableOn V B (μ.marksOver {s}) :=
    Measure.integrableOn_of_bounded (M := max M 0) hmass.ne hVm.aestronglyMeasurable
      (.of_forall fun z => hM z)
  have h2 : IntegrableOn V Set.univ (μ.marksOver {s}) :=
    h1.of_forall_sdiff_eq_zero MeasurableSet.univ fun z hz => Function.notMem_support.1 hz.2
  simpa [IntegrableOn] using h2

/-- For a boundedly finite point measure without mass at time `0`, the integral of a bounded
measurable function with bounded support is the sum over times of its integrals against the
marked measures at those times. -/
private lemma markedIntegral_eq_tsum_marksOver {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {μ : Measure (ℝ≥0 × S)} (hbf : μ.IsBoundedlyFinite) (hpt : μ.IsPointMeasure)
    (h0 : μ ({0} ×ˢ Set.univ) = 0)
    {V : S → ℝ} (hVm : Measurable V) (hVb : Bornology.IsBounded (Function.support V))
    (hVbound : ∃ M, ∀ z, |V z| ≤ M) (t : ℝ≥0) :
    ∫ p in Set.Ioc 0 t ×ˢ Set.univ, V p.2 ∂μ =
      ∑' s : Set.Iic t, ∫ z, V z ∂(μ.marksOver {(s : ℝ≥0)}) := by
  classical
  let B : Set S := Function.support V
  have hB : MeasurableSet B := measurableSet_support hVm
  obtain ⟨M, hM⟩ := hVbound
  have hM' : ∀ z, |V z| ≤ max M 0 := fun z => (hM z).trans (le_max_left _ _)
  have hV0 : ∀ z ∉ B, V z = 0 := fun z hz => Function.notMem_support.1 hz
  let A : Set (ℝ≥0 × S) := Set.Ioc 0 t ×ˢ B
  have hAmeas : MeasurableSet A := measurableSet_Ioc.prod hB
  have hAbdd : Bornology.IsBounded A := (Metric.isBounded_Ioc 0 t).prod hVb
  have hAmass : μ A < ∞ := hbf.measure_lt_top_of_isBounded hAbdd
  let μ' : Measure (ℝ≥0 × S) := μ.restrict A
  have hμ'univ : μ' Set.univ < ∞ := by
    simpa [μ', Measure.restrict_apply_univ, A] using hAmass
  have : IsFiniteMeasure μ' := ⟨hμ'univ⟩
  have hbf' : μ'.IsBoundedlyFinite := inferInstance
  have hpt' : μ'.IsPointMeasure := isPointMeasure_restrict hpt hAmeas
  obtain ⟨ι, hι, x, hx⟩ := Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hbf' hpt'
  have hfinι : Finite ι := by
    by_contra hinf
    have : Infinite ι := not_finite_iff_infinite.mp hinf
    have hsum : Measure.sum (fun i => Measure.dirac (x i)) Set.univ = ∑' _ : ι, (1 : ℝ≥0∞) := by
      rw [Measure.sum_apply _ MeasurableSet.univ]
      simp
    have htop : (∑' _ : ι, (1 : ℝ≥0∞)) = ∞ :=
      ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
    rw [← hx, hsum, htop] at hμ'univ
    exact (lt_irrefl _) hμ'univ
  let : Fintype ι := Fintype.ofFinite ι
  have hmem : ∀ i, x i ∈ A := by
    intro i
    have hzero : μ' Aᶜ = 0 := by
      change (μ.restrict A) Aᶜ = 0
      rw [Measure.restrict_apply hAmeas.compl]
      simp
    rw [← hx, Measure.sum_apply _ hAmeas.compl] at hzero
    have hterm : (Measure.dirac (x i)) Aᶜ = 0 := by
      have hle := ENNReal.le_tsum (f := fun j => (Measure.dirac (x j)) Aᶜ) i
      rw [hzero] at hle
      exact le_antisymm hle zero_le
    by_contra hxi
    have hone : (Measure.dirac (x i)) Aᶜ = 1 := by
      rw [Measure.dirac_apply' _ hAmeas.compl]
      simp [Set.indicator, hxi]
    rw [hone] at hterm
    norm_num at hterm
  have hLHS : ∫ p in Set.Ioc 0 t ×ˢ Set.univ, V p.2 ∂μ = ∑' i, V (x i).2 := by
    have hIeq : ∫ p in Set.Ioc 0 t ×ˢ Set.univ, V p.2 ∂μ = ∫ p in A, V p.2 ∂μ := by
      rw [← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
        ← integral_indicator hAmeas]
      refine integral_congr_ae (.of_forall fun p => ?_)
      by_cases hp : p ∈ Set.Ioc 0 t ×ˢ Set.univ
      · by_cases h2 : p.2 ∈ B
        · simp [A, Set.mem_prod, hp.1, h2]
        · have hpA : p ∉ A := fun h => h2 h.2
          simp [Set.indicator_of_mem hp, hV0 p.2 h2, hpA]
      · have hpA : p ∉ A := fun h => hp ⟨h.1, trivial⟩
        simp [Set.indicator_of_notMem hp, hpA]
    rw [hIeq]
    change ∫ p, V p.2 ∂μ' = ∑' i, V (x i).2
    have hInt : Integrable (fun p : ℝ≥0 × S => V p.2) μ' :=
      Measure.integrableOn_of_bounded (M := max M 0) hAmass.ne
        (hVm.comp measurable_snd).aestronglyMeasurable (.of_forall fun p => hM' p.2)
    have hIntsum : Integrable (fun p : ℝ≥0 × S => V p.2)
        (Measure.sum (fun i => Measure.dirac (x i))) := by
      rwa [hx]
    rw [← hx, integral_sum_measure hIntsum]
    refine tsum_congr fun i => ?_
    exact integral_dirac' (fun p : ℝ≥0 × S => V p.2) (x i) (hVm.comp measurable_snd).stronglyMeasurable
  have hIntegral_s : ∀ s : ℝ≥0, 0 < s → s ≤ t →
      ∫ z, V z ∂(μ.marksOver {s}) = ∑' i, if (x i).1 = s then V (x i).2 else 0 := by
    intro s hs0 hst
    have hmeas_eq : (μ.marksOver {s}).restrict B = (μ'.marksOver {s}).restrict B := by
      ext C hC
      rw [Measure.restrict_apply hC, Measure.restrict_apply hC,
        Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable _ (hC.inter hB),
        Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable _ (hC.inter hB)]
      change μ ({s} ×ˢ (C ∩ B)) = (μ.restrict A) ({s} ×ˢ (C ∩ B))
      rw [Measure.restrict_apply ((MeasurableSet.singleton s).prod (hC.inter hB))]
      have hsub : ({s} ×ˢ (C ∩ B) : Set (ℝ≥0 × S)) ⊆ A := by
        rintro ⟨r, z⟩ ⟨hr, hz⟩
        simp only [Set.mem_singleton_iff] at hr
        refine ⟨⟨?_, ?_⟩, hz.2⟩
        · simpa [hr] using hs0
        · simpa [hr] using hst
      rw [Set.inter_eq_left.mpr hsub]
    have hInt1 : Integrable V (μ.marksOver {s}) :=
      integrable_marksOver_of_support hbf hVm hVb hM' s
    have hInt2 : Integrable V (μ'.marksOver {s}) :=
      integrable_marksOver_of_support hbf' hVm hVb hM' s
    have hVeager : ∫ z, V z ∂(μ.marksOver {s}) = ∫ z, V z ∂(μ'.marksOver {s}) := by
      calc ∫ z, V z ∂(μ.marksOver {s})
          = ∫ z in B, V z ∂(μ.marksOver {s}) := (setIntegral_eq_integral_of_forall_compl_eq_zero hV0).symm
        _ = ∫ z, V z ∂((μ.marksOver {s}).restrict B) := rfl
        _ = ∫ z, V z ∂((μ'.marksOver {s}).restrict B) := by rw [hmeas_eq]
        _ = ∫ z in B, V z ∂(μ'.marksOver {s}) := rfl
        _ = ∫ z, V z ∂(μ'.marksOver {s}) := setIntegral_eq_integral_of_forall_compl_eq_zero hV0
    rw [hVeager]
    have hmarks : μ'.marksOver {s} = Measure.sum (fun i => (Measure.dirac (x i)).marksOver {s}) := by
      rw [← hx]
      exact Kallenberg.Internal.PointProcesses.marksOver_sum _ (MeasurableSet.singleton s)
    have hInt2sum : Integrable V (Measure.sum (fun i => (Measure.dirac (x i)).marksOver {s})) := by
      rwa [← hmarks]
    rw [hmarks, integral_sum_measure hInt2sum]
    refine tsum_congr fun i => ?_
    rw [dirac_marksOver]
    by_cases h : (x i).1 = s
    · simp [h]
    · simp [h]
  have hRHS : (∑' s : Set.Iic t, ∫ z, V z ∂(μ.marksOver {(s : ℝ≥0)})) = ∑' i, V (x i).2 := by
    let sOf : ι → Set.Iic t := fun i => ⟨(x i).1, (hmem i).1.2⟩
    let F : Finset (Set.Iic t) := Finset.univ.image sOf
    have houtside : ∀ s : Set.Iic t, s ∉ F → ∫ z, V z ∂(μ.marksOver {(s : ℝ≥0)}) = 0 := by
      intro s hsF
      by_cases hs0 : (s : ℝ≥0) = 0
      · have hν0 : μ.marksOver {(s : ℝ≥0)} = 0 := by
          have hB0 : μ ({(s : ℝ≥0)} ×ˢ Set.univ) = 0 := by simpa [hs0] using h0
          have huniv : μ.marksOver {(s : ℝ≥0)} Set.univ = 0 := by
            rw [Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable _ MeasurableSet.univ]
            exact hB0
          exact Measure.measure_univ_eq_zero.mp huniv
        simp [hν0]
      · have hspos : 0 < (s : ℝ≥0) := lt_of_le_of_ne (by positivity : (0 : ℝ≥0) ≤ (s : ℝ≥0)) (Ne.symm hs0)
        have hst : (s : ℝ≥0) ≤ t := s.2
        have hno : ∀ i, (x i).1 ≠ (s : ℝ≥0) := by
          intro i heq
          apply hsF
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Subtype.ext heq⟩
        have hBmass : μ.marksOver {(s : ℝ≥0)} B = 0 := by
          rw [Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable _ hB]
          have hAeq : μ ({(s : ℝ≥0)} ×ˢ B) = μ' ({(s : ℝ≥0)} ×ˢ B) := by
            change μ ({(s : ℝ≥0)} ×ˢ B) = (μ.restrict A) ({(s : ℝ≥0)} ×ˢ B)
            rw [Measure.restrict_apply ((MeasurableSet.singleton (s : ℝ≥0)).prod hB)]
            have hsub : ({(s : ℝ≥0)} ×ˢ B : Set (ℝ≥0 × S)) ⊆ A := by
              rintro ⟨r, z⟩ ⟨hr, hz⟩
              simp only [Set.mem_singleton_iff] at hr
              refine ⟨⟨?_, ?_⟩, hz⟩
              · simpa [hr] using hspos
              · simpa [hr] using hst
            rw [Set.inter_eq_left.mpr hsub]
          rw [hAeq, ← hx, Measure.sum_apply _ ((MeasurableSet.singleton (s : ℝ≥0)).prod hB)]
          refine ENNReal.tsum_eq_zero.mpr fun i => ?_
          rw [Measure.dirac_apply' _ ((MeasurableSet.singleton (s : ℝ≥0)).prod hB)]
          have hxnot : x i ∉ ({(s : ℝ≥0)} ×ˢ B : Set (ℝ≥0 × S)) := by
            simp only [Set.mem_prod, Set.mem_singleton_iff]
            rintro ⟨h1, -⟩
            exact hno i h1
          simp [Set.indicator, hxnot]
        have hνrestrict0 : (μ.marksOver {(s : ℝ≥0)}).restrict B = 0 := by
          rw [Measure.restrict_eq_zero]
          exact hBmass
        have hInt := integrable_marksOver_of_support hbf hVm hVb hM' (s : ℝ≥0)
        calc ∫ z, V z ∂(μ.marksOver {(s : ℝ≥0)})
            = ∫ z in B, V z ∂(μ.marksOver {(s : ℝ≥0)}) := (setIntegral_eq_integral_of_forall_compl_eq_zero hV0).symm
          _ = ∫ z, V z ∂((μ.marksOver {(s : ℝ≥0)}).restrict B) := rfl
          _ = 0 := by rw [hνrestrict0]; simp
    have hFterm : ∀ s ∈ F, ∫ z, V z ∂(μ.marksOver {(s : ℝ≥0)}) =
        ∑' i, if (x i).1 = (s : ℝ≥0) then V (x i).2 else 0 := by
      intro s hsF
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hsF
      exact hIntegral_s (x j).1 (hmem j).1.1 (hmem j).1.2
    have hsum_out : (∑' s : Set.Iic t, ∫ z, V z ∂(μ.marksOver {(s : ℝ≥0)})) =
        ∑ s ∈ F, ∑' i, if (x i).1 = (s : ℝ≥0) then V (x i).2 else 0 := by
      rw [tsum_eq_sum (s := F) (fun s hs => houtside s hs)]
      exact Finset.sum_congr rfl fun s hs => hFterm s hs
    rw [hsum_out]
    simp_rw [tsum_fintype]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmem_si : sOf i ∈ F := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rw [Finset.sum_eq_single (sOf i)]
    · simp [sOf]
    · intro s hsF hne
      have hne' : (x i).1 ≠ (s : ℝ≥0) := by
        intro heq
        apply hne
        exact Subtype.ext heq.symm
      simp [hne']
    · intro hnot
      exact absurd hmem_si hnot
  rw [hLHS, hRHS]

/-- For a zero-one measure, the square of the integral of a function is bounded by the integral of
any nonnegative measurable majorant of its pointwise square norm. -/
private lemma enorm_sq_integral_le_lintegral_of_zeroOne {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] {ν : Measure S} (h01 : IsZeroOneMeasure ν) {f : S → ℝ}
    (hf : Measurable f) {g : S → ℝ≥0∞} (hg : Measurable g) (hfg : ∀ z, ‖f z‖ₑ ^ 2 ≤ g z) :
    ‖∫ z, f z ∂ν‖ₑ ^ 2 ≤ ∫⁻ z, g z ∂ν := by
  have : IsZeroOneMeasure ν := h01
  rcases @Measure.zero_one S _ ν h01 Set.univ with h0 | h1
  · have hν0 : ν = 0 := Measure.measure_univ_eq_zero.mp h0
    rw [hν0]
    simp
  · have hne : NeZero ν := ⟨fun h => by simp [h] at h1⟩
    obtain ⟨v, rfl⟩ := @IsZeroOneMeasure.exists_eq_dirac S _ ν h01 _ hne
    rw [integral_dirac' _ v hf.stronglyMeasurable, lintegral_dirac' v hg]
    exact hfg v

/-- For a zero-one measure, the integral of a product is the product of the integrals. -/
private lemma integral_mul_integral_of_isZeroOneMeasure {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] {m : Measure S} (h01 : IsZeroOneMeasure m) {f g : S → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    (∫ z, f z ∂m) * (∫ z, g z ∂m) = ∫ z, f z * g z ∂m := by
  have : IsZeroOneMeasure m := h01
  rcases @Measure.zero_one S _ m h01 Set.univ with h0 | h1
  · have hm0 : m = 0 := Measure.measure_univ_eq_zero.mp h0
    rw [hm0]
    simp
  · have hne : NeZero m := ⟨fun h => by simp [h] at h1⟩
    obtain ⟨v, rfl⟩ := @IsZeroOneMeasure.exists_eq_dirac S _ m h01 _ hne
    rw [integral_dirac' _ v hf.stronglyMeasurable, integral_dirac' _ v hg.stronglyMeasurable,
      integral_dirac' (fun z => f z * g z) v (hf.mul hg).stronglyMeasurable]

/-- For a marked point process, the marked integral of a product of two bounded functions of the
mark is the sum of the products of the jumps of their marked integrals. -/
private lemma markedIntegral_mul_eq_tsum_pathJump_mul {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : Ω → Measure 𝐉} (hξm : IsMarkedRandomMeasure ξ) (hp : IsMarkedPointProcess ξ P)
    {f g : JumpVector 𝐄 → ℝ}
    (hfm : Measurable f) (hfb : Bornology.IsBounded (Function.support f)) (hfbnd : ∃ b, ∀ z, |f z| ≤ b)
    (hgm : Measurable g) (hgbnd : ∃ c, ∀ z, |g z| ≤ c)
    (hJf : ∀ ω t, pathJump (fun s ↦ markedIntegral (fun _ _ z ↦ f z) ξ s ω) t =
      ∫ z, f z ∂(ξ ω).marksOver {t})
    (hJg : ∀ ω t, pathJump (fun s ↦ markedIntegral (fun _ _ z ↦ g z) ξ s ω) t =
      ∫ z, g z ∂(ξ ω).marksOver {t}) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      markedIntegral (fun _ _ z ↦ f z * g z) ξ t ω =
        ∑' s : Set.Iic t,
          pathJump (fun u ↦ markedIntegral (fun _ _ z ↦ f z) ξ u ω) (s : ℝ≥0) *
            pathJump (fun u ↦ markedIntegral (fun _ _ z ↦ g z) ξ u ω) (s : ℝ≥0) := by
  obtain ⟨b, hb⟩ := hfbnd
  obtain ⟨c, hc⟩ := hgbnd
  let M : ℝ := max b 0 * max c 0
  have hM : ∀ z, |f z * g z| ≤ M := by
    intro z
    have hb0 : 0 ≤ max b 0 := le_max_right _ _
    have hc0 : 0 ≤ max c 0 := le_max_right _ _
    rw [abs_mul]
    exact mul_le_mul ((hb z).trans (le_max_left _ _)) ((hc z).trans (le_max_left _ _))
      (abs_nonneg _) hb0
  have hfgm : Measurable fun z : JumpVector 𝐄 => f z * g z := hfm.mul hgm
  have hfg_supp : Bornology.IsBounded (Function.support fun z : JumpVector 𝐄 => f z * g z) :=
    hfb.subset fun z hz => left_ne_zero_of_mul hz
  filter_upwards [hp.ae_isPointMeasure, hp.ae_le_one] with ω hpt hle t
  have hdec := markedIntegral_eq_tsum_marksOver (hξm.isBoundedlyFinite ω) hpt
    (hξm.measure_zero ω) hfgm hfg_supp ⟨M, hM⟩ t
  change ∫ p in Set.Ioc 0 t ×ˢ Set.univ, (fun z => f z * g z) p.2 ∂ξ ω = _
  rw [hdec]
  refine tsum_congr fun s => ?_
  have h01 : IsZeroOneMeasure ((ξ ω).marksOver {(s : ℝ≥0)}) :=
    Kallenberg.Internal.PointProcesses.isZeroOneMeasure_marksOver_singleton hpt (hle (s : ℝ≥0))
  rw [hJf ω (s : ℝ≥0), hJg ω (s : ℝ≥0)]
  exact (integral_mul_integral_of_isZeroOneMeasure h01 hfm hgm).symm

/-- The squared-jump sum of the stopped marked integral of a function vanishing outside a radius
is bounded by the corresponding square energy of the marked measure. -/
private lemma lintegral_tsum_sq_pathJump_stopped_le_energy {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {ξ : Ω → Measure 𝐉} (hξm : IsMarkedRandomMeasure ξ) (hp : IsMarkedPointProcess ξ P)
    {f : JumpVector 𝐄 → ℝ} (hfm : Measurable f)
    (hJf : ∀ ω t, pathJump (fun s ↦ markedIntegral (fun _ _ z ↦ f z) ξ s ω) t =
      ∫ z, f z ∂(ξ ω).marksOver {t})
    (hLξcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ markedIntegral (fun _ _ z ↦ f z) ξ t ω)
    {r : ℝ} (hfr : ∀ z, ‖f z‖ₑ ^ 2 ≤ if ‖z.val‖ ≤ r then ‖z.val‖ₑ ^ 2 else 0)
    {τ : Ω → WithTop ℝ≥0} :
    ∀ᵐ ω ∂P,
      ∑' s : ℝ≥0,
          ‖pathJump (fun u ↦ stoppedProcess (fun t ↦ markedIntegral (fun _ _ z ↦ f z) ξ t) τ u ω) s‖ₑ ^ 2 ≤
        energy (ξ ω) r (τ ω) := by
  let g : JumpVector 𝐄 → ℝ≥0∞ := fun z => if ‖z.val‖ ≤ r then ‖z.val‖ₑ ^ 2 else 0
  have hnorm_meas : Measurable fun p : 𝐉 => ‖p.2.val‖ :=
    continuous_norm.measurable.comp (measurable_subtype_coe.comp measurable_snd)
  have hg : Measurable g := by
    have hnorm_meas_z : Measurable fun z : JumpVector 𝐄 => ‖z.val‖ :=
      continuous_norm.measurable.comp measurable_subtype_coe
    refine Measurable.ite (hnorm_meas_z measurableSet_Iic) ?_ measurable_const
    exact (measurable_enorm.comp measurable_subtype_coe).pow_const 2
  have hset_meas : ∀ τω : WithTop ℝ≥0, MeasurableSet {p : 𝐉 | (p.1 : WithTop ℝ≥0) ≤ τω ∧ ‖p.2.val‖ ≤ r} := by
    intro τω
    have h1 : Measurable fun p : 𝐉 => (p.1 : WithTop ℝ≥0) := WithTop.measurable_coe.comp measurable_fst
    exact (h1 measurableSet_Iic).inter (hnorm_meas measurableSet_Iic)
  filter_upwards [hp.ae_isPointMeasure, hp.ae_le_one, hLξcad] with ω hpt hle hcad
  have hstep : ∀ s : ℝ≥0,
      ‖pathJump (fun u ↦ stoppedProcess (fun t ↦ markedIntegral (fun _ _ z ↦ f z) ξ t) τ u ω) s‖ₑ ^ 2 ≤
        if ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω then ∫⁻ z, g z ∂((ξ ω).marksOver {s}) else 0 := by
    intro s
    rw [pathJump_stoppedProcess_apply_eq hcad τ s]
    by_cases hs : ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω
    · simp only [hs, ite_true]
      rw [hJf ω s]
      have h01 : IsZeroOneMeasure ((ξ ω).marksOver {s}) :=
        Kallenberg.Internal.PointProcesses.isZeroOneMeasure_marksOver_singleton hpt (hle s)
      exact enorm_sq_integral_le_lintegral_of_zeroOne h01 hfm hg (fun z => hfr z)
    · rw [ite_eq_right hs]
      simp
  calc ∑' s : ℝ≥0,
        ‖pathJump (fun u ↦ stoppedProcess (fun t ↦ markedIntegral (fun _ _ z ↦ f z) ξ t) τ u ω) s‖ₑ ^ 2
      ≤ ∑' s : ℝ≥0,
          if ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω then ∫⁻ z, g z ∂((ξ ω).marksOver {s}) else 0 :=
        ENNReal.tsum_le_tsum hstep
    _ = ∫⁻ p, (if (p.1 : WithTop ℝ≥0) ≤ τ ω then g p.2 else 0) ∂ξ ω := by
        have hmeas1 : MeasurableSet {p : 𝐉 | (p.1 : WithTop ℝ≥0) ≤ τ ω} :=
          (WithTop.measurable_coe.comp measurable_fst) measurableSet_Iic
        let gτ : ℝ≥0 → JumpVector 𝐄 → ℝ≥0∞ := fun s z =>
          if (s : WithTop ℝ≥0) ≤ τ ω then g z else 0
        have hmeas2 : Measurable fun p : 𝐉 => gτ p.1 p.2 :=
          Measurable.ite hmeas1 (hg.comp measurable_snd) measurable_const
        rw [lintegral_pointMeasure_eq_tsum_marksOver (hξm.isBoundedlyFinite ω) hpt hmeas2]
        refine tsum_congr fun s => ?_
        simp only [gτ]
        by_cases hs : ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω
        · rw [ite_eq_left hs]
          refine (lintegral_congr fun z => ?_).symm
          rw [ite_eq_left hs]
        · rw [ite_eq_right hs]
          have hzero : (fun z : JumpVector 𝐄 =>
              (if ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω then g z else 0)) = fun _ => 0 := by
            funext z
            rw [ite_eq_right hs]
          rw [hzero]
          simp
    _ = energy (ξ ω) r (τ ω) := by
        rw [energy]
        have hset := hset_meas (τ ω)
        rw [← lintegral_indicator hset]
        refine lintegral_congr fun p => ?_
        by_cases h1 : (p.1 : WithTop ℝ≥0) ≤ τ ω
        · by_cases h2 : ‖p.2.val‖ ≤ r
          · have hmem : p ∈ {q : 𝐉 | (q.1 : WithTop ℝ≥0) ≤ τ ω ∧ ‖q.2.val‖ ≤ r} := ⟨h1, h2⟩
            simp only [g]
            rw [Set.indicator_of_mem hmem, ite_eq_left h1, ite_eq_left h2]
          · have hnot : p ∉ {q : 𝐉 | (q.1 : WithTop ℝ≥0) ≤ τ ω ∧ ‖q.2.val‖ ≤ r} := fun h => h2 h.2
            simp only [g]
            rw [Set.indicator_of_notMem hnot, ite_eq_left h1, ite_eq_right h2]
        · have hnot : p ∉ {q : 𝐉 | (q.1 : WithTop ℝ≥0) ≤ τ ω ∧ ‖q.2.val‖ ≤ r} := fun h => h1 h.1
          simp only [g]
          rw [Set.indicator_of_notMem hnot, ite_eq_right h1]

/-- Agreement with probability one preserves the class of `L²`-bounded martingales. -/
private lemma isL2BoundedMartingale_congr {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} (hf : 𝓕.IsCompleteFor P) {M N : ℝ≥0 → Ω → ℝ}
    (hM : IsL2BoundedMartingale 𝓕 P M) (hMN : Indistinguishable P M N) :
    IsL2BoundedMartingale 𝓕 P N := by
  refine ⟨Martingale.congr_ae hf hM.martingale (fun t => hMN.ae_eq_eval t), ?_, ?_⟩
  · filter_upwards [hM.isCadlag, hMN] with ω hcad hEq
    have hfun : (fun t => N t ω) = fun t => M t ω := funext fun t => (hEq t).symm
    rwa [hfun]
  · have hsup : (⨆ t : ℝ≥0, eLpNorm (N t) 2 P) = ⨆ t : ℝ≥0, eLpNorm (M t) 2 P :=
      iSup_congr fun t => eLpNorm_congr_ae (hMN.ae_eq_eval t).symm
    rw [hsup]
    exact hM.bounded

/-- The stopped difference of the marked integral of a function vanishing outside a radius and its
compensator is an `L²`-bounded martingale, with the maximal square estimate. -/
private lemma stopped_bracket_l2_bound {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {ξ ν : Ω → Measure 𝐉} (hf : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ν)
    (hp : IsMarkedPointProcess ξ P) {f : JumpVector 𝐄 → ℝ} (hm : Measurable f)
    (hb : Bornology.IsBounded (Function.support f)) {b : ℝ} (h : ∀ z, |f z| ≤ b)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {r : ℝ}
    (hfr : ∀ z, ‖f z‖ₑ ^ 2 ≤ if ‖z.val‖ ≤ r then ‖z.val‖ₑ ^ 2 else 0)
    (hE : ∫⁻ ω, energy (ξ ω) r (τ ω) ∂P < ∞) :
    let L := fun (μ : Ω → Measure 𝐉) ↦ markedIntegral (fun _ _ z ↦ f z) μ
    IsL2BoundedMartingale 𝓕 P (stoppedProcess (fun t ω ↦ L ξ t ω - L ν t ω) τ) ∧
      (∫⁻ ω, totalSup (stoppedProcess (fun t ω ↦ L ξ t ω - L ν t ω) τ) ω ^ 2 ∂P) ≤
        4 * ∫⁻ ω, energy (ξ ω) r (τ ω) ∂P := by
  intro L
  let b' : ℝ := max b 0
  have hf' : ∀ z, |f z| ≤ b' := fun z => (h z).trans (le_max_left _ _)
  obtain ⟨-, -, hLsc, hLstop, hLjump⟩ :=
    Kallenberg.Internal.Semimartingales.ShellSums.band hf hc hm hb hf'
  obtain ⟨hBad, hBliv, hBsc⟩ := hLstop τ hτ
  let B : ℝ≥0 → Ω → ℝ := stoppedProcess (L ξ) τ
  let A : ℝ≥0 → Ω → ℝ := stoppedProcess (L ν) τ
  have hB0 : ∀ᵐ ω ∂P, B 0 ω = 0 := by
    refine .of_forall fun ω => ?_
    change (L ξ) ((min ((0 : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA) ω = 0
    have hmin : min ((0 : ℝ≥0) : WithTop ℝ≥0) (τ ω) = 0 := by
      cases τ ω with
      | top => simp
      | coe c => rw [← WithTop.coe_min, min_eq_left (by positivity : (0 : ℝ≥0) ≤ c), WithTop.coe_zero]
    rw [hmin]
    change markedIntegral (fun _ _ z ↦ f z) ξ 0 ω = 0
    simp [markedIntegral]
  have hbound : (∫⁻ ω, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ B r ω) s‖ₑ ^ 2 ∂P) ≤
      ∫⁻ ω, energy (ξ ω) r (τ ω) ∂P := by
    have hptwise := lintegral_tsum_sq_pathJump_stopped_le_energy (d := d) (P := P) (𝓕 := 𝓕)
      hc.source hp hm (fun ω t => hLjump ξ (by simp) ω t) hLsc.isCadlag hfr (τ := τ)
    refine lintegral_mono_ae ?_
    filter_upwards [hptwise] with ω hω
    simpa only [B] using hω
  have hcfin : (∫⁻ ω, energy (ξ ω) r (τ ω) ∂P) < ∞ := hE
  have hres := isL2BoundedMartingale_and_totalSup_sq_le_of_compensator hf hBad hB0 hBliv hBsc
    hcfin hbound
  have hsub : Indistinguishable P
      (fun t ω ↦ B t ω - A t ω)
      (stoppedProcess (fun t ω ↦ L ξ t ω - L ν t ω) τ) := by
    refine .of_forall fun ω t => ?_
    simp only [B, A, stoppedProcess]
  refine ⟨?_, ?_⟩
  · exact isL2BoundedMartingale_congr hf hres.1 hsub
  · have hlin : (∫⁻ ω, totalSup (stoppedProcess (fun t ω ↦ L ξ t ω - L ν t ω) τ) ω ^ 2 ∂P) =
        ∫⁻ ω, totalSup (fun t ω ↦ B t ω - A t ω) ω ^ 2 ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hsub] with ω hω
      simp only [totalSup]
      rfl
    exact hlin.trans_le hres.2

/-- A path of locally finite variation with bounded jumps gives a summable product of jumps with
any bounded path. -/
private lemma summable_abs_mul_pathJump {a b : ℝ≥0 → ℝ} {t : ℝ≥0} {B : ℝ}
    (ha : ∀ s : ℝ≥0, |a s| ≤ B) (hb : Summable fun s : Set.Iic t => |b (s : ℝ≥0)|) :
    Summable fun s : Set.Iic t => |a (s : ℝ≥0) * b (s : ℝ≥0)| := by
  refine Summable.of_nonneg_of_le (fun s => abs_nonneg _) (fun s => ?_) (hb.mul_left B)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (ha (s : ℝ≥0)) (abs_nonneg _)

/-- The sum over times of the products of the jumps of a bounded-jump path with those of a
càdlàg path of locally finite variation has locally integrable variation, when the latter has
locally integrable variation. -/
private lemma hasLocallyIntegrableVariation_tsum_of_bounded_jumps {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {A X : ℝ≥0 → Ω → ℝ}
    (hXcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hXfv : HasLocallyFiniteVariation P X)
    (hXliv : HasLocallyIntegrableVariation 𝓕 P X)
    {b : ℝ} (hb : 0 ≤ b) (hA_jump : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, |pathJump (fun u ↦ A u ω) s| ≤ b) :
    HasLocallyIntegrableVariation 𝓕 P
      (fun t ω ↦ ∑' s : Set.Iic t,
        pathJump (fun u ↦ A u ω) (s : ℝ≥0) * pathJump (fun u ↦ X u ω) (s : ℝ≥0)) := by
  let R : ℝ≥0 → Ω → ℝ := fun t ω => ∑' s : Set.Iic t,
    pathJump (fun u ↦ A u ω) (s : ℝ≥0) * pathJump (fun u ↦ X u ω) (s : ℝ≥0)
  have hsumm (ω : Ω) (hAj : ∀ s : ℝ≥0, |pathJump (fun u ↦ A u ω) s| ≤ b)
      (hXc : IsCadlag fun t ↦ X t ω) (hXv : LocallyBoundedVariationOn (fun t ↦ X t ω) Set.univ)
      (t : ℝ≥0) :
      Summable fun s : Set.Iic t =>
        |pathJump (fun u ↦ A u ω) (s : ℝ≥0) * pathJump (fun u ↦ X u ω) (s : ℝ≥0)| :=
    summable_abs_mul_pathJump hAj (summable_abs_pathJump hXv hXc.isRightContinuous t)
  constructor
  · filter_upwards [hXcad, hXfv, hA_jump] with ω hXc hXv hAj
    have hvar : LocallyBoundedVariationOn (fun t ↦ R t ω) Set.univ := by
      refine locallyBoundedVariationOn_tsum_Iic (a := fun s : ℝ≥0 =>
        pathJump (fun u ↦ A u ω) s * pathJump (fun u ↦ X u ω) s) ?_
      intro t
      exact hsumm ω hAj hXc hXv t
    simpa only [R] using hvar
  · obtain ⟨τ, hτ, hintX⟩ := hXliv.exists_localizing
    refine ⟨τ, hτ, fun n => ?_⟩
    have hpt : ∀ᵐ ω ∂P,
        eVariationOn (fun t ↦ stoppedProcess R (τ n) t ω) Set.univ ≤
          ENNReal.ofReal b * eVariationOn (fun t ↦ stoppedProcess X (τ n) t ω) Set.univ := by
      filter_upwards [hA_jump, hXcad, hXfv] with ω hAj hXc hXv
      let a : ℝ≥0 → ℝ := fun s =>
        pathJump (fun u ↦ A u ω) (s : ℝ≥0) * pathJump (fun u ↦ X u ω) (s : ℝ≥0)
      have ha_sum : ∀ t : ℝ≥0, Summable fun s : Set.Iic t => |a (s : ℝ≥0)| :=
        fun t => hsumm ω hAj hXc hXv t
      have h1 := eVariationOn_stopped_tsum_Iic_le ha_sum (τ n) ω
      have hfun : (fun t : ℝ≥0 => stoppedProcess R (τ n) t ω) =
          fun t : ℝ≥0 => stoppedProcess (fun t (_ : Ω) => ∑' s : Set.Iic t, a (s : ℝ≥0)) (τ n) t ω := by
        funext t
        rfl
      rw [hfun]
      refine h1.trans ?_
      have hterm : ∀ s : ℝ≥0,
          (if ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω then ENNReal.ofReal |a s| else 0) ≤
            ENNReal.ofReal b * (if ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω then
              ENNReal.ofReal |pathJump (fun u ↦ X u ω) s| else 0) := by
        intro s
        by_cases hs : ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω
        · simp only [hs, ite_true]
          rw [← ENNReal.ofReal_mul hb]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [a]
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hAj s) (abs_nonneg _)
        · rw [ite_eq_right hs]
          simp
      calc (∑' s : ℝ≥0, if ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω then ENNReal.ofReal |a s| else 0)
          ≤ ∑' s : ℝ≥0, ENNReal.ofReal b *
              (if ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω then
                ENNReal.ofReal |pathJump (fun u ↦ X u ω) s| else 0) :=
            ENNReal.tsum_le_tsum hterm
        _ = ENNReal.ofReal b * ∑' s : ℝ≥0,
              (if ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω then
                ENNReal.ofReal |pathJump (fun u ↦ X u ω) s| else 0) :=
            ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal b * eVariationOn (fun t : ℝ≥0 => stoppedProcess X (τ n) t ω) Set.univ := by
            gcongr
            have heq : (∑' s : ℝ≥0,
                (if ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω then
                  ENNReal.ofReal |pathJump (fun u ↦ X u ω) s| else 0)) =
                ∑' s : ℝ≥0, ‖pathJump (fun u ↦ stoppedProcess X (τ n) u ω) s‖ₑ := by
              refine tsum_congr fun s => ?_
              rw [pathJump_stoppedProcess_apply_eq hXc (τ n) s]
              by_cases hs : ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω
              · rw [ite_eq_left hs]
                have hinner : (if ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω then
                    pathJump (fun s ↦ X s ω) s else 0) = pathJump (fun s ↦ X s ω) s :=
                  ite_eq_left hs
                rw [hinner, Real.enorm_eq_ofReal_abs]
              · rw [ite_eq_right hs]
                have hinner : (if ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω then
                    pathJump (fun s ↦ X s ω) s else 0) = 0 :=
                  ite_eq_right hs
                rw [hinner]
                simp
            rw [heq]
            exact tsum_enorm_pathJump_le_eVariationOn (isCadlag_stoppedProcess hXc (τ n))
    calc ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess R (τ n) t ω) Set.univ ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal b * eVariationOn (fun t ↦ stoppedProcess X (τ n) t ω) Set.univ ∂P :=
          lintegral_mono_ae hpt
      _ = ENNReal.ofReal b * ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess X (τ n) t ω) Set.univ ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hintX n)

/-- A signed compensator has a semimartingale decomposition. -/
private lemma isSemimartingale_of_isSignedCompensator {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (hf : 𝓕.IsCompleteFor P) {X A : ℝ≥0 → Ω → ℝ}
    (h : IsSignedCompensator 𝓕 P X A) : IsSemimartingale 𝓕 P X := by
  have hAsem : IsSemimartingale 𝓕 P A :=
    (isSemimartingale_of_isLocalMartingale_and_linear hf).2.1 A
      (adapted_of_isPredictableProcess hf h.isPredictableProcess)
      h.isCadlag_compensator h.hasLocallyIntegrableVariation.hasLocallyFiniteVariation
  have hMcad : ∀ᵐ ω ∂P, IsCadlag fun t => X t ω - A t ω := by
    filter_upwards [h.isCadlag, h.isCadlag_compensator] with ω h1 h2
    exact h1.fun_sub h2
  have hMsem : IsSemimartingale 𝓕 P (fun t ω => X t ω - A t ω) :=
    (isSemimartingale_of_isLocalMartingale_and_linear hf).1 _ h.isLocalMartingale hMcad
  have hlin := (isSemimartingale_of_isLocalMartingale_and_linear hf).2.2
    (fun t ω => X t ω - A t ω) A hMsem hAsem 1 1
  refine IsSemimartingale.congr hf hlin (.of_forall fun ω t => ?_)
  ring

/-- For two marked integrals of bounded functions of the mark against the same point process, the
optional covariation of the integral processes is the marked integral of their product. -/
private lemma isOptionalCovariation_markedIntegral_mul {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (hf : 𝓕.IsCompleteFor P) {Lξ Gξ Hξ : ℝ≥0 → Ω → ℝ}
    (hLξsemi : IsSemimartingale 𝓕 P Lξ) (hGξsemi : IsSemimartingale 𝓕 P Gξ)
    (hGξfv : HasLocallyFiniteVariation P Gξ)
    (hH : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Hξ t ω = ∑' s : Set.Iic t,
      pathJump (fun u => Lξ u ω) (s : ℝ≥0) * pathJump (fun u => Gξ u ω) (s : ℝ≥0)) :
    IsOptionalCovariation 𝓕 P Lξ Gξ Hξ := by
  obtain ⟨⟨C, hC⟩, -⟩ := exists_isOptionalCovariation_and_unique hf hLξsemi hGξsemi
  have hC_eq := ae_optionalCovariation_eq_tsum hf hGξfv hC
  have hCH : Indistinguishable P C Hξ := by
    filter_upwards [hC_eq, hH] with ω h1 h2 t
    rw [(h1 t).2, ← h2 t]
  exact IsOptionalCovariation.congr hf hC (.refl P Lξ) (.refl P Gξ) hCH

/-- The covariation of the compensated marked integrals of two bounded functions of the mark,
with the corresponding predictable covariation. -/
private lemma predictableCovariation_bracket {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {ξ ν : Ω → Measure 𝐉} (hf : 𝓕.IsCompleteFor P)
    (hc : IsCompensatorMeasure 𝓕 P ξ ν) (hp : IsMarkedPointProcess ξ P)
    {f : JumpVector 𝐄 → ℝ} (hm : Measurable f) (hb : Bornology.IsBounded (Function.support f))
    {b : ℝ} (h : ∀ z, |f z| ≤ b)
    (g : JumpVector 𝐄 → ℝ) (hgm : Measurable g) (hgb : Bornology.IsBounded (Function.support g))
    (hgbnd : ∃ c, ∀ z, |g z| ≤ c) :
    let L := fun (μ : Ω → Measure 𝐉) ↦ markedIntegral (fun _ _ z ↦ f z) μ
    let G := fun (μ : Ω → Measure 𝐉) ↦ markedIntegral (fun _ _ z ↦ g z) μ
    let D := fun t ω ↦ L ξ t ω - L ν t ω
    let E := fun t ω ↦ G ξ t ω - G ν t ω
    IsPredictableCovariation 𝓕 P D E
      (fun t ω ↦ markedIntegral (fun _ _ z ↦ f z * g z) ν t ω -
        ∑' s : Set.Iic t, pathJump (fun u ↦ L ν u ω) s.val * pathJump (fun u ↦ G ν u ω) s.val) := by
  intro L G D E
  let b' : ℝ := max b 0
  have hb' : 0 ≤ b' := le_max_right _ _
  have hf' : ∀ z, |f z| ≤ b' := fun z => (h z).trans (le_max_left _ _)
  obtain ⟨c, hc_g⟩ := hgbnd
  let c' : ℝ := max c 0
  have hc' : 0 ≤ c' := le_max_right _ _
  have hg' : ∀ z, |g z| ≤ c' := fun z => (hc_g z).trans (le_max_left _ _)
  let Mfg : ℝ := b' * c'
  have hMfg : ∀ z, |f z * g z| ≤ Mfg := by
    intro z
    rw [abs_mul]
    exact mul_le_mul (hf' z) (hg' z) (abs_nonneg _) hb'
  have hfgm : Measurable fun z : JumpVector 𝐄 => f z * g z := hm.mul hgm
  have hfg_supp : Bornology.IsBounded (Function.support fun z : JumpVector 𝐄 => f z * g z) :=
    hb.subset fun z hz => left_ne_zero_of_mul hz
  obtain ⟨hLad, hLliv, hLsc, -, hLjump⟩ :=
    Kallenberg.Internal.Semimartingales.ShellSums.band hf hc hm hb hf'
  obtain ⟨hGad, hGliv, hGsc, -, hGjump⟩ :=
    Kallenberg.Internal.Semimartingales.ShellSums.band hf hc hgm hgb hg'
  obtain ⟨hHad, hHliv, hHsc, -, hHjump⟩ :=
    Kallenberg.Internal.Semimartingales.ShellSums.band hf hc hfgm hfg_supp hMfg
  let Lν := L ν
  let Gν := G ν
  let Gξ := G ξ
  let Hξ := markedIntegral (fun _ _ z ↦ f z * g z) ξ
  let Hν := markedIntegral (fun _ _ z ↦ f z * g z) ν
  have hLcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ L ξ t ω := hLsc.isCadlag
  have hLνcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Lν t ω := hLsc.isCadlag_compensator
  have hGcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Gξ t ω := hGsc.isCadlag
  have hGνcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Gν t ω := hGsc.isCadlag_compensator
  have hHνcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Hν t ω := hHsc.isCadlag_compensator
  have hLν_fv : HasLocallyFiniteVariation P Lν :=
    hLsc.hasLocallyIntegrableVariation.hasLocallyFiniteVariation
  have hGν_fv : HasLocallyFiniteVariation P Gν :=
    hGsc.hasLocallyIntegrableVariation.hasLocallyFiniteVariation
  have hDcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ D t ω := by
    filter_upwards [hLcad, hLνcad] with ω h1 h2
    exact h1.fun_sub h2
  have hEcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ E t ω := by
    filter_upwards [hGcad, hGνcad] with ω h1 h2
    exact h1.fun_sub h2
  have hDlm : IsLocalMartingale 𝓕 P D := hLsc.isLocalMartingale
  have hElm : IsLocalMartingale 𝓕 P E := hGsc.isLocalMartingale
  have hDsemi : IsSemimartingale 𝓕 P D :=
    (isSemimartingale_of_isLocalMartingale_and_linear hf).1 D hDlm hDcad
  have hEsemi : IsSemimartingale 𝓕 P E :=
    (isSemimartingale_of_isLocalMartingale_and_linear hf).1 E hElm hEcad
  have hLξsemi : IsSemimartingale 𝓕 P (L ξ) := isSemimartingale_of_isSignedCompensator hf hLsc
  have hGξsemi : IsSemimartingale 𝓕 P Gξ := isSemimartingale_of_isSignedCompensator hf hGsc
  have hLνsemi : IsSemimartingale 𝓕 P Lν :=
    (isSemimartingale_of_isLocalMartingale_and_linear hf).2.1 Lν
      (adapted_of_isPredictableProcess hf hLsc.isPredictableProcess) hLνcad hLν_fv
  have hGνsemi : IsSemimartingale 𝓕 P Gν :=
    (isSemimartingale_of_isLocalMartingale_and_linear hf).2.1 Gν
      (adapted_of_isPredictableProcess hf hGsc.isPredictableProcess) hGνcad hGν_fv
  let T1 : ℝ≥0 → Ω → ℝ := fun t ω => ∑' s : Set.Iic t,
    pathJump (fun u ↦ Lν u ω) (s : ℝ≥0) * pathJump (fun u ↦ E u ω) (s : ℝ≥0)
  let T2 : ℝ≥0 → Ω → ℝ := fun t ω => ∑' s : Set.Iic t,
    pathJump (fun u ↦ Gν u ω) (s : ℝ≥0) * pathJump (fun u ↦ D u ω) (s : ℝ≥0)
  let R : ℝ≥0 → Ω → ℝ := fun t ω => ∑' s : Set.Iic t,
    pathJump (fun u ↦ Lν u ω) (s : ℝ≥0) * pathJump (fun u ↦ Gν u ω) (s : ℝ≥0)
  have hH_tsum : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Hξ t ω = ∑' s : Set.Iic t,
        pathJump (fun u ↦ (L ξ) u ω) (s : ℝ≥0) * pathJump (fun u ↦ Gξ u ω) (s : ℝ≥0) :=
    @markedIntegral_mul_eq_tsum_pathJump_mul d Ω m P ξ hc.source hp f g hm hb ⟨b', hf'⟩ hgm ⟨c', hg'⟩
      (fun ω t => hLjump ξ (by simp) ω t) (fun ω t => hGjump ξ (by simp) ω t)
  have hLξ_Gξ : IsOptionalCovariation 𝓕 P (L ξ) Gξ Hξ :=
    isOptionalCovariation_markedIntegral_mul hf hLξsemi hGξsemi
      hGliv.hasLocallyFiniteVariation hH_tsum
  obtain ⟨hT1_cov, hT1_lm⟩ :=
    isOptionalCovariation_tsum_of_predictable_finiteVariation hf hLsc.isPredictableProcess
      hLνcad hLν_fv hEsemi
  have hT1_lm' : IsLocalMartingale 𝓕 P T1 := hT1_lm hElm
  obtain ⟨hT2_cov, hT2_lm⟩ :=
    isOptionalCovariation_tsum_of_predictable_finiteVariation hf hGsc.isPredictableProcess
      hGνcad hGν_fv hDsemi
  have hT2_lm' : IsLocalMartingale 𝓕 P T2 := hT2_lm hDlm
  have hR_cov_LGν : IsOptionalCovariation 𝓕 P Lν Gν R :=
    (isOptionalCovariation_tsum_of_predictable_finiteVariation hf hLsc.isPredictableProcess
      hLνcad hLν_fv hGνsemi).1
  have hLξ_Gν : IsOptionalCovariation 𝓕 P (L ξ) Gν (fun t ω => R t ω + T2 t ω) := by
    have hlin := isOptionalCovariation_linear hf hR_cov_LGν
      (isOptionalCovariation_comm.1 hT2_cov) 1 1
    have hEqX : Indistinguishable P (fun t ω => 1 * Lν t ω + 1 * D t ω) (L ξ) := by
      refine .of_forall fun ω t => ?_
      simp only [D, Lν]
      ring
    have hEqC : Indistinguishable P (fun t ω => 1 * R t ω + 1 * T2 t ω)
        (fun t ω => R t ω + T2 t ω) := by
      refine .of_forall fun ω t => ?_
      ring
    exact IsOptionalCovariation.congr hf hlin hEqX (.refl P Gν) hEqC
  have hLν_Gξ : IsOptionalCovariation 𝓕 P Lν Gξ (fun t ω => R t ω + T1 t ω) := by
    have hlin := isOptionalCovariation_linear hf (isOptionalCovariation_comm.1 hR_cov_LGν)
      (isOptionalCovariation_comm.1 hT1_cov) 1 1
    have hEqX : Indistinguishable P (fun t ω => 1 * Gν t ω + 1 * E t ω) Gξ := by
      refine .of_forall fun ω t => ?_
      simp only [E, Gν, Gξ]
      ring
    have hEqC : Indistinguishable P (fun t ω => 1 * R t ω + 1 * T1 t ω)
        (fun t ω => R t ω + T1 t ω) := by
      refine .of_forall fun ω t => ?_
      ring
    have hGξ_Lν := IsOptionalCovariation.congr hf hlin hEqX (.refl P Lν) hEqC
    exact isOptionalCovariation_comm.1 hGξ_Lν
  have hLξ_E : IsOptionalCovariation 𝓕 P (L ξ) E
      (fun t ω => Hξ t ω - (R t ω + T2 t ω)) := by
    have hlin := isOptionalCovariation_linear hf (isOptionalCovariation_comm.1 hLξ_Gξ)
      (isOptionalCovariation_comm.1 hLξ_Gν) 1 (-1)
    have hEqX : Indistinguishable P (fun t ω => 1 * Gξ t ω + (-1) * Gν t ω) E := by
      refine .of_forall fun ω t => ?_
      simp only [E, Gν, Gξ]
      ring
    have hEqC : Indistinguishable P (fun t ω => 1 * Hξ t ω + (-1) * (R t ω + T2 t ω))
        (fun t ω => Hξ t ω - (R t ω + T2 t ω)) := by
      refine .of_forall fun ω t => ?_
      ring
    have hGξ_E := IsOptionalCovariation.congr hf hlin hEqX (.refl P (L ξ)) hEqC
    exact isOptionalCovariation_comm.1 hGξ_E
  let C' : ℝ≥0 → Ω → ℝ := fun t ω => (Hξ t ω - (R t ω + T2 t ω)) - T1 t ω
  have hC'_cov : IsOptionalCovariation 𝓕 P D E C' := by
    have hlin := isOptionalCovariation_linear hf hLξ_E hT1_cov 1 (-1)
    have hEqX : Indistinguishable P (fun t ω => 1 * L ξ t ω + (-1) * Lν t ω) D := by
      refine .of_forall fun ω t => ?_
      simp only [D, Lν]
      ring
    have hEqC : Indistinguishable P
        (fun t ω => 1 * (Hξ t ω - (R t ω + T2 t ω)) + (-1) * T1 t ω) C' := by
      refine .of_forall fun ω t => ?_
      simp only [C']
      ring
    exact IsOptionalCovariation.congr hf hlin hEqX (.refl P E) hEqC
  let Q : ℝ≥0 → Ω → ℝ := fun t ω => Hν t ω - R t ω
  have hν_le : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (ν ω).marksOver {t} Set.univ ≤ 1 := by
    filter_upwards [(Kallenberg.Internal.Semimartingales.AtomLevels.times hf hc hp).2] with ω hω t
    simpa [marksOver_singleton_univ] using hω t
  have hLν_jump_bound : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, |pathJump (fun u ↦ Lν u ω) s| ≤ b' := by
    filter_upwards [hν_le] with ω hω s
    exact abs_pathJump_markedIntegral_le hb' hf' (hω s) (hLjump ν (by simp) ω s)
  have hΔLν_lbp : IsLocallyBoundedPredictable 𝓕 P (fun t ω ↦ pathJump (fun s ↦ Lν s ω) t) :=
    isLocallyBoundedPredictable_pathJump hf hLsc.isPredictableProcess hLνcad
  have hR_fvi := tsum_pathJump_eq_finiteVariationIntegral hLνcad hGνcad hGν_fv hΔLν_lbp
  have hR_reg := finiteVariationIntegral_regular_of_isLocallyBoundedPredictable hf
    (adapted_of_isPredictableProcess hf hGsc.isPredictableProcess) hGνcad hGν_fv hΔLν_lbp
  have hR_cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ R t ω := by
    filter_upwards [hR_reg.2.1, hR_fvi] with ω hc hEq
    have hfun : (fun t => R t ω) =
        fun t => finiteVariationIntegral (fun t ω => pathJump (fun s ↦ Lν s ω) t) Gν t ω :=
      funext fun t => hEq t
    rwa [hfun]
  have hR_zero : ∀ᵐ ω ∂P, R 0 ω = 0 := by
    filter_upwards [hR_fvi] with ω hEq
    have hEq0 : R 0 ω = finiteVariationIntegral (fun t ω => pathJump (fun s ↦ Lν s ω) t) Gν 0 ω :=
      hEq 0
    rw [hEq0, hR_reg.2.2.1 ω]
  have hVint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ∫⁻ s in Set.Ioc 0 t, ‖pathJump (fun s ↦ Lν s ω) s‖ₑ
        ∂pathVariationMeasure (fun s ↦ Gν s ω) < ∞ := by
    filter_upwards [ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hΔLν_lbp,
      hGνcad, hGν_fv] with ω hInt hGc hGv t
    exact hasFiniteIntegral_iff_enorm.mp (hInt _ hGv hGc.isRightContinuous t).2
  have hR_pred_fvi := isPredictableProcess_finiteVariationIntegral hf hGνcad hGν_fv
    hGsc.isPredictableProcess hΔLν_lbp.isPredictableProcess hVint
  have hR_pred : IsPredictableProcess 𝓕 P R :=
    isPredictableProcess_congr hR_pred_fvi hR_fvi.symm
  have hR_liv : HasLocallyIntegrableVariation 𝓕 P R :=
    hasLocallyIntegrableVariation_tsum_of_bounded_jumps hGνcad hGν_fv
      hGsc.hasLocallyIntegrableVariation hb' hLν_jump_bound
  have hQ_pred : IsPredictableProcess 𝓕 P Q :=
    Kallenberg.Internal.Semimartingales.isPredictableProcess_sub hHsc.isPredictableProcess hR_pred
  have hQ_cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Q t ω := by
    filter_upwards [hHνcad, hR_cad] with ω h1 h2
    exact h1.fun_sub h2
  have hQ_zero : ∀ᵐ ω ∂P, Q 0 ω = 0 := by
    filter_upwards [hHsc.zero, hR_zero] with ω h1 h2
    simp only [Q]
    rw [h2, sub_zero]
    exact h1
  have hnegR_liv : HasLocallyIntegrableVariation 𝓕 P (fun t ω => -R t ω) := by
    obtain ⟨hfv, τ, hτ, hint⟩ := hR_liv
    refine ⟨?_, τ, hτ, fun n => ?_⟩
    · filter_upwards [hfv] with ω hω
      intro a b ha hb
      have h := hω a b ha hb
      have hneg : eVariationOn (fun t => -R t ω) (Set.univ ∩ Set.Icc a b) =
          eVariationOn (fun t => R t ω) (Set.univ ∩ Set.Icc a b) := by
        have hfun : (fun t => -R t ω) = -(fun t => R t ω) := rfl
        rw [hfun]
        exact Kallenberg.Internal.Measure.eVariationOn_neg (fun t => R t ω) _
      unfold BoundedVariationOn at h ⊢
      rwa [hneg]
    · have heq : (fun ω => eVariationOn (fun t ↦ stoppedProcess (fun t ω ↦ -R t ω) (τ n) t ω) Set.univ) =
          fun ω => eVariationOn (fun t ↦ stoppedProcess R (τ n) t ω) Set.univ := by
        funext ω
        have hfun : (fun t ↦ stoppedProcess (fun t ω ↦ -R t ω) (τ n) t ω) =
            -(fun t ↦ stoppedProcess R (τ n) t ω) := by
          funext t
          rfl
        rw [hfun]
        exact Kallenberg.Internal.Measure.eVariationOn_neg
          (fun t ↦ stoppedProcess R (τ n) t ω) Set.univ
      rw [heq]
      exact hint n
  have hQ_liv_add : HasLocallyIntegrableVariation 𝓕 P (fun t ω => Hν t ω + (-R t ω)) :=
    hasLocallyIntegrableVariation_add_of_adapted hf
      (adapted_of_isPredictableProcess hf hHsc.isPredictableProcess)
      (hHνcad.mono fun ω h => h.isRightContinuous)
      hHsc.hasLocallyIntegrableVariation hnegR_liv
  have hQ_liv : HasLocallyIntegrableVariation 𝓕 P Q :=
    hasLocallyIntegrableVariation_congr hQ_liv_add (.of_forall fun ω t => by
      simp only [Q, Hν]
      ring)
  have hT1_cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ T1 t ω :=
    (exists_isOptionalCovariation_and_unique hf hLνsemi hEsemi).2.2 T1 hT1_cov |>.2.1
  have hT2_cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ T2 t ω :=
    (exists_isOptionalCovariation_and_unique hf hGνsemi hDsemi).2.2 T2 hT2_cov |>.2.1
  have hHdiff_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t => Hξ t ω - Hν t ω := by
    filter_upwards [hHsc.isCadlag, hHνcad] with ω h1 h2
    exact (h1.fun_sub h2).isRightContinuous
  have hT1_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t => T1 t ω :=
    hT1_cad.mono fun ω h => h.isRightContinuous
  have hT2_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t => T2 t ω :=
    hT2_cad.mono fun ω h => h.isRightContinuous
  have hdiff_lm : IsLocalMartingale 𝓕 P (fun t ω => (Hξ t ω - Hν t ω) - T1 t ω) :=
    IsLocalMartingale.sub hf hHsc.isLocalMartingale hT1_lm' hHdiff_rc hT1_rc
  have hdiff_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t => (Hξ t ω - Hν t ω) - T1 t ω := by
    filter_upwards [hHdiff_rc, hT1_rc] with ω h1 h2
    exact h1.fun_sub h2
  have hdiff2_lm : IsLocalMartingale 𝓕 P
      (fun t ω => ((Hξ t ω - Hν t ω) - T1 t ω) - T2 t ω) :=
    IsLocalMartingale.sub hf hdiff_lm hT2_lm' hdiff_rc hT2_rc
  have hCQ_eq : Indistinguishable P
      (fun t ω => ((Hξ t ω - Hν t ω) - T1 t ω) - T2 t ω)
      (fun t ω => C' t ω - Q t ω) := by
    refine .of_forall fun ω t => ?_
    simp only [C', Q]
    ring
  have hCQ_lm : IsLocalMartingale 𝓕 P (fun t ω => C' t ω - Q t ω) :=
    IsLocalMartingale.congr_indistinguishable hf hdiff2_lm hCQ_eq
  have hC'_cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ C' t ω :=
    (exists_isOptionalCovariation_and_unique hf hDsemi hEsemi).2.2 C' hC'_cov |>.2.1
  have hC'_sc : IsSignedCompensator 𝓕 P C' Q :=
    { isCadlag := hC'_cad
      isPredictableProcess := hQ_pred
      isCadlag_compensator := hQ_cad
      zero := hQ_zero
      hasLocallyIntegrableVariation := hQ_liv
      isLocalMartingale := hCQ_lm }
  have hiff := isPredictableCovariation_iff_isSignedCompensator hf hDlm hElm hC'_cov Q
  exact hiff.mpr hC'_sc

/-- [kallenberg2021], Theorem 16.20: the compensated marked integral of a bounded function of the
mark is a local `L²`-martingale, its predictable covariation is given by the compensated marked
integral of the product minus the compensator of the jump-product sum, and the stopped maximal
square estimate holds. -/
theorem bracket {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {d : ℕ}
    {ξ ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hf : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ν) (hp : IsMarkedPointProcess ξ P)
    {f : JumpVector (EuclideanSpace ℝ (Fin d)) → ℝ} (hm : Measurable f)
    (hb : Bornology.IsBounded (Function.support f)) {b : ℝ} (h : ∀ z, |f z| ≤ b) :
    let L := fun (μ : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) ↦
      markedIntegral (fun _ _ z ↦ f z) μ
    let D := fun t ω ↦ L ξ t ω - L ν t ω
    IsLocalL2Martingale 𝓕 P D ∧
      (∀ g : JumpVector (EuclideanSpace ℝ (Fin d)) → ℝ, Measurable g →
        Bornology.IsBounded (Function.support g) → (∃ c, ∀ z, |g z| ≤ c) →
        let G := fun (μ : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) ↦
          markedIntegral (fun _ _ z ↦ g z) μ
        IsPredictableCovariation 𝓕 P D (fun t ω ↦ G ξ t ω - G ν t ω)
          (fun t ω ↦ markedIntegral (fun _ _ z ↦ f z * g z) ν t ω -
            ∑' s : Set.Iic t, pathJump (fun u ↦ L ν u ω) s.val * pathJump (fun u ↦ G ν u ω) s.val)) ∧
      ∀ τ, IsStoppingTime 𝓕 τ → ∀ r : ℝ,
        (∀ z, ‖f z‖ₑ ^ 2 ≤ if ‖z.val‖ ≤ r then ‖z.val‖ₑ ^ 2 else 0) →
        (∫⁻ ω, energy (ξ ω) r (τ ω) ∂P) < ∞ →
        IsL2BoundedMartingale 𝓕 P (stoppedProcess D τ) ∧
          (∫⁻ ω, totalSup (stoppedProcess D τ) ω ^ 2 ∂P) ≤ 4 * ∫⁻ ω, energy (ξ ω) r (τ ω) ∂P := by
  intro L D
  refine ⟨?_, ?_, ?_⟩
  · exact isLocalL2Martingale_markedIntegral_diff hf hc hp hm hb h
  · intro g hgm hgb hgbnd G
    exact predictableCovariation_bracket hf hc hp hm hb h g hgm hgb hgbnd
  · intro τ hτ r hfr hE
    have h := stopped_bracket_l2_bound hf hc hp hm hb h hτ hfr hE
    simpa only [L, D] using h

end

end Kallenberg.Internal.Semimartingales.ShellBracket
