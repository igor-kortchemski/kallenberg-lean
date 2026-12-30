/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions
public import Kallenberg.Internal.VagueConvergence.LaplaceConvergence
public import Kallenberg.Internal.VagueConvergence.ConvergenceInLawCriteria
public import Kallenberg.Internal.VagueConvergence.VagueTopologyCharacterization
public import Kallenberg.Internal.PointProcesses.MixedPoissonBase
public import Kallenberg.PointProcesses.DefinitionChecks
public import Kallenberg.PointProcesses.LaplaceTransforms

/-! # Auxiliary results: continuity of the Cox transform, with a given limit

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.CoxContinuity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.VagueConvergence

private lemma ofReal_oneSubExpNeg_eq_toNNReal (x : ℝ≥0) :
    ENNReal.ofReal (1 - ENNReal.expNeg (x : ℝ≥0∞)) =
      (Real.toNNReal (1 - Real.exp (-(x : ℝ))) : ℝ≥0∞) := by
  rw [ENNReal.expNeg_coe, ← ENNReal.ofNNReal_toNNReal]

/-- If `f` and `g` are test functions, then `s ↦ (1 - e^{-f(s)}) + g(s)` (with values in `ℝ≥0`) is a
test function. -/
theorem isVagueTestFunction_oneSubExpNeg_add {S : Type*} [TopologicalSpace S] [Bornology S]
    {f g : S → ℝ≥0} (hf : IsVagueTestFunction f) (hg : IsVagueTestFunction g) :
    IsVagueTestFunction (fun s ↦ Real.toNNReal (1 - Real.exp (-(f s : ℝ))) + g s) where
  continuous := by
    have h1 : Continuous fun s : S ↦ Real.exp (-(f s : ℝ)) :=
      Real.continuous_exp.comp (continuous_neg.comp (continuous_subtype_val.comp hf.continuous))
    have h2 : Continuous fun s : S ↦ Real.toNNReal (1 - Real.exp (-(f s : ℝ))) :=
      continuous_real_toNNReal.comp (continuous_const.sub h1)
    exact h2.add hg.continuous
  exists_le := by
    obtain ⟨C, hC⟩ := hg.exists_le
    refine ⟨1 + C, fun s ↦ ?_⟩
    have hle : Real.toNNReal (1 - Real.exp (-(f s : ℝ))) ≤ 1 := by
      rw [Real.toNNReal_le_one]
      linarith [Real.exp_pos (-(f s : ℝ))]
    exact add_le_add hle (hC s)
  isBounded_support := by
    have hsub : Function.support (fun s ↦ Real.toNNReal (1 - Real.exp (-(f s : ℝ))) + g s) ⊆
        Function.support f ∪ Function.support g := by
      intro s hs
      by_contra hnot
      have hf0 : f s = 0 := by
        by_contra hne
        exact hnot (Or.inl hne)
      have hg0 : g s = 0 := by
        by_contra hne
        exact hnot (Or.inr hne)
      apply hs
      simp [hf0, hg0]
    exact (hf.isBounded_support.union hg.isBounded_support).subset hsub

/-- If `ξ` is a Cox process directed by `η`, then for test functions `f` and `g` on `S`,
`E e^{-ξ f - η g} = E e^{-η (1 - e^{-f} + g)}`. -/
theorem integral_expNeg_add_of_isCoxProcess {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [Bornology S] [LocalizedSpace S] {ξ η : Ω → Measure S} (hξ : IsCoxProcess ξ η P)
    {f g : S → ℝ≥0} (hf : IsVagueTestFunction f) (hg : IsVagueTestFunction g) :
    ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω + ∫⁻ s, (g s : ℝ≥0∞) ∂η ω) ∂P =
      ∫ ω, ENNReal.expNeg (∫⁻ s,
        ((Real.toNNReal (1 - Real.exp (-(f s : ℝ))) + g s : ℝ≥0) : ℝ≥0∞) ∂η ω) ∂P := by
  classical
  let φ : S → ℝ≥0 := fun s ↦ Real.toNNReal (1 - Real.exp (-(f s : ℝ))) + g s
  have hf_meas : Measurable fun s : S ↦ (f s : ℝ≥0∞) :=
    hf.continuous.measurable.coe_nnreal_ennreal
  have hg_meas : Measurable fun s : S ↦ (g s : ℝ≥0∞) :=
    hg.continuous.measurable.coe_nnreal_ennreal
  have hψ_meas : Measurable fun s : S ↦
      ENNReal.ofReal (1 - ENNReal.expNeg ((f s : ℝ≥0) : ℝ≥0∞)) :=
    ENNReal.continuous_ofReal.measurable.comp
      (measurable_const.sub (Kallenberg.Internal.PointProcesses.measurable_expNeg.comp hf_meas))
  let F : Ω → ℝ := fun ω ↦ ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω)
  let G : Ω → ℝ := fun ω ↦
    ENNReal.expNeg (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg ((f s : ℝ≥0) : ℝ≥0∞)) ∂η ω)
  let W : Ω → ℝ := fun ω ↦ ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂η ω)
  let H : Ω → ℝ := fun ω ↦ ENNReal.expNeg (∫⁻ s, (φ s : ℝ≥0∞) ∂η ω)
  have hF_meas : Measurable F :=
    Kallenberg.Internal.PointProcesses.measurable_expNeg.comp
      ((Measure.measurable_lintegral hf_meas).comp hξ.measurable)
  have hW_meas : Measurable W :=
    Kallenberg.Internal.PointProcesses.measurable_expNeg.comp
      ((Measure.measurable_lintegral hg_meas).comp hξ.directing.measurable)
  have hF_int : Integrable F P :=
    Kallenberg.Internal.PointProcesses.integrable_of_abs_le 1 hF_meas fun ω ↦ by
      rw [abs_of_nonneg (Kallenberg.Internal.PointProcesses.expNeg_nonneg _)]
      exact Kallenberg.Internal.PointProcesses.expNeg_le_one _
  have hW_int : Integrable W P :=
    Kallenberg.Internal.PointProcesses.integrable_of_abs_le 1 hW_meas fun ω ↦ by
      rw [abs_of_nonneg (Kallenberg.Internal.PointProcesses.expNeg_nonneg _)]
      exact Kallenberg.Internal.PointProcesses.expNeg_le_one _
  have hFW_int : Integrable (fun ω ↦ F ω * W ω) P :=
    Kallenberg.Internal.PointProcesses.integrable_of_abs_le 1 (hF_meas.mul hW_meas) fun ω ↦ by
      rw [abs_mul, abs_of_nonneg (Kallenberg.Internal.PointProcesses.expNeg_nonneg _),
        abs_of_nonneg (Kallenberg.Internal.PointProcesses.expNeg_nonneg _)]
      calc F ω * W ω ≤ 1 * 1 := mul_le_mul (Kallenberg.Internal.PointProcesses.expNeg_le_one _)
            (Kallenberg.Internal.PointProcesses.expNeg_le_one _) (Kallenberg.Internal.PointProcesses.expNeg_nonneg _) zero_le_one
        _ = 1 := mul_one 1
  have hΦ : Measurable fun μ : Measure S ↦ ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂μ) :=
    Kallenberg.Internal.PointProcesses.measurable_expNeg.comp (Measure.measurable_lintegral hg_meas)
  have hWm : StronglyMeasurable[MeasurableSpace.comap η inferInstance] W := by
    change StronglyMeasurable[MeasurableSpace.comap η inferInstance]
      (fun ω ↦ ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂η ω))
    exact (hΦ.comp (comap_measurable η)).stronglyMeasurable
  have hcond := Kallenberg.Internal.PointProcesses.condExp_expNeg_of_isCoxProcess hξ hf_meas
  have hmain := Kallenberg.Internal.PointProcesses.integral_mul_of_condExp_eq
    hξ.directing.measurable.comap_le hF_int hFW_int hWm hcond
  calc
    ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω + ∫⁻ s, (g s : ℝ≥0∞) ∂η ω) ∂P
        = ∫ ω, F ω * W ω ∂P := by
            refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
            change ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω + ∫⁻ s, (g s : ℝ≥0∞) ∂η ω) =
              ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω) *
                ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂η ω)
            rw [ENNReal.expNeg_add]
    _ = ∫ ω, G ω * W ω ∂P := hmain
    _ = ∫ ω, H ω ∂P := by
            refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
            change ENNReal.expNeg (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg ((f s : ℝ≥0) : ℝ≥0∞)) ∂η ω) *
                ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂η ω) =
              ENNReal.expNeg (∫⁻ s, (φ s : ℝ≥0∞) ∂η ω)
            rw [← ENNReal.expNeg_add]
            congr 1
            rw [← lintegral_add_left hψ_meas]
            refine lintegral_congr fun s ↦ ?_
            change ENNReal.ofReal (1 - ENNReal.expNeg (f s : ℝ≥0∞)) + (g s : ℝ≥0∞) =
              ((Real.toNNReal (1 - Real.exp (-(f s : ℝ))) + g s : ℝ≥0) : ℝ≥0∞)
            rw [ofReal_oneSubExpNeg_eq_toNNReal, ENNReal.coe_add]

/-- The bound `-2 w ≤ log (1 - w)` for `0 ≤ w ≤ 1/2`. -/
private lemma neg_two_mul_le_log_one_sub {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1 / 2) :
    -2 * w ≤ Real.log (1 - w) := by
  have hpos : 0 < 1 - w := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have hinv_le : (1 - w)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    linarith
  have h1 : 1 - (1 - w)⁻¹ = -w * (1 - w)⁻¹ := by
    calc
      1 - (1 - w)⁻¹ = (1 - w) * (1 - w)⁻¹ - (1 - w)⁻¹ := by
        rw [mul_inv_cancel₀ (ne_of_gt hpos)]
      _ = -w * (1 - w)⁻¹ := by ring
  have h2 : -2 * w ≤ 1 - (1 - w)⁻¹ := by
    rw [h1]
    have hmul : w * (1 - w)⁻¹ ≤ w * 2 := mul_le_mul_of_nonneg_left hinv_le hw0
    nlinarith
  linarith

/-- For a test function `g ≤ 1/2`, the function `x ↦ Real.toNNReal (-Real.log (1 - g x))` is a test
function; it satisfies `1 - e^{-f} = g` and `f ≤ 2 g`. -/
theorem isVagueTestFunction_negLog_one_sub {S : Type*} [TopologicalSpace S] [Bornology S]
    {g : S → ℝ≥0} (hg : IsVagueTestFunction g) (hg_half : ∀ x, g x ≤ 1 / 2) :
    IsVagueTestFunction (fun x ↦ Real.toNNReal (-Real.log (1 - (g x : ℝ)))) ∧
      (∀ x, ENNReal.ofReal (1 - ENNReal.expNeg
        ((Real.toNNReal (-Real.log (1 - (g x : ℝ)))) : ℝ≥0∞)) = (g x : ℝ≥0∞)) ∧
      (∀ x, Real.toNNReal (-Real.log (1 - (g x : ℝ))) ≤ 2 * g x) := by
  have hpos : ∀ x, 0 < 1 - (g x : ℝ) := fun x ↦ by
    have h1 : (g x : ℝ) ≤ 1 / 2 := by exact_mod_cast hg_half x
    linarith
  have hle_two : ∀ x, -Real.log (1 - (g x : ℝ)) ≤ 2 * (g x : ℝ) := fun x ↦ by
    have h0 : 0 ≤ (g x : ℝ) := NNReal.coe_nonneg _
    have h1 : (g x : ℝ) ≤ 1 / 2 := by exact_mod_cast hg_half x
    have h := neg_two_mul_le_log_one_sub h0 h1
    linarith
  have hnonneg : ∀ x, 0 ≤ -Real.log (1 - (g x : ℝ)) := fun x ↦ by
    have h1 : 1 - (g x : ℝ) ≤ 1 := by linarith [NNReal.coe_nonneg (g x)]
    have h := Real.log_nonpos (hpos x).le h1
    linarith
  have hcont_log : Continuous fun x : S ↦ Real.log (1 - (g x : ℝ)) := by
    have hu : Continuous fun x : S ↦ 1 - (g x : ℝ) :=
      continuous_const.sub (continuous_subtype_val.comp hg.continuous)
    simpa [Function.comp_def] using
      Real.continuousOn_log.comp_continuous hu (fun x ↦ by simpa using (hpos x).ne')
  have hcont : Continuous fun x : S ↦ Real.toNNReal (-Real.log (1 - (g x : ℝ))) :=
    continuous_real_toNNReal.comp hcont_log.neg
  have hfg : ∀ x, ENNReal.ofReal (1 - ENNReal.expNeg
      ((Real.toNNReal (-Real.log (1 - (g x : ℝ)))) : ℝ≥0∞)) = (g x : ℝ≥0∞) := by
    intro x
    have hcoe : ((Real.toNNReal (-Real.log (1 - (g x : ℝ)))) : ℝ) =
        -Real.log (1 - (g x : ℝ)) := Real.coe_toNNReal _ (hnonneg x)
    have hexp : ENNReal.expNeg ((Real.toNNReal (-Real.log (1 - (g x : ℝ)))) : ℝ≥0∞) =
        1 - (g x : ℝ) := by
      rw [ENNReal.expNeg_coe, hcoe, neg_neg, Real.exp_log (hpos x)]
    rw [hexp, show 1 - (1 - (g x : ℝ)) = (g x : ℝ) by ring, ENNReal.ofReal_coe_nnreal]
  have hsupp : Function.support (fun x ↦ Real.toNNReal (-Real.log (1 - (g x : ℝ)))) ⊆
      Function.support g := by
    intro x hx
    by_contra hg0
    have hgx : g x = 0 := by simpa using hg0
    apply hx
    simp [hgx]
  refine ⟨⟨hcont, ?_, hg.isBounded_support.subset hsupp⟩, hfg, ?_⟩
  · refine ⟨1, fun x ↦ ?_⟩
    rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_one]
    have h1 : (g x : ℝ) ≤ 1 / 2 := by exact_mod_cast hg_half x
    have h2 : 2 * (g x : ℝ) ≤ 1 := by linarith
    linarith [hle_two x, h2]
  · intro x
    rw [Real.toNNReal_le_iff_le_coe]
    exact hle_two x

section CoxContinuity

variable {S : Type u} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*}
  {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξ η : ∀ n, Ω n → Measure S} {ζ θ : Ω' → Measure S}

/-- [kallenberg2021], Theorem 23.21, for Cox processes with a given limit: let `ξ_n` be a Cox
process directed by `η_n`, and `ζ` a Cox process directed by `θ`. Then `ξ_n → ζ` in distribution for
the vague topology iff `η_n → θ`, and in that case `(ξ_n, η_n) → (ζ, θ)` jointly. -/
theorem tendstoInLawVague_iff_and_pair_of_isCoxProcess (hξ : ∀ n, IsCoxProcess (ξ n) (η n) (P n))
    (hζ : IsCoxProcess ζ θ P') :
    (TendstoInLawVague ξ atTop ζ P P' ↔ TendstoInLawVague η atTop θ P P') ∧
      (TendstoInLawVague η atTop θ P P' → TendstoInLawVaguePair ξ η atTop ζ θ P P') := by
  classical
  have hξrm : ∀ n, IsRandomMeasure (ξ n) (P n) := fun n ↦
    (Kallenberg.Internal.PointProcesses.isPointProcess_of_isCoxProcess (hξ n)).toIsRandomMeasure
  have hηrm : ∀ n, IsRandomMeasure (η n) (P n) := fun n ↦ (hξ n).directing
  have hζrm : IsRandomMeasure ζ P' :=
    (Kallenberg.Internal.PointProcesses.isPointProcess_of_isCoxProcess hζ).toIsRandomMeasure
  have hθrm : IsRandomMeasure θ P' := hζ.directing
  have hlap_of : ∀ {ξ' : ∀ n, Ω n → Measure S} {ζ' : Ω' → Measure S},
      (∀ n, IsRandomMeasure (ξ' n) (P n)) → IsRandomMeasure ζ' P' →
      TendstoInLawVague ξ' atTop ζ' P P' →
      ∀ {h : S → ℝ≥0}, IsVagueTestFunction h →
      Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, (h s : ℝ≥0∞) ∂ξ' n ω) ∂P n) atTop
        (𝓝 (∫ ω, ENNReal.expNeg (∫⁻ s, (h s : ℝ≥0∞) ∂ζ' ω) ∂P')) := by
    intro ξ' ζ' hξ' hζ' hconv h hh
    exact tendsto_integral_expNeg_of_tendstoInLaw
      (tendstoInLaw_lintegral_of_tendstoInLawVague hξ' hζ' hconv hh)
  have hpair_of : TendstoInLawVague η atTop θ P P' → TendstoInLawVaguePair ξ η atTop ζ θ P P' := by
    intro hηθ
    refine tendstoInLawVaguePair_of_laplace hξrm hηrm hζrm hθrm one_pos ?_
    intro f g hf hg _ _
    let h : S → ℝ≥0 := fun s ↦ Real.toNNReal (1 - Real.exp (-(f s : ℝ))) + g s
    have hh : IsVagueTestFunction h := isVagueTestFunction_oneSubExpNeg_add hf hg
    have hseq : ∀ n, ∫ ω, ENNReal.expNeg
        (∫⁻ s, (f s : ℝ≥0∞) ∂ξ n ω + ∫⁻ s, (g s : ℝ≥0∞) ∂η n ω) ∂P n =
        ∫ ω, ENNReal.expNeg (∫⁻ s, (h s : ℝ≥0∞) ∂η n ω) ∂P n := fun n ↦
      integral_expNeg_add_of_isCoxProcess (hξ n) hf hg
    have hlim : ∫ ω, ENNReal.expNeg
        (∫⁻ s, (f s : ℝ≥0∞) ∂ζ ω + ∫⁻ s, (g s : ℝ≥0∞) ∂θ ω) ∂P' =
        ∫ ω, ENNReal.expNeg (∫⁻ s, (h s : ℝ≥0∞) ∂θ ω) ∂P' :=
      integral_expNeg_add_of_isCoxProcess hζ hf hg
    simp_rw [hseq, hlim]
    exact hlap_of hηrm hθrm hηθ hh
  refine ⟨⟨?_, ?_⟩, hpair_of⟩
  · intro hξζ
    refine tendstoInLawVague_of_laplace hηrm hθrm (c := 1 / 2) (by norm_num) ?_
    intro g hg hg_half
    let f : S → ℝ≥0 := fun x ↦ Real.toNNReal (-Real.log (1 - (g x : ℝ)))
    have hI := isVagueTestFunction_negLog_one_sub hg hg_half
    have hf_test : IsVagueTestFunction f := by
      change IsVagueTestFunction (fun x ↦ Real.toNNReal (-Real.log (1 - (g x : ℝ))))
      exact hI.1
    have hf_eq : ∀ x, Real.toNNReal (1 - Real.exp (-(f x : ℝ))) = g x := by
      intro x
      have h := hI.2.1 x
      rw [ENNReal.expNeg_coe, ← ENNReal.ofNNReal_toNNReal] at h
      exact ENNReal.coe_inj.mp h
    have hEq_n : ∀ n, ∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂η n ω) ∂P n =
        ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ n ω) ∂P n := by
      intro n
      have hT := integral_expNeg_add_of_isCoxProcess (hξ n) hf_test
        (isVagueTestFunction_zero (S := S))
      simpa [hf_eq] using hT.symm
    have hEq_lim : ∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂θ ω) ∂P' =
        ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ζ ω) ∂P' := by
      have hT := integral_expNeg_add_of_isCoxProcess hζ hf_test
        (isVagueTestFunction_zero (S := S))
      simpa [hf_eq] using hT.symm
    rw [show (fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂η n ω) ∂P n) =
          fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ n ω) ∂P n from funext hEq_n]
    rw [hEq_lim]
    exact hlap_of hξrm hζrm hξζ hf_test
  · intro hηθ
    have hpair := hpair_of hηθ
    simpa [TendstoInLawVague] using tendstoInLaw_comp continuous_fst hpair

end CoxContinuity

end Kallenberg.Internal.VagueConvergence
