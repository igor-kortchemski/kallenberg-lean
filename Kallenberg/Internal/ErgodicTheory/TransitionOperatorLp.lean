/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsContractions
public import Kallenberg.Internal.ErgodicTheory.InvariantKernelLpContractions
public import Kallenberg.Internal.ErgodicTheory.MarkovPathExpectations
public import Kallenberg.Internal.ErgodicTheory.LpContractionChecks

/-! # Auxiliary results

[kallenberg2021], 26.1: transition operators on all L^p, and the shift of the path space.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.TransitionContractions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

section TransitionLpExistence

variable {S : Type*} [MeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S}

/-- For an invariant `ν` and a function in `L¹(ν)`, the function is integrable
for `κ x` for `ν`-almost every `x`. -/
private theorem ae_integrable_of_eLpNorm_one_lt_top {κ : Kernel S S} {ν : Measure S}
    (hν : κ.Invariant ν) {f : S → ℝ} (hf : AEStronglyMeasurable f ν) (hfin : eLpNorm f 1 ν < ∞) :
    ∀ᵐ x ∂ν, Integrable f (κ x) := by
  have hf_ae : ∀ᵐ x ∂ν, AEStronglyMeasurable f (κ x) := by
    have h_ae : ∀ᵐ x ∂ν, f =ᵐ[κ x] hf.mk f := ae_ae_of_invariant hν hf.ae_eq_mk
    filter_upwards [h_ae] with x hx
    have hx' : hf.mk f =ᵐ[κ x] f := hx.symm
    exact hf.stronglyMeasurable_mk.aestronglyMeasurable.congr hx'
  let F : S → ℝ≥0∞ := fun x => ∫⁻ y, ‖f y‖ₑ ∂κ x
  let Fmk : S → ℝ≥0∞ := fun x => ∫⁻ y, ‖(hf.mk f) y‖ₑ ∂κ x
  have hFmk_meas : Measurable Fmk := hf.stronglyMeasurable_mk.enorm.lintegral_kernel
  have hF_eq : F =ᵐ[ν] Fmk := by
    filter_upwards [ae_ae_of_invariant hν hf.ae_eq_mk] with x hx
    exact lintegral_congr_ae (hx.mono fun y hy => congrArg (fun z => ‖z‖ₑ) hy)
  have hF_meas : AEMeasurable F ν := hFmk_meas.aemeasurable.congr hF_eq.symm
  have hg_meas : AEMeasurable (fun y => ‖f y‖ₑ) (ν.bind κ) := by
    rw [hν]
    exact hf.enorm
  have hbind : ∫⁻ x, F x ∂ν = ∫⁻ y, ‖f y‖ₑ ∂ν := by
    calc
      ∫⁻ x, F x ∂ν = ∫⁻ y, ‖f y‖ₑ ∂ν.bind κ :=
        (Measure.lintegral_bind (m := ν) (μ := κ) (f := fun y => ‖f y‖ₑ)
          (Kernel.aemeasurable κ) hg_meas).symm
      _ = ∫⁻ y, ‖f y‖ₑ ∂ν := congrArg (fun m : Measure S => ∫⁻ y, ‖f y‖ₑ ∂m) hν
  have hF_lt : ∀ᵐ x ∂ν, F x < ∞ := by
    refine ae_lt_top' hF_meas ?_
    rw [hbind, ← eLpNorm_one_eq_lintegral_enorm hf]
    exact hfin.ne
  filter_upwards [hf_ae, hF_lt] with x hx hx_fin
  exact ⟨hx, hx_fin⟩

/-- For an invariant measure `ν` and a function in `L^p(ν)` with `1 ≤ p`, the function is
integrable for `κ x` for `ν`-almost every `x`. -/
private theorem ae_integrable_of_memLp {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S}
    (hν : κ.Invariant ν) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : S → ℝ} (hf : MemLp f p ν) :
    ∀ᵐ x ∂ν, Integrable f (κ x) := by
  have h_asm : ∀ᵐ x ∂ν, AEStronglyMeasurable f (κ x) := by
    have h_ae : ∀ᵐ x ∂ν, f =ᵐ[κ x] hf.aestronglyMeasurable.mk f :=
      ae_ae_of_invariant hν hf.aestronglyMeasurable.ae_eq_mk
    filter_upwards [h_ae] with x hx
    have hx' : hf.aestronglyMeasurable.mk f =ᵐ[κ x] f := hx.symm
    exact hf.aestronglyMeasurable.stronglyMeasurable_mk.aestronglyMeasurable.congr hx'
  by_cases hp_top : p = ∞
  · subst p
    let C : ℝ := (eLpNorm f ∞ ν).toReal
    have hae_f : ∀ᵐ y ∂ν, ‖f y‖ ≤ C := by
      filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := ν)] with y hy
      rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hy
      have hy' : ‖f y‖ₑ ≤ ENNReal.ofReal C := by
        simpa [C, ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne] using hy
      have hy2 : (‖f y‖ₑ).toReal ≤ (ENNReal.ofReal C).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hy'
      rwa [toReal_enorm, ENNReal.toReal_ofReal (ENNReal.toReal_nonneg (a := eLpNorm f ∞ ν))] at hy2
    have hk_ae : ∀ᵐ x ∂ν, ∀ᵐ y ∂κ x, ‖f y‖ ≤ C := ae_ae_of_invariant hν hae_f
    filter_upwards [hk_ae, h_asm] with x hx_bound hx_asm
    exact memLp_one_iff_integrable.mp (MemLp.of_bound hx_asm C hx_bound)
  · have hp0 : p ≠ 0 := by
      exact ne_of_gt (lt_of_lt_of_le (zero_lt_one : (0 : ℝ≥0∞) < 1) hp)
    have hnr : MemLp (fun y => ‖f y‖ ^ p.toReal) 1 ν :=
      hf.norm_rpow hp0 hp_top
    have hint_rpow : ∀ᵐ x ∂ν, Integrable (fun y => ‖f y‖ ^ p.toReal) (κ x) :=
      ae_integrable_of_eLpNorm_one_lt_top hν hnr.aestronglyMeasurable hnr.eLpNorm_lt_top
    have h_mem : ∀ᵐ x ∂ν, MemLp f p (κ x) := by
      filter_upwards [hint_rpow, h_asm] with x hx_int hx_asm
      exact (integrable_norm_rpow_iff hx_asm hp0 hp_top).mp hx_int
    filter_upwards [h_mem] with x hx_mem
    exact MemLp.integrable hp hx_mem

/-- The transition operator maps `L^p(ν)` into `L^p(ν)` when `ν` is invariant. -/
private theorem memLp_transitionOp {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S}
    (hν : κ.Invariant ν) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Lp ℝ p ν) :
    MemLp (κ.transitionOp (f : S → ℝ)) p ν := by
  rw [memLp_iff]
  exact (eLpNorm_transitionOp_le hν (Fact.out : 1 ≤ p) (Lp.aestronglyMeasurable f)).trans_lt
    (Lp.eLpNorm_lt_top f)

/-- The transition operator as a map on `L^p(ν)`. -/
private noncomputable def transitionOpToLp {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S}
    (hν : κ.Invariant ν) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Lp ℝ p ν) : Lp ℝ p ν :=
  (memLp_transitionOp hν p f).toLp (κ.transitionOp (f : S → ℝ))

/-- The transition operator as a linear map on `L^p(ν)`. -/
private noncomputable def transitionOpLpₗ {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S}
    (hν : κ.Invariant ν) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p ν →ₗ[ℝ] Lp ℝ p ν where
  toFun := transitionOpToLp hν p
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_transitionOp hν p (f + g)),
      MemLp.coeFn_toLp (memLp_transitionOp hν p f),
      MemLp.coeFn_toLp (memLp_transitionOp hν p g),
      Lp.coeFn_add (transitionOpToLp hν p f) (transitionOpToLp hν p g),
      ae_integrable_of_memLp hν (Fact.out : 1 ≤ p) (Lp.memLp f),
      ae_integrable_of_memLp hν (Fact.out : 1 ≤ p) (Lp.memLp g),
      ae_ae_of_invariant hν (Lp.coeFn_add f g)] with x hfgT hfT hgT hsumT hfint hgint hx_add
    calc
      (transitionOpToLp hν p (f + g) : S → ℝ) x
          = κ.transitionOp ((f + g : Lp ℝ p ν) : S → ℝ) x := hfgT
      _ = ∫ y, ((f + g : Lp ℝ p ν) : S → ℝ) y ∂κ x := rfl
      _ = ∫ y, (f y + g y) ∂κ x := integral_congr_ae hx_add
      _ = ∫ y, f y ∂κ x + ∫ y, g y ∂κ x := integral_add hfint hgint
      _ = κ.transitionOp (f : S → ℝ) x + κ.transitionOp (g : S → ℝ) x := rfl
      _ = (transitionOpToLp hν p f : S → ℝ) x + (transitionOpToLp hν p g : S → ℝ) x := by
          dsimp only [transitionOpToLp]
          rw [hfT, hgT]
      _ = ((transitionOpToLp hν p f + transitionOpToLp hν p g : Lp ℝ p ν) : S → ℝ) x := hsumT.symm
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_transitionOp hν p (c • f)),
      MemLp.coeFn_toLp (memLp_transitionOp hν p f),
      Lp.coeFn_smul c (transitionOpToLp hν p f),
      ae_ae_of_invariant hν (Lp.coeFn_smul c f)] with x hcfT hfT hsmulT hx_smul
    calc
      (transitionOpToLp hν p (c • f) : S → ℝ) x
          = κ.transitionOp ((c • f : Lp ℝ p ν) : S → ℝ) x := hcfT
      _ = ∫ y, ((c • f : Lp ℝ p ν) : S → ℝ) y ∂κ x := rfl
      _ = ∫ y, c * f y ∂κ x := by
          refine integral_congr_ae ?_
          filter_upwards [hx_smul] with y hy
          simpa using hy
      _ = c * ∫ y, f y ∂κ x := integral_const_mul c f
      _ = c * κ.transitionOp (f : S → ℝ) x := rfl
      _ = c * (transitionOpToLp hν p f : S → ℝ) x := by
          dsimp only [transitionOpToLp]
          rw [hfT]
      _ = ((c • transitionOpToLp hν p f : Lp ℝ p ν) : S → ℝ) x := by
          simpa using hsmulT.symm

/-- The transition operator on `L^p(ν)` is a contraction. -/
private theorem norm_transitionOpToLp_le {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S}
    (hν : κ.Invariant ν) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Lp ℝ p ν) :
    ‖transitionOpToLp hν p f‖ ≤ ‖f‖ := by
  have h_enorm : ‖transitionOpToLp hν p f‖ₑ ≤ ‖f‖ₑ := by
    rw [Lp.enorm_def, Lp.enorm_def]
    calc
      eLpNorm (transitionOpToLp hν p f : S → ℝ) p ν
          = eLpNorm (κ.transitionOp (f : S → ℝ)) p ν := by
            apply eLpNorm_congr_ae
            simpa [transitionOpToLp] using MemLp.coeFn_toLp (memLp_transitionOp hν p f)
      _ ≤ eLpNorm (f : S → ℝ) p ν :=
            eLpNorm_transitionOp_le hν (Fact.out : 1 ≤ p) (Lp.aestronglyMeasurable f)
  have hf_fin : ‖f‖ₑ ≠ ∞ := by simpa [Lp.enorm_def] using Lp.eLpNorm_ne_top f
  have h := ENNReal.toReal_mono hf_fin h_enorm
  simpa [toReal_enorm] using h

/-- Step for [kallenberg2021], Lemma 26.1 (i): for an invariant measure `ν` and every `p` in
`[1, ∞]`, there is a continuous linear operator on `L^p(ν)` that agrees almost everywhere with the
transition operator `f ↦ ∫ f dκ x`. -/
theorem exists_transitionLp {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S}
    (hν : κ.Invariant ν) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ T : Lp ℝ p ν →L[ℝ] Lp ℝ p ν, ∀ f : Lp ℝ p ν, T f =ᵐ[ν] κ.transitionOp f := by
  let L : Lp ℝ p ν →ₗ[ℝ] Lp ℝ p ν := transitionOpLpₗ hν p
  have hbound : ∀ f : Lp ℝ p ν, ‖L f‖ ≤ 1 * ‖f‖ := fun f => by
    change ‖transitionOpToLp hν p f‖ ≤ 1 * ‖f‖
    simpa using norm_transitionOpToLp_le hν p f
  let T : Lp ℝ p ν →L[ℝ] Lp ℝ p ν := L.mkContinuous 1 hbound
  refine ⟨T, ?_⟩
  intro f
  change (transitionOpToLp hν p f : S → ℝ) =ᵐ[ν] κ.transitionOp (f : S → ℝ)
  simpa [transitionOpToLp] using MemLp.coeFn_toLp (memLp_transitionOp hν p f)

/-- [kallenberg2021], Lemma 26.1 (i), the evaluation of the transition operator on `L^p`: if `ν` is
invariant for the probability kernel `κ`, then for every `p` in `[1, ∞]` and `f` in `L^p(ν)`, one
has `T f(x) = ∫ f(y) κ(x, dy)` for almost every `x`. The measure `ν` can be infinite, and need not
be σ-finite. -/
theorem coeFn_transitionLp {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S}
    (hν : κ.Invariant ν) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Lp ℝ p ν) :
    κ.transitionLp ν p f =ᵐ[ν] κ.transitionOp f := by
  have h : ∃ T : Lp ℝ p ν →L[ℝ] Lp ℝ p ν, ∀ g : Lp ℝ p ν, T g =ᵐ[ν] κ.transitionOp g :=
    exists_transitionLp hν p
  rw [Kernel.transitionLp, dite_eq_left h]
  exact h.choose_spec f

end TransitionLpExistence

section TransitionLpUniqueness

variable {S : Type*} [MeasurableSpace S] {κ : Kernel S S} {ν : Measure S}

/-- The evaluation formula determines the transition operator on `L^p`: it is satisfied by at most
one operator, `transitionLp`. -/
theorem eq_transitionLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : Lp ℝ p ν →L[ℝ] Lp ℝ p ν}
    (hT : ∀ f : Lp ℝ p ν, T f =ᵐ[ν] κ.transitionOp f) :
    T = κ.transitionLp ν p := by
  have h : ∃ U : Lp ℝ p ν →L[ℝ] Lp ℝ p ν, ∀ f : Lp ℝ p ν, U f =ᵐ[ν] κ.transitionOp f :=
    ⟨T, hT⟩
  rw [Kernel.transitionLp, dite_eq_left h]
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  exact (hT f).trans (h.choose_spec f).symm

end TransitionLpUniqueness

section TransitionLpContraction

variable {S : Type*} [MeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S}

/-- For an invariant probability kernel, the transition operator on `L^p` is a positive contraction.
-/
private theorem isPositiveLpContraction_transitionLp (hν : κ.Invariant ν) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsPositiveLpContraction (κ.transitionLp ν p) := by
  constructor
  · intro f hf
    rw [← Lp.coeFn_nonneg]
    have hf_ae : 0 ≤ᵐ[ν] (f : S → ℝ) := (Lp.coeFn_nonneg f).mpr hf
    have h_ae : ∀ᵐ x ∂ν, ∀ᵐ y ∂κ x, 0 ≤ f y := ae_ae_of_invariant hν hf_ae
    filter_upwards [coeFn_transitionLp hν p f, h_ae] with x hx hx_ae
    rw [hx]
    exact integral_nonneg_of_ae hx_ae
  · intro f
    calc
      ‖κ.transitionLp ν p f‖ = ENNReal.toReal (eLpNorm (κ.transitionLp ν p f) p ν) :=
        Lp.norm_def _
      _ = ENNReal.toReal (eLpNorm (κ.transitionOp (f : S → ℝ)) p ν) := by
            rw [eLpNorm_congr_ae (coeFn_transitionLp hν p f)]
      _ ≤ ENNReal.toReal (eLpNorm (f : S → ℝ) p ν) :=
            ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
              (eLpNorm_transitionOp_le hν (Fact.out : 1 ≤ p) (Lp.aestronglyMeasurable f))
      _ = ‖f‖ := (Lp.norm_def f).symm

/-- [kallenberg2021], Lemma 26.1 (i): if `ν` is invariant for the probability kernel `κ`, the
transition operator is a positive `L¹`-`L^∞`-contraction on `(S, ν)`: a positive contraction of
`L^p(ν)` for every `p` in `[1, ∞]`, `p = ∞` included, and these operators agree on common domains.
-/
theorem isPositiveL1LinftyContraction_transitionLp (hν : κ.Invariant ν) :
    IsPositiveL1LinftyContraction fun p [Fact (1 ≤ p)] ↦ κ.transitionLp ν p := by
  refine ⟨fun p _ ↦ isPositiveLpContraction_transitionLp hν p, ?_⟩
  intro p q _ _ f g hfg
  have hfg' : (f : S → ℝ) =ᵐ[ν] (g : S → ℝ) := hfg
  have hOp := transitionOp_congr_ae hν hfg'
  filter_upwards [coeFn_transitionLp hν p f, coeFn_transitionLp hν q g, hOp] with
    x hpf hqg hop
  exact hpf.trans (hop.trans hqg.symm)

end TransitionLpContraction

section ShiftPathContraction

variable {S : Type*} [MeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S}

/-- [kallenberg2021], Lemma 26.1 (ii): if `ν` is invariant for the probability kernel `κ`, the shift
of the path space preserves the measure `P_ν`, and the operator `f ↦ f ∘ θ` is a positive
`L¹`-`L^∞`-contraction on the path space with the measure `P_ν`. -/
theorem isPositiveL1LinftyContraction_shiftPath (hν : κ.Invariant ν) :
    ∃ hθ : MeasurePreserving (shiftPath 1 : (ℕ → S) → ℕ → S) (ν.bind κ.pathKernel) (ν.bind κ.pathKernel),
      IsPositiveL1LinftyContraction fun p [Fact (1 ≤ p)] ↦
        (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) ℝ _ hθ).toContinuousLinearMap := by
  let hθ : MeasurePreserving (shiftPath 1 : (ℕ → S) → ℕ → S) (ν.bind κ.pathKernel)
      (ν.bind κ.pathKernel) := measurePreserving_shiftPath_one_bind_pathKernel hν
  exact ⟨hθ, isPositiveL1LinftyContraction_compMeasurePreserving hθ⟩

end ShiftPathContraction

end Kallenberg.Internal.ErgodicTheory
