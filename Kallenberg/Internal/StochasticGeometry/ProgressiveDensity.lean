/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
import Kallenberg.Internal.StochasticGeometry.PrimitiveTests
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
import Kallenberg.Internal.StochasticCalculus.TimeChangeErrors
import Kallenberg.Internal.StochasticCalculus.Stopped
import Kallenberg.Internal.StochasticCalculus.Paths
import Kallenberg.Internal.BrownianCalculus.IdentityPath

/-! # Auxiliary results: Progressive derivative of an adapted primitive

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.CharacteristicChecks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus
open Kallenberg.Internal.BrownianCalculus

namespace Kallenberg.Internal.StochasticGeometry

section ProgressiveDensity

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- A right-continuous path of locally bounded variation whose variation measure is absolutely
continuous with respect to Lebesgue measure, starting at `0`, is the primitive of a measurable
signed real density with a pathwise integrable limit of backward difference quotients. -/
private lemma exists_path_density (x : ℝ≥0 → ℝ) (hxvar : LocallyBoundedVariationOn x Set.univ)
    (hxc : Continuous x) (hx0 : x 0 = 0)
    (hxac : pathVariationMeasure x ≪ lebesgueNNReal) :
    ∃ d : ℝ≥0 → ℝ, Measurable d ∧
      (∀ t : ℝ≥0, x t = ∫ s in Set.Ioc 0 t, d s ∂lebesgueNNReal) ∧
      (∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖d s‖ₑ ∂lebesgueNNReal < ⊤) ∧
      ∀ᵐ s ∂lebesgueNNReal, Tendsto (PrimitiveTests.back x s) atTop (𝓝 (d s)) := by
  classical
  let ν := pathVariationMeasure x
  have progressiveDensityLocallyFinite : IsLocallyFiniteMeasure ν :=
    isLocallyFiniteMeasure_pathVariationMeasure x
  have progressiveDensitySigmaLeb : SigmaFinite (lebesgueNNReal : Measure ℝ≥0) :=
    Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hrc : IsRightContinuous x := hxc.isRightContinuous
  have hνfin : ∀ t : ℝ≥0, ν (Set.Ioc 0 t) < ⊤ := fun t ↦
    pathVariationMeasure_Ioc_lt_top hxvar hrc t
  obtain ⟨h, hhmeas, hhsign, hhint⟩ := exists_sign_density hxvar hrc
  let g : ℝ≥0 → ℝ≥0∞ := ν.rnDeriv lebesgueNNReal
  have hgmeas : Measurable g := Measure.measurable_rnDeriv ν lebesgueNNReal
  have hg_eq : lebesgueNNReal.withDensity g = ν :=
    Measure.withDensity_rnDeriv_eq ν lebesgueNNReal hxac
  let d : ℝ≥0 → ℝ := fun s ↦ (g s).toReal * h s
  have hdmeas : Measurable d := hgmeas.ennreal_toReal.mul hhmeas
  have hlin_g : ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, g s ∂lebesgueNNReal < ⊤ := by
    intro t
    rw [← withDensity_apply g measurableSet_Ioc, hg_eq]
    exact hνfin t
  have hgf_top : ∀ t : ℝ≥0, ∀ᵐ s ∂lebesgueNNReal.restrict (Set.Ioc 0 t), g s < ⊤ := by
    intro t
    exact ae_lt_top hgmeas (by simpa using (hlin_g t).ne)
  have hd_lin : ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖d s‖ₑ ∂lebesgueNNReal < ⊤ := by
    intro t
    have hnorm_eq : ∀ᵐ s ∂lebesgueNNReal.restrict (Set.Ioc 0 t), ‖d s‖ₑ = g s := by
      filter_upwards [hgf_top t] with s hs
      have hhs : |h s| = 1 := by
        rcases hhsign s with h1 | h1 <;> simp [h1]
      have hdeq : |d s| = (g s).toReal := by
        simp only [d, abs_mul, hhs, mul_one, abs_of_nonneg ENNReal.toReal_nonneg]
      rw [Real.enorm_eq_ofReal_abs, hdeq, ENNReal.ofReal_toReal hs.ne]
    calc ∫⁻ s in Set.Ioc 0 t, ‖d s‖ₑ ∂lebesgueNNReal
        = ∫⁻ s in Set.Ioc 0 t, g s ∂lebesgueNNReal := lintegral_congr_ae hnorm_eq
      _ < ⊤ := hlin_g t
  have hd_int : ∀ t : ℝ≥0, IntegrableOn d (Set.Ioc 0 t) lebesgueNNReal := fun t ↦
    integrableOn_of_lintegral_lt_top hdmeas (hd_lin t)
  have hd_prim : ∀ t : ℝ≥0, x t = ∫ s in Set.Ioc 0 t, d s ∂lebesgueNNReal := by
    intro t
    have hint1 : IntegrableOn (fun _ : ℝ≥0 ↦ (1 : ℝ)) (Set.Ioc 0 t) ν :=
      integrableOn_const (hνfin t).ne
    have hpath1 : pathIntegral (fun _ : ℝ≥0 ↦ (1 : ℝ)) x t = x t := by
      have h := (pathIntegral_spec hxvar hrc).2.1 t
      simpa [hx0] using h
    have hh := hhint (fun _ : ℝ≥0 ↦ (1 : ℝ)) t hint1
    calc x t = pathIntegral (fun _ : ℝ≥0 ↦ (1 : ℝ)) x t := hpath1.symm
      _ = ∫ s in Set.Ioc 0 t, (1 : ℝ) * h s ∂ν := hh
      _ = ∫ s in Set.Ioc 0 t, h s ∂ν := by simp only [one_mul]
      _ = ∫ s in Set.Ioc 0 t, h s ∂(lebesgueNNReal.withDensity g) := by rw [hg_eq]
      _ = ∫ s in Set.Ioc 0 t, (g s).toReal • h s ∂lebesgueNNReal :=
        setIntegral_withDensity_eq_setIntegral_toReal_smul hgmeas (hgf_top t) h measurableSet_Ioc
      _ = ∫ s in Set.Ioc 0 t, d s ∂lebesgueNNReal := by
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        simp [d]
  have hd_lim : ∀ᵐ s ∂lebesgueNNReal, Tendsto (PrimitiveTests.back x s) atTop (𝓝 (d s)) := by
    have hrec := PrimitiveTests.recover hd_int
    have hfx : (fun t : ℝ≥0 ↦ ∫ r in Set.Ioc 0 t, d r ∂lebesgueNNReal) = x :=
      funext fun t ↦ (hd_prim t).symm
    simpa [hfx] using hrec
  exact ⟨d, hdmeas, hd_prim, hd_lin, hd_lim⟩

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Forward direction of the characterization of absolutely continuous processes: a continuous
adapted process of locally finite variation whose variation measure is absolutely continuous is
indistinguishable from the integral of a strongly progressive density. -/
private lemma exists_density_of_isAbsolutelyContinuousProcess (h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ}
    (hA : Adapted 𝓕 A) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω) (h0 : ∀ᵐ ω ∂P, A 0 ω = 0)
    (hv : HasLocallyFiniteVariation P A) (hAC : IsAbsolutelyContinuousProcess P A) :
    ∃ a : ℝ≥0 → Ω → ℝ, IsStronglyProgressive 𝓕 a ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖a s ω‖ₑ ∂lebesgueNNReal < ⊤) ∧
        Indistinguishable P A fun t ω ↦ ∫ s in Set.Ioc 0 t, a s ω ∂lebesgueNNReal := by
  classical
  obtain ⟨A', hA'strong, hA'props, hAA'⟩ :=
    exists_continuous_indistinguishable_of_ae h𝓕 hA.stronglyAdapted hc
      (p := fun x ↦ x 0 = 0 ∧ LocallyBoundedVariationOn x Set.univ)
      ⟨rfl, locallyBoundedVariationOn_of_monotone monotone_const⟩ (h0.and hv)
  have hA'cont : ∀ ω, Continuous fun t ↦ A' t ω := fun ω ↦ (hA'props ω).1
  have hA'0 : ∀ ω, A' 0 ω = 0 := fun ω ↦ (hA'props ω).2.1
  have hA'var : ∀ ω, LocallyBoundedVariationOn (fun t ↦ A' t ω) Set.univ :=
    fun ω ↦ (hA'props ω).2.2
  have hA'ac : ∀ᵐ ω ∂P, pathVariationMeasure (fun t ↦ A' t ω) ≪ lebesgueNNReal := by
    filter_upwards [hAC, hAA'] with ω hω hωAA'
    have hpath : (fun t ↦ A' t ω) = fun t ↦ A t ω := funext fun t ↦ (hωAA' t).symm
    rw [hpath]
    exact hω.2.2
  let F : ℕ → ℝ≥0 → Ω → ℝ := fun n s ω ↦ PrimitiveTests.back (fun t ↦ A' t ω) s n
  have hFprog : ∀ n, IsStronglyProgressive 𝓕 (F n) := by
    intro n T
    let c : ℝ≥0 := ((n : ℝ≥0) + 1)⁻¹
    have hA'T : StronglyMeasurable[Subtype.instMeasurableSpace.prod (𝓕 T)]
        fun p : Set.Iic T × Ω ↦ A' p.1 p.2 :=
      isStronglyProgressive_of_isRightContinuous hA'strong
        (fun ω ↦ (hA'cont ω).isRightContinuous) T
    have hvalSub : Continuous fun s : Set.Iic T ↦ (s : ℝ≥0) - c :=
      continuous_subtype_val.sub continuous_const
    have hshiftSub : Continuous fun s : Set.Iic T =>
        (⟨(s : ℝ≥0) - c, le_trans (tsub_le_self (a := (s : ℝ≥0)) (b := c)) s.2⟩ : Set.Iic T) := by
      apply Continuous.subtype_mk (p := fun x : ℝ≥0 ↦ x ≤ T)
      exact continuous_subtype_val.sub continuous_const
    have hshift : Measurable[Subtype.instMeasurableSpace.prod (𝓕 T),
        Subtype.instMeasurableSpace.prod (𝓕 T)] fun p : Set.Iic T × Ω ↦
        ((⟨(p.1 : ℝ≥0) - c,
          le_trans (tsub_le_self (a := (p.1 : ℝ≥0)) (b := c)) p.1.2⟩ : Set.Iic T), p.2) :=
      Measurable.prodMk (hshiftSub.measurable.comp measurable_fst) measurable_snd
    have hA'shift : StronglyMeasurable[Subtype.instMeasurableSpace.prod (𝓕 T)]
        fun p : Set.Iic T × Ω ↦ A' ((p.1 : ℝ≥0) - c) p.2 := by
      simpa [Function.comp_def] using hA'T.comp_measurable hshift
    have hden : StronglyMeasurable[Subtype.instMeasurableSpace.prod (𝓕 T)]
        fun p : Set.Iic T × Ω ↦ ((p.1 : ℝ) - (((p.1 : ℝ≥0) - c : ℝ≥0) : ℝ)) := by
      have hcont : Continuous fun s : ℝ≥0 ↦ (s : ℝ) - ((s - c : ℝ≥0) : ℝ) := by fun_prop
      have hmeas : Measurable[Subtype.instMeasurableSpace.prod (𝓕 T)]
          fun p : Set.Iic T × Ω ↦ ((p.1 : ℝ) - (((p.1 : ℝ≥0) - c : ℝ≥0) : ℝ)) :=
        hcont.measurable.comp (measurable_subtype_coe.comp measurable_fst)
      exact hmeas.stronglyMeasurable
    have hnum : StronglyMeasurable[Subtype.instMeasurableSpace.prod (𝓕 T)]
        fun p : Set.Iic T × Ω ↦ A' p.1 p.2 - A' ((p.1 : ℝ≥0) - c) p.2 :=
      hA'T.sub hA'shift
    have hquot : StronglyMeasurable[Subtype.instMeasurableSpace.prod (𝓕 T)]
        fun p : Set.Iic T × Ω ↦
          (A' p.1 p.2 - A' ((p.1 : ℝ≥0) - c) p.2) /
            ((p.1 : ℝ) - (((p.1 : ℝ≥0) - c : ℝ≥0) : ℝ)) :=
      hnum.div hden
    simpa [F, PrimitiveTests.back, c] using hquot
  let a : ℝ≥0 → Ω → ℝ := fun s ω ↦ limUnder atTop (fun n ↦ F n s ω)
  have haprog : IsStronglyProgressive 𝓕 a := by
    simpa [a] using isStronglyProgressive_limUnder hFprog
  have hd_ex (ω : Ω) (hω : pathVariationMeasure (fun t ↦ A' t ω) ≪ lebesgueNNReal) :
      ∃ d : ℝ≥0 → ℝ, Measurable d ∧
        (∀ t : ℝ≥0, A' t ω = ∫ s in Set.Ioc 0 t, d s ∂lebesgueNNReal) ∧
        (∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖d s‖ₑ ∂lebesgueNNReal < ⊤) ∧
        ∀ᵐ s ∂lebesgueNNReal, Tendsto (PrimitiveTests.back (fun t ↦ A' t ω) s) atTop (𝓝 (d s)) :=
    exists_path_density (fun t ↦ A' t ω) (hA'var ω) (hA'cont ω) (hA'0 ω) hω
  let d : Ω → ℝ≥0 → ℝ := fun ω ↦
    if hω : pathVariationMeasure (fun t ↦ A' t ω) ≪ lebesgueNNReal then
      Classical.choose (hd_ex ω hω)
    else fun _ ↦ 0
  have hd_props (ω : Ω) (hω : pathVariationMeasure (fun t ↦ A' t ω) ≪ lebesgueNNReal) :
      Measurable (d ω) ∧
        (∀ t : ℝ≥0, A' t ω = ∫ s in Set.Ioc 0 t, d ω s ∂lebesgueNNReal) ∧
        (∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖d ω s‖ₑ ∂lebesgueNNReal < ⊤) ∧
        ∀ᵐ s ∂lebesgueNNReal,
          Tendsto (PrimitiveTests.back (fun t ↦ A' t ω) s) atTop (𝓝 (d ω s)) := by
    have hdval : d ω = Classical.choose (hd_ex ω hω) := by
      simp [d, hω]
    rw [hdval]
    exact Classical.choose_spec (hd_ex ω hω)
  have hgood : ∀ᵐ ω ∂P, (∀ t, A t ω = A' t ω) ∧
      pathVariationMeasure (fun t ↦ A' t ω) ≪ lebesgueNNReal ∧
      (∀ᵐ s ∂lebesgueNNReal, a s ω = d ω s) := by
    filter_upwards [hAA', hA'ac] with ω hωAA hωac
    refine ⟨hωAA, hωac, ?_⟩
    have hdlim := (hd_props ω hωac).2.2.2
    filter_upwards [hdlim] with s hs
    simpa [a, F] using hs.limUnder_eq
  have hlin_a : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖a s ω‖ₑ ∂lebesgueNNReal < ⊤ := by
    filter_upwards [hgood] with ω hω
    obtain ⟨-, hωac, ha_dω⟩ := hω
    intro t
    have hdlin := (hd_props ω hωac).2.2.1 t
    have hcongr : (fun s ↦ ‖a s ω‖ₑ) =ᵐ[lebesgueNNReal.restrict (Set.Ioc 0 t)]
        fun s ↦ ‖d ω s‖ₑ :=
      (ae_restrict_of_ae ha_dω).mono fun s hs ↦ by dsimp only; rw [hs]
    rw [lintegral_congr_ae hcongr]
    exact hdlin
  have hind : Indistinguishable P A fun t ω ↦ ∫ s in Set.Ioc 0 t, a s ω ∂lebesgueNNReal := by
    filter_upwards [hgood] with ω hω
    obtain ⟨hωAA, hωac, ha_dω⟩ := hω
    intro t
    have hdprim := (hd_props ω hωac).2.1 t
    have hcongr : (fun s ↦ a s ω) =ᵐ[lebesgueNNReal.restrict (Set.Ioc 0 t)]
        fun s ↦ d ω s := ae_restrict_of_ae ha_dω
    calc A t ω = A' t ω := hωAA t
      _ = ∫ s in Set.Ioc 0 t, d ω s ∂lebesgueNNReal := hdprim
      _ = ∫ s in Set.Ioc 0 t, a s ω ∂lebesgueNNReal := (integral_congr_ae hcongr).symm
  exact ⟨a, haprog, hlin_a, hind⟩

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Reverse direction of the characterization of absolutely continuous processes: the pathwise
integral of a strongly progressive density with finite `(0, t]` norm integrals has absolutely
continuous variation measure. -/
private lemma isAbsolutelyContinuousProcess_of_exists_density {A a : ℝ≥0 → Ω → ℝ}
    (haprog : IsStronglyProgressive 𝓕 a)
    (hlin : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖a s ω‖ₑ ∂lebesgueNNReal < ⊤)
    (hind : Indistinguishable P A fun t ω ↦ ∫ s in Set.Ioc 0 t, a s ω ∂lebesgueNNReal) :
    IsAbsolutelyContinuousProcess P A := by
  filter_upwards [hind, hlin] with ω hEq hInt
  let v : ℝ≥0 → ℝ := fun s ↦ a s ω
  have hvmeas : Measurable v := measurable_section_of_isStronglyProgressive haprog ω
  have hvint : ∀ t : ℝ≥0, IntegrableOn v (Set.Ioc 0 t) lebesgueNNReal := fun t ↦
    integrableOn_of_lintegral_lt_top hvmeas (hInt t)
  have hv' : ∀ t : ℝ≥0, IntegrableOn v (Set.Ioc 0 t)
      (pathVariationMeasure (fun t : ℝ≥0 ↦ (t : ℝ))) := by
    intro t
    simpa only [Kallenberg.Internal.BrownianCalculus.pathVariationMeasure_coe] using hvint t
  have hBcont : Continuous fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, v s ∂lebesgueNNReal := by
    rw [Kallenberg.Internal.BrownianCalculus.setIntegral_eq_pathIntegral v]
    exact continuous_pathIntegral Kallenberg.Internal.BrownianCalculus.locallyBoundedVariationOn_coe
      NNReal.continuous_coe hv'
  have hBvar : LocallyBoundedVariationOn
      (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, v s ∂lebesgueNNReal) Set.univ := by
    rw [Kallenberg.Internal.BrownianCalculus.setIntegral_eq_pathIntegral v]
    exact locallyBoundedVariationOn_pathIntegral Kallenberg.Internal.BrownianCalculus.locallyBoundedVariationOn_coe
      NNReal.continuous_coe.isRightContinuous hv'
  have hBac : pathVariationMeasure
      (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, v s ∂lebesgueNNReal) ≪ lebesgueNNReal := by
    rw [Kallenberg.Internal.BrownianCalculus.setIntegral_eq_pathIntegral v,
      pathVariationMeasure_pathIntegral Kallenberg.Internal.BrownianCalculus.locallyBoundedVariationOn_coe
        NNReal.continuous_coe.isRightContinuous hv',
      Kallenberg.Internal.BrownianCalculus.pathVariationMeasure_coe]
    exact withDensity_absolutelyContinuous _ _
  have hpath : (fun t ↦ A t ω) = fun t ↦ ∫ s in Set.Ioc 0 t, v s ∂lebesgueNNReal :=
    funext hEq
  rw [hpath]
  exact ⟨hBcont, hBvar, hBac⟩

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Check of `IsAbsolutelyContinuousProcess`: a process of locally finite variation is absolutely
continuous iff it is the integral of a progressive density. -/
theorem isAbsolutelyContinuousProcess_iff_exists_density (h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ}
    (hA : Adapted 𝓕 A) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω) (h0 : ∀ᵐ ω ∂P, A 0 ω = 0)
    (hv : HasLocallyFiniteVariation P A) :
    IsAbsolutelyContinuousProcess P A ↔ ∃ a : ℝ≥0 → Ω → ℝ, IsStronglyProgressive 𝓕 a ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖a s ω‖ₑ ∂lebesgueNNReal < ⊤) ∧
        Indistinguishable P A fun t ω ↦ ∫ s in Set.Ioc 0 t, a s ω ∂lebesgueNNReal := by
  constructor
  · intro hAC
    exact exists_density_of_isAbsolutelyContinuousProcess h𝓕 hA hc h0 hv hAC
  · rintro ⟨a, haprog, hlin, hind⟩
    exact isAbsolutelyContinuousProcess_of_exists_density haprog hlin hind

end ProgressiveDensity

end Kallenberg.Internal.StochasticGeometry
