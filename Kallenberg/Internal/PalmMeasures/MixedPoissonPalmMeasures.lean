/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.PalmDiracShift
public import Kallenberg.Internal.PalmMeasures.CampbellMeasureIntegrals
public import Kallenberg.Internal.PalmMeasures.PalmKernelExistence
public import Kallenberg.Internal.PalmMeasures.PoissonPalmCriterion
public import Kallenberg.PointProcesses.PoissonIntegralChecks
public import Kallenberg.Internal.PointProcesses.Laws
public import Kallenberg.Internal.PointProcesses.RandomMeasureBasics

/-! # Palm measures of mixed Poisson processes

Proof of Theorem 31.10 of [kallenberg2021] for mixed Poisson processes, stated in
`Kallenberg.PalmMeasures.PalmCriteria`: the Mecke equation is integrated over the mixing variable,
and the Poisson processes are recognized by the moments of this variable. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

private lemma isMarkovKernel_poissonKernel {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] : IsMarkovKernel (poissonKernel S) :=
  (Kallenberg.Internal.PointProcesses.isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel

private lemma sFinite_mixedPoissonLaw {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] (lam : Measure S) (m : Measure ℝ≥0) [SFinite m] : SFinite (mixedPoissonLaw lam m) := by
  have : IsMarkovKernel (poissonKernel S) := isMarkovKernel_poissonKernel
  have := Kernel.IsSFiniteKernel.comap (κ := poissonKernel S) (Kallenberg.Internal.PointProcesses.measurable_nnreal_smul_measure (μ := lam))
  change SFinite ((poissonKernel S).comap (fun a : ℝ≥0 ↦ (a : ℝ≥0∞) • lam) Kallenberg.Internal.PointProcesses.measurable_nnreal_smul_measure ∘ₘ m)
  infer_instance

private lemma ae_isBoundedlyFinite_poissonKernel_of_isBoundedlyFinite {S : Type*}
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {μ : Measure S}
    (hμ : μ.IsBoundedlyFinite) : ∀ᵐ x ∂(poissonKernel S μ), x.IsBoundedlyFinite := by
  let _ : μ.IsBoundedlyFinite := hμ
  exact Kallenberg.Internal.PointProcesses.ae_isBoundedlyFinite_of_isPoissonProcess
    ((Kallenberg.Internal.PointProcesses.isPoissonKernel_poissonKernel (S := S)).1.isPoissonProcess μ hμ)

private lemma ae_isBoundedlyFinite_mixedPoissonLaw {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {lam : Measure S} (hlam : lam.IsBoundedlyFinite) (m : Measure ℝ≥0) :
    ∀ᵐ x ∂(mixedPoissonLaw lam m), x.IsBoundedlyFinite := by
  rw [ae_iff]
  have hset : MeasurableSet {x : Measure S | ¬ x.IsBoundedlyFinite} :=
    BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite.compl
  rw [mixedPoissonLaw, Measure.bind_apply hset]
  · have hzero : ∀ a : ℝ≥0, poissonKernel S ((a : ℝ≥0∞) • lam)
        {x : Measure S | ¬ x.IsBoundedlyFinite} = 0 := by
      intro a
      exact ae_iff.mp (ae_isBoundedlyFinite_poissonKernel_of_isBoundedlyFinite
        (Kallenberg.Internal.PointProcesses.isBoundedlyFinite_smul (a : ℝ≥0∞) ENNReal.coe_ne_top hlam))
    change ∫⁻ a : ℝ≥0, poissonKernel S ((a : ℝ≥0∞) • lam)
      {x : Measure S | ¬ x.IsBoundedlyFinite} ∂m = 0
    simp_rw [hzero]
    exact lintegral_zero
  · exact (Kernel.measurable (poissonKernel S)).comp
      Kallenberg.Internal.PointProcesses.measurable_nnreal_smul_measure |>.aemeasurable

private lemma bind_mixedPoissonLaw {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {lam : Measure S} (hlam : lam.IsBoundedlyFinite) (m : Measure ℝ≥0) :
    (mixedPoissonLaw lam m).bind id = (∫⁻ a, (a : ℝ≥0∞) ∂m) • lam := by
  have hκ : Measurable fun a : ℝ≥0 ↦ poissonKernel S ((a : ℝ≥0∞) • lam) :=
    (Kernel.measurable (poissonKernel S)).comp
      Kallenberg.Internal.PointProcesses.measurable_nnreal_smul_measure
  have hκ' : Measurable fun a : ℝ≥0 ↦ (poissonKernel S ((a : ℝ≥0∞) • lam)).bind id :=
    (Measure.measurable_bind' (g := id) measurable_id).comp hκ
  ext B hB
  rw [mixedPoissonLaw, Measure.bind_bind hκ.aemeasurable aemeasurable_id,
    Measure.bind_apply hB hκ'.aemeasurable]
  have hinner : ∀ a : ℝ≥0, ((poissonKernel S ((a : ℝ≥0∞) • lam)).bind id) B =
      (a : ℝ≥0∞) * lam B := by
    intro a
    have hproc : IsPoissonProcess (fun x : Measure S ↦ x) ((a : ℝ≥0∞) • lam)
        (poissonKernel S ((a : ℝ≥0∞) • lam)) :=
      (Kallenberg.Internal.PointProcesses.isPoissonKernel_poissonKernel (S := S)).1.isPoissonProcess _
        (Kallenberg.Internal.PointProcesses.isBoundedlyFinite_smul (a : ℝ≥0∞) ENNReal.coe_ne_top hlam)
    calc
      ((poissonKernel S ((a : ℝ≥0∞) • lam)).bind id) B = ((a : ℝ≥0∞) • lam) B :=
        congrArg (fun ν : Measure S ↦ ν B)
          (Kallenberg.Internal.PointProcesses.bind_eq_of_isPoissonProcess hproc)
      _ = (a : ℝ≥0∞) * lam B := by rw [Measure.smul_apply, smul_eq_mul]
  simp_rw [hinner]
  rw [lintegral_mul_const _ measurable_coe_nnreal_ennreal, Measure.smul_apply, smul_eq_mul]

private lemma map_eq_mixedPoissonLaw {Ω S : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure S} {lam : Measure S} {α : Ω → ℝ≥0}
    (hξ : IsMixedPoissonProcess ξ lam α P) : P.map ξ = mixedPoissonLaw lam (P.map α) := by
  let _ : IsMarkovKernel (poissonKernel S) := isMarkovKernel_poissonKernel
  let scale : ℝ≥0 → Measure S := fun a ↦ (a : ℝ≥0∞) • lam
  have hscale : Measurable scale := Kallenberg.Internal.PointProcesses.measurable_nnreal_smul_measure
  have hη : Measurable fun ω ↦ scale (α ω) := hscale.comp hξ.measurable_mixing
  have hmapη : P.map (fun ω ↦ scale (α ω)) = (P.map α).map scale :=
    (Measure.map_map hscale hξ.measurable_mixing).symm
  calc
    P.map ξ = (P.map fun ω ↦ (scale (α ω), ξ ω)).snd :=
      (Measure.snd_map_prodMk hη hξ.isCoxProcess.measurable).symm
    _ = ((P.map fun ω ↦ scale (α ω)) ⊗ₘ poissonKernel S).snd := by
      rw [hξ.isCoxProcess.hasCondDistrib.map_eq]
    _ = (P.map fun ω ↦ scale (α ω)).bind (poissonKernel S) := Measure.snd_compProd _ _
    _ = ((P.map α).map scale).bind (poissonKernel S) := by rw [hmapη]
    _ = (P.map α).bind (fun a ↦ poissonKernel S (scale a)) :=
      Measure.bind_map hscale.aemeasurable (poissonKernel S).aemeasurable
    _ = mixedPoissonLaw lam (P.map α) := rfl

private lemma bind_eq_intensity_mixedPoissonLaw {Ω S : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure S} {lam : Measure S} {α : Ω → ℝ≥0}
    (hξ : IsMixedPoissonProcess ξ lam α P) :
    P.bind ξ = (∫⁻ a, (a : ℝ≥0∞) ∂(P.map α)) • lam := by
  calc
    P.bind ξ = (P.map ξ).bind id :=
      (Measure.bind_map hξ.isCoxProcess.measurable.aemeasurable aemeasurable_id).symm
    _ = (mixedPoissonLaw lam (P.map α)).bind id := by rw [map_eq_mixedPoissonLaw hξ]
    _ = (∫⁻ a, (a : ℝ≥0∞) ∂(P.map α)) • lam :=
      bind_mixedPoissonLaw hξ.isBoundedlyFinite (P.map α)

private lemma mecke_poissonKernel {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {μ : Measure S} (hμ : μ.IsBoundedlyFinite)
    {f : S × Measure S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : Measure S, ∫⁻ s, f (s, x) ∂x ∂(poissonKernel S μ) =
      ∫⁻ s, ∫⁻ x : Measure S, f (s, x + Measure.dirac s) ∂(poissonKernel S μ) ∂μ := by
  let _ : IsMarkovKernel (poissonKernel S) := isMarkovKernel_poissonKernel
  let _ : μ.IsBoundedlyFinite := hμ
  have hproc : IsPoissonProcess (fun x : Measure S ↦ x) μ (poissonKernel S μ) :=
    (Kallenberg.Internal.PointProcesses.isPoissonKernel_poissonKernel (S := S)).1.isPoissonProcess μ hμ
  have hrandom : IsRandomMeasure (fun x : Measure S ↦ x) (poissonKernel S μ) :=
    ⟨measurable_id, Kallenberg.Internal.PointProcesses.ae_isBoundedlyFinite_of_isPoissonProcess hproc⟩
  have hbind : (poissonKernel S μ).bind (fun x : Measure S ↦ x) = μ :=
    Kallenberg.Internal.PointProcesses.bind_eq_of_isPoissonProcess hproc
  let _ : SigmaFinite ((poissonKernel S μ).bind (fun x : Measure S ↦ x)) := by
    rw [hbind]
    exact Measure.sigmaFinite_of_isBoundedlyFinite μ
  have hproc' : IsPoissonProcess (fun x : Measure S ↦ x)
      ((poissonKernel S μ).bind (fun x : Measure S ↦ x)) (poissonKernel S μ) := by
    rw [hbind]
    exact hproc
  have hm := (isPoissonProcess_iff_mecke hrandom).mp hproc' f hf
  rw [hbind] at hm
  exact hm

private lemma measurable_lintegral_add_dirac_poissonKernel {S : Type*} [MeasurableSpace S]
    [Bornology S] [LocalizedSpace S] {f : S × Measure S → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun p : Measure S × S ↦
      ∫⁻ x : Measure S, f (p.2, x + Measure.dirac p.2) ∂(poissonKernel S p.1) := by
  let _ : IsMarkovKernel (poissonKernel S) := isMarkovKernel_poissonKernel
  let K : Kernel (Measure S × S) (Measure S) :=
    (poissonKernel S).comap Prod.fst measurable_fst
  let _ : IsSFiniteKernel K := Kernel.IsSFiniteKernel.comap (κ := poissonKernel S) measurable_fst
  have hF : Measurable fun q : (Measure S × S) × Measure S ↦
      f (q.1.2, q.2 + Measure.dirac q.1.2) := by
    apply hf.comp
    exact (measurable_snd.comp measurable_fst).prodMk
      (measurable_snd.add (Measure.measurable_dirac.comp (measurable_snd.comp measurable_fst)))
  simpa [K] using hF.lintegral_kernel_prod_right' (κ := K)

private lemma mixed_mecke {Ω S : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S] [Bornology S]
    [LocalizedSpace S] {ξ : Ω → Measure S} {lam : Measure S} {α : Ω → ℝ≥0}
    (hξ : IsMixedPoissonProcess ξ lam α P) {f : S × Measure S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ s, f (s, ξ ω) ∂(ξ ω) ∂P =
      ∫⁻ s, ∫⁻ x : Measure S, f (s, x + Measure.dirac s)
        ∂(mixedPoissonLaw lam ((P.map α).withDensity fun a ↦ (a : ℝ≥0∞))) ∂lam := by
  let _ : IsMarkovKernel (poissonKernel S) := isMarkovKernel_poissonKernel
  let _ : lam.IsBoundedlyFinite := hξ.isBoundedlyFinite
  let _ : SigmaFinite lam := Measure.sigmaFinite_of_isBoundedlyFinite lam
  let scale : ℝ≥0 → Measure S := fun a ↦ (a : ℝ≥0∞) • lam
  let η : Ω → Measure S := fun ω ↦ scale (α ω)
  let F : Measure S × Measure S → ℝ≥0∞ := fun z ↦
    ∫⁻ s, f (s, z.2) ∂(evalKernelVersion z.2)
  let J : Measure S × S → ℝ≥0∞ := fun z ↦
    ∫⁻ x : Measure S, f (z.2, x + Measure.dirac z.2) ∂(poissonKernel S z.1)
  let G : Measure S → ℝ≥0∞ := fun ν ↦ ∫⁻ s, J (ν, s) ∂(evalKernelVersion ν)
  let B : ℝ≥0 → ℝ≥0∞ := fun a ↦ ∫⁻ s, J (scale a, s) ∂lam
  have hscale : Measurable scale := Kallenberg.Internal.PointProcesses.measurable_nnreal_smul_measure
  have hη : Measurable η := hscale.comp hξ.measurable_mixing
  have hbf_scale : ∀ a : ℝ≥0, (scale a).IsBoundedlyFinite := fun a ↦
    Kallenberg.Internal.PointProcesses.isBoundedlyFinite_smul (a : ℝ≥0∞) ENNReal.coe_ne_top hξ.isBoundedlyFinite
  have hset : MeasurableSet {x : Measure S | x.IsBoundedlyFinite} :=
    BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite
  have hηbf : ∀ᵐ ν ∂(P.map η), ν.IsBoundedlyFinite := by
    rw [ae_map_iff hη.aemeasurable hset]
    exact Eventually.of_forall fun ω ↦ hbf_scale (α ω)
  have hκ : Measurable fun a : ℝ≥0 ↦ poissonKernel S (scale a) :=
    (Kernel.measurable (poissonKernel S)).comp hscale
  have hpoint : IsPointProcess ξ P :=
    Kallenberg.Internal.PointProcesses.isPointProcess_of_isCoxProcess hξ.isCoxProcess
  have hF : Measurable F := by
    let _ : IsSFiniteKernel (evalKernelVersion (S := S)) := isSFiniteKernel_evalKernelVersion
    let K : Kernel (Measure S × Measure S) S :=
      (evalKernelVersion (S := S)).comap Prod.snd measurable_snd
    let _ : IsSFiniteKernel K := Kernel.IsSFiniteKernel.comap
      (κ := evalKernelVersion (S := S)) measurable_snd
    have hfun : Measurable fun q : (Measure S × Measure S) × S ↦ f (q.2, q.1.2) :=
      hf.comp (measurable_snd.prodMk measurable_fst.snd)
    simpa [F, K] using hfun.lintegral_kernel_prod_right' (κ := K)
  have hJ : Measurable J := by
    simpa [J] using measurable_lintegral_add_dirac_poissonKernel hf
  have hG : Measurable G := by
    let K : Kernel (Measure S) S := evalKernelVersion (S := S)
    let _ : IsSFiniteKernel K := isSFiniteKernel_evalKernelVersion
    have hfun : Measurable fun q : Measure S × S ↦ J q := hJ
    simpa [G, K] using hfun.lintegral_kernel_prod_right' (κ := K)
  have hA : Measurable (Function.uncurry fun a : ℝ≥0 ↦ fun s : S ↦ J (scale a, s)) :=
    hJ.comp (hscale.prodMap measurable_id)
  have hB : Measurable B := hA.lintegral_prod_right' (ν := lam)
  have hmapη : P.map η = (P.map α).map scale :=
    (Measure.map_map hscale hξ.measurable_mixing).symm
  calc
    ∫⁻ ω, ∫⁻ s, f (s, ξ ω) ∂(ξ ω) ∂P =
        ∫⁻ z, F z ∂(P.map fun ω ↦ (η ω, ξ ω)) := by
      rw [lintegral_map hF (hη.prodMk hξ.isCoxProcess.measurable)]
      apply lintegral_congr_ae
      filter_upwards [hpoint.ae_isBoundedlyFinite] with ω hω
      dsimp [F]
      rw [evalKernelVersion_apply_of_isBoundedlyFinite hω]
    _ = ∫⁻ z, F z ∂((P.map η) ⊗ₘ poissonKernel S) := by
      rw [hξ.isCoxProcess.hasCondDistrib.map_eq]
    _ = ∫⁻ ν, ∫⁻ x : Measure S, F (ν, x) ∂(poissonKernel S ν) ∂(P.map η) :=
      Measure.lintegral_compProd hF
    _ = ∫⁻ ν, ∫⁻ x : Measure S, (∫⁻ s, f (s, x) ∂x) ∂(poissonKernel S ν) ∂(P.map η) := by
      apply lintegral_congr_ae
      filter_upwards [hηbf] with ν hν
      apply lintegral_congr_ae
      filter_upwards [ae_isBoundedlyFinite_poissonKernel_of_isBoundedlyFinite hν] with x hx
      dsimp [F]
      rw [evalKernelVersion_apply_of_isBoundedlyFinite hx]
    _ = ∫⁻ ν, ∫⁻ s, ∫⁻ x : Measure S, f (s, x + Measure.dirac s)
        ∂(poissonKernel S ν) ∂ν ∂(P.map η) := by
      apply lintegral_congr_ae
      filter_upwards [hηbf] with ν hν
      exact mecke_poissonKernel hν hf
    _ = ∫⁻ ν, G ν ∂(P.map η) := by
      apply lintegral_congr_ae
      filter_upwards [hηbf] with ν hν
      dsimp [G, J]
      rw [evalKernelVersion_apply_of_isBoundedlyFinite hν]
    _ = ∫⁻ a, G (scale a) ∂(P.map α) := by
      rw [hmapη, lintegral_map hG hscale]
    _ = ∫⁻ a, (a : ℝ≥0∞) * B a ∂(P.map α) := by
      apply lintegral_congr
      intro a
      dsimp [G, B]
      rw [evalKernelVersion_apply_of_isBoundedlyFinite (hbf_scale a),
        lintegral_smul_measure, smul_eq_mul]
    _ = ∫⁻ a, B a ∂((P.map α).withDensity fun a ↦ (a : ℝ≥0∞)) := by
      rw [lintegral_withDensity_eq_lintegral_mul (P.map α) measurable_coe_nnreal_ennreal hB]
      rfl
    _ = ∫⁻ s, ∫⁻ a, J (scale a, s) ∂((P.map α).withDensity fun a ↦ (a : ℝ≥0∞)) ∂lam := by
      simpa [B] using lintegral_lintegral_swap
        (μ := (P.map α).withDensity fun a ↦ (a : ℝ≥0∞)) (ν := lam) hA.aemeasurable
    _ = ∫⁻ s, ∫⁻ x : Measure S, f (s, x + Measure.dirac s)
        ∂(mixedPoissonLaw lam ((P.map α).withDensity fun a ↦ (a : ℝ≥0∞))) ∂lam := by
      apply lintegral_congr
      intro s
      have hadd : Measurable fun x : Measure S ↦ x + Measure.dirac s :=
        measurable_id.add (Measure.measurable_dirac.comp measurable_const)
      rw [mixedPoissonLaw]
      exact (Measure.lintegral_bind hκ.aemeasurable
        (hf.comp (measurable_const.prodMk hadd)).aemeasurable).symm

/-- [kallenberg2021], Theorem 31.10 (i): a mixed Poisson process has Palm kernels for its base
measure, and the reduced Palm law is the size-biased mixed Poisson law. -/
theorem exists_isPalmKernel_and_map_sub_dirac_eq_mixedPoissonLaw {Ω S : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
    [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} {lam : Measure S}
    [StandardBorelSpace S] {α : Ω → ℝ≥0}
    (hξ : IsMixedPoissonProcess ξ lam α P) :
    (∃ κ, IsPalmKernel κ lam ξ (fun ω ↦ (ξ ω).boundedlyFiniteVersion) P) ∧
      ∀ κ, IsPalmKernel κ lam ξ (fun ω ↦ (ξ ω).boundedlyFiniteVersion) P →
        ∀ᵐ s ∂lam, ((κ s).map fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S) - Measure.dirac s) =
          mixedPoissonLaw lam ((P.map α).withDensity fun a ↦ (a : ℝ≥0∞)) := by
  let _ : StandardBorelSpace (BoundedlyFiniteMeasure S) := standardBorelSpace_boundedlyFiniteMeasure
  let _ : lam.IsBoundedlyFinite := hξ.isBoundedlyFinite
  let _ : SigmaFinite lam := Measure.sigmaFinite_of_isBoundedlyFinite lam
  have hpoint : IsPointProcess ξ P :=
    Kallenberg.Internal.PointProcesses.isPointProcess_of_isCoxProcess hξ.isCoxProcess
  have hη : Measurable fun ω ↦ (ξ ω).boundedlyFiniteVersion :=
    Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hpoint.measurable
  let _ : SigmaFinite (campbellMeasure ξ (fun ω ↦ (ξ ω).boundedlyFiniteVersion) P) :=
    sigmaFinite_campbellMeasure_boundedlyFiniteVersion hpoint.toIsRandomMeasure
  have hac : P.bind ξ ≪ lam := by
    rw [bind_eq_intensity_mixedPoissonLaw hξ]
    exact Measure.smul_absolutelyContinuous
  obtain ⟨κ₀, hκ₀⟩ := exists_isPalmKernel_of_absolutelyContinuous
    hpoint.toIsRandomMeasure hη lam hac
  refine ⟨⟨κ₀, hκ₀⟩, fun κ hκ ↦ ?_⟩
  let Q : Measure (Measure S) :=
    mixedPoissonLaw lam ((P.map α).withDensity fun a ↦ (a : ℝ≥0∞))
  have : SFinite Q := sFinite_mixedPoissonLaw _ _
  have := isSFiniteKernel_addDiracKernel Q
  have hae := ae_eq_map_coe_of_forall_lintegral_eq hpoint.toIsRandomMeasure hκ (L := addDiracKernel Q)
    (ae_of_all _ (addDiracKernel_not_isBoundedlyFinite (ae_isBoundedlyFinite_mixedPoissonLaw hξ.isBoundedlyFinite _)))
    (fun f hf ↦ (mixed_mecke hξ hf).trans (lintegral_congr fun s ↦ (lintegral_addDiracKernel Q s (hf.comp measurable_prodMk_left)).symm))
  exact hae.mono fun s hs ↦ map_coe_sub_dirac_eq_of_map_coe_eq (hs.trans (addDiracKernel_apply Q s))

/-- The integral `∫ aⁿ e^{-ab} m(da)`. -/
private noncomputable def mixMoment (m : Measure ℝ≥0) (b : ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ a, ENNReal.ofReal ((a : ℝ) ^ n * Real.exp (-((a : ℝ) * (b : ℝ)))) ∂m

private lemma measurable_momentIntegrand (b : ℝ≥0) (n : ℕ) :
    Measurable fun a : ℝ≥0 ↦ ENNReal.ofReal ((a : ℝ) ^ n * Real.exp (-((a : ℝ) * (b : ℝ)))) := by
  fun_prop

private lemma mixMoment_withDensity (m : Measure ℝ≥0) (b : ℝ≥0) (n : ℕ) :
    mixMoment (m.withDensity fun a ↦ (a : ℝ≥0∞)) b n = mixMoment m b (n + 1) := by
  rw [mixMoment, mixMoment, lintegral_withDensity_eq_lintegral_mul m
    measurable_coe_nnreal_ennreal (measurable_momentIntegrand b n)]
  apply lintegral_congr
  intro a
  simp only [Pi.mul_apply]
  rw [ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_mul (NNReal.coe_nonneg a)]
  congr 1
  ring

private lemma poissonKernel_count {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {μ : Measure S} (hμ : μ.IsBoundedlyFinite) {B : Set S}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (n : ℕ) :
    poissonKernel S μ {x : Measure S | x B = (n : ℝ≥0∞)} =
      ENNReal.ofReal (Real.exp (-((μ B).toNNReal : ℝ)) * ((μ B).toNNReal : ℝ) ^ n / Nat.factorial n) := by
  let _ : μ.IsBoundedlyFinite := hμ
  have hproc : IsPoissonProcess (fun x : Measure S ↦ x) μ (poissonKernel S μ) :=
    (Kallenberg.Internal.PointProcesses.isPoissonKernel_poissonKernel (S := S)).1.isPoissonProcess μ hμ
  have hfin : μ B ≠ ∞ := (hμ.measure_lt_top_of_isBounded hBb).ne
  have hlaw := hproc.hasLaw_apply B hB hfin
  have hmeas : Measurable fun x : Measure S ↦ x B := Measure.measurable_coe hB
  calc
    poissonKernel S μ {x : Measure S | x B = (n : ℝ≥0∞)} =
        (poissonKernel S μ).map (fun x : Measure S ↦ x B) {(n : ℝ≥0∞)} :=
      (Measure.map_apply hmeas (measurableSet_singleton _)).symm
    _ = ((poissonMeasure (μ B).toNNReal).map fun k : ℕ ↦ (k : ℝ≥0∞)) {(n : ℝ≥0∞)} := by
      rw [hlaw.map_eq]
    _ = poissonMeasure (μ B).toNNReal {n} := by
      rw [Measure.map_apply measurable_from_nat (measurableSet_singleton _)]
      congr 1
      ext k
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact Nat.cast_injective.eq_iff
    _ = ENNReal.ofReal (Real.exp (-((μ B).toNNReal : ℝ)) * ((μ B).toNNReal : ℝ) ^ n / Nat.factorial n) :=
      poissonMeasure_singleton _ _

private lemma mixedPoissonLaw_count {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {lam : Measure S} (hlam : lam.IsBoundedlyFinite) (m : Measure ℝ≥0)
    {B : Set S} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (n : ℕ) :
    mixedPoissonLaw lam m {x : Measure S | x B = (n : ℝ≥0∞)} =
      ENNReal.ofReal (((lam B).toNNReal : ℝ) ^ n / Nat.factorial n) * mixMoment m (lam B).toNNReal n := by
  let b : ℝ≥0 := (lam B).toNNReal
  have hκ : Measurable fun a : ℝ≥0 ↦ poissonKernel S ((a : ℝ≥0∞) • lam) :=
    (Kernel.measurable (poissonKernel S)).comp
      Kallenberg.Internal.PointProcesses.measurable_nnreal_smul_measure
  have hEvent : MeasurableSet {x : Measure S | x B = (n : ℝ≥0∞)} :=
    measurableSet_eq_fun (Measure.measurable_coe hB) measurable_const
  have hbf : ∀ a : ℝ≥0, ((a : ℝ≥0∞) • lam).IsBoundedlyFinite := fun a ↦
    Kallenberg.Internal.PointProcesses.isBoundedlyFinite_smul (a : ℝ≥0∞) ENNReal.coe_ne_top hlam
  rw [mixedPoissonLaw, Measure.bind_apply hEvent hκ.aemeasurable]
  simp_rw [poissonKernel_count (hbf _) hB hBb]
  rw [mixMoment, ← lintegral_const_mul _ (measurable_momentIntegrand b n)]
  apply lintegral_congr
  intro a
  have hr : (((a : ℝ≥0∞) • lam) B).toNNReal = a * b := by
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.toNNReal_mul]
    simp [b]
  rw [hr]
  simp only [NNReal.coe_mul]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ ((b : ℝ) ^ n / Nat.factorial n))]
  congr 1
  ring

private lemma ae_eq_one_of_mixMoment_eq {m : Measure ℝ≥0} [IsProbabilityMeasure m]
    {b : ℝ≥0} (hb : 0 < b)
    (h₁₀ : mixMoment m b 1 = mixMoment m b 0)
    (h₂₁ : mixMoment m b 2 = mixMoment m b 1) :
    ∀ᵐ a ∂m, a = 1 := by
  have hbR : 0 < (b : ℝ) := hb
  have hpoint : ∀ a : ℝ≥0,
      ENNReal.ofReal ((a : ℝ) * Real.exp (-((a : ℝ) * (b : ℝ)))) ≤
        ENNReal.ofReal (1 / (b : ℝ)) := by
    intro a
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_neg, inv_eq_one_div,
      show (a : ℝ) * (1 / Real.exp ((a : ℝ) * (b : ℝ))) =
        (a : ℝ) / Real.exp ((a : ℝ) * (b : ℝ)) by ring]
    apply (div_le_div_iff₀ (Real.exp_pos _) hbR).2
    have h := Real.add_one_le_exp ((a : ℝ) * (b : ℝ))
    nlinarith [NNReal.coe_nonneg a]
  have hU₁_top : mixMoment m b 1 ≠ ∞ := by
    apply ne_of_lt
    calc
      mixMoment m b 1 ≤ ∫⁻ _ : ℝ≥0, ENNReal.ofReal (1 / (b : ℝ)) ∂m := by
        exact lintegral_mono (fun a ↦ by simpa only [pow_one] using hpoint a)
      _ = ENNReal.ofReal (1 / (b : ℝ)) := by simp
      _ < ∞ := ENNReal.ofReal_lt_top
  have hSqMeas : Measurable fun a : ℝ≥0 ↦
      ENNReal.ofReal (((a : ℝ) - 1) ^ 2 * Real.exp (-((a : ℝ) * (b : ℝ)))) := by
    fun_prop
  have hpointSq : ∀ a : ℝ≥0,
      ENNReal.ofReal (((a : ℝ) - 1) ^ 2 * Real.exp (-((a : ℝ) * (b : ℝ)))) +
          2 * ENNReal.ofReal ((a : ℝ) * Real.exp (-((a : ℝ) * (b : ℝ)))) =
        ENNReal.ofReal ((a : ℝ) ^ 2 * Real.exp (-((a : ℝ) * (b : ℝ)))) +
          ENNReal.ofReal (Real.exp (-((a : ℝ) * (b : ℝ)))) := by
    intro a
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
    congr 1
    ring
  have hexpand :
      (∫⁻ a, ENNReal.ofReal (((a : ℝ) - 1) ^ 2 * Real.exp (-((a : ℝ) * (b : ℝ)))) ∂m) +
          2 * mixMoment m b 1 = mixMoment m b 2 + mixMoment m b 0 := by
    simp only [mixMoment, pow_zero, pow_one, one_mul]
    calc
      (∫⁻ a, ENNReal.ofReal (((a : ℝ) - 1) ^ 2 * Real.exp (-((a : ℝ) * (b : ℝ)))) ∂m) +
          2 * ∫⁻ a, ENNReal.ofReal ((a : ℝ) * Real.exp (-((a : ℝ) * (b : ℝ)))) ∂m =
        ∫⁻ a, (ENNReal.ofReal (((a : ℝ) - 1) ^ 2 * Real.exp (-((a : ℝ) * (b : ℝ)))) +
          2 * ENNReal.ofReal ((a : ℝ) * Real.exp (-((a : ℝ) * (b : ℝ))))) ∂m := by
        rw [lintegral_add_left hSqMeas,
          lintegral_const_mul _ (by simpa only [pow_one] using measurable_momentIntegrand b 1)]
      _ = ∫⁻ a, (ENNReal.ofReal ((a : ℝ) ^ 2 * Real.exp (-((a : ℝ) * (b : ℝ)))) +
          ENNReal.ofReal (Real.exp (-((a : ℝ) * (b : ℝ))))) ∂m :=
        lintegral_congr hpointSq
      _ = (∫⁻ a, ENNReal.ofReal ((a : ℝ) ^ 2 * Real.exp (-((a : ℝ) * (b : ℝ)))) ∂m) +
          ∫⁻ a, ENNReal.ofReal (Real.exp (-((a : ℝ) * (b : ℝ)))) ∂m := by
        rw [lintegral_add_left (measurable_momentIntegrand b 2)]
  have hsum : mixMoment m b 2 + mixMoment m b 0 = 2 * mixMoment m b 1 := by
    rw [h₂₁, h₁₀]
    ring
  have hcancel :
      (∫⁻ a, ENNReal.ofReal (((a : ℝ) - 1) ^ 2 * Real.exp (-((a : ℝ) * (b : ℝ)))) ∂m) +
          2 * mixMoment m b 1 = 0 + 2 * mixMoment m b 1 := by
    rw [zero_add]
    exact hexpand.trans hsum
  have hsquare :
      (∫⁻ a, ENNReal.ofReal (((a : ℝ) - 1) ^ 2 * Real.exp (-((a : ℝ) * (b : ℝ)))) ∂m) = 0 :=
    (ENNReal.add_left_inj (ENNReal.mul_ne_top (by simp : (2 : ℝ≥0∞) ≠ ∞) hU₁_top)).1 hcancel
  have hzero := (lintegral_eq_zero_iff hSqMeas).mp hsquare
  filter_upwards [hzero] with a ha
  have hle : ((a : ℝ) - 1) ^ 2 * Real.exp (-((a : ℝ) * (b : ℝ))) ≤ 0 :=
    ENNReal.ofReal_eq_zero.mp ha
  have hsq : ((a : ℝ) - 1) ^ 2 ≤ 0 := by
    nlinarith [Real.exp_pos (-((a : ℝ) * (b : ℝ)))]
  have hz : (a : ℝ) - 1 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  exact_mod_cast sub_eq_zero.mp hz

private lemma isPoissonProcess_of_map_eq_poissonKernel {Ω S : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {ξ : Ω → Measure S} {lam : Measure S} {α : Ω → ℝ≥0}
    (hξ : IsMixedPoissonProcess ξ lam α P) (hmap : P.map ξ = poissonKernel S lam) :
    IsPoissonProcess ξ lam P := by
  let _ : IsMarkovKernel (poissonKernel S) := isMarkovKernel_poissonKernel
  let _ : lam.IsBoundedlyFinite := hξ.isBoundedlyFinite
  have hlaw : HasLaw ξ (poissonKernel S lam) P :=
    ⟨hξ.isCoxProcess.measurable.aemeasurable, hmap⟩
  have hcox : IsCoxProcess ξ (fun _ : Ω ↦ lam) P := by
    refine ⟨?_, hξ.isCoxProcess.measurable, Kallenberg.Internal.PointProcesses.hasCondDistrib_const_iff.mpr hlaw⟩
    exact ⟨measurable_const, Eventually.of_forall fun _ ↦ hξ.isBoundedlyFinite⟩
  exact Kallenberg.Internal.PointProcesses.isCoxProcess_const_iff.mp hcox

private lemma isPoissonProcess_of_ae_map_sub_dirac_eq_map {Ω S : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} {lam : Measure S}
    {α : Ω → ℝ≥0} (hξ : IsMixedPoissonProcess ξ lam α P)
    {κ : Kernel S (BoundedlyFiniteMeasure S)}
    (hκ : IsPalmKernel κ lam ξ (fun ω ↦ (ξ ω).boundedlyFiniteVersion) P)
    (hred : ∀ᵐ s ∂lam, ((κ s).map fun μ : BoundedlyFiniteMeasure S ↦
      (μ : Measure S) - Measure.dirac s) = P.map ξ) : IsPoissonProcess ξ lam P := by
  by_cases hlam : lam = 0
  · subst lam
    apply isPoissonProcess_of_map_eq_poissonKernel hξ
    rw [map_eq_mixedPoissonLaw hξ, mixedPoissonLaw]
    have hfun : (fun a : ℝ≥0 ↦ poissonKernel S ((a : ℝ≥0∞) • (0 : Measure S))) =
        fun _ ↦ poissonKernel S (0 : Measure S) := by
      funext a
      simp
    rw [hfun, Measure.bind_const]
    simp
  · have hLaw : ∀ᵐ s ∂lam,
        mixedPoissonLaw lam ((P.map α).withDensity fun a ↦ (a : ℝ≥0∞)) =
          mixedPoissonLaw lam (P.map α) := by
      filter_upwards [(exists_isPalmKernel_and_map_sub_dirac_eq_mixedPoissonLaw hξ).2 κ hκ,
        hred] with s hs hsred
      exact hs.symm.trans (hsred.trans (map_eq_mixedPoissonLaw hξ))
    have hUn : lam (⋃ n, LocalizedSpace.seq S n) ≠ 0 := by
      rw [LocalizedSpace.iUnion_seq]
      exact Measure.measure_univ_ne_zero.mpr hlam
    obtain ⟨k, hk⟩ := exists_measure_pos_of_not_measure_iUnion_null hUn
    let B : Set S := LocalizedSpace.seq S k
    have hB : MeasurableSet B := LocalizedSpace.measurableSet_seq k
    have hBb : Bornology.IsBounded B := LocalizedSpace.isBounded_seq k
    have hB0 : lam B ≠ 0 := hk.ne'
    have hBtop : lam B ≠ ∞ := (hξ.isBoundedlyFinite.measure_lt_top_of_isBounded hBb).ne
    obtain ⟨s, -, hsLaw⟩ := ((frequently_ae_mem_iff.2 hB0).and_eventually hLaw).exists
    let b : ℝ≥0 := (lam B).toNNReal
    have hb : 0 < b := ENNReal.toNNReal_pos hB0 hBtop
    have hcount : ∀ n : ℕ,
        ENNReal.ofReal ((b : ℝ) ^ n / Nat.factorial n) * mixMoment (P.map α) b (n + 1) =
          ENNReal.ofReal ((b : ℝ) ^ n / Nat.factorial n) * mixMoment (P.map α) b n := by
      intro n
      have h := congrArg (fun Q : Measure (Measure S) ↦ Q {x : Measure S | x B = (n : ℝ≥0∞)}) hsLaw
      rw [mixedPoissonLaw_count hξ.isBoundedlyFinite _ hB hBb n,
        mixedPoissonLaw_count hξ.isBoundedlyFinite _ hB hBb n,
        mixMoment_withDensity] at h
      exact h
    have hfactor : ∀ n : ℕ,
        ENNReal.ofReal ((b : ℝ) ^ n / Nat.factorial n) ≠ 0 ∧
          ENNReal.ofReal ((b : ℝ) ^ n / Nat.factorial n) ≠ ∞ := by
      intro n
      exact ⟨ENNReal.ofReal_ne_zero_iff.mpr (by positivity), ENNReal.ofReal_ne_top⟩
    have h₁₀ : mixMoment (P.map α) b 1 = mixMoment (P.map α) b 0 :=
      (ENNReal.mul_right_inj (hfactor 0).1 (hfactor 0).2).1 (by simpa using hcount 0)
    have h₂₁ : mixMoment (P.map α) b 2 = mixMoment (P.map α) b 1 :=
      (ENNReal.mul_right_inj (hfactor 1).1 (hfactor 1).2).1 (by simpa using hcount 1)
    have hαm : ∀ᵐ a ∂(P.map α), a = 1 := ae_eq_one_of_mixMoment_eq hb h₁₀ h₂₁
    have hα : ∀ᵐ ω ∂P, α ω = 1 := by
      have hset : MeasurableSet {a : ℝ≥0 | a = 1} :=
        measurableSet_eq_fun measurable_id measurable_const
      simpa only [id_eq] using (ae_map_iff hξ.measurable_mixing.aemeasurable hset).1 hαm
    apply isPoissonProcess_of_map_eq_poissonKernel hξ
    have hm : P.map α = Measure.dirac 1 := by
      calc
        P.map α = P.map (fun _ : Ω ↦ (1 : ℝ≥0)) := Measure.map_congr hα
        _ = Measure.dirac 1 := by simp
    rw [map_eq_mixedPoissonLaw hξ, hm, mixedPoissonLaw]
    have hmeas : Measurable fun a : ℝ≥0 ↦ poissonKernel S ((a : ℝ≥0∞) • lam) :=
      (Kernel.measurable (poissonKernel S)).comp
        Kallenberg.Internal.PointProcesses.measurable_nnreal_smul_measure
    rw [Measure.dirac_bind hmeas]
    simp

/-- [kallenberg2021], Theorem 31.10 (ii): the reduced Palm law of a mixed Poisson process agrees
with its own law almost everywhere exactly when the process is Poisson with the same intensity. -/
theorem ae_map_sub_dirac_eq_map_iff_isPoissonProcess_of_isMixedPoissonProcess {Ω S : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
    [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} {lam : Measure S}
    [StandardBorelSpace S] {α : Ω → ℝ≥0}
    (hξ : IsMixedPoissonProcess ξ lam α P) {κ : Kernel S (BoundedlyFiniteMeasure S)}
    (hκ : IsPalmKernel κ lam ξ (fun ω ↦ (ξ ω).boundedlyFiniteVersion) P) :
    (∀ᵐ s ∂lam, ((κ s).map fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S) - Measure.dirac s) = P.map ξ) ↔
      IsPoissonProcess ξ lam P := by
  have : lam.IsBoundedlyFinite := hξ.isBoundedlyFinite
  have : SigmaFinite lam := Measure.sigmaFinite_of_isBoundedlyFinite lam
  exact ⟨isPoissonProcess_of_ae_map_sub_dirac_eq_map hξ hκ, fun hPois ↦ ae_map_sub_dirac_eq_map_of_isPoissonProcess
    (Kallenberg.Internal.PointProcesses.isPointProcess_of_isPoissonProcess hPois).toIsRandomMeasure hPois hκ⟩

end Kallenberg.Internal.PalmMeasures
