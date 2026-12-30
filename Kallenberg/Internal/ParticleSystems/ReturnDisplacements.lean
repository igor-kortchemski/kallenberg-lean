/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.MotionLaws
public import Kallenberg.Internal.PointProcesses.KernelTransformComposition
-- `import all` for the private `expNeg_integral_kernel_comp`
import all Kallenberg.Internal.PointProcesses.KernelTransformComposition
public import Kallenberg.Internal.PointProcesses.MarkedProcessDisintegration
-- `import all` for the private `ae_fst_eq_of_isRandomization`
import all Kallenberg.Internal.PointProcesses.MarkedProcessDisintegration
-- `import all` for the private `integral_expNeg_mem_Icc`
import all Kallenberg.Internal.ParticleSystems.RowLaplace
import Kallenberg.PointProcesses.LaplaceTransforms
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.Internal.PointProcesses.Laplace
import Kallenberg.Internal.PointProcesses.ExpNeg
import Kallenberg.Internal.Renewal.RenewalMeasure
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.MeasureTheory.Measure.Prod

/-! # Auxiliary results: Forward and reverse marking identities

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ConstantVelocities`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ParticleSystems.ReturnDisplacements

variable {d : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin d)

private lemma isNonLattice_conv {μ ν : Measure D} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsNonLattice μ) : IsNonLattice (μ.conv ν) := by
  intro H hH hne a
  refine lt_of_le_of_ne prob_le_one fun h1 => ?_
  have hmeas : MeasurableSet {x : D | x - a ∈ H} :=
    (hH.preimage (continuous_id.sub continuous_const)).measurableSet
  have hprod_meas : MeasurableSet {p : D × D | p.1 + p.2 - a ∈ H} :=
    (hH.preimage ((continuous_fst.add continuous_snd).sub continuous_const)).measurableSet
  have hprod : (μ.prod ν) {p : D × D | p.1 + p.2 - a ∈ H} = 1 := by
    rw [← h1, Measure.conv]
    rw [Measure.map_apply (f := fun p : D × D => p.1 + p.2)
      (measurable_fst.add measurable_snd) hmeas]
    rfl
  have hae_prod : ∀ᵐ p ∂(μ.prod ν), p.1 + p.2 - a ∈ H :=
    (mem_ae_iff_prob_eq_one hprod_meas).2 hprod
  have h_ae_ae : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, x + y - a ∈ H :=
    (Measure.ae_prod_iff_ae_ae (p := fun p : D × D => p.1 + p.2 - a ∈ H) hprod_meas).1 hae_prod
  have h_ae_ae' : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, x + y - a ∈ H :=
    (Measure.ae_ae_comm (p := fun x y : D => x + y - a ∈ H) hprod_meas).1 h_ae_ae
  have hex : ∃ y : D, ∀ᵐ x ∂μ, x + y - a ∈ H := by
    have hne0 : ν (Set.univ : Set D) ≠ 0 := by simp
    have hres : ∀ᵐ y ∂ν.restrict (Set.univ : Set D), ∀ᵐ x ∂μ, x + y - a ∈ H := by
      rwa [Measure.restrict_univ]
    obtain ⟨y, -, hy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hne0 hres
    exact ⟨y, hy⟩
  obtain ⟨y, hy⟩ := hex
  have hy' : ∀ᵐ x ∂μ, x - (a - y) ∈ H := by
    filter_upwards [hy] with x hx
    convert hx using 1
    abel
  have hmeas' : MeasurableSet {x : D | x - (a - y) ∈ H} :=
    (hH.preimage (continuous_id.sub continuous_const)).measurableSet
  have hμ1 : μ {x : D | x - (a - y) ∈ H} = 1 :=
    (mem_ae_iff_prob_eq_one hmeas').1 hy'
  have hlt := hμ H hH hne (a - y)
  rw [hμ1] at hlt
  exact lt_irrefl 1 hlt

private lemma isNonLattice_map_smul {μ : Measure D} [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t)
    (hμ : IsNonLattice μ) : IsNonLattice (μ.map (t • ·)) := by
  intro H hH hne a
  refine lt_of_le_of_ne prob_le_one fun h1 => ?_
  have hmeas : MeasurableSet {x : D | x - a ∈ H} :=
    (hH.preimage (continuous_id.sub continuous_const)).measurableSet
  have hpre : μ {v : D | t • v - a ∈ H} = 1 := by
    rw [Measure.map_apply (continuous_const_smul t).measurable hmeas] at h1
    simpa [Set.preimage] using h1
  let H' : AddSubgroup D :=
    { carrier := {v : D | t • v ∈ H}
      zero_mem' := by simp
      add_mem' := fun {v w} hv hw => by
        change t • (v + w) ∈ H
        rw [smul_add]
        exact H.add_mem hv hw
      neg_mem' := fun {v} hv => by
        change t • (-v) ∈ H
        rw [smul_neg]
        exact H.neg_mem hv }
  have hH' : IsClosed (H' : Set D) := hH.preimage (continuous_const_smul t)
  have hne' : H' ≠ ⊤ := by
    intro htop
    apply hne
    refine (AddSubgroup.eq_top_iff' H).2 fun y => ?_
    have hy : t⁻¹ • y ∈ H' := by
      rw [htop]
      exact AddSubgroup.mem_top _
    change t • (t⁻¹ • y) ∈ H at hy
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] at hy
    exact hy
  have hset : {v : D | v - t⁻¹ • a ∈ H'} = {v : D | t • v - a ∈ H} := by
    ext v
    change t • (v - t⁻¹ • a) ∈ H ↔ t • v - a ∈ H
    rw [smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hcontra : μ {v : D | v - t⁻¹ • a ∈ H'} = 1 := by
    rw [hset]
    exact hpre
  have hlt := hμ H' hH' hne' (t⁻¹ • a)
  rw [hcontra] at hlt
  exact lt_irrefl 1 hlt

private lemma displacementKernel_conv {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd₂ E] (ν η : Measure E) [SFinite ν] [SFinite η] :
    displacementKernel (ν.conv η) = displacementKernel η ∘ₖ displacementKernel ν := by
  refine Kernel.ext fun x => Measure.ext fun B hB => ?_
  rw [Kernel.comp_apply' _ _ _ hB]
  rw [Kallenberg.displacementKernel_apply (ν.conv η) x]
  rw [Measure.map_apply (measurable_const_add x) hB]
  have hpre_meas : MeasurableSet ((fun y : E => x + y) ⁻¹' B) :=
    (measurable_const_add x) hB
  rw [Measure.conv, Measure.map_apply (f := fun p : E × E => p.1 + p.2)
    (measurable_fst.add measurable_snd) hpre_meas]
  have hpre : (fun p : E × E => p.1 + p.2) ⁻¹' ((fun y : E => x + y) ⁻¹' B)
      = {p : E × E | x + (p.1 + p.2) ∈ B} := rfl
  rw [hpre]
  have hmeas : MeasurableSet {p : E × E | x + (p.1 + p.2) ∈ B} :=
    ((measurable_const_add x).comp (measurable_fst.add measurable_snd)) hB
  rw [Measure.prod_apply hmeas]
  rw [Kallenberg.displacementKernel_apply ν x]
  rw [lintegral_map (Kernel.measurable_coe (displacementKernel η) hB)
    (measurable_const_add x)]
  refine lintegral_congr fun z => ?_
  rw [Kallenberg.displacementKernel_apply η (x + z)]
  rw [Measure.map_apply (measurable_const_add (x + z)) hB]
  congr 1
  ext w
  change x + (z + w) ∈ B ↔ (x + z) + w ∈ B
  rw [add_assoc]

private lemma integral_expNeg_randomizationKernel_const {E : Type*} [MeasurableSpace E]
    {ρ : Measure E} [IsProbabilityMeasure ρ] {F : E × E → ℝ≥0∞} (hF : Measurable F) (y : E) :
    (∫ p, ENNReal.expNeg (F p) ∂(randomizationKernel (Kernel.const E ρ) y))
      = ∫ v, ENNReal.expNeg (F (y, v)) ∂ρ := by
  rw [Kallenberg.randomizationKernel_apply (Kernel.const E ρ) y, Kernel.const_apply,
    Measure.dirac_prod]
  rw [integral_map (μ := ρ) (φ := Prod.mk y) (f := fun p : E × E => ENNReal.expNeg (F p))
    measurable_prodMk_left.aemeasurable
    ((Kallenberg.Internal.PointProcesses.measurable_expNeg.comp hF).aestronglyMeasurable)]

private lemma negLog_integral_expNeg_comp {κ₁ κ₂ : Kernel D D} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {f : D → ℝ≥0∞} (hf : Measurable f) (x : D) :
    ENNReal.negLog (∫ y, ENNReal.expNeg (f y) ∂(κ₂ ∘ₖ κ₁) x)
      = ENNReal.negLog (∫ z, ENNReal.expNeg
          (ENNReal.negLog (∫ y, ENNReal.expNeg (f y) ∂κ₂ z)) ∂κ₁ x) := by
  congr 1
  exact (Kallenberg.Internal.PointProcesses.expNeg_integral_kernel_comp (μ := κ₁) (ν := κ₂) hf x).symm

private lemma integral_expNeg_affine_conv {μ ρ : Measure D} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {t : ℝ} {f : D → ℝ≥0∞} (hf : Measurable f) (x : D) :
    (∫ v, ENNReal.expNeg (ENNReal.negLog (∫ w, ENNReal.expNeg (f (x + t • v - t • w)) ∂ρ)) ∂μ)
      = ∫ y, ENNReal.expNeg (f y) ∂displacementKernel
          ((μ.map (t • ·)).conv (ρ.map ((-t) • ·))) x := by
  let ν : Measure D := μ.map (t • ·)
  let α : Measure D := ρ.map ((-t) • ·)
  have hν : IsProbabilityMeasure ν := by dsimp only [ν]; infer_instance
  have hα : IsProbabilityMeasure α := by dsimp only [α]; infer_instance
  let F : D → ℝ := fun z => ENNReal.expNeg (f (x + z))
  have hF_meas : Measurable F :=
    (Kallenberg.Internal.PointProcesses.measurable_expNeg.comp hf).comp (measurable_const_add x)
  have hF_int_conv : Integrable F (ν.conv α) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Kallenberg.Internal.PointProcesses.expNeg_nonneg _)]
    exact Kallenberg.Internal.PointProcesses.expNeg_le_one _
  have hQ : (fun v : D => ENNReal.expNeg (ENNReal.negLog
      (∫ w, ENNReal.expNeg (f (x + t • v - t • w)) ∂ρ)))
      = fun v : D => ∫ w, ENNReal.expNeg (f (x + t • v - t • w)) ∂ρ := by
    funext v
    refine (Kallenberg.negLog_expNeg_and_expNeg_negLog).2 _ ?_
    exact Kallenberg.Internal.ParticleSystems.RowLaplace.integral_expNeg_mem_Icc (P := ρ)
      (fun w : D => f (x + t • v - t • w))
  have hF_eq : ∀ v w : D, ENNReal.expNeg (f (x + t • v - t • w)) = F (t • v + (-t) • w) := by
    intro v w
    dsimp only [F]
    congr 2
    rw [neg_smul]
    abel
  have hL : (∫ v, ∫ w, ENNReal.expNeg (f (x + t • v - t • w)) ∂ρ ∂μ)
      = ∫ v, ∫ w, F (t • v + (-t) • w) ∂ρ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards with v
    refine integral_congr_ae ?_
    filter_upwards with w
    exact hF_eq v w
  have hstep1 : (∫ v, ∫ w, F (t • v + (-t) • w) ∂ρ ∂μ)
      = ∫ v, ∫ z, F (t • v + z) ∂α ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards with v
    change (∫ w, F (t • v + (-t) • w) ∂ρ)
      = ∫ z, F (t • v + z) ∂(ρ.map ((-t) • ·))
    rw [integral_map (μ := ρ) (φ := fun w : D => (-t) • w)
      (f := fun z : D => F (t • v + z))
      (continuous_const_smul (-t)).measurable.aemeasurable
      ((hF_meas.comp (by fun_prop)).aestronglyMeasurable)]
  have hstep2 : (∫ v, ∫ z, F (t • v + z) ∂α ∂μ)
      = ∫ y, ∫ z, F (y + z) ∂α ∂ν := by
    let G : D → ℝ := fun y => ∫ z, F (y + z) ∂α
    have hG_meas : StronglyMeasurable G := by
      have huncurry : StronglyMeasurable (fun p : D × D => F (p.1 + p.2)) :=
        (hF_meas.comp (by fun_prop)).stronglyMeasurable
      simpa only [G] using huncurry.integral_prod_right' (ν := α)
    have hmap := integral_map (μ := μ) (φ := fun v : D => t • v) (f := G)
      (continuous_const_smul t).measurable.aemeasurable hG_meas.aestronglyMeasurable
    exact hmap.symm
  have hstep3 : (∫ y, ∫ z, F (y + z) ∂α ∂ν) = ∫ z, F z ∂(ν.conv α) := by
    exact (MeasureTheory.integral_conv (μ := ν) (ν := α) (f := F) hF_int_conv).symm
  have hstep4 : (∫ z, F z ∂(ν.conv α))
      = ∫ y, ENNReal.expNeg (f y) ∂displacementKernel (ν.conv α) x := by
    rw [Kallenberg.displacementKernel_apply (ν.conv α) x]
    rw [integral_map (μ := ν.conv α) (φ := fun z : D => x + z)
      (f := fun y : D => ENNReal.expNeg (f y))
      (measurable_const_add x).aemeasurable
      ((Kallenberg.Internal.PointProcesses.measurable_expNeg.comp hf).aestronglyMeasurable)]
  calc
    (∫ v, ENNReal.expNeg (ENNReal.negLog (∫ w, ENNReal.expNeg (f (x + t • v - t • w)) ∂ρ)) ∂μ)
        = ∫ v, ∫ w, ENNReal.expNeg (f (x + t • v - t • w)) ∂ρ ∂μ := by
          rw [hQ]
    _ = ∫ v, ∫ w, F (t • v + (-t) • w) ∂ρ ∂μ := hL
    _ = ∫ v, ∫ z, F (t • v + z) ∂α ∂μ := hstep1
    _ = ∫ y, ∫ z, F (y + z) ∂α ∂ν := hstep2
    _ = ∫ z, F z ∂(ν.conv α) := hstep3
    _ = ∫ y, ENNReal.expNeg (f y) ∂displacementKernel (ν.conv α) x := hstep4
    _ = ∫ y, ENNReal.expNeg (f y) ∂displacementKernel
          ((μ.map (t • ·)).conv (ρ.map ((-t) • ·))) x := rfl

private lemma step_identity {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → Measure D} {ζ : Ω → Measure (D × D)}
    {μ ρ : Measure D} {t : ℝ}
    (hf : IsRandomization ζ ξ (Kernel.const _ μ) P)
    (hb : IsRandomization (fun ω ↦ (ζ ω).freeMotion t)
      (fun ω ↦ (ζ ω).positionsAt t) (Kernel.const _ ρ) P) :
    ∀ f : D → ℝ≥0∞, Measurable f →
      (∫ ω, ENNReal.expNeg (∫⁻ y, f y ∂ξ ω) ∂P) =
      ∫ ω, ENNReal.expNeg (∫⁻ x, ENNReal.negLog
        (∫ y, ENNReal.expNeg (f y) ∂displacementKernel
          ((μ.map (t • ·)).conv (ρ.map ((-t) • ·))) x) ∂ξ ω) ∂P := by
  have hμ : IsProbabilityMeasure μ :=
    (Kallenberg.isMarkovKernel_randomizationKernel_const_iff).1 hf.isMarkovKernel
  have hρ : IsProbabilityMeasure ρ :=
    (Kallenberg.isMarkovKernel_randomizationKernel_const_iff).1 hb.isMarkovKernel
  have hrandμ : IsMarkovKernel (randomizationKernel (Kernel.const D μ)) := hf.isMarkovKernel
  have hrandρ : IsMarkovKernel (randomizationKernel (Kernel.const D ρ)) := hb.isMarkovKernel
  let ν : Measure D := μ.map (t • ·)
  let α : Measure D := ρ.map ((-t) • ·)
  have hν : IsProbabilityMeasure ν := by dsimp only [ν]; infer_instance
  have hα : IsProbabilityMeasure α := by dsimp only [α]; infer_instance
  let σ : Measure D := ν.conv α
  have hσ : IsProbabilityMeasure σ := by dsimp only [σ]; infer_instance
  intro f hf_meas
  let η : Ω → Measure (D × D) := fun ω => (ζ ω).freeMotion t
  let ξt : Ω → Measure D := fun ω => (ζ ω).positionsAt t
  let g : D × D → ℝ≥0∞ := fun p => f (p.1 - t • p.2)
  let H : D → ℝ≥0∞ := fun y => ENNReal.negLog (∫ v, ENNReal.expNeg (f (y - t • v)) ∂ρ)
  let K : D × D → ℝ≥0∞ := fun p => H (p.1 + t • p.2)
  let T : D → ℝ≥0∞ := fun x => ENNReal.negLog (∫ y, ENNReal.expNeg (f y) ∂displacementKernel σ x)
  have hg_meas : Measurable g := hf_meas.comp (by fun_prop)
  have hmeas_sum : Measurable fun p : D × D => p.1 + t • p.2 :=
    measurable_fst.add (measurable_snd.const_smul t)
  have hH_meas : Measurable H := by
    have hH_eq : H = fun y => ENNReal.negLog
        (∫ z, ENNReal.expNeg (f z) ∂displacementKernel α y) := by
      funext y
      dsimp only [H]
      congr 1
      rw [Kallenberg.displacementKernel_apply α y]
      rw [integral_map (μ := α) (φ := fun z : D => y + z)
        (f := fun z : D => ENNReal.expNeg (f z))
        (measurable_const_add y).aemeasurable
        ((Kallenberg.Internal.PointProcesses.measurable_expNeg.comp hf_meas).aestronglyMeasurable)]
      have hα : α = ρ.map ((-t) • ·) := rfl
      rw [hα]
      rw [integral_map (μ := ρ) (φ := fun v : D => (-t) • v)
        (f := fun w : D => ENNReal.expNeg (f (y + w)))
        (continuous_const_smul (-t)).measurable.aemeasurable
        ((Kallenberg.Internal.PointProcesses.measurable_expNeg.comp
          (hf_meas.comp (by fun_prop))).aestronglyMeasurable)]
      refine integral_congr_ae (μ := ρ)
        (f := fun v : D => ENNReal.expNeg (f (y - t • v)))
        (g := fun v : D => ENNReal.expNeg (f (y + (-t) • v))) ?_
      filter_upwards with v
      congr 2
      rw [neg_smul]
      abel
    rw [hH_eq]
    exact Kallenberg.Internal.PointProcesses.measurable_negLog.comp
      (Kallenberg.Internal.PointProcesses.measurable_integral_expNeg_kernel
        (ν := displacementKernel α) hf_meas)
  have hK_meas : Measurable K := hH_meas.comp hmeas_sum
  have h_i : (∫ ω, ENNReal.expNeg (∫⁻ y, f y ∂ξ ω) ∂P)
      = ∫ ω, ENNReal.expNeg (∫⁻ p, g p ∂η ω) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [Kallenberg.Internal.PointProcesses.ae_fst_eq_of_isRandomization hf] with ω hω
    congr 1
    rw [← hω]
    change (∫⁻ y : D, f y ∂(ζ ω).fst) = ∫⁻ p : D × D, g p ∂(ζ ω).freeMotion t
    have hφ_meas : Measurable fun p : D × D => (p.1 + t • p.2, p.2) :=
      (measurable_fst.add (measurable_snd.const_smul t)).prodMk measurable_snd
    rw [Measure.freeMotion, lintegral_map (g := fun p : D × D => (p.1 + t • p.2, p.2))
      hg_meas hφ_meas]
    have hg_eq : (fun q : D × D => g (q.1 + t • q.2, q.2)) = fun q : D × D => f q.1 := by
      funext q
      dsimp only [g]
      congr 2
      abel
    rw [hg_eq, Measure.fst, lintegral_map hf_meas measurable_fst]
  have hcondb := Kallenberg.condExp_expNeg_of_isKernelTransform hb (f := g) hg_meas
  have hcondb' : P[fun ω => ENNReal.expNeg (∫⁻ p, g p ∂η ω) |
        MeasurableSpace.comap ξt inferInstance] =ᵐ[P]
      fun ω => ENNReal.expNeg (∫⁻ y, H y ∂ξt ω) := by
    filter_upwards [hcondb] with ω hω
    rw [hω]
    congr 1
    refine lintegral_congr fun y => ?_
    congr 1
    exact integral_expNeg_randomizationKernel_const hg_meas y
  have h_ii : (∫ ω, ENNReal.expNeg (∫⁻ p, g p ∂η ω) ∂P)
      = ∫ ω, ENNReal.expNeg (∫⁻ y, H y ∂ξt ω) ∂P := by
    rw [← integral_condExp (μ := P) (m := MeasurableSpace.comap ξt inferInstance)
      (f := fun ω => ENNReal.expNeg (∫⁻ p, g p ∂η ω)) hb.source.measurable.comap_le]
    exact integral_congr_ae hcondb'
  have h_iii : (∫ ω, ENNReal.expNeg (∫⁻ y, H y ∂ξt ω) ∂P)
      = ∫ ω, ENNReal.expNeg (∫⁻ p, K p ∂ζ ω) ∂P := by
    refine integral_congr_ae (μ := P) ?_
    filter_upwards with ω
    congr 1
    change (∫⁻ y : D, H y ∂(ζ ω).positionsAt t) = ∫⁻ p : D × D, K p ∂ζ ω
    rw [Measure.positionsAt, lintegral_map hH_meas hmeas_sum]
  have hcondf := Kallenberg.condExp_expNeg_of_isKernelTransform hf (f := K) hK_meas
  have hcondf' : P[fun ω => ENNReal.expNeg (∫⁻ p, K p ∂ζ ω) |
        MeasurableSpace.comap ξ inferInstance] =ᵐ[P]
      fun ω => ENNReal.expNeg (∫⁻ x, T x ∂ξ ω) := by
    filter_upwards [hcondf] with ω hω
    rw [hω]
    congr 1
    refine lintegral_congr fun x => ?_
    congr 1
    rw [integral_expNeg_randomizationKernel_const hK_meas x]
    exact integral_expNeg_affine_conv hf_meas x
  have h_iv : (∫ ω, ENNReal.expNeg (∫⁻ p, K p ∂ζ ω) ∂P)
      = ∫ ω, ENNReal.expNeg (∫⁻ x, T x ∂ξ ω) ∂P := by
    rw [← integral_condExp (μ := P) (m := MeasurableSpace.comap ξ inferInstance)
      (f := fun ω => ENNReal.expNeg (∫⁻ p, K p ∂ζ ω)) hf.source.measurable.comap_le]
    exact integral_congr_ae hcondf'
  calc
    (∫ ω, ENNReal.expNeg (∫⁻ y, f y ∂ξ ω) ∂P)
        = ∫ ω, ENNReal.expNeg (∫⁻ p, g p ∂η ω) ∂P := h_i
    _ = ∫ ω, ENNReal.expNeg (∫⁻ y, H y ∂ξt ω) ∂P := h_ii
    _ = ∫ ω, ENNReal.expNeg (∫⁻ p, K p ∂ζ ω) ∂P := h_iii
    _ = ∫ ω, ENNReal.expNeg (∫⁻ x, T x ∂ξ ω) ∂P := h_iv
    _ = ∫ ω, ENNReal.expNeg (∫⁻ x, ENNReal.negLog
          (∫ y, ENNReal.expNeg (f y) ∂displacementKernel
            ((μ.map (t • ·)).conv (ρ.map ((-t) • ·))) x) ∂ξ ω) ∂P := rfl

/-- For a system of particles whose velocities have law `μ`, if at time `t > 0` the velocities are
independent of the positions, with law `ρ`, and `μ` is non-lattice, then there is a non-lattice
probability measure `σ` (the law of the return displacement `t V - t W` for independent `V` of law
`μ` and `W` of law `ρ`) such that the Laplace functional of the point process `ξ` is invariant under
independent displacements of law `σ^{*n}`, for every `n`. -/
theorem iterate {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure D} {ζ : Ω → Measure (D × D)}
    {μ ρ : Measure D} {t : ℝ≥0} (ht : 0 < t) (hn : IsNonLattice μ)
    (hf : IsRandomization ζ ξ (Kernel.const _ μ) P)
    (hb : IsRandomization (fun ω ↦ (ζ ω).freeMotion t)
      (fun ω ↦ (ζ ω).positionsAt t) (Kernel.const _ ρ) P) :
    ∃ σ : Measure D, IsProbabilityMeasure σ ∧ IsNonLattice σ ∧
      ∀ (n : ℕ) (f : D → ℝ≥0∞), Measurable f →
        (∫ ω, ENNReal.expNeg (∫⁻ y, f y ∂ξ ω) ∂P) =
        ∫ ω, ENNReal.expNeg (∫⁻ x, ENNReal.negLog
          (∫ y, ENNReal.expNeg (f y) ∂displacementKernel (σ.convPower n) x) ∂ξ ω) ∂P := by
  have hμ : IsProbabilityMeasure μ :=
    (Kallenberg.isMarkovKernel_randomizationKernel_const_iff).1 hf.isMarkovKernel
  have hρ : IsProbabilityMeasure ρ :=
    (Kallenberg.isMarkovKernel_randomizationKernel_const_iff).1 hb.isMarkovKernel
  let tR : ℝ := (t : ℝ)
  have htR : 0 < tR := by exact_mod_cast ht
  let σ : Measure D := (μ.map (tR • ·)).conv (ρ.map ((-tR) • ·))
  have hσ_prob : IsProbabilityMeasure σ := by dsimp only [σ]; infer_instance
  have hσ_nonlat : IsNonLattice σ := by
    have hμt : IsNonLattice (μ.map (tR • ·)) := isNonLattice_map_smul htR hn
    exact isNonLattice_conv hμt
  refine ⟨σ, hσ_prob, hσ_nonlat, ?_⟩
  have hstep := step_identity (t := tR) hf hb
  intro n
  induction n with
  | zero =>
    intro f hf_meas
    rw [Measure.convPower]
    refine integral_congr_ae (μ := P) ?_
    filter_upwards with ω
    congr 1
    refine lintegral_congr fun x => ?_
    have hdisp : (∫ y, ENNReal.expNeg (f y) ∂displacementKernel (Measure.dirac 0) x)
        = ENNReal.expNeg (f x) := by
      rw [Kallenberg.displacementKernel_apply (Measure.dirac 0) x]
      have hmap : (Measure.dirac (0 : D)).map (fun y : D => x + y) = Measure.dirac x := by
        rw [Measure.map_dirac]
        simp
      rw [hmap]
      simp
    rw [hdisp]
    exact ((Kallenberg.negLog_expNeg_and_expNeg_negLog).1 (f x)).symm
  | succ n ih =>
    intro f hf_meas
    have hPn : IsProbabilityMeasure (σ.convPower n) :=
      Kallenberg.Internal.Renewal.isProbabilityMeasure_convPower σ n
    have hPDn : IsMarkovKernel (displacementKernel (σ.convPower n)) :=
      Kallenberg.isMarkovKernel_displacementKernel_iff.2 hPn
    have hPDs : IsMarkovKernel (displacementKernel σ) :=
      Kallenberg.isMarkovKernel_displacementKernel_iff.2 hσ_prob
    have hcomp : ∀ x, ENNReal.negLog (∫ y, ENNReal.expNeg (f y)
        ∂displacementKernel (σ.convPower (n + 1)) x)
        = ENNReal.negLog (∫ z, ENNReal.expNeg (ENNReal.negLog (∫ y, ENNReal.expNeg (f y)
          ∂displacementKernel σ z)) ∂displacementKernel (σ.convPower n) x) := by
      intro x
      rw [Measure.convPower]
      rw [displacementKernel_conv]
      exact negLog_integral_expNeg_comp (κ₁ := displacementKernel (σ.convPower n))
        (κ₂ := displacementKernel σ) hf_meas x
    have hT_meas : Measurable fun x =>
        ENNReal.negLog (∫ y, ENNReal.expNeg (f y) ∂displacementKernel σ x) :=
      Kallenberg.Internal.PointProcesses.measurable_negLog.comp
        (Kallenberg.Internal.PointProcesses.measurable_integral_expNeg_kernel
          (ν := displacementKernel σ) hf_meas)
    have hstep_f : (∫ ω, ENNReal.expNeg (∫⁻ y, f y ∂ξ ω) ∂P)
        = ∫ ω, ENNReal.expNeg (∫⁻ x, ENNReal.negLog
          (∫ y, ENNReal.expNeg (f y) ∂displacementKernel σ x) ∂ξ ω) ∂P := by
      simpa only [σ, tR] using hstep f hf_meas
    have ih_g := ih (fun x => ENNReal.negLog
      (∫ y, ENNReal.expNeg (f y) ∂displacementKernel σ x)) hT_meas
    calc
      (∫ ω, ENNReal.expNeg (∫⁻ y, f y ∂ξ ω) ∂P)
          = ∫ ω, ENNReal.expNeg (∫⁻ x, ENNReal.negLog
              (∫ y, ENNReal.expNeg (f y) ∂displacementKernel σ x) ∂ξ ω) ∂P := hstep_f
      _ = ∫ ω, ENNReal.expNeg (∫⁻ x, ENNReal.negLog
            (∫ z, ENNReal.expNeg (ENNReal.negLog (∫ y, ENNReal.expNeg (f y)
              ∂displacementKernel σ z)) ∂displacementKernel (σ.convPower n) x) ∂ξ ω) ∂P := ih_g
      _ = ∫ ω, ENNReal.expNeg (∫⁻ x, ENNReal.negLog
            (∫ y, ENNReal.expNeg (f y) ∂displacementKernel (σ.convPower (n + 1)) x) ∂ξ ω) ∂P := by
        refine integral_congr_ae (μ := P) ?_
        filter_upwards with ω
        congr 1
        refine lintegral_congr fun x => ?_
        rw [hcomp x]

end Kallenberg.Internal.ParticleSystems.ReturnDisplacements
