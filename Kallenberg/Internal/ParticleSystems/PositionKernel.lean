/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.InvariantScattering
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.PointProcesses.LaplaceTransforms
import Kallenberg.Internal.PointProcesses.PointMeasure
import Kallenberg.Internal.ErgodicTheory.InvariantSigmaFields
import Kallenberg.Internal.ErgodicTheory.StationaryMeasureTranslationFlow
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.ProductMeasure

/-! # Auxiliary results: Displacements from marked trajectories

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ConstantVelocities`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

section ConstantVelocities

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
  {μ : Measure (EuclideanSpace ℝ (Fin d))} {ζ : Ω → Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}

/-- On a point, the randomization kernel that attaches a velocity of law `μ` maps under
`(x, v) ↦ x + t • v` to the displacement kernel of `μ.map (t • ·)`. -/
private lemma map_positionsAt_randomizationKernel_const
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (randomizationKernel (Kernel.const (EuclideanSpace ℝ (Fin d)) μ) x).map
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 + t • p.2) =
      displacementKernel (μ.map (t • ·)) x := by
  unfold randomizationKernel
  rw [Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  have hF : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 + t • p.2) := by
    fun_prop
  rw [Measure.map_map hF measurable_prodMk_left]
  rw [Kallenberg.Internal.ParticleSystems.displacementKernel_apply (μ.map (t • ·)) x,
    Measure.map_map (measurable_const_add x) (measurable_const_smul t)]
  rfl

/-- For a boundedly finite point measure `m`, the integral of the mass of `B` under the positions
map against the randomization transform kernel of `m` is the convolution of `m` with the law of
`t • γ`, where `γ` has law `μ`. -/
private lemma lintegral_positionsAt_transformKernel
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] {t : ℝ}
    {B : Set (EuclideanSpace ℝ (Fin d))} (hb : MeasurableSet B)
    {m : Measure (EuclideanSpace ℝ (Fin d))} (hbf : m.IsBoundedlyFinite) (hpt : m.IsPointMeasure) :
    ∫⁻ η, (η.map (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 + t • p.2)) B
      ∂(transformKernel (randomizationKernel (Kernel.const (EuclideanSpace ℝ (Fin d)) μ)) m) =
      (m ∗ μ.map (t • ·)) B := by
  classical
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ p.1 + t • p.2
  have hF : Measurable F := by fun_prop
  let K : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    randomizationKernel (Kernel.const (EuclideanSpace ℝ (Fin d)) μ)
  have hK : IsMarkovKernel K := by
    rw [show K = randomizationKernel (Kernel.const (EuclideanSpace ℝ (Fin d)) μ) from rfl,
      Kallenberg.Internal.ParticleSystems.isMarkovKernel_randomizationKernel_const_iff]
    infer_instance
  have hKT : IsMarkovKernel (transformKernel K) :=
    (Kallenberg.isTransformKernel_transformKernel K).1.isMarkovKernel
  obtain ⟨ι, hι, s, hs⟩ := Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hbf hpt
  have hbf' : (Measure.sum fun i ↦ Measure.dirac (s i)).IsBoundedlyFinite := by
    rwa [hs]
  rw [← hs]
  have hlaw := (Kallenberg.isTransformKernel_transformKernel K).1.apply_sum_dirac ι s hbf'
  rw [hlaw]
  unfold transformLaw
  have h_eval_meas : Measurable (fun η : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
      (η.map F) B) :=
    (Measure.measurable_coe hb).comp (Measure.measurable_map F hF)
  rw [lintegral_map (f := fun η : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
    (η.map F) B) h_eval_meas Kallenberg.Internal.PointProcesses.measurable_sum_dirac]
  let φ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
  have hφ : Measurable φ := measurable_one.indicator hb
  have hdirac : ∀ y : EuclideanSpace ℝ (Fin d), (Measure.dirac y) B = φ y := by
    intro y
    rw [Measure.dirac_apply' _ hb]
  have hterm : ∀ τ : ι → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ((Measure.sum fun j ↦ Measure.dirac (τ j)).map F) B = ∑' j, (Measure.dirac (F (τ j))) B := by
    intro τ
    rw [Measure.map_sum (f := F) hF.aemeasurable, Measure.sum_apply _ hb]
    congr 1
    ext j
    rw [Measure.map_dirac]
  have hfun_eq : (fun τ : ι → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      ((Measure.sum fun j ↦ Measure.dirac (τ j)).map F) B) =
      fun τ ↦ ∑' j, (Measure.dirac (F (τ j))) B := by
    funext τ
    exact hterm τ
  rw [hfun_eq]
  rw [lintegral_tsum]
  · have hterm_int : ∀ i : ι,
        ∫⁻ τ, (Measure.dirac (F (τ i))) B ∂Measure.infinitePi (fun j ↦ K (s j)) =
          displacementKernel (μ.map (t • ·)) (s i) B := by
      intro i
      have hfun_i : (fun τ : ι → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          (Measure.dirac (F (τ i))) B) = fun τ ↦ (φ ∘ F) (τ i) := by
        funext τ
        rw [hdirac]
        rfl
      rw [hfun_i]
      change ∫⁻ τ, (φ ∘ F) (τ i) ∂Measure.infinitePi (fun j ↦ K (s j)) =
        displacementKernel (μ.map (t • ·)) (s i) B
      rw [← lintegral_map (f := φ ∘ F)
        (g := fun τ : ι → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ τ i)
        (hφ.comp hF) (measurable_pi_apply i)]
      rw [Measure.infinitePi_map_eval]
      have h1 : ∫⁻ y, (φ ∘ F) y ∂K (s i) = (K (s i)).map F B := by
        rw [Measure.map_apply hF hb, ← lintegral_indicator_one (hF hb)]
        refine lintegral_congr fun y => ?_
        by_cases hy : F y ∈ B <;> simp [φ, hy]
      rw [h1]
      have hmap := map_positionsAt_randomizationKernel_const μ t (s i)
      simpa [K] using congrArg (fun η : Measure (EuclideanSpace ℝ (Fin d)) ↦ η B) hmap
    calc ∑' i, ∫⁻ τ, (Measure.dirac (F (τ i))) B ∂Measure.infinitePi (fun j ↦ K (s j))
        = ∑' i, displacementKernel (μ.map (t • ·)) (s i) B := tsum_congr hterm_int
      _ = ∫⁻ x, displacementKernel (μ.map (t • ·)) x B
            ∂(Measure.sum fun i ↦ Measure.dirac (s i)) := by
          rw [lintegral_sum_measure]
          simp only [lintegral_dirac]
      _ = ((Measure.sum fun i ↦ Measure.dirac (s i)) ∗ (μ.map (t • ·))) B := by
          have hconv : ((Measure.sum fun i ↦ Measure.dirac (s i)) ∗ (μ.map (t • ·))) B =
              ∫⁻ x, displacementKernel (μ.map (t • ·)) x B
                ∂(Measure.sum fun i ↦ Measure.dirac (s i)) := by
            rw [← lintegral_indicator_one hb]
            rw [Measure.lintegral_conv (μ := Measure.sum fun i ↦ Measure.dirac (s i))
              (ν := μ.map (t • ·)) (f := B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞))
              (measurable_one.indicator hb)]
            refine lintegral_congr fun x => ?_
            rw [Kallenberg.Internal.ParticleSystems.displacementKernel_apply (μ.map (t • ·)) x,
              Measure.map_apply (measurable_const_add x) hb]
            rw [← lintegral_indicator_one (measurable_const_add x hb)]
            refine lintegral_congr fun y => ?_
            by_cases hy : x + y ∈ B <;> simp [hy]
          exact hconv.symm
  · intro i
    have hmeas_i : Measurable (fun τ : ι → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        (Measure.dirac (F (τ i))) B) := by
      have : (fun τ : ι → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          (Measure.dirac (F (τ i))) B) = fun τ ↦ φ (F (τ i)) := by
        funext τ
        rw [hdirac]
      rw [this]
      exact hφ.comp (hF.comp (measurable_pi_apply i))
    exact hmeas_i.aemeasurable

/-- Conditional mean of the count in `B` at time `t`, on an event of the σ-field generated by `ξ`:
it equals the integral of the count in `B` under the convolution `ξ ∗ μ.map (t • ·)`. -/
theorem PositionKernel.mean (hζ : IsRandomization ζ ξ (Kernel.const _ μ) P)
    (t : ℝ) {B : Set (EuclideanSpace ℝ (Fin d))} (hb : MeasurableSet B)
    {H : Set Ω} (hh : MeasurableSet[MeasurableSpace.comap ξ inferInstance] H) :
    (∫⁻ ω in H, (ζ ω).positionsAt t B ∂P) =
      ∫⁻ ω in H, (ξ ω ∗ μ.map (t • ·)) B ∂P := by
  classical
  have hμ : IsProbabilityMeasure μ := by
    have h := hζ.isMarkovKernel
    rwa [Kallenberg.Internal.ParticleSystems.isMarkovKernel_randomizationKernel_const_iff] at h
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ p.1 + t • p.2
  have hF : Measurable F := by fun_prop
  let K : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    randomizationKernel (Kernel.const (EuclideanSpace ℝ (Fin d)) μ)
  have hK : IsMarkovKernel K := hζ.isMarkovKernel
  have hKT : IsMarkovKernel (transformKernel K) :=
    (Kallenberg.isTransformKernel_transformKernel K).1.isMarkovKernel
  obtain ⟨A, hA, hHA⟩ := MeasurableSpace.measurableSet_comap.mp hh
  let g : Measure (EuclideanSpace ℝ (Fin d)) ×
      Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    (Prod.fst ⁻¹' A).indicator (fun p ↦ (p.2.map F) B)
  have heval : Measurable (fun p : Measure (EuclideanSpace ℝ (Fin d)) ×
      Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ (p.2.map F) B) :=
    (Measure.measurable_coe hb).comp ((Measure.measurable_map F hF).comp measurable_snd)
  have hg : Measurable g := heval.indicator (hA.preimage measurable_fst)
  have hpair : Measurable (fun ω : Ω ↦ (ξ ω, ζ ω)) :=
    hζ.source.measurable.prodMk hζ.target.measurable
  have hR_meas : Measurable (fun m : Measure (EuclideanSpace ℝ (Fin d)) ↦
      (m ∗ μ.map (t • ·)) B) :=
    (Measure.measurable_coe hb).comp
      (Kallenberg.Internal.ErgodicTheory.measurable_conv_right (μ.map (t • ·)))
  have h1 : (∫⁻ ω in H, (ζ ω).positionsAt t B ∂P) = ∫⁻ ω, g (ξ ω, ζ ω) ∂P := by
    rw [← hHA, ← lintegral_indicator (hA.preimage hζ.source.measurable)]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ξ ω ∈ A <;> simp [g, hω, F, Measure.positionsAt]
  have h2 : ∫⁻ ω, g (ξ ω, ζ ω) ∂P =
      ∫⁻ p, g p ∂(P.map (fun ω ↦ (ξ ω, ζ ω))) := by
    rw [lintegral_map hg hpair]
  have h3 : ∫⁻ p, g p ∂(P.map (fun ω ↦ (ξ ω, ζ ω))) =
      ∫⁻ m, ∫⁻ η, g (m, η) ∂(transformKernel K m) ∂(P.map ξ) := by
    rw [show P.map (fun ω ↦ (ξ ω, ζ ω)) = (P.map ξ) ⊗ₘ transformKernel K from
      hζ.hasCondDistrib.map_eq]
    exact Measure.lintegral_compProd hg
  have h4 : ∫⁻ m, ∫⁻ η, g (m, η) ∂(transformKernel K m) ∂(P.map ξ) =
      ∫⁻ m, A.indicator (fun m ↦ ∫⁻ η, (η.map F) B ∂(transformKernel K m)) m ∂(P.map ξ) := by
    refine lintegral_congr fun m => ?_
    by_cases hm : m ∈ A <;> simp [g, hm]
  have hae_good : ∀ᵐ m ∂(P.map ξ), m.IsBoundedlyFinite ∧ m.IsPointMeasure :=
    Kallenberg.Internal.PointProcesses.ae_isBoundedlyFinite_and_isPointMeasure_map hζ.source
  have h5 : ∫⁻ m, A.indicator (fun m ↦ ∫⁻ η, (η.map F) B ∂(transformKernel K m)) m ∂(P.map ξ) =
      ∫⁻ m, A.indicator (fun m ↦ (m ∗ μ.map (t • ·)) B) m ∂(P.map ξ) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae_good] with m hm
    have h_eq : ∫⁻ η, (η.map F) B ∂(transformKernel K m) = (m ∗ μ.map (t • ·)) B := by
      simpa [F, K] using lintegral_positionsAt_transformKernel hb hm.1 hm.2
    by_cases hmA : m ∈ A <;> simp [hmA, h_eq]
  have h6 : ∫⁻ m, A.indicator (fun m ↦ (m ∗ μ.map (t • ·)) B) m ∂(P.map ξ) =
      ∫⁻ ω, A.indicator (fun m ↦ (m ∗ μ.map (t • ·)) B) (ξ ω) ∂P := by
    rw [lintegral_map (hR_meas.indicator hA) hζ.source.measurable]
  have h7 : ∫⁻ ω, A.indicator (fun m ↦ (m ∗ μ.map (t • ·)) B) (ξ ω) ∂P =
      ∫⁻ ω in H, (ξ ω ∗ μ.map (t • ·)) B ∂P := by
    calc ∫⁻ ω, A.indicator (fun m ↦ (m ∗ μ.map (t • ·)) B) (ξ ω) ∂P
        = ∫⁻ ω, (ξ ⁻¹' A).indicator (fun ω ↦ (ξ ω ∗ μ.map (t • ·)) B) ω ∂P := by
            refine lintegral_congr fun ω => ?_
            by_cases hω : ξ ω ∈ A <;> simp [hω]
      _ = ∫⁻ ω in ξ ⁻¹' A, (ξ ω ∗ μ.map (t • ·)) B ∂P :=
            lintegral_indicator (hA.preimage hζ.source.measurable) _
      _ = ∫⁻ ω in H, (ξ ω ∗ μ.map (t • ·)) B ∂P := by rw [hHA]
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))

/-- The positions at time `t` of a boundedly finite point measure form a point measure when they are
locally finite. -/
private lemma isPointMeasure_positionsAt
    {t : ℝ} {m : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hbf : m.IsBoundedlyFinite) (hpt : m.IsPointMeasure)
    (hbf_map : (m.positionsAt t).IsBoundedlyFinite) :
    (m.positionsAt t).IsPointMeasure := by
  classical
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ p.1 + t • p.2
  have hF : Measurable F := by fun_prop
  obtain ⟨ι, hι, s, hs⟩ := Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hbf hpt
  rw [← hs] at hbf_map ⊢
  have hsum : (Measure.sum fun i ↦ Measure.dirac (s i)).map F =
      Measure.sum fun i ↦ Measure.dirac (F (s i)) := by
    rw [Measure.map_sum hF.aemeasurable]
    congr 1
    ext i
    rw [Measure.map_dirac]
  have hbf_sum : (Measure.sum fun i ↦ Measure.dirac (F (s i))).IsBoundedlyFinite := by
    simpa [hsum, Measure.positionsAt, F] using hbf_map
  rw [Measure.positionsAt, show (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p.1 + t • p.2) = F from rfl, hsum]
  exact Kallenberg.Internal.PointProcesses.isPointMeasure_sum_dirac (fun i ↦ F (s i)) hbf_sum

/-- The positions at time `t` of a point process with almost surely finite sample intensity form a
point process. -/
private lemma isPointProcess_positionsAt
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {ζ : Ω → Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hξ : IsStationaryRandomMeasure ξ P) (hfin : ∀ᵐ ω ∂P, sampleIntensity ξ P ω < ∞)
    (hζ : IsRandomization ζ ξ (Kernel.const _ μ) P) (t : ℝ) :
    IsPointProcess (fun ω ↦ (ζ ω).positionsAt t) P := by
  classical
  have hμ : IsProbabilityMeasure μ := by
    have h := hζ.isMarkovKernel
    rwa [Kallenberg.Internal.ParticleSystems.isMarkovKernel_randomizationKernel_const_iff] at h
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ p.1 + t • p.2
  have hF : Measurable F := by fun_prop
  have hmeas : Measurable (fun ω : Ω ↦ (ζ ω).positionsAt t) := by
    change Measurable (fun ω : Ω ↦ (ζ ω).map F)
    exact (Measure.measurable_map F hF).comp hζ.target.measurable
  have hkey : ∀ r n : ℕ, ∀ᵐ ω ∂P, sampleIntensity ξ P ω ≤ r →
      ((ζ ω).positionsAt t) (LocalizedSpace.seq (EuclideanSpace ℝ (Fin d)) n) < ∞ := by
    intro r n
    let H : Set Ω := {ω | sampleIntensity ξ P ω ≤ r}
    have hH_inv : MeasurableSet[(MeasurableSpace.jointInvariants
        (Measure.translate (E := EuclideanSpace ℝ (Fin d)))).comap ξ] H :=
      Kallenberg.Internal.ErgodicTheory.measurable_sampleIntensity ξ P measurableSet_Iic
    have hH_comap : MeasurableSet[MeasurableSpace.comap ξ inferInstance] H :=
      (MeasurableSpace.comap_mono (Kallenberg.Internal.ErgodicTheory.jointInvariants_le _)) H hH_inv
    have hH_meas : MeasurableSet H :=
      (Kallenberg.Internal.ErgodicTheory.comap_jointInvariants_translate_le hζ.source.measurable) H hH_inv
    have hmean := PositionKernel.mean hζ t
      (LocalizedSpace.measurableSet_seq (S := EuclideanSpace ℝ (Fin d)) n) hH_comap
    have hconv := Kallenberg.Internal.ErgodicTheory.setLIntegral_conv_apply hξ (μ.map (t • ·))
      (H := H) hH_inv (LocalizedSpace.measurableSet_seq (S := EuclideanSpace ℝ (Fin d)) n)
    have hint : ∫⁻ ω in H, sampleIntensity ξ P ω ∂P ≤ (r : ℝ≥0∞) := by
      calc ∫⁻ ω in H, sampleIntensity ξ P ω ∂P
          ≤ ∫⁻ _ in H, (r : ℝ≥0∞) ∂P :=
              setLIntegral_mono measurable_const fun ω hω ↦ hω
        _ = (r : ℝ≥0∞) * P H := setLIntegral_const _ _
        _ ≤ (r : ℝ≥0∞) := mul_le_of_le_one_right' prob_le_one
    have hmasstot : ∫⁻ ω in H,
        ((ζ ω).positionsAt t) (LocalizedSpace.seq (EuclideanSpace ℝ (Fin d)) n) ∂P ≠ ∞ := by
      rw [hmean, hconv]
      exact ENNReal.mul_ne_top
        (LocalizedSpace.isBounded_seq (S := EuclideanSpace ℝ (Fin d)) n).measure_lt_top.ne
        (hint.trans_lt (ENNReal.natCast_lt_top r)).ne
    have hmeas_f : Measurable (fun ω : Ω ↦
        ((ζ ω).positionsAt t) (LocalizedSpace.seq (EuclideanSpace ℝ (Fin d)) n)) :=
      (Measure.measurable_coe
        (LocalizedSpace.measurableSet_seq (S := EuclideanSpace ℝ (Fin d)) n)).comp hmeas
    have hfin_ind : ∫⁻ ω, (H.indicator (fun ω ↦
        ((ζ ω).positionsAt t) (LocalizedSpace.seq (EuclideanSpace ℝ (Fin d)) n))) ω ∂P ≠ ∞ := by
      have hrew : ∫⁻ ω, (H.indicator (fun ω ↦
          ((ζ ω).positionsAt t) (LocalizedSpace.seq (EuclideanSpace ℝ (Fin d)) n))) ω ∂P =
          ∫⁻ ω in H, ((ζ ω).positionsAt t)
            (LocalizedSpace.seq (EuclideanSpace ℝ (Fin d)) n) ∂P :=
        lintegral_indicator hH_meas _
      rw [hrew]
      exact hmasstot
    have h_ae := ae_lt_top (hmeas_f.indicator hH_meas) hfin_ind
    filter_upwards [h_ae] with ω hω hωH
    have hωH' : ω ∈ H := hωH
    simpa [Set.indicator_of_mem hωH'] using hω
  have hae_bf : ∀ᵐ ω ∂P, ((ζ ω).positionsAt t).IsBoundedlyFinite := by
    have hall : ∀ᵐ ω ∂P, ∀ r n : ℕ, sampleIntensity ξ P ω ≤ r →
        ((ζ ω).positionsAt t) (LocalizedSpace.seq (EuclideanSpace ℝ (Fin d)) n) < ∞ :=
      ae_all_iff.2 fun r ↦ ae_all_iff.2 fun n ↦ hkey r n
    filter_upwards [hfin, hall] with ω hωfin hω
    rw [Measure.isBoundedlyFinite_iff_seq]
    intro n
    obtain ⟨r, hr⟩ := ENNReal.exists_nat_gt hωfin.ne
    exact hω r n hr.le
  have hae_pt : ∀ᵐ ω ∂P, ((ζ ω).positionsAt t).IsPointMeasure := by
    filter_upwards [hζ.target.ae_isBoundedlyFinite, hζ.target.ae_isPointMeasure, hae_bf] with ω hbf hpt hbfmap
    exact isPointMeasure_positionsAt hbf hpt hbfmap
  exact { measurable := hmeas, ae_isBoundedlyFinite := hae_bf, ae_isPointMeasure := hae_pt }

/-- [kallenberg2021], Corollary 30.15: the positions at time `t` of a stationary point process whose
points move with independent velocities of law `μ` form a displacement transform for the law of
`t • γ`, where `γ` has law `μ`. -/
theorem isKernelTransform_positionsAt (hξ : IsStationaryRandomMeasure ξ P) (hfin : ∀ᵐ ω ∂P, sampleIntensity ξ P ω < ∞)
    (hζ : IsRandomization ζ ξ (Kernel.const _ μ) P) (t : ℝ) :
    IsKernelTransform (fun ω ↦ (ζ ω).positionsAt t) ξ (displacementKernel (μ.map (t • ·))) P := by
  classical
  have hμ : IsProbabilityMeasure μ := by
    have h := hζ.isMarkovKernel
    rwa [Kallenberg.Internal.ParticleSystems.isMarkovKernel_randomizationKernel_const_iff] at h
  have hν : IsProbabilityMeasure (μ.map (t • ·)) := inferInstance
  have hdisp : IsMarkovKernel (displacementKernel (μ.map (t • ·))) :=
    Kallenberg.Internal.ParticleSystems.isMarkovKernel_displacementKernel_iff.mpr hν
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ p.1 + t • p.2
  have hF : Measurable F := by fun_prop
  have htarget : IsPointProcess (fun ω ↦ (ζ ω).positionsAt t) P :=
    isPointProcess_positionsAt hξ hfin hζ t
  have hrand : IsRandomMeasure (fun ω ↦ (ζ ω).positionsAt t) P := htarget.toIsRandomMeasure
  have hcond : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ≥0, Measurable f →
      Bornology.IsBounded (Function.support f) →
      P[fun ω ↦ ENNReal.expNeg (∫⁻ y, (f y : ℝ≥0∞) ∂(ζ ω).positionsAt t) |
          MeasurableSpace.comap ξ inferInstance] =ᵐ[P]
        fun ω ↦ ENNReal.expNeg (∫⁻ x, ENNReal.negLog
          (∫ y, ENNReal.expNeg ((f y : ℝ≥0∞)) ∂displacementKernel (μ.map (t • ·)) x) ∂ξ ω) := by
    intro f hf _
    let g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun p ↦ (f (F p) : ℝ≥0∞)
    have hg : Measurable g := hf.coe_nnreal_ennreal.comp hF
    have h_exp_meas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ENNReal.expNeg ((f y : ℝ≥0∞))) :=
      Kallenberg.Internal.PointProcesses.measurable_expNeg.comp hf.coe_nnreal_ennreal
    have hKmark : IsMarkovKernel (randomizationKernel (Kernel.const (EuclideanSpace ℝ (Fin d)) μ)) :=
      hζ.isMarkovKernel
    have hLHS_eq : (fun ω ↦ ENNReal.expNeg (∫⁻ y, (f y : ℝ≥0∞) ∂(ζ ω).positionsAt t)) =
        fun ω ↦ ENNReal.expNeg (∫⁻ p, g p ∂ζ ω) := by
      funext ω
      congr 1
      change ∫⁻ y, (f y : ℝ≥0∞) ∂(ζ ω).map F = ∫⁻ p, g p ∂ζ ω
      exact lintegral_map (μ := ζ ω) (f := fun y ↦ (f y : ℝ≥0∞)) hf.coe_nnreal_ennreal hF
    have h := Kallenberg.condExp_expNeg_of_isKernelTransform hζ hg
    rw [hLHS_eq]
    refine h.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
    refine congrArg ENNReal.expNeg ?_
    refine lintegral_congr fun x ↦ ?_
    refine congrArg ENNReal.negLog ?_
    rw [← map_positionsAt_randomizationKernel_const μ t x]
    exact (integral_map hF.aemeasurable h_exp_meas.aestronglyMeasurable).symm
  exact (Kallenberg.isKernelTransform_iff_condExp_expNeg hζ.source hrand).mpr hcond

end ConstantVelocities

end Kallenberg.Internal.ParticleSystems
