/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.ChainLaws
import Kallenberg.Internal.ErgodicTheory.StationaryMeasureTranslationFlow
import Kallenberg.Internal.Measure.AsymptoticInvariance
import Kallenberg.Internal.Markov.Recursion
import Kallenberg.Internal.PointProcesses.PointMeasure
import Kallenberg.Internal.PointProcesses.Laws
import Kallenberg.Internal.VagueConvergence.MeasureVersion
import Kallenberg.Internal.VagueConvergence.VagueTopologyCharacterization
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! # Auxiliary results: Versions and lifts of canonical laws

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.StationaryClusters`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology unitInterval

universe u

namespace Kallenberg.Internal.ParticleSystems

/-! ### Helpers -/

private lemma lintegral_sampleIntensity_eq_join_map {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hξ : IsStationaryRandomMeasure ξ P) :
    ∫⁻ ω, sampleIntensity ξ P ω ∂P = (P.map ξ).join (Kallenberg.euclideanCube 1) := by
  have hC : MeasurableSet (Kallenberg.euclideanCube (d := d) 1) :=
    Kallenberg.Internal.Measure.measurableSet_euclideanCube 1
  calc
    ∫⁻ ω, sampleIntensity ξ P ω ∂P
        = ∫⁻ ω in (Set.univ : Set Ω), sampleIntensity ξ P ω ∂P := by rw [Measure.restrict_univ]
    _ = ∫⁻ ω in (Set.univ : Set Ω), ξ ω (Kallenberg.euclideanCube 1) ∂P :=
          Kallenberg.Internal.ErgodicTheory.setLIntegral_sampleIntensity hξ.measurable MeasurableSet.univ
    _ = ∫⁻ ω, ξ ω (Kallenberg.euclideanCube 1) ∂P := by rw [Measure.restrict_univ]
    _ = (P.map ξ).join (Kallenberg.euclideanCube 1) := by
          rw [Measure.join_apply hC]
          exact (lintegral_map (Measure.measurable_coe hC) hξ.measurable).symm

private lemma isRandomMeasure_id_map {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {η : Ω → Measure S} (hη : IsRandomMeasure η P) :
    IsRandomMeasure (fun μ : Measure S ↦ μ) (P.map η) :=
  { measurable := measurable_id
    ae_isBoundedlyFinite := Kallenberg.Internal.PointProcesses.ae_isBoundedlyFinite_map hη }

private lemma isPointProcess_id_map {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {η : Ω → Measure S} (hη : IsPointProcess η P) :
    IsPointProcess (fun μ : Measure S ↦ μ) (P.map η) := by
  refine { measurable := measurable_id
           ae_isBoundedlyFinite := Kallenberg.Internal.PointProcesses.ae_isBoundedlyFinite_map hη.toIsRandomMeasure
           ae_isPointMeasure := ?_ }
  rw [ae_map_iff hη.measurable.aemeasurable
    (Kallenberg.Internal.PointProcesses.measurableSet_isPointMeasure (S := S))]
  exact hη.ae_isPointMeasure

private lemma isStationaryRandomMeasure_id_map {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {d : ℕ} {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hξ : IsStationaryRandomMeasure ξ P) :
    IsStationaryRandomMeasure (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ) (P.map ξ) := by
  refine { measurable := measurable_id
           ae_isBoundedlyFinite := Kallenberg.Internal.PointProcesses.ae_isBoundedlyFinite_map hξ.toIsRandomMeasure
           identDistrib_translate := ?_ }
  intro s
  have hT : Measurable (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ.translate s) :=
    Kallenberg.Internal.ErgodicTheory.measurable_translate (E := EuclideanSpace ℝ (Fin d)) s
  refine ⟨hT.aemeasurable, measurable_id.aemeasurable, ?_⟩
  rw [Measure.map_map hT hξ.measurable]
  have h_rhs : Measure.map (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ) (P.map ξ) = P.map ξ := by
    rw [show (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ) = id from rfl, Measure.map_id]
  rw [h_rhs]
  exact (hξ.identDistrib_translate s).map_eq

private lemma isStationaryRandomMeasure_of_map_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {d : ℕ} {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    (hξ : IsRandomMeasure ξ P) (hQ : IsStationaryRandomMeasure (fun μ ↦ μ) Q) (hmap : P.map ξ = Q) :
    IsStationaryRandomMeasure ξ P := by
  refine { measurable := hξ.measurable
           ae_isBoundedlyFinite := hξ.ae_isBoundedlyFinite
           identDistrib_translate := ?_ }
  intro s
  have hT : Measurable (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ.translate s) :=
    Kallenberg.Internal.ErgodicTheory.measurable_translate (E := EuclideanSpace ℝ (Fin d)) s
  refine ⟨(hT.comp hξ.measurable).aemeasurable, hξ.measurable.aemeasurable, ?_⟩
  calc P.map (fun ω ↦ (ξ ω).translate s)
      = P.map ((fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ.translate s) ∘ ξ) := rfl
    _ = (P.map ξ).map (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ.translate s) :=
          (Measure.map_map hT hξ.measurable).symm
    _ = Q.map (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ.translate s) := by rw [hmap]
    _ = Q := by simpa using (hQ.identDistrib_translate s).map_eq
    _ = P.map ξ := hmap.symm

private lemma measurable_boundedlyFiniteVersion_bound {d : ℕ}
    (F : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) →ᵇ ℝ) :
    Measurable (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ F (μ.boundedlyFiniteVersion)) := by
  let _ : TopologicalSpace.MetrizableSpace (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :=
    Kallenberg.Internal.VagueConvergence.metrizableSpace_boundedlyFiniteMeasure
  let _ : SecondCountableTopology (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :=
    Kallenberg.Internal.VagueConvergence.secondCountableTopology_boundedlyFiniteMeasure
  let _ : BorelSpace (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :=
    Kallenberg.Internal.VagueConvergence.borelSpace_boundedlyFiniteMeasure
  exact F.continuous.measurable.comp
    (Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion (S := EuclideanSpace ℝ (Fin d)))

private lemma integral_boundedlyFiniteVersion_eq_clusterLaw {d : ℕ}
    {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))} {𝓕 : Filtration ℕ m}
    (hξ : IsClusterProcess ν ξ 𝓕 P) (n : ℕ)
    (F : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) →ᵇ ℝ) :
    ∫ ω, F ((ξ n ω).boundedlyFiniteVersion) ∂P =
      ∫ μ, F (μ.boundedlyFiniteVersion) ∂(clusterLaw ν (P.map (ξ 0)) n) := by
  have hmeas : Measurable
      (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ F (μ.boundedlyFiniteVersion)) :=
    measurable_boundedlyFiniteVersion_bound F
  have hmap := map_eq_clusterLaw_of_isClusterProcess hξ n
  rw [← hmap]
  exact (integral_map (hξ.hasTransitionKernels.adapted.measurable (i := n)).aemeasurable
    hmeas.aestronglyMeasurable).symm

private lemma tendstoInLawVague_clusterLaw_of_process {d : ℕ}
    {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}
    {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ξ : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))} {𝓕 : Filtration ℕ m}
    (hξ : IsClusterProcess ν ξ 𝓕 P) {φ : ℕ → ℕ}
    {η : Ω' → Measure (EuclideanSpace ℝ (Fin d))} (hη : IsRandomMeasure η P')
    (hlim : TendstoInLawVague (fun j ↦ ξ (φ j)) atTop η (fun _ ↦ P) P') :
    TendstoInLawVague (fun _ μ ↦ μ) atTop (fun μ ↦ μ)
      (fun j ↦ clusterLaw ν (P.map (ξ 0)) (φ j)) (P'.map η) := by
  intro F
  have hmeas : Measurable
      (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ F (μ.boundedlyFiniteVersion)) :=
    measurable_boundedlyFiniteVersion_bound F
  have hF := hlim F
  have hRHS : ∫ ω', F ((η ω').boundedlyFiniteVersion) ∂P' =
      ∫ μ, F (μ.boundedlyFiniteVersion) ∂(P'.map η) :=
    (integral_map hη.measurable.aemeasurable hmeas.aestronglyMeasurable).symm
  rw [hRHS] at hF
  exact hF.congr (fun j ↦ integral_boundedlyFiniteVersion_eq_clusterLaw hξ (φ j) F)

private lemma tendstoInLawVague_of_clusterLaw_vanishing {d : ℕ}
    {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))} {𝓕 : Filtration ℕ m}
    (hξ : IsClusterProcess ν ξ 𝓕 P)
    (hlim : TendstoInLawVague (fun _ μ ↦ μ) atTop (fun _ : Unit ↦ 0)
      (clusterLaw ν (P.map (ξ 0))) (Measure.dirac ())) :
    TendstoInLawVague ξ atTop (fun _ : Ω ↦ 0) (fun _ ↦ P) P := by
  intro F
  have hF := hlim F
  have hLHS : ∀ n, ∫ μ, F (μ.boundedlyFiniteVersion) ∂(clusterLaw ν (P.map (ξ 0)) n) =
      ∫ ω, F ((ξ n ω).boundedlyFiniteVersion) ∂P :=
    fun n ↦ (integral_boundedlyFiniteVersion_eq_clusterLaw hξ n F).symm
  have hlim0 : ∫ ω, F ((0 : Measure (EuclideanSpace ℝ (Fin d))).boundedlyFiniteVersion) ∂P =
      ∫ _ : Unit, F ((0 : Measure (EuclideanSpace ℝ (Fin d))).boundedlyFiniteVersion)
        ∂(Measure.dirac ()) := by
    simp
  rw [hlim0]
  exact hF.congr hLHS

private lemma tendstoInLawVague_clusterLaw_vanishing_of_process {d : ℕ}
    {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))} {𝓕 : Filtration ℕ m}
    {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    (hξ : IsClusterProcess ν ξ 𝓕 P) (hmap0 : P.map (ξ 0) = Q)
    (hlim : TendstoInLawVague ξ atTop (fun _ : Ω ↦ 0) (fun _ ↦ P) P) :
    TendstoInLawVague (fun _ μ ↦ μ) atTop (fun _ : Unit ↦ 0) (clusterLaw ν Q) (Measure.dirac ()) := by
  intro F
  have hF := hlim F
  have hLHS : ∀ n, ∫ ω, F ((ξ n ω).boundedlyFiniteVersion) ∂P =
      ∫ μ, F (μ.boundedlyFiniteVersion) ∂(clusterLaw ν Q n) := by
    intro n
    have h := integral_boundedlyFiniteVersion_eq_clusterLaw hξ n F
    rwa [hmap0] at h
  have hlim0 : ∫ ω, F ((0 : Measure (EuclideanSpace ℝ (Fin d))).boundedlyFiniteVersion) ∂P =
      ∫ _ : Unit, F ((0 : Measure (EuclideanSpace ℝ (Fin d))).boundedlyFiniteVersion)
        ∂(Measure.dirac ()) := by
    simp
  rw [hlim0] at hF
  exact hF.congr hLHS

private lemma isClusterProcess_ulift {d : ℕ}
    {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}
    {Ω₀ : Type} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {ξ₀ : ℕ → Ω₀ → Measure (EuclideanSpace ℝ (Fin d))} {𝓕₀ : Filtration ℕ m₀}
    (hξ₀ : IsClusterProcess ν ξ₀ 𝓕₀ P₀) :
    let P : Measure (ULift.{u} Ω₀) := P₀.map ULift.up
    let ξ : ℕ → ULift.{u} Ω₀ → Measure (EuclideanSpace ℝ (Fin d)) := fun n ω ↦ ξ₀ n (ULift.down ω)
    ∃ (𝓕 : Filtration ℕ (inferInstance : MeasurableSpace (ULift.{u} Ω₀))),
      IsClusterProcess ν ξ 𝓕 P ∧ P.map (ξ 0) = P₀.map (ξ₀ 0) := by
  let P : Measure (ULift.{u} Ω₀) := P₀.map ULift.up
  let ξ : ℕ → ULift.{u} Ω₀ → Measure (EuclideanSpace ℝ (Fin d)) := fun n ω ↦ ξ₀ n (ULift.down ω)
  have hξ₀meas : ∀ n, Measurable (ξ₀ n) :=
    fun n ↦ hξ₀.hasTransitionKernels.adapted.measurable (i := n)
  have hξmeas : ∀ n, Measurable (ξ n) := fun n ↦ (hξ₀meas n).comp measurable_down
  refine ⟨Filtration.induced ξ hξmeas, ?_, ?_⟩
  · refine ⟨{ measurable := hξmeas 0, ae_isBoundedlyFinite := ?_, ae_isPointMeasure := ?_ }, ?_⟩
    · exact (ae_map_iff (p := fun ω : ULift.{u} Ω₀ ↦ (ξ₀ 0 (ULift.down ω)).IsBoundedlyFinite)
        measurable_up.aemeasurable
        ((BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite (S := EuclideanSpace ℝ (Fin d))).preimage (hξmeas 0))).2
        (by simpa using hξ₀.isPointProcess_zero.ae_isBoundedlyFinite)
    · exact (ae_map_iff (p := fun ω : ULift.{u} Ω₀ ↦ (ξ₀ 0 (ULift.down ω)).IsPointMeasure)
        measurable_up.aemeasurable
        ((Kallenberg.Internal.PointProcesses.measurableSet_isPointMeasure (S := EuclideanSpace ℝ (Fin d))).preimage (hξmeas 0))).2
        (by simpa using hξ₀.isPointProcess_zero.ae_isPointMeasure)
    · have hmapmeas : Measurable (fun (ω : ULift.{u} Ω₀) (n : ℕ) ↦ ξ n ω) :=
        measurable_pi_iff.2 hξmeas
      have hpath : P₀.map (fun ω n ↦ ξ₀ n ω) = P.map (fun ω n ↦ ξ n ω) := by
        calc P₀.map (fun ω n ↦ ξ₀ n ω)
            = P₀.map ((fun (ω : ULift.{u} Ω₀) n ↦ ξ n ω) ∘ ULift.up) := by
                congr 1
          _ = (P₀.map ULift.up).map (fun (ω : ULift.{u} Ω₀) n ↦ ξ n ω) :=
                (Measure.map_map hmapmeas measurable_up).symm
          _ = P.map (fun ω n ↦ ξ n ω) := rfl
      exact Kallenberg.Internal.Markov.hasTransitionKernels_induced_of_map_eq hξ₀.hasTransitionKernels hξmeas hpath
  · calc P.map (ξ 0)
        = (P₀.map ULift.up).map (fun (ω : ULift.{u} Ω₀) ↦ ξ₀ 0 (ULift.down ω)) := rfl
      _ = P₀.map ((fun (ω : ULift.{u} Ω₀) ↦ ξ₀ 0 (ULift.down ω)) ∘ ULift.up) :=
            Measure.map_map (hξmeas 0) measurable_up
      _ = P₀.map (ξ₀ 0) := rfl

/-! ### Targets -/

/-- Check of the intensity `P.bind ξ [0, 1)^d`: it is the mean of the sample intensity, `E ξ̄`. -/
theorem lintegral_sampleIntensity_eq_bind {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} (hξ : IsStationaryRandomMeasure ξ P) :
    ∫⁻ ω, sampleIntensity ξ P ω ∂P = P.bind ξ (Kallenberg.euclideanCube 1) := by
  have hC : MeasurableSet (Kallenberg.euclideanCube (d := d) 1) :=
    Kallenberg.Internal.Measure.measurableSet_euclideanCube 1
  calc
    ∫⁻ ω, sampleIntensity ξ P ω ∂P
        = ∫⁻ ω in (Set.univ : Set Ω), sampleIntensity ξ P ω ∂P := by rw [Measure.restrict_univ]
    _ = ∫⁻ ω in (Set.univ : Set Ω), ξ ω (Kallenberg.euclideanCube 1) ∂P :=
          Kallenberg.Internal.ErgodicTheory.setLIntegral_sampleIntensity hξ.measurable MeasurableSet.univ
    _ = ∫⁻ ω, ξ ω (Kallenberg.euclideanCube 1) ∂P := by rw [Measure.restrict_univ]
    _ = P.bind ξ (Kallenberg.euclideanCube 1) :=
          (Measure.bind_apply hC hξ.measurable.aemeasurable).symm

/-- Check of `IsStableCluster`, [kallenberg2021], Theorem 30.20 (i), for branching processes on
arbitrary probability spaces. -/
theorem isStableCluster_iff_forall_process {d : ℕ}
    {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))} [IsMarkovKernel ν] :
    IsStableCluster ν ↔ ∀ (Ω Ω' : Type u) [m : MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P]
      [IsProbabilityMeasure P'] (ξ : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))) (𝓕 : Filtration ℕ m), IsClusterProcess ν ξ 𝓕 P →
        IsStationaryRandomMeasure (ξ 0) P → ∫⁻ ω, sampleIntensity (ξ 0) P ω ∂P < ∞ → ∀ (φ : ℕ → ℕ) (η : Ω' → Measure (EuclideanSpace ℝ (Fin d))),
          StrictMono φ → IsRandomMeasure η P' → TendstoInLawVague (fun j ↦ ξ (φ j)) atTop η (fun _ ↦ P) P' → P'.bind η = P.bind (ξ 0) := by
  constructor
  · intro hstable Ω Ω' _ _ P P' _ _ ξ 𝓕 hξ hstat hfin φ η hφ hη hlim
    let Q : Measure (Measure (EuclideanSpace ℝ (Fin d))) := P.map (ξ 0)
    let Q' : Measure (Measure (EuclideanSpace ℝ (Fin d))) := P'.map η
    have hmap0 : P.map (ξ 0) = Q := rfl
    have hmap' : P'.map η = Q' := rfl
    have hQ : IsStationaryPointLaw Q :=
      { isProbabilityMeasure := inferInstance
        isPointProcess := isPointProcess_id_map hξ.isPointProcess_zero
        isStationaryRandomMeasure := isStationaryRandomMeasure_id_map hstat }
    have hQfin : Q.join (Kallenberg.euclideanCube 1) < ∞ := by
      simpa [lintegral_sampleIntensity_eq_join_map hstat, hmap0] using hfin
    have hQ'prob : IsProbabilityMeasure Q' := inferInstance
    have hQ'rand : IsRandomMeasure (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ) Q' :=
      isRandomMeasure_id_map hη
    have hlim' : TendstoInLawVague (fun _ μ ↦ μ) atTop (fun μ ↦ μ)
        (fun j ↦ clusterLaw ν Q (φ j)) Q' := by
      rw [← hmap']
      exact tendstoInLawVague_clusterLaw_of_process hξ hη hlim
    have hres := hstable Q hQ hQfin φ Q' hφ hQ'prob hQ'rand hlim'
    change (P'.map η).join = (P.map (ξ 0)).join
    rw [hmap', hmap0]
    exact hres
  · intro h Q hQ hQfin φ Q' hφ hQ'prob hQ'rand hlim
    have _ : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
    obtain ⟨Ω₀, m₀, P₀, ξ₀, 𝓕₀, hP₀prob, hξ₀, hmap0⟩ :=
      exists_isClusterProcess (S := EuclideanSpace ℝ (Fin d)) ν hQ.isPointProcess
    let Ω : Type u := ULift.{u} Ω₀
    let P : Measure Ω := P₀.map ULift.up
    let ξ : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d)) := fun n ω ↦ ξ₀ n (ULift.down ω)
    obtain ⟨𝓕, hξ, hmap⟩ := isClusterProcess_ulift hξ₀
    have hξmap0 : P.map (ξ 0) = Q := by
      rw [hmap, hmap0]
    have hstat : IsStationaryRandomMeasure (ξ 0) P :=
      isStationaryRandomMeasure_of_map_eq hξ.isPointProcess_zero.toIsRandomMeasure
        hQ.isStationaryRandomMeasure hξmap0
    have hfin : ∫⁻ ω, sampleIntensity (ξ 0) P ω ∂P < ∞ := by
      rw [lintegral_sampleIntensity_eq_join_map hstat, hξmap0]
      exact hQfin
    let Ω' : Type u := ULift.{u} (Measure (EuclideanSpace ℝ (Fin d)))
    let P' : Measure Ω' := Q'.map ULift.up
    let η : Ω' → Measure (EuclideanSpace ℝ (Fin d)) := fun μ ↦ ULift.down μ
    have hP'prob : IsProbabilityMeasure P' := inferInstance
    have hηrand : IsRandomMeasure η P' := by
      refine { measurable := measurable_down, ae_isBoundedlyFinite := ?_ }
      exact (ae_map_iff
        (p := fun (μ : ULift.{u} (Measure (EuclideanSpace ℝ (Fin d)))) ↦ (ULift.down μ).IsBoundedlyFinite)
        measurable_up.aemeasurable
        ((BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite (S := EuclideanSpace ℝ (Fin d))).preimage measurable_down)).2
        (by simpa using hQ'rand.ae_isBoundedlyFinite)
    have hP'η : P'.map η = Q' := by
      have hmeas : Measurable (fun (μ : ULift.{u} (Measure (EuclideanSpace ℝ (Fin d)))) ↦ ULift.down μ) :=
        measurable_down
      calc P'.map η
          = (Q'.map ULift.up).map (fun μ ↦ ULift.down μ) := rfl
        _ = Q'.map ((fun (μ : ULift.{u} (Measure (EuclideanSpace ℝ (Fin d)))) ↦ ULift.down μ) ∘ ULift.up) :=
              Measure.map_map hmeas measurable_up
        _ = Q' := by exact Measure.map_id
    have hlim_η : TendstoInLawVague (fun j ↦ ξ (φ j)) atTop η (fun _ ↦ P) P' := by
      intro F
      have hmeas : Measurable
          (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ F (μ.boundedlyFiniteVersion)) :=
        measurable_boundedlyFiniteVersion_bound F
      have hF := hlim F
      have hLHS : ∀ j, ∫ μ, F (μ.boundedlyFiniteVersion) ∂(clusterLaw ν Q (φ j)) =
          ∫ ω, F ((ξ (φ j) ω).boundedlyFiniteVersion) ∂P := by
        intro j
        have h := integral_boundedlyFiniteVersion_eq_clusterLaw hξ (φ j) F
        rw [hξmap0] at h
        exact h.symm
      have hRHS : ∫ μ, F (μ.boundedlyFiniteVersion) ∂Q' =
          ∫ ω', F ((η ω').boundedlyFiniteVersion) ∂P' := by
        rw [← hP'η]
        exact integral_map hηrand.measurable.aemeasurable hmeas.aestronglyMeasurable
      rw [hRHS] at hF
      exact hF.congr hLHS
    have hres := h Ω Ω' P P' ξ 𝓕 hξ hstat hfin φ η hφ hηrand hlim_η
    rw [← hP'η, ← hξmap0]
    simpa [Measure.bind] using hres

/-- Check of `IsVanishingCluster`, [kallenberg2021], Theorem 30.20 (ii), for branching processes on
arbitrary probability spaces. -/
theorem isVanishingCluster_iff_forall_process {d : ℕ}
    {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))} [IsMarkovKernel ν] :
    IsVanishingCluster ν ↔ ∀ (Ω : Type u) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d)))
      (𝓕 : Filtration ℕ m), IsClusterProcess ν ξ 𝓕 P → IsStationaryRandomMeasure (ξ 0) P → ∫⁻ ω, sampleIntensity (ξ 0) P ω ∂P < ∞ →
        TendstoInLawVague ξ atTop (fun _ : Ω ↦ 0) (fun _ ↦ P) P := by
  constructor
  · intro hvan Ω _ P _ ξ 𝓕 hξ hstat hfin
    let Q : Measure (Measure (EuclideanSpace ℝ (Fin d))) := P.map (ξ 0)
    have hmap0 : P.map (ξ 0) = Q := rfl
    have hQ : IsStationaryPointLaw Q :=
      { isProbabilityMeasure := inferInstance
        isPointProcess := isPointProcess_id_map hξ.isPointProcess_zero
        isStationaryRandomMeasure := isStationaryRandomMeasure_id_map hstat }
    have hQfin : Q.join (Kallenberg.euclideanCube 1) < ∞ := by
      simpa [lintegral_sampleIntensity_eq_join_map hstat, hmap0] using hfin
    have hlim : TendstoInLawVague (fun _ μ ↦ μ) atTop (fun _ : Unit ↦ 0)
        (clusterLaw ν Q) (Measure.dirac ()) := hvan Q hQ hQfin
    exact tendstoInLawVague_of_clusterLaw_vanishing hξ hlim
  · intro h Q hQ hQfin
    have _ : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
    obtain ⟨Ω₀, m₀, P₀, ξ₀, 𝓕₀, hP₀prob, hξ₀, hmap0⟩ :=
      exists_isClusterProcess (S := EuclideanSpace ℝ (Fin d)) ν hQ.isPointProcess
    let Ω : Type u := ULift.{u} Ω₀
    let P : Measure Ω := P₀.map ULift.up
    let ξ : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d)) := fun n ω ↦ ξ₀ n (ULift.down ω)
    obtain ⟨𝓕, hξ, hmap⟩ := isClusterProcess_ulift hξ₀
    have hξmap0 : P.map (ξ 0) = Q := by
      rw [hmap, hmap0]
    have hstat : IsStationaryRandomMeasure (ξ 0) P :=
      isStationaryRandomMeasure_of_map_eq hξ.isPointProcess_zero.toIsRandomMeasure
        hQ.isStationaryRandomMeasure hξmap0
    have hfin : ∫⁻ ω, sampleIntensity (ξ 0) P ω ∂P < ∞ := by
      rw [lintegral_sampleIntensity_eq_join_map hstat, hξmap0]
      exact hQfin
    have hlim : TendstoInLawVague ξ atTop (fun _ : Ω ↦ 0) (fun _ ↦ P) P :=
      h Ω P ξ 𝓕 hξ hstat hfin
    exact tendstoInLawVague_clusterLaw_vanishing_of_process hξ hξmap0 hlim

end Kallenberg.Internal.ParticleSystems
