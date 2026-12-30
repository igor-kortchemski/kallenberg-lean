/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Feller.Compactification
public import Kallenberg.Feller.Regularization
public import Kallenberg.Feller.Operators
public import Kallenberg.Internal.Markov.PathLaws

/-! # Auxiliary results

Existence and uniqueness of the family of laws; comparison with the family on the compactification.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ConservativeFeller`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.ErgodicTheory

/-- A measure on `CadlagPath S` is determined by its image on the space of paths `ℝ≥0 → S`. -/
theorem map_cadlagPath_val_injective {S : Type*} [TopologicalSpace S] [MeasurableSpace S] :
    Function.Injective fun ρ : Measure (CadlagPath S) ↦ ρ.map Subtype.val := by
  intro ρ ρ' h
  refine Measure.ext fun A hA ↦ ?_
  obtain ⟨B, hB, rfl⟩ := hA
  have h' := congrArg (fun η : Measure (ℝ≥0 → S) ↦ η B) h
  simpa only [Measure.map_apply measurable_subtype_coe hB] using h'

/-- Used to pass to the compactification: the transition kernels given by [kallenberg2021],
Proposition 17.14, for a Feller semigroup on `C₀(S)`, at points of `S` are the images by the open
embedding `S → S ∪ {∞}` of the transition kernels of `κ` on `S`. -/
theorem kernel_map_coe_eq {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S]
    [T2Space S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    {κ : ℝ≥0 → Kernel S S} {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    (hκ : Kernel.IsTransitionSemigroup κ) (hT : IsFellerSemigroup T)
    (hTκ : ∀ t (f : C₀(S, ℝ)) (x : S), T t f x = (κ t).transitionOp f x)
    {μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} (hμ : HasFellerKernels T μ) (t : ℝ≥0) (x : S) :
    μ t x = (κ t x).map OnePoint.some := by
  classical
  rcases isEmpty_or_nonempty S with hS | hS
  · exact isEmptyElim x
  have hcoe_meas : Measurable (OnePoint.some : S → OnePoint S) :=
    OnePoint.continuous_coe.measurable
  have hcoeEmb : MeasurableEmbedding (OnePoint.some : S → OnePoint S) :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding
  obtain ⟨r, hr_meas, hr_coe⟩ :=
    hcoeEmb.exists_measurable_extend (g := id) measurable_id (fun _ ↦ hS)
  have hr_coe_apply (y : S) : r (y : OnePoint S) = y := congrFun hr_coe y
  let K₁ (s : ℝ≥0) : Kernel (OnePoint S) S := (κ s).comap r hr_meas
  let K₂ (s : ℝ≥0) : Kernel (OnePoint S) (OnePoint S) := (K₁ s).map OnePoint.some
  let ν (s : ℝ≥0) : Kernel (OnePoint S) (OnePoint S) :=
    Kernel.piecewise (measurableSet_singleton OnePoint.infty)
      (Kernel.const (OnePoint S) (Measure.dirac OnePoint.infty)) (K₂ s)
  have hν_infty (s : ℝ≥0) : ν s OnePoint.infty = Measure.dirac OnePoint.infty := by
    change (if OnePoint.infty ∈ ({OnePoint.infty} : Set (OnePoint S)) then
      Measure.dirac OnePoint.infty else K₂ s OnePoint.infty) = _
    rw [ite_eq_left (Set.mem_singleton OnePoint.infty)]
  have hν_coe (s : ℝ≥0) (y : S) : ν s (y : OnePoint S) = (κ s y).map OnePoint.some := by
    change (if (y : OnePoint S) ∈ ({OnePoint.infty} : Set (OnePoint S)) then
      Measure.dirac OnePoint.infty else K₂ s (y : OnePoint S)) = _
    simp only [Set.mem_singleton_iff, OnePoint.coe_ne_infty, ite_false]
    simp only [K₂, K₁]
    rw [Kernel.map_apply _ hcoe_meas]
    change (κ s (r (y : OnePoint S))).map OnePoint.some = _
    rw [hr_coe_apply]
  have hν_markov (s : ℝ≥0) : IsMarkovKernel (ν s) := by
    refine ⟨fun y ↦ ?_⟩
    induction y using OnePoint.rec with
    | infty =>
        rw [hν_infty s]
        infer_instance
    | coe y =>
        rw [hν_coe s y]
        have : IsMarkovKernel (κ s) := hκ.isMarkovKernel s
        infer_instance
  have hν_zero : ν 0 = Kernel.id := by
    ext y : 1
    induction y using OnePoint.rec with
    | infty =>
        rw [hν_infty 0, Kernel.id_apply]
    | coe y =>
        rw [hν_coe 0 y, hκ.zero]
        simp only [Kernel.id_apply, Measure.map_dirac]
  have hν_add (s t : ℝ≥0) : ν (s + t) = ν t ∘ₖ ν s := by
    ext y : 1
    induction y using OnePoint.rec with
    | infty =>
        rw [hν_infty (s + t), Kernel.comp_apply, hν_infty s, Measure.dirac_bind (ν t).measurable,
          hν_infty t]
    | coe y =>
        rw [hν_coe (s + t) y, hκ.add s t]
        simp only [Kernel.comp_apply, hν_coe s y]
        calc
          ((κ s y).bind (κ t)).map OnePoint.some
              = (κ s y).bind (fun z ↦ ν t (z : OnePoint S)) := by
                rw [Measure.map_bind (Kernel.aemeasurable (κ t)) hcoe_meas.aemeasurable]
                exact Measure.bind_congr_right (ae_of_all _ fun z ↦ (hν_coe t z).symm)
          _ = ((κ s y).map OnePoint.some).bind (ν t) :=
                (Measure.bind_map hcoe_meas.aemeasurable (Kernel.aemeasurable (ν t))).symm
  have hν_apply : ∀ s (f : C₀(S, ℝ)) (x : S), T s f x = ∫ y, f.toOnePoint y ∂ν s x := by
    intro s f x
    rw [hν_coe s x, hTκ s f x]
    simp only [Kernel.transitionOp]
    rw [integral_map hcoe_meas.aemeasurable
      (f.toOnePoint.continuous.measurable.aestronglyMeasurable)]
    simp only [ZeroAtInftyContinuousMap.toOnePoint_coe]
  have hν : HasFellerKernels T ν :=
    { isTransitionSemigroup :=
        { isMarkovKernel := hν_markov
          zero := hν_zero
          add := hν_add }
      apply_eq := hν_apply
      absorbing_infty := hν_infty }
  obtain ⟨μ₀, -, huniq⟩ := Kallenberg.existsUnique_hasFellerKernels hT
  have hμν : μ = ν := (huniq μ hμ).trans (huniq ν hν).symm
  rw [hμν, hν_coe t x]

/-- The canonical filtration `Filtration.piLE` on a product space is carried by a coordinatewise
measurable map `f`: the preimage of a measurable set of the target filtration belongs to the source
filtration. -/
private theorem comap_piLE_piMap {ι : Type*} [Preorder ι] {X Y : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)] {f : ∀ i, X i → Y i}
    (hf : ∀ i, Measurable (f i)) :
    ∀ s : ι, (Filtration.piLE (X := Y) s).comap (fun (x : Π i, X i) (i : ι) ↦ f i (x i)) ≤
      Filtration.piLE (X := X) s := by
  intro s C hC
  rw [MeasurableSpace.measurableSet_comap] at hC
  obtain ⟨A, hA, rfl⟩ := hC
  change MeasurableSet[MeasurableSpace.pi.comap (Preorder.restrictLe (π := Y) s)] A at hA
  rw [MeasurableSpace.measurableSet_comap] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  change MeasurableSet[MeasurableSpace.pi.comap (Preorder.restrictLe (π := X) s)]
    ((fun (x : Π i, X i) (i : ι) ↦ f i (x i)) ⁻¹' (Preorder.restrictLe (π := Y) s) ⁻¹' B)
  rw [MeasurableSpace.measurableSet_comap]
  refine ⟨(fun (u : (i : Set.Iic s) → X i) (i : Set.Iic s) ↦ f i (u i)) ⁻¹' B, ?_, ?_⟩
  · have hmeas : Measurable (fun (u : (i : Set.Iic s) → X i) (i : Set.Iic s) ↦ f i (u i)) :=
      measurable_pi_iff.2 fun i ↦ (hf i).comp (measurable_pi_apply i)
    exact hmeas hB
  · ext x
    simp only [Set.mem_preimage, Preorder.restrictLe_apply]
    rfl

/-- A path law for the transition kernels `κ` on `S` pushes forward along `S → S ∪ {∞}` to a path
law for the Feller kernels `μ` on `S ∪ {∞}`, at the points of `S`. -/
private theorem hasTransitionKernels_piMap_coe {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    {κ : ℝ≥0 → Kernel S S} {μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)}
    (hκ : ∀ t, IsMarkovKernel (κ t)) (hμ : ∀ t, IsMarkovKernel (μ t))
    (hmap : ∀ t (y : S), μ t (y : OnePoint S) = (κ t y).map OnePoint.some)
    {R : Measure (ℝ≥0 → S)} [IsProbabilityMeasure R]
    (hR : HasTransitionKernels (fun t (ρ : ℝ≥0 → S) ↦ ρ t) Filtration.piLE
      (fun s t ↦ κ (t - s)) R) :
    HasTransitionKernels (fun t (w : ℝ≥0 → OnePoint S) ↦ w t) Filtration.piLE
      (fun s t ↦ μ (t - s)) (R.map (fun ρ t ↦ (ρ t : OnePoint S))) := by
  let coePath : (ℝ≥0 → S) → (ℝ≥0 → OnePoint S) := fun ρ t ↦ (ρ t : OnePoint S)
  have hcoe_meas : Measurable (OnePoint.some : S → OnePoint S) :=
    OnePoint.continuous_coe.measurable
  have hcoePath_meas : Measurable coePath :=
    Measurable.of_eval fun t ↦ hcoe_meas.comp (measurable_pi_apply t)
  let R' : Measure (ℝ≥0 → OnePoint S) := R.map coePath
  have : IsProbabilityMeasure R' := inferInstance
  have hadapted : Adapted Filtration.piLE (fun t (w : ℝ≥0 → OnePoint S) ↦ w t) := by
    intro t
    have h1 : Measurable[Filtration.piLE t]
        (Preorder.restrictLe (π := fun _ : ℝ≥0 ↦ OnePoint S) t) := comap_measurable _
    exact (measurable_pi_apply (⟨t, le_rfl⟩ : Set.Iic t)).comp h1
  refine ⟨hadapted, fun s t _ ↦ hμ (t - s), fun s t hst ↦ ?_⟩
  have : IsMarkovKernel (μ (t - s)) := hμ (t - s)
  refine (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict (Filtration.piLE.le s)
    (hadapted s) (measurable_pi_apply t) (μ (t - s))).2 fun A hA ↦ ?_
  have hA_amb : MeasurableSet A := Filtration.piLE.le s A hA
  let A' : Set (ℝ≥0 → S) := coePath ⁻¹' A
  have hA'_filt : MeasurableSet[Filtration.piLE s] A' := by
    apply comap_piLE_piMap (X := fun _ : ℝ≥0 ↦ S) (Y := fun _ : ℝ≥0 ↦ OnePoint S)
      (f := fun _ ↦ OnePoint.some) (fun _ ↦ hcoe_meas) s
    rw [MeasurableSpace.measurableSet_comap]
    exact ⟨A, hA, rfl⟩
  have hA'_amb : MeasurableSet A' := Filtration.piLE.le s A' hA'_filt
  have hrestrict : R'.restrict A = (R.restrict A').map coePath :=
    Measure.restrict_map hcoePath_meas hA_amb
  let ν : Measure S := (R.restrict A').map (fun ρ : ℝ≥0 → S ↦ ρ s)
  have hRres : (R.restrict A').map (fun ρ : ℝ≥0 → S ↦ ρ t) = κ (t - s) ∘ₘ ν :=
    (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict (Filtration.piLE.le s)
      (hR.adapted s) (measurable_pi_apply t) (κ (t - s))).1 (hR.condProb hst) A' hA'_filt
  have hL : (R'.restrict A).map (fun w : ℝ≥0 → OnePoint S ↦ w t) =
      (R.restrict A').map (fun ρ : ℝ≥0 → S ↦ (ρ t : OnePoint S)) := by
    rw [hrestrict, Measure.map_map (measurable_pi_apply t) hcoePath_meas]
    rfl
  have hS : (R'.restrict A).map (fun w : ℝ≥0 → OnePoint S ↦ w s) = ν.map OnePoint.some := by
    rw [hrestrict, Measure.map_map (measurable_pi_apply s) hcoePath_meas]
    exact (Measure.map_map hcoe_meas (measurable_pi_apply s)).symm
  calc
    (R'.restrict A).map (fun w : ℝ≥0 → OnePoint S ↦ w t)
        = (R.restrict A').map (fun ρ : ℝ≥0 → S ↦ (ρ t : OnePoint S)) := hL
    _ = ((R.restrict A').map (fun ρ : ℝ≥0 → S ↦ ρ t)).map OnePoint.some :=
          (Measure.map_map hcoe_meas (measurable_pi_apply t)).symm
    _ = (κ (t - s) ∘ₘ ν).map OnePoint.some := by rw [hRres]
    _ = ν.bind (fun y : S ↦ (κ (t - s) y).map OnePoint.some) :=
          Measure.map_bind (Kernel.aemeasurable (κ (t - s))) hcoe_meas.aemeasurable
    _ = ν.bind (fun y : S ↦ μ (t - s) (y : OnePoint S)) := by
          refine Measure.bind_congr_right ?_
          exact ae_of_all _ fun y ↦ (hmap (t - s) y).symm
    _ = μ (t - s) ∘ₘ (ν.map OnePoint.some) :=
          (Measure.bind_map hcoe_meas.aemeasurable (Kernel.aemeasurable (μ (t - s)))).symm
    _ = μ (t - s) ∘ₘ (R'.restrict A).map (fun w : ℝ≥0 → OnePoint S ↦ w s) := by rw [hS]

/-- If a path law for the Feller kernels `μ` on `S ∪ {∞}` never charges paths visiting `∞` at a
fixed time, then its image under a measurable retraction `r : S ∪ {∞} → S` is a path law for `κ`. -/
private theorem hasTransitionKernels_piRetraction {S : Type*} [TopologicalSpace S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    {κ : ℝ≥0 → Kernel S S} {μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)}
    (hκ : ∀ t, IsMarkovKernel (κ t)) (hμ : ∀ t, IsMarkovKernel (μ t))
    (hmap : ∀ t (y : S), μ t (y : OnePoint S) = (κ t y).map OnePoint.some)
    {r : OnePoint S → S} (hr_meas : Measurable r) (hr_coe : ∀ y : S, r (y : OnePoint S) = y)
    {R' : Measure (ℝ≥0 → OnePoint S)} [IsProbabilityMeasure R']
    (hR' : HasTransitionKernels (fun t (w : ℝ≥0 → OnePoint S) ↦ w t) Filtration.piLE
      (fun s t ↦ μ (t - s)) R')
    (hR'S : ∀ t, R' {w : ℝ≥0 → OnePoint S | w t = OnePoint.infty} = 0) :
    HasTransitionKernels (fun t (ρ : ℝ≥0 → S) ↦ ρ t) Filtration.piLE
      (fun s t ↦ κ (t - s)) (R'.map (fun w t ↦ r (w t))) := by
  let rPath : (ℝ≥0 → OnePoint S) → (ℝ≥0 → S) := fun w t ↦ r (w t)
  have hrPath_meas : Measurable rPath :=
    Measurable.of_eval fun t ↦ hr_meas.comp (measurable_pi_apply t)
  have hcoe_meas : Measurable (OnePoint.some : S → OnePoint S) :=
    OnePoint.continuous_coe.measurable
  let R : Measure (ℝ≥0 → S) := R'.map rPath
  have : IsProbabilityMeasure R := inferInstance
  have hadapted : Adapted Filtration.piLE (fun t (ρ : ℝ≥0 → S) ↦ ρ t) := by
    intro t
    have h1 : Measurable[Filtration.piLE t]
        (Preorder.restrictLe (π := fun _ : ℝ≥0 ↦ S) t) := comap_measurable _
    exact (measurable_pi_apply (⟨t, le_rfl⟩ : Set.Iic t)).comp h1
  refine ⟨hadapted, fun s t _ ↦ hκ (t - s), fun s t hst ↦ ?_⟩
  have : IsMarkovKernel (κ (t - s)) := hκ (t - s)
  refine (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict (Filtration.piLE.le s)
    (hadapted s) (measurable_pi_apply t) (κ (t - s))).2 fun A hA ↦ ?_
  have hA_amb : MeasurableSet A := Filtration.piLE.le s A hA
  let A' : Set (ℝ≥0 → OnePoint S) := rPath ⁻¹' A
  have hA'_filt : MeasurableSet[Filtration.piLE s] A' := by
    apply comap_piLE_piMap (X := fun _ : ℝ≥0 ↦ OnePoint S) (Y := fun _ : ℝ≥0 ↦ S)
      (f := fun _ ↦ r) (fun _ ↦ hr_meas) s
    rw [MeasurableSpace.measurableSet_comap]
    exact ⟨A, hA, rfl⟩
  have hrestrict : R.restrict A = (R'.restrict A').map rPath :=
    Measure.restrict_map hrPath_meas hA_amb
  let ν : Measure (OnePoint S) := (R'.restrict A').map (fun w : ℝ≥0 → OnePoint S ↦ w s)
  have hR'res : (R'.restrict A').map (fun w : ℝ≥0 → OnePoint S ↦ w t) = μ (t - s) ∘ₘ ν :=
    (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict (Filtration.piLE.le s)
      (hR'.adapted s) (measurable_pi_apply t) (μ (t - s))).1 (hR'.condProb hst) A' hA'_filt
  have hL : (R.restrict A).map (fun ρ : ℝ≥0 → S ↦ ρ t) =
      (R'.restrict A').map (fun w : ℝ≥0 → OnePoint S ↦ r (w t)) := by
    rw [hrestrict, Measure.map_map (measurable_pi_apply t) hrPath_meas]
    rfl
  have hS : (R.restrict A).map (fun ρ : ℝ≥0 → S ↦ ρ s) = ν.map r := by
    rw [hrestrict, Measure.map_map (measurable_pi_apply s) hrPath_meas]
    exact (Measure.map_map hr_meas (measurable_pi_apply s)).symm
  have hν_zero : ν {OnePoint.infty} = 0 := by
    have hle : ν ≤ R'.map (fun w : ℝ≥0 → OnePoint S ↦ w s) :=
      Measure.map_mono Measure.restrict_le_self (measurable_pi_apply s)
    have h0 : (R'.map (fun w : ℝ≥0 → OnePoint S ↦ w s)) {OnePoint.infty} = 0 := by
      rw [Measure.map_apply (measurable_pi_apply s) (measurableSet_singleton _)]
      exact hR'S s
    exact le_antisymm ((hle _).trans_eq h0) zero_le
  have hν_ae : ∀ᵐ z ∂ν, z ≠ OnePoint.infty := by
    simpa [Set.mem_singleton_iff] using measure_eq_zero_iff_ae_notMem.1 hν_zero
  have hpt : ∀ᵐ z ∂ν, (μ (t - s) z).map r = κ (t - s) (r z) := by
    filter_upwards [hν_ae] with z hz
    have hz_eq : z = ((r z : S) : OnePoint S) := by
      induction z using OnePoint.rec with
      | infty => exact (hz rfl).elim
      | coe y => simp [hr_coe y]
    calc
      (μ (t - s) z).map r = (μ (t - s) ((r z : S) : OnePoint S)).map r := by
            conv_lhs => rw [hz_eq]
      _ = ((κ (t - s) (r z)).map OnePoint.some).map r := by rw [hmap (t - s) (r z)]
      _ = κ (t - s) (r z) := by
            rw [Measure.map_map hr_meas hcoe_meas]
            have hrc : (r ∘ (OnePoint.some : S → OnePoint S)) = id := funext hr_coe
            rw [hrc, Measure.map_id]
  let g₁ : Kernel (OnePoint S) S := (μ (t - s)).map r
  let g₂ : Kernel (OnePoint S) S := (κ (t - s)).comap r hr_meas
  have hg₁ : ∀ z, g₁ z = (μ (t - s) z).map r := fun z ↦ Kernel.map_apply _ hr_meas z
  have hg₂ : ∀ z, g₂ z = κ (t - s) (r z) := fun _ ↦ rfl
  have hbind : ν.bind g₁ = ν.bind g₂ := by
    refine Measure.ext fun B hB ↦ ?_
    rw [Measure.bind_apply hB (Kernel.aemeasurable g₁), Measure.bind_apply hB (Kernel.aemeasurable g₂)]
    refine lintegral_congr_ae ?_
    filter_upwards [hpt] with z hz
    rw [hg₁ z, hg₂ z, hz]
  calc
    (R.restrict A).map (fun ρ : ℝ≥0 → S ↦ ρ t)
        = (R'.restrict A').map (fun w : ℝ≥0 → OnePoint S ↦ r (w t)) := hL
    _ = ((R'.restrict A').map (fun w : ℝ≥0 → OnePoint S ↦ w t)).map r :=
          (Measure.map_map hr_meas (measurable_pi_apply t)).symm
    _ = (μ (t - s) ∘ₘ ν).map r := by rw [hR'res]
    _ = ν.bind g₁ := by
          rw [Measure.map_bind (Kernel.aemeasurable (μ (t - s))) hr_meas.aemeasurable]
          exact Measure.bind_congr_right (ae_of_all _ fun z ↦ (hg₁ z).symm)
    _ = ν.bind g₂ := hbind
    _ = (ν.map r).bind (κ (t - s)) := by
          rw [Measure.bind_map hr_meas.aemeasurable (Kernel.aemeasurable (κ (t - s)))]
          exact Measure.bind_congr_right (ae_of_all _ fun z ↦ (hg₂ z).symm)
    _ = κ (t - s) ∘ₘ (R.restrict A).map (fun ρ : ℝ≥0 → S ↦ ρ s) := by rw [hS]

/-- [kallenberg2021], Theorem 17.15: the laws of a conservative Feller process on `S` and the
canonical Feller laws on `S ∪ {∞}` agree at points of `S`. -/
theorem map_eq_of_isFellerFamily {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)}
    {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {Q : Kernel (OnePoint S) (FellerPath S)}
    (hQ : IsFellerFamily T Q) (hP : IsConservativeFellerFamily κ P)
    (hT : ∀ t f x, T t f x = (κ t).transitionOp f x) (x : S) :
    (P x).map (fun ω t ↦ (ω.1 t : OnePoint S)) = (Q x).map Subtype.val := by
  classical
  obtain ⟨μ, hμ, hQlaw⟩ := hQ.exists_kernels
  have hκ : Kernel.IsTransitionSemigroup κ := hP.isFellerTransitionSemigroup.isTransitionSemigroup
  have hκmarkov : ∀ t, IsMarkovKernel (κ t) := hκ.isMarkovKernel
  have hμmarkov : ∀ t, IsMarkovKernel (μ t) := hμ.isTransitionSemigroup.isMarkovKernel
  have hmap : ∀ t (y : S), μ t (y : OnePoint S) = (κ t y).map OnePoint.some :=
    fun t y ↦ kernel_map_coe_eq hκ hQ.isFellerSemigroup hT hμ t y
  let R : Measure (ℝ≥0 → S) := (P x).map Subtype.val
  have hR_prob : IsProbabilityMeasure R := (hP.isPathLaw x).isProbabilityMeasure
  let coePath : (ℝ≥0 → S) → (ℝ≥0 → OnePoint S) := fun ρ t ↦ (ρ t : OnePoint S)
  have hcoe_meas : Measurable (OnePoint.some : S → OnePoint S) :=
    OnePoint.continuous_coe.measurable
  have hcoePath_meas : Measurable coePath :=
    Measurable.of_eval fun t ↦ hcoe_meas.comp (measurable_pi_apply t)
  let R' : Measure (ℝ≥0 → OnePoint S) := R.map coePath
  have hRker' : HasTransitionKernels (fun t (w : ℝ≥0 → OnePoint S) ↦ w t) Filtration.piLE
      (fun s t ↦ μ (t - s)) R' :=
    hasTransitionKernels_piMap_coe hκmarkov hμmarkov hmap (hP.isPathLaw x).hasTransitionKernels
  have hR'0 : R'.map (fun w : ℝ≥0 → OnePoint S ↦ w 0) = Measure.dirac (x : OnePoint S) := by
    have hR0 : R.map (fun ρ : ℝ≥0 → S ↦ ρ 0) = Measure.dirac x := (hP.isPathLaw x).map_bot
    calc
      R'.map (fun w : ℝ≥0 → OnePoint S ↦ w 0)
          = (R.map coePath).map (fun w : ℝ≥0 → OnePoint S ↦ w 0) := rfl
      _ = R.map (fun ρ : ℝ≥0 → S ↦ (ρ 0 : OnePoint S)) := by
            rw [Measure.map_map (measurable_pi_apply 0) hcoePath_meas]
            rfl
      _ = (R.map (fun ρ : ℝ≥0 → S ↦ ρ 0)).map OnePoint.some :=
            (Measure.map_map hcoe_meas (measurable_pi_apply 0)).symm
      _ = Measure.dirac (x : OnePoint S) := by rw [hR0]; simp
  have hQ' : IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac (x : OnePoint S))
      ((Q x).map Subtype.val) := hQlaw (x : OnePoint S)
  have hQ'_prob : IsProbabilityMeasure ((Q x).map Subtype.val) := hQ'.isProbabilityMeasure
  have hLHS : (P x).map (fun ω t ↦ (ω.1 t : OnePoint S)) = R' := by
    change (P x).map (coePath ∘ Subtype.val) = R.map coePath
    rw [← Measure.map_map hcoePath_meas measurable_subtype_coe]
  rw [hLHS]
  have hpath := Kallenberg.Internal.Markov.map_path_eq_of_hasTransitionKernels
    (μ := fun s t : ℝ≥0 ↦ μ (t - s)) (P' := (Q x).map Subtype.val) hRker'
    hQ'.hasTransitionKernels (hR'0.trans hQ'.map_bot.symm)
  have hfun : (fun (ω : ℝ≥0 → OnePoint S) (t : ℝ≥0) ↦ ω t) = id := funext fun _ ↦ rfl
  rw [hfun, Measure.map_id, Measure.map_id] at hpath
  exact hpath

/-- [kallenberg2021], Theorem 17.15: every conservative Feller semigroup on `S` has a unique family
of laws on the space of right-continuous paths with left limits in `S`. -/
theorem existsUnique_isConservativeFellerFamily {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
    {κ : ℝ≥0 → Kernel S S} (hκ : IsFellerTransitionSemigroup κ) :
    ∃! P : Kernel S (CadlagPath S), IsConservativeFellerFamily κ P := by
  classical
  rcases isEmpty_or_nonempty S with hS | hS
  · refine ⟨0, ⟨hκ, fun x ↦ isEmptyElim x⟩, fun P' _ ↦ ?_⟩
    exact Kernel.ext fun x ↦ isEmptyElim x
  · let : MeasurableSpace (OnePoint S) := borel (OnePoint S)
    have : BorelSpace (OnePoint S) := ⟨rfl⟩
    obtain ⟨T, hT, hTκ⟩ := hκ.exists_isFellerSemigroup
    obtain ⟨Q, hQ, -⟩ := Kallenberg.existsUnique_isFellerFamily hT
    obtain ⟨μ, hμ, hQlaw⟩ := hQ.exists_kernels
    have hκtrans : Kernel.IsTransitionSemigroup κ := hκ.isTransitionSemigroup
    have hκmarkov : ∀ t, IsMarkovKernel (κ t) := hκtrans.isMarkovKernel
    have hμmarkov : ∀ t, IsMarkovKernel (μ t) := hμ.isTransitionSemigroup.isMarkovKernel
    have hTcons : IsConservativeSemigroup T :=
      (isConservativeSemigroup_iff_exists_kernel hT).2 ⟨κ, hκtrans, hTκ⟩
    have hμinf : ∀ t (y : S), μ t (y : OnePoint S) {OnePoint.infty} = 0 :=
      (isConservativeSemigroup_iff_measure_infty hμ).1 hTcons
    have hmap : ∀ t (y : S), μ t (y : OnePoint S) = (κ t y).map OnePoint.some :=
      fun t y ↦ kernel_map_coe_eq hκtrans hT hTκ hμ t y
    have hQmarkov : IsMarkovKernel Q := (Kallenberg.isMarkovKernel_of_isFellerFamily hQ).1
    have hQ0 : ∀ y : OnePoint S, ∀ᵐ ω ∂Q y, ω.1 0 = y :=
      (Kallenberg.isMarkovKernel_of_isFellerFamily hQ).2
    have hcoeEmb : MeasurableEmbedding (OnePoint.some : S → OnePoint S) :=
      OnePoint.isOpenEmbedding_coe.measurableEmbedding
    obtain ⟨r, hr_meas, hr_coe⟩ :=
      hcoeEmb.exists_measurable_extend (g := id) measurable_id (fun _ ↦ hS)
    have hr_coe_apply (y : S) : r (y : OnePoint S) = y := congrFun hr_coe y
    have hPex : ∀ x : S, ∃ Px : Measure (CadlagPath S),
        IsPathLaw (fun s t ↦ κ (t - s)) (Measure.dirac x) (Px.map Subtype.val) := by
      intro x
      have hQx : (Measure.dirac (x : OnePoint S)).bind Q = Q x :=
        Measure.dirac_bind Q.measurable (x : OnePoint S)
      have hXproc : IsFellerProcess T (fun t (ω : FellerPath S) ↦ ω.1 t)
          (fellerFiltration S) (Q x) := by
        have h := (Kallenberg.isFellerProcess_canonical hQ (Measure.dirac (x : OnePoint S))).2.2
        rwa [hQx] at h
      have hx0 : ∀ᵐ ω ∂Q x, ω.1 0 ≠ OnePoint.infty := by
        filter_upwards [hQ0 (x : OnePoint S)] with ω hω
        rw [hω]
        exact OnePoint.coe_ne_infty x
      obtain ⟨X', hX'm, hX'cad, hX'ver⟩ :=
        Kallenberg.exists_isCadlag_version_of_isConservative hXproc hTcons hx0
      let Φ : FellerPath S → CadlagPath S := fun ω ↦ ⟨fun t ↦ X' t ω, hX'cad ω⟩
      have hΦ_meas : Measurable Φ :=
        Measurable.subtype_mk (Measurable.of_eval hX'm) (h := hX'cad)
      let Px : Measure (CadlagPath S) := (Q x).map Φ
      have hPx_val : Px.map Subtype.val = (Q x).map (fun ω t ↦ X' t ω) := by
        rw [Measure.map_map measurable_subtype_coe hΦ_meas]
        rfl
      refine ⟨Px, ?_⟩
      let R : Measure (ℝ≥0 → S) := Px.map Subtype.val
      let R' : Measure (ℝ≥0 → OnePoint S) := (Q x).map Subtype.val
      have hR'_law : IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac (x : OnePoint S)) R' :=
        hQlaw (x : OnePoint S)
      have hR'_prob : IsProbabilityMeasure R' := hR'_law.isProbabilityMeasure
      let rPath : (ℝ≥0 → OnePoint S) → (ℝ≥0 → S) := fun w t ↦ r (w t)
      have hrPath_meas : Measurable rPath :=
        Measurable.of_eval fun t ↦ hr_meas.comp (measurable_pi_apply t)
      have hR_eq : R = R'.map rPath := by
        dsimp only [R, R']
        rw [hPx_val, Measure.map_map hrPath_meas measurable_subtype_coe]
        have hX1 : AEMeasurable (fun (ω : FellerPath S) (t : ℝ≥0) ↦ X' t ω) (Q x) :=
          (Measurable.of_eval hX'm).aemeasurable
        have hX2 : AEMeasurable (fun (ω : FellerPath S) (t : ℝ≥0) ↦ r (ω.1 t)) (Q x) :=
          (Measurable.of_eval fun t ↦
            hr_meas.comp ((measurable_pi_apply t).comp measurable_subtype_coe)).aemeasurable
        have h_ae : ∀ t : ℝ≥0, (fun ω : FellerPath S ↦ X' t ω) =ᵐ[Q x]
            (fun ω : FellerPath S ↦ r (ω.1 t)) := by
          intro t
          filter_upwards [hX'ver t] with ω hω
          rw [hω, hr_coe_apply]
        exact map_eq_of_forall_ae_eq hX1 hX2 h_ae
      have hR'ker : HasTransitionKernels (fun t (w : ℝ≥0 → OnePoint S) ↦ w t) Filtration.piLE
          (fun s t ↦ μ (t - s)) R' := hR'_law.hasTransitionKernels
      have hR'S : ∀ t : ℝ≥0, R' {w : ℝ≥0 → OnePoint S | w t = OnePoint.infty} = 0 := by
        intro t
        have hRt : R'.map (fun w : ℝ≥0 → OnePoint S ↦ w t) = μ t (x : OnePoint S) := by
          have h := Kallenberg.Internal.Markov.map_eq_bind_initial
            (μ := μ) hR'_law.hasTransitionKernels t
          have hbot : R'.map (fun w : ℝ≥0 → OnePoint S ↦ w 0) = Measure.dirac (x : OnePoint S) := by
            simpa only [NNReal.bot_eq_zero] using hR'_law.map_bot
          rw [h, hbot, Measure.dirac_bind (μ t).measurable]
        have hset : R' {w : ℝ≥0 → OnePoint S | w t = OnePoint.infty} =
            R'.map (fun w : ℝ≥0 → OnePoint S ↦ w t) {OnePoint.infty} := by
          rw [Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton _)]
          rfl
        rw [hset, hRt, hμinf t x]
      have hRker : HasTransitionKernels (fun t (ρ : ℝ≥0 → S) ↦ ρ t) Filtration.piLE
          (fun s t ↦ κ (t - s)) (R'.map rPath) :=
        hasTransitionKernels_piRetraction hκmarkov hμmarkov hmap hr_meas hr_coe_apply hR'ker hR'S
      have hR_prob : IsProbabilityMeasure R := by
        rw [hR_eq]
        infer_instance
      have hR_bot : R.map (fun ρ : ℝ≥0 → S ↦ ρ 0) = Measure.dirac x := by
        rw [hR_eq, Measure.map_map (measurable_pi_apply 0) hrPath_meas]
        have h0 : R'.map (fun w : ℝ≥0 → OnePoint S ↦ w 0) = Measure.dirac (x : OnePoint S) :=
          hR'_law.map_bot
        have hcomp : ((fun ρ : ℝ≥0 → S ↦ ρ 0) ∘ rPath) =
            r ∘ (fun w : ℝ≥0 → OnePoint S ↦ w 0) := rfl
        rw [hcomp, ← Measure.map_map hr_meas (measurable_pi_apply 0), h0]
        simp [hr_coe_apply]
      have hRker' : HasTransitionKernels (fun t (ρ : ℝ≥0 → S) ↦ ρ t) Filtration.piLE
          (fun s t ↦ κ (t - s)) R := by
        rw [hR_eq]
        exact hRker
      exact ⟨hR_prob, hR_bot, hRker'⟩
    choose Pfun hPfun using hPex
    have hRfun_meas : Measurable (fun x : S ↦ (Pfun x).map Subtype.val) :=
      (Kallenberg.Internal.Markov.pathLaw_mixture (μ := fun s t : ℝ≥0 ↦ κ (t - s)) hPfun).1
    have hPfun_meas : Measurable Pfun := by
      refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
      obtain ⟨B, hB, rfl⟩ := hA
      have h (x : S) : Pfun x (Subtype.val ⁻¹' B) = (Pfun x).map Subtype.val B := by
        rw [Measure.map_apply measurable_subtype_coe hB]
      simp only [h]
      exact (Measure.measurable_coe hB).comp hRfun_meas
    let P : Kernel S (CadlagPath S) := ⟨Pfun, hPfun_meas⟩
    have hP : IsConservativeFellerFamily κ P := ⟨hκ, hPfun⟩
    refine ⟨P, hP, fun P' hP' ↦ ?_⟩
    refine Kernel.ext fun x ↦ map_cadlagPath_val_injective ?_
    have h1 := hP'.isPathLaw x
    have h2 := hP.isPathLaw x
    have h1prob : IsProbabilityMeasure ((P' x).map Subtype.val) := h1.isProbabilityMeasure
    have h2prob : IsProbabilityMeasure ((P x).map Subtype.val) := h2.isProbabilityMeasure
    have hEq := Kallenberg.Internal.Markov.map_path_eq_of_hasTransitionKernels
      (μ := fun s t : ℝ≥0 ↦ κ (t - s)) (X := fun t (ρ : ℝ≥0 → S) ↦ ρ t)
      (Y := fun t (ρ : ℝ≥0 → S) ↦ ρ t) (𝓕 := Filtration.piLE) (𝓖 := Filtration.piLE)
      (P := (P' x).map Subtype.val) (P' := (P x).map Subtype.val)
      h1.hasTransitionKernels h2.hasTransitionKernels (h1.map_bot.trans h2.map_bot.symm)
    have hfun : (fun (ρ : ℝ≥0 → S) (t : ℝ≥0) ↦ ρ t) = id := funext fun _ ↦ rfl
    rw [hfun, Measure.map_id, Measure.map_id] at hEq
    exact hEq

end Kallenberg.Internal.ErgodicTheory
