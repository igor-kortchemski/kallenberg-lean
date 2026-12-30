/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.RandomWalk.Walks
public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Internal.Exchangeability.BridgeDyadic
public import Kallenberg.Internal.Exchangeability.BridgeEuclidean
public import Kallenberg.Internal.Exchangeability.RotatableFamilyChecks
public import Kallenberg.Internal.LevyProcesses.ConvergenceInMeasure

/-! # Auxiliary results

Exchangeable processes: implications, versions, extensions of the probability space.

* Rotatable processes are exchangeable, and exchangeable processes are contractable. The restriction
  to `[0, 1]` of an exchangeable process on `ℝ₊` is exchangeable.
* The versions of an exchangeable, contractable or rotatable process have the same property.
* The three properties hold for a process `X` iff they hold for `X ∘ π`, for a measure preserving
  map `π`.
* If `B` is exchangeable, with continuous paths, and independent of `(α, σ)`, then the process
  `α t + σ B_t` is exchangeable.

The file imports the dyadic approximation of `Kallenberg.Internal.Exchangeability.BridgeDyadic`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability
section RestrictionChecks

/-! ### Checks of exchangeability, contractability and restriction to `[0, 1]` -/

private lemma unitInterval_toNNReal_mono : Monotone unitInterval.toNNReal := by
  intro s t hst
  rw [← NNReal.coe_le_coe]
  simpa using hst

private lemma unitInterval_dist_toNNReal (s t : I) :
    dist (unitInterval.toNNReal s) (unitInterval.toNNReal t) = dist s t := by
  rw [NNReal.dist_eq, Subtype.dist_eq, Real.dist_eq]
  simp [unitInterval.coe_toNNReal]

private lemma unitInterval_toNNReal_le_one (t : I) : unitInterval.toNNReal t ≤ 1 := by
  rw [← NNReal.coe_le_coe]
  simpa using t.2.2

private lemma unitInterval_toNNReal_mem_Ioc_iff {s t : I} {x : ℝ≥0} (hx : x ≤ 1) :
    x ∈ Set.Ioc (unitInterval.toNNReal s) (unitInterval.toNNReal t) ↔
      (⟨(x : ℝ), x.coe_nonneg, by simpa using hx⟩ : I) ∈ Set.Ioc s t := by
  simp only [Set.mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · exact_mod_cast h1
    · exact_mod_cast h2
  · rintro ⟨h1, h2⟩
    constructor
    · exact_mod_cast h1
    · exact_mod_cast h2

private lemma disjoint_Ioc_toNNReal {s t u v : I}
    (h : Disjoint (Set.Ioc s t) (Set.Ioc u v)) :
    Disjoint (Set.Ioc (unitInterval.toNNReal s) (unitInterval.toNNReal t))
      (Set.Ioc (unitInterval.toNNReal u) (unitInterval.toNNReal v)) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hxle1 : x ≤ 1 := (hx1.2).trans (unitInterval_toNNReal_le_one t)
  let y : I := ⟨(x : ℝ), x.coe_nonneg, by simpa using hxle1⟩
  have hy1 : y ∈ Set.Ioc s t := (unitInterval_toNNReal_mem_Ioc_iff hxle1).1 hx1
  have hy2 : y ∈ Set.Ioc u v := (unitInterval_toNNReal_mem_Ioc_iff hxle1).1 hx2
  exact (Set.disjoint_left.1 h) hy1 hy2

/-- Disjoint intervals of equal length in `[0, 1]` are disjoint intervals of equal length in `ℝ≥0`.
-/
theorem isDisjointEqualLength_toNNReal {n : ℕ} {s t : Fin n → I} {h : ℝ}
    (hst : IsDisjointEqualLength s t h) :
    IsDisjointEqualLength (fun i ↦ unitInterval.toNNReal (s i)) (fun i ↦ unitInterval.toNNReal (t i)) h where
  le i := unitInterval_toNNReal_mono (hst.le i)
  dist_eq i := by rw [unitInterval_dist_toNNReal, hst.dist_eq i]
  pairwise_disjoint i j hij := disjoint_Ioc_toNNReal (hst.pairwise_disjoint hij)

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
variable {T E : Type*} [PseudoMetricSpace T] [Preorder T] [Zero T] [NormedAddCommGroup E] [MeasurableSpace E]

/-- An exchangeable process is contractable. -/
theorem isContractableProcess_of_isExchangeableProcess {X : T → Ω → E} (hX : IsExchangeableProcess X P) :
    IsContractableProcess X P := by
  refine ⟨hX.zero, hX.isContinuousInProbability, ?_⟩
  intro n s t h hst _
  exact isContractable_of_isExchangeable (hX.hasExchangeableIncrements n s t h hst)

/-- A rotatable process is exchangeable. -/
theorem isExchangeableProcess_of_isRotatableProcess [NormedSpace ℝ E] {X : T → Ω → E} (hX : IsRotatableProcess X P) :
    IsExchangeableProcess X P := by
  refine ⟨hX.zero, hX.isContinuousInProbability, ?_⟩
  intro n s t h hst
  exact isExchangeable_fin_of_isRotatable (hX.hasRotatableIncrements n s t h hst)

/-- The restriction to `[0, 1]` of an exchangeable process on `ℝ≥0` is an exchangeable process on
`[0, 1]`. -/
theorem isExchangeableProcess_restrict_unitInterval {X : ℝ≥0 → Ω → E} (hX : IsExchangeableProcess X P) :
    IsExchangeableProcess (fun t : I ↦ X (unitInterval.toNNReal t)) P := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using hX.zero
  · intro t
    exact TendstoInMeasure.comp (f := X) (ns := unitInterval.toNNReal)
      (hX.isContinuousInProbability (unitInterval.toNNReal t))
      (unitInterval.toNNReal_continuous.tendsto t)
  · intro n s t h hst
    have hst' := isDisjointEqualLength_toNNReal hst
    simpa only [Function.comp_def] using hX.hasExchangeableIncrements n
      (fun i ↦ unitInterval.toNNReal (s i)) (fun i ↦ unitInterval.toNNReal (t i)) h hst'

end RestrictionChecks

section IdentDistribTransport

variable {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}

private lemma identDistrib_self_comp_measurePreserving {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {γ : Type*} [MeasurableSpace γ]
    {f : Ω → γ} (hf : AEMeasurable f P) : IdentDistrib f (f ∘ π) P P' :=
  (identDistrib_id_of_measurePreserving hπ).comp_of_aemeasurable (by rwa [Measure.map_id])

private lemma identDistrib_comp_measurePreserving {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {γ : Type*} [MeasurableSpace γ]
    {f g : Ω → γ} (h : IdentDistrib f g P P) : IdentDistrib (f ∘ π) (g ∘ π) P' P' :=
  ((identDistrib_self_comp_measurePreserving hπ h.aemeasurable_fst).symm.trans h).trans
    (identDistrib_self_comp_measurePreserving hπ h.aemeasurable_snd)

private lemma identDistrib_of_comp_measurePreserving {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {γ : Type*} [MeasurableSpace γ]
    {f g : Ω → γ} (hf : Measurable f) (hg : Measurable g) (h : IdentDistrib (f ∘ π) (g ∘ π) P' P') : IdentDistrib f g P P :=
  ((identDistrib_self_comp_measurePreserving hπ hf.aemeasurable).trans h).trans
    (identDistrib_self_comp_measurePreserving hπ hg.aemeasurable).symm

end IdentDistribTransport

section Congruence

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

private lemma eventuallyEq_pi_of_forall {κ : Type*} [Finite κ] {S : Type*}
    {X Y : κ → Ω → S} (hXY : ∀ i, X i =ᵐ[P] Y i) :
    (fun ω i ↦ X i ω) =ᵐ[P] (fun ω i ↦ Y i ω) := by
  filter_upwards [Filter.eventually_all.2 hXY] with ω hω
  exact funext hω

private lemma isInvariantInLaw_congr_of_ae_eq_finite {κ ι : Type*} [Fintype κ] {S : Type*} [MeasurableSpace S]
    {X Y : ι → Ω → S} (hXY : ∀ i, X i =ᵐ[P] Y i) {F : Set (κ → ι)}
    (hX : IsInvariantInLaw X F P) : IsInvariantInLaw Y F P := by
  intro f hf g hg
  have h := hX f hf g hg
  have h1 : (fun ω i ↦ X (f i) ω) =ᵐ[P] (fun ω i ↦ Y (f i) ω) :=
    eventuallyEq_pi_of_forall fun i ↦ hXY (f i)
  have h2 : (fun ω i ↦ X (g i) ω) =ᵐ[P] (fun ω i ↦ Y (g i) ω) :=
    eventuallyEq_pi_of_forall fun i ↦ hXY (g i)
  exact Internal.RandomWalk.identDistrib_congr_ae h h1 h2

/-- If the variables of a finite exchangeable family are changed on null sets, then the family
remains exchangeable. -/
theorem isExchangeable_congr_of_ae_eq {n : ℕ} {S : Type*} [MeasurableSpace S]
    {X Y : Fin n → Ω → S} (hXY : ∀ i, X i =ᵐ[P] Y i) (hX : IsExchangeable X P) : IsExchangeable Y P :=
  isInvariantInLaw_congr_of_ae_eq_finite hXY hX

private lemma isContractable_congr_of_ae_eq {ι : Type*} [Preorder ι] {S : Type*} [MeasurableSpace S]
    {X Y : ι → Ω → S} (hXY : ∀ i, X i =ᵐ[P] Y i) (hX : IsContractable X P) :
    IsContractable Y P :=
  fun n ↦ isInvariantInLaw_congr_of_ae_eq_finite hXY (hX n)

section Increments

variable {T E : Type*} [PseudoMetricSpace T] [Preorder T] [Sub E] [MeasurableSpace E]

omit [PseudoMetricSpace T] [Preorder T] [MeasurableSpace E] in
private lemma increment_ae_eq_of_isVersion {X Y : T → Ω → E}
    (hXY : IsVersion P X Y) (s t : T) :
    (fun ω ↦ X t ω - X s ω) =ᵐ[P] (fun ω ↦ Y t ω - Y s ω) := by
  filter_upwards [hXY t, hXY s] with ω ht hs
  rw [ht, hs]

/-- Passing to a version preserves exchangeable increments. -/
theorem hasExchangeableIncrements_of_isVersion {X Y : T → Ω → E}
    (hXY : IsVersion P X Y) (hX : HasExchangeableIncrements X P) : HasExchangeableIncrements Y P := by
  intro n s t h hst
  have hXex := hX n s t h hst
  refine isExchangeable_congr_of_ae_eq (fun i ↦ ?_) hXex
  exact increment_ae_eq_of_isVersion hXY (s i) (t i)

/-- Passing to a version preserves contractable increments. -/
theorem hasContractableIncrements_of_isVersion {X Y : T → Ω → E}
    (hXY : IsVersion P X Y) (hX : HasContractableIncrements X P) : HasContractableIncrements Y P := by
  intro n s t h hst horder
  have hXc := hX n s t h hst horder
  refine isContractable_congr_of_ae_eq (fun i ↦ ?_) hXc
  exact increment_ae_eq_of_isVersion hXY (s i) (t i)

end Increments

section RotatableIncrements

variable {T E : Type*} [PseudoMetricSpace T] [Preorder T] [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]

/-- Passing to a version preserves rotatable increments. -/
theorem hasRotatableIncrements_of_isVersion {X Y : T → Ω → E}
    (hXY : IsVersion P X Y) (hX : HasRotatableIncrements X P) : HasRotatableIncrements Y P := by
  intro n s t h hst m k U
  have hrot := hX n s t h hst m k U
  have h1 : (fun (ω : Ω) (i : Fin m) ↦ ∑ j : Fin m, (U : Matrix (Fin m) (Fin m) ℝ) i j •
      (X (t (k j)) ω - X (s (k j)) ω)) =ᵐ[P]
      (fun (ω : Ω) (i : Fin m) ↦ ∑ j : Fin m, (U : Matrix (Fin m) (Fin m) ℝ) i j •
        (Y (t (k j)) ω - Y (s (k j)) ω)) := by
    apply eventuallyEq_pi_of_forall
    intro i
    have hpoint : ∀ᵐ ω ∂P, ∀ j : Fin m,
        (U : Matrix (Fin m) (Fin m) ℝ) i j • (X (t (k j)) ω - X (s (k j)) ω) =
        (U : Matrix (Fin m) (Fin m) ℝ) i j • (Y (t (k j)) ω - Y (s (k j)) ω) := by
      rw [Filter.eventually_all]
      intro j
      filter_upwards [hXY (t (k j)), hXY (s (k j))] with ω ht hs
      rw [ht, hs]
    filter_upwards [hpoint] with ω hω
    exact Finset.sum_congr rfl fun j _ ↦ hω j
  have h2 : (fun (ω : Ω) (i : Fin m) ↦ X (t (k i)) ω - X (s (k i)) ω) =ᵐ[P]
      (fun (ω : Ω) (i : Fin m) ↦ Y (t (k i)) ω - Y (s (k i)) ω) :=
    eventuallyEq_pi_of_forall fun i ↦ increment_ae_eq_of_isVersion hXY (s (k i)) (t (k i))
  exact Internal.RandomWalk.identDistrib_congr_ae hrot h1 h2

end RotatableIncrements

section Processes

variable {T E : Type*} [PseudoMetricSpace T] [Preorder T] [Zero T] [NormedAddCommGroup E] [MeasurableSpace E]

/-- If `Y` is a version of an exchangeable process `X`, then `Y` is exchangeable. -/
theorem isExchangeableProcess_of_isVersion {X Y : T → Ω → E} (hXY : IsVersion P X Y)
    (hX : IsExchangeableProcess X P) : IsExchangeableProcess Y P := by
  refine ⟨?_, ?_, ?_⟩
  · exact (hXY 0).symm.trans hX.zero
  · intro t
    exact TendstoInMeasure.congr hXY (hXY t) (hX.isContinuousInProbability t)
  · exact hasExchangeableIncrements_of_isVersion hXY hX.hasExchangeableIncrements

/-- If `Y` is a version of a contractable process `X`, then `Y` is contractable. -/
theorem isContractableProcess_of_isVersion {X Y : T → Ω → E} (hXY : IsVersion P X Y)
    (hX : IsContractableProcess X P) : IsContractableProcess Y P := by
  refine ⟨?_, ?_, ?_⟩
  · exact (hXY 0).symm.trans hX.zero
  · intro t
    exact TendstoInMeasure.congr hXY (hXY t) (hX.isContinuousInProbability t)
  · exact hasContractableIncrements_of_isVersion hXY hX.hasContractableIncrements

/-- If `Y` is a version of a rotatable process `X`, then `Y` is rotatable. -/
theorem isRotatableProcess_of_isVersion [NormedSpace ℝ E] {X Y : T → Ω → E} (hXY : IsVersion P X Y)
    (hX : IsRotatableProcess X P) : IsRotatableProcess Y P := by
  refine ⟨?_, ?_, ?_⟩
  · exact (hXY 0).symm.trans hX.zero
  · intro t
    exact TendstoInMeasure.congr hXY (hXY t) (hX.isContinuousInProbability t)
  · exact hasRotatableIncrements_of_isVersion hXY hX.hasRotatableIncrements

end Processes
end Congruence

section Transforms

/-! ### Transforms of real exchangeable processes -/

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- If a finite exchangeable family is independent of a pair `C`, then its affine transforms with
the coefficients `C` are exchangeable. -/
private lemma isExchangeable_add_mul_of_indepFun [IsFiniteMeasure P] {n : ℕ} {C : Ω → ℝ × ℝ} {Δ : Fin n → Ω → ℝ} (h : ℝ)
    (hC : AEMeasurable C P) (hCΔ : IndepFun C (fun ω i ↦ Δ i ω) P) (hΔ : IsExchangeable Δ P) :
    IsExchangeable (fun i ω ↦ (C ω).1 * h + (C ω).2 * Δ i ω) P := by
  rw [isExchangeable_iff_forall_perm] at hΔ ⊢
  intro π
  have hperm : Measurable fun (d : Fin n → ℝ) i ↦ d (π i) := measurable_pi_iff.2 fun i ↦ measurable_pi_apply (π i)
  have hprod := IdentDistrib.prodMk (IdentDistrib.refl hC) (hΔ π) (hCΔ.comp measurable_id hperm) hCΔ
  have hΦ : Measurable fun (p : (ℝ × ℝ) × (Fin n → ℝ)) i ↦ p.1.1 * h + p.1.2 * p.2 i := measurable_pi_iff.2 fun i ↦
    (measurable_fst.fst.mul_const _).add (measurable_fst.snd.mul ((measurable_pi_apply i).comp measurable_snd))
  exact hprod.comp hΦ

/-- Used for [kallenberg2021], after Theorem 27.10: if `B` is a real exchangeable process with
continuous paths, independent of the pair `(α, σ)`, then the process `α t + σ B_t` is exchangeable.
The function `c` is the coordinate of the times, on `[0, 1]` or on `ℝ≥0`. -/
theorem isExchangeableProcess_add_mul [IsProbabilityMeasure P] {T : Type*} [PseudoMetricSpace T] [Preorder T] [Zero T] {c : T → ℝ}
    (hc : Continuous c) (hc0 : c 0 = 0) (hcd : ∀ s t, s ≤ t → c t - c s = dist s t) {α σ : Ω → ℝ} {B : T → Ω → ℝ} (hα : Measurable α)
    (hσ : Measurable σ) (hB : IsExchangeableProcess B P) (hBm : ∀ t, AEMeasurable (B t) P) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hind : IndepFun (fun ω ↦ (α ω, σ ω)) (fun ω t ↦ B t ω) P) : IsExchangeableProcess (fun t ω ↦ α ω * c t + σ ω * B t ω) P := by
  have hm (t : T) : AEMeasurable (fun ω ↦ α ω * c t + σ ω * B t ω) P :=
    (hα.aemeasurable.mul_const _).add (hσ.aemeasurable.mul (hBm t))
  refine ⟨?_, fun t ↦ Kallenberg.Internal.LevyProcesses.tendstoInMeasure_of_ae_tendsto hm ?_, fun n s t h hst ↦ ?_⟩
  · filter_upwards [hB.zero] with ω hω
    simp [hω, hc0]
  · filter_upwards [hBc] with ω hω
    exact ((continuous_const.mul hc).add (continuous_const.mul hω)).tendsto t
  · have hinc : Measurable fun (f : T → ℝ) (i : Fin n) ↦ f (t i) - f (s i) :=
      measurable_pi_iff.2 fun i ↦ (measurable_pi_apply _).sub (measurable_pi_apply _)
    have h1 := isExchangeable_add_mul_of_indepFun (C := fun ω ↦ (α ω, σ ω)) (Δ := fun i ω ↦ B (t i) ω - B (s i) ω) h
      (hα.prodMk hσ).aemeasurable (hind.comp measurable_id hinc) (hB.hasExchangeableIncrements n s t h hst)
    refine isExchangeable_congr_of_ae_eq (fun i ↦ ae_of_all _ fun ω ↦ ?_) h1
    have h2 := hcd (s i) (t i) (hst.le i)
    rw [hst.dist_eq i] at h2
    dsimp only
    rw [← h2]
    ring

/-- A real exchangeable process is exchangeable as a process in `ℝ¹`. -/
theorem isExchangeableProcess_realToEuclidean {T : Type*} [PseudoMetricSpace T] [Preorder T] [Zero T] {X : T → Ω → ℝ}
    (h : IsExchangeableProcess X P) : IsExchangeableProcess (fun t ω ↦ Kallenberg.Internal.LevyProcesses.realToEuclidean (X t ω)) P := by
  refine ⟨?_, fun t ε hε ↦ ?_, fun n s t l hst f hf g hg ↦ ?_⟩
  · filter_upwards [h.zero] with ω hω
    rw [hω, map_zero]
  · simpa only [Internal.LevyProcesses.edist_realToEuclidean] using h.isContinuousInProbability t ε hε
  · have h1 := (h.hasExchangeableIncrements n s t l hst f hf g hg).comp
      (measurable_pi_iff.2 fun i ↦
        Kallenberg.Internal.LevyProcesses.realToEuclidean.continuous.measurable.comp (measurable_pi_apply i) :
        Measurable fun (v : Fin n → ℝ) i ↦ Kallenberg.Internal.LevyProcesses.realToEuclidean (v i))
    simpa only [Function.comp_def, map_sub] using h1

end Transforms

section ZeroContinuityTransport

variable {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
  {T E : Type*} [PseudoMetricSpace T] [NormedAddCommGroup E] [MeasurableSpace E]

omit [MeasurableSpace E] in
private lemma isContinuousInProbability_comp_measurePreserving
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {X : T → Ω → E}
    (hX : IsContinuousInProbability X P) :
    IsContinuousInProbability (fun t ω' ↦ X t (π ω')) P' := by
  intro t
  have hXt : TendstoInMeasure P X (𝓝 t) (X t) := hX t
  rw [tendstoInMeasure_iff_dist] at hXt ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hXt ε hε)
    (fun _ ↦ zero_le) (fun s ↦ ?_)
  exact hπ.measure_preimage_le {ω | ε ≤ dist (X s ω) (X t ω)}

private lemma isContinuousInProbability_of_comp_measurePreserving
    [OpensMeasurableSpace E] [SecondCountableTopology E]
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {X : T → Ω → E} (hXm : ∀ t, Measurable (X t))
    (hX : IsContinuousInProbability (fun t ω' ↦ X t (π ω')) P') :
    IsContinuousInProbability X P := by
  intro t
  have hXt : TendstoInMeasure P' (fun s ω' ↦ X s (π ω')) (𝓝 t) (fun ω' ↦ X t (π ω')) := hX t
  rw [tendstoInMeasure_iff_dist] at hXt ⊢
  intro ε hε
  refine (hXt ε hε).congr fun s ↦ ?_
  have hset : MeasurableSet {ω | ε ≤ dist (X s ω) (X t ω)} :=
    measurableSet_le measurable_const ((hXm s).dist (hXm t))
  exact hπ.measure_preimage hset.nullMeasurableSet

private lemma measurePreserving_zero_iff [OpensMeasurableSpace E]
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {Z : Ω → E} (hZ : Measurable Z) :
    (∀ᵐ ω ∂P, Z ω = 0) ↔ (∀ᵐ ω' ∂P', Z (π ω') = 0) := by
  constructor
  · intro h0
    exact hπ.quasiMeasurePreserving.ae h0
  · intro h0
    have hpre : P' (π ⁻¹' {ω | Z ω ≠ 0}) = 0 := by
      have h0' : P' {ω' | Z (π ω') = 0}ᶜ = 0 := by
        have := Filter.eventually_iff.mp h0
        rwa [mem_ae_iff] at this
      convert h0' using 2
      ext ω'
      simp [Set.preimage]
    have hset : MeasurableSet {ω | Z ω ≠ 0} :=
      (hZ (isClosed_singleton : IsClosed ({0} : Set E)).measurableSet).compl
    have hP : P {ω | Z ω ≠ 0} = 0 := by
      rw [← hπ.measure_preimage hset.nullMeasurableSet]
      exact hpre
    rw [Filter.eventually_iff, mem_ae_iff]
    convert hP using 2
    ext ω
    simp

end ZeroContinuityTransport

section IncrementTransport

variable {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
  {T E : Type*} [PseudoMetricSpace T] [Preorder T] [Sub E] [MeasurableSpace E]

private lemma isExchangeable_fin_comp_measurePreserving {n : ℕ} {S : Type*} [MeasurableSpace S]
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {X : Fin n → Ω → S}
    (hX : IsExchangeable X P) : IsExchangeable (fun i ω' ↦ X i (π ω')) P' := by
  rw [isExchangeable_iff_forall_perm] at hX ⊢
  intro π
  exact identDistrib_comp_measurePreserving hπ (hX π)

private lemma isExchangeable_fin_of_comp_measurePreserving {n : ℕ} {S : Type*} [MeasurableSpace S]
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {X : Fin n → Ω → S} (hXm : ∀ i, Measurable (X i))
    (hX : IsExchangeable (fun i ω' ↦ X i (π ω')) P') : IsExchangeable X P := by
  rw [isExchangeable_iff_forall_perm] at hX ⊢
  intro π
  have hf : Measurable (fun ω i ↦ X (π i) ω) := measurable_pi_iff.mpr fun i ↦ hXm (π i)
  have hg : Measurable (fun ω i ↦ X i ω) := measurable_pi_iff.mpr hXm
  exact identDistrib_of_comp_measurePreserving hπ hf hg (hX π)

private lemma hasExchangeableIncrements_comp_measurePreserving {X : T → Ω → E}
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) (hX : HasExchangeableIncrements X P) :
    HasExchangeableIncrements (fun t ω' ↦ X t (π ω')) P' := by
  intro n s t h hst
  exact isExchangeable_fin_comp_measurePreserving hπ (hX n s t h hst)

private lemma hasExchangeableIncrements_of_comp_measurePreserving [MeasurableSub₂ E]
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {X : T → Ω → E} (hXm : ∀ t, Measurable (X t))
    (hX : HasExchangeableIncrements (fun t ω' ↦ X t (π ω')) P') : HasExchangeableIncrements X P := by
  intro n s t h hst
  have hmeas : ∀ i : Fin n, Measurable (fun ω ↦ X (t i) ω - X (s i) ω) :=
    fun i => (hXm (t i)).sub (hXm (s i))
  exact isExchangeable_fin_of_comp_measurePreserving hπ hmeas (hX n s t h hst)

private lemma isContractable_comp_measurePreserving {ι : Type*} [Preorder ι] {S : Type*} [MeasurableSpace S]
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {X : ι → Ω → S}
    (hX : IsContractable X P) : IsContractable (fun i ω' ↦ X i (π ω')) P' := by
  intro n f hf g hg
  exact identDistrib_comp_measurePreserving hπ (hX n f hf g hg)

private lemma isContractable_of_comp_measurePreserving {ι : Type*} [Preorder ι] {S : Type*} [MeasurableSpace S]
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {X : ι → Ω → S} (hXm : ∀ i, Measurable (X i))
    (hX : IsContractable (fun i ω' ↦ X i (π ω')) P') : IsContractable X P := by
  intro n f hf g hg
  have h := hX n f hf g hg
  have hmf : Measurable (fun (ω : Ω) (i : Fin n) ↦ X (f i) ω) := measurable_pi_iff.mpr fun i ↦ hXm (f i)
  have hmg : Measurable (fun (ω : Ω) (i : Fin n) ↦ X (g i) ω) := measurable_pi_iff.mpr fun i ↦ hXm (g i)
  exact identDistrib_of_comp_measurePreserving hπ hmf hmg h

private lemma hasContractableIncrements_comp_measurePreserving {X : T → Ω → E}
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) (hX : HasContractableIncrements X P) :
    HasContractableIncrements (fun t ω' ↦ X t (π ω')) P' := by
  intro n s t h hst horder
  exact isContractable_comp_measurePreserving hπ (hX n s t h hst horder)

private lemma hasContractableIncrements_of_comp_measurePreserving [MeasurableSub₂ E]
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {X : T → Ω → E} (hXm : ∀ t, Measurable (X t))
    (hX : HasContractableIncrements (fun t ω' ↦ X t (π ω')) P') : HasContractableIncrements X P := by
  intro n s t h hst horder
  have hmeas : ∀ i, Measurable (fun ω ↦ X (t i) ω - X (s i) ω) :=
    fun i => (hXm (t i)).sub (hXm (s i))
  exact isContractable_of_comp_measurePreserving hπ hmeas (hX n s t h hst horder)

end IncrementTransport

section RotatableIncrementTransport

variable {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
  {T E : Type*} [PseudoMetricSpace T] [Preorder T] [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]

private lemma hasRotatableIncrements_comp_measurePreserving {X : T → Ω → E}
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) (hX : HasRotatableIncrements X P) :
    HasRotatableIncrements (fun t ω' ↦ X t (π ω')) P' := by
  intro n s t h hst m k U
  exact identDistrib_comp_measurePreserving hπ (hX n s t h hst m k U)

private lemma hasRotatableIncrements_of_comp_measurePreserving
    [MeasurableSub₂ E] [MeasurableAdd₂ E] [MeasurableConstSMul ℝ E]
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {X : T → Ω → E} (hXm : ∀ t, Measurable (X t))
    (hX : HasRotatableIncrements (fun t ω' ↦ X t (π ω')) P') : HasRotatableIncrements X P := by
  intro n s t h hst m k U
  have hinc : ∀ j : Fin n, Measurable (fun ω ↦ X (t j) ω - X (s j) ω) :=
    fun j => (hXm (t j)).sub (hXm (s j))
  have hf : Measurable (fun ω (i : Fin m) ↦ ∑ j : Fin m,
      (U : Matrix (Fin m) (Fin m) ℝ) i j • (X (t (k j)) ω - X (s (k j)) ω)) := by
    rw [measurable_pi_iff]
    intro i
    exact Finset.measurable_fun_sum Finset.univ fun j _ => (hinc (k j)).const_smul _
  have hg : Measurable (fun ω (i : Fin m) ↦ X (t (k i)) ω - X (s (k i)) ω) :=
    measurable_pi_iff.mpr fun i => hinc (k i)
  have hh := hX n s t h hst m k U
  exact identDistrib_of_comp_measurePreserving hπ hf hg hh

end RotatableIncrementTransport

section ProcessTransport

variable {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
  {T E : Type*} [PseudoMetricSpace T] [Preorder T] [Zero T] [NormedAddCommGroup E] [MeasurableSpace E]

/-- Pulling an exchangeable process back along a measure-preserving map keeps it exchangeable. -/
theorem isExchangeableProcess_comp_measurePreserving
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {X : T → Ω → E}
    (hX : IsExchangeableProcess X P) :
    IsExchangeableProcess (fun t ω' ↦ X t (π ω')) P' := by
  refine ⟨?_, ?_, ?_⟩
  · exact hπ.quasiMeasurePreserving.ae_eq_comp hX.zero
  · exact isContinuousInProbability_comp_measurePreserving hπ hX.isContinuousInProbability
  · exact hasExchangeableIncrements_comp_measurePreserving hπ hX.hasExchangeableIncrements

/-- Conversely, if the pullback along a measure-preserving map is exchangeable and `X` is
measurable, then `X` is exchangeable. -/
theorem isExchangeableProcess_of_comp_measurePreserving [BorelSpace E] [SecondCountableTopology E]
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {X : T → Ω → E} (hXm : ∀ t, Measurable (X t))
    (hX : IsExchangeableProcess (fun t ω' ↦ X t (π ω')) P') : IsExchangeableProcess X P := by
  refine ⟨?_, ?_, ?_⟩
  · exact (measurePreserving_zero_iff hπ (hXm 0)).2 hX.zero
  · exact isContinuousInProbability_of_comp_measurePreserving hπ hXm hX.isContinuousInProbability
  · exact hasExchangeableIncrements_of_comp_measurePreserving hπ hXm hX.hasExchangeableIncrements

/-- For measurable `X`, exchangeability of `X ∘ π` under `P'` is equivalent to exchangeability of
`X` under `P`. -/
theorem isExchangeableProcess_comp_measurePreserving_iff [BorelSpace E] [SecondCountableTopology E]
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {X : T → Ω → E} (hXm : ∀ t, Measurable (X t)) :
    IsExchangeableProcess (fun t ω' ↦ X t (π ω')) P' ↔ IsExchangeableProcess X P :=
  ⟨isExchangeableProcess_of_comp_measurePreserving hπ hXm,
    isExchangeableProcess_comp_measurePreserving hπ⟩

/-- Pulling a contractable process back along a measure-preserving map keeps it contractable. -/
theorem isContractableProcess_comp_measurePreserving
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {X : T → Ω → E}
    (hX : IsContractableProcess X P) :
    IsContractableProcess (fun t ω' ↦ X t (π ω')) P' := by
  refine ⟨?_, ?_, ?_⟩
  · exact hπ.quasiMeasurePreserving.ae_eq_comp hX.zero
  · exact isContinuousInProbability_comp_measurePreserving hπ hX.isContinuousInProbability
  · exact hasContractableIncrements_comp_measurePreserving hπ hX.hasContractableIncrements

/-- Conversely, if the pullback along a measure-preserving map is contractable and `X` is
measurable, then `X` is contractable. -/
theorem isContractableProcess_of_comp_measurePreserving [BorelSpace E] [SecondCountableTopology E]
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {X : T → Ω → E} (hXm : ∀ t, Measurable (X t))
    (hX : IsContractableProcess (fun t ω' ↦ X t (π ω')) P') : IsContractableProcess X P := by
  refine ⟨?_, ?_, ?_⟩
  · exact (measurePreserving_zero_iff hπ (hXm 0)).2 hX.zero
  · exact isContinuousInProbability_of_comp_measurePreserving hπ hXm hX.isContinuousInProbability
  · exact hasContractableIncrements_of_comp_measurePreserving hπ hXm hX.hasContractableIncrements

/-- For measurable `X`, contractability of `X ∘ π` under `P'` is equivalent to contractability of
`X` under `P`. -/
theorem isContractableProcess_comp_measurePreserving_iff [BorelSpace E] [SecondCountableTopology E]
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {X : T → Ω → E} (hXm : ∀ t, Measurable (X t)) :
    IsContractableProcess (fun t ω' ↦ X t (π ω')) P' ↔ IsContractableProcess X P :=
  ⟨isContractableProcess_of_comp_measurePreserving hπ hXm,
    isContractableProcess_comp_measurePreserving hπ⟩

/-- Pulling a rotatable process back along a measure-preserving map keeps it rotatable. -/
theorem isRotatableProcess_comp_measurePreserving [NormedSpace ℝ E]
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {X : T → Ω → E}
    (hX : IsRotatableProcess X P) :
    IsRotatableProcess (fun t ω' ↦ X t (π ω')) P' := by
  refine ⟨?_, ?_, ?_⟩
  · exact hπ.quasiMeasurePreserving.ae_eq_comp hX.zero
  · exact isContinuousInProbability_comp_measurePreserving hπ hX.isContinuousInProbability
  · exact hasRotatableIncrements_comp_measurePreserving hπ hX.hasRotatableIncrements

/-- Conversely, if the pullback along a measure-preserving map is rotatable and `X` is measurable,
then `X` is rotatable. -/
theorem isRotatableProcess_of_comp_measurePreserving [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {X : T → Ω → E} (hXm : ∀ t, Measurable (X t))
    (hX : IsRotatableProcess (fun t ω' ↦ X t (π ω')) P') : IsRotatableProcess X P := by
  refine ⟨?_, ?_, ?_⟩
  · exact (measurePreserving_zero_iff hπ (hXm 0)).2 hX.zero
  · exact isContinuousInProbability_of_comp_measurePreserving hπ hXm hX.isContinuousInProbability
  · exact hasRotatableIncrements_of_comp_measurePreserving hπ hXm hX.hasRotatableIncrements

/-- For measurable `X`, rotatability of `X ∘ π` under `P'` is equivalent to rotatability of `X`
under `P`. -/
theorem isRotatableProcess_comp_measurePreserving_iff [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {X : T → Ω → E} (hXm : ∀ t, Measurable (X t)) :
    IsRotatableProcess (fun t ω' ↦ X t (π ω')) P' ↔ IsRotatableProcess X P :=
  ⟨isRotatableProcess_of_comp_measurePreserving hπ hXm,
    isRotatableProcess_comp_measurePreserving hπ⟩

end ProcessTransport

end Kallenberg.Internal.Exchangeability
