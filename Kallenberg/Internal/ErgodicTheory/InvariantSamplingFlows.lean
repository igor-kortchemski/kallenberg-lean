/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsSmoothing
public import Kallenberg.Internal.ErgodicTheory.AsymptoticInvariantSampling
public import Kallenberg.Internal.ErgodicTheory.InvariantSetConditionalExpectations
public import Kallenberg.Internal.ErgodicTheory.InvariantSigmaFields

/-! # Auxiliary results

Samples of stationary sequences on ℤ and of flows, with exactly invariant sets.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.InvariantSampling`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-- For the integer shift on paths, every measurable almost invariant set is almost everywhere equal
to a measurable exactly invariant set. -/
private theorem exists_measurableSet_jointInvariants_ae_eq_shiftPath {S : Type*} [MeasurableSpace S]
    {μ : Measure (ℤ → S)} {D : Set (ℤ → S)} (hD : MeasurableSet D)
    (hD_ae : ∀ k : ℤ, (shiftPath (S := S) k) ⁻¹' D =ᵐ[μ] D) :
    ∃ I : Set (ℤ → S),
      MeasurableSet[MeasurableSpace.jointInvariants (fun k : ℤ ↦ shiftPath (S := S) k)] I ∧
        D =ᵐ[μ] I := by
  let I : Set (ℤ → S) := ⋂ k : ℤ, (shiftPath (S := S) k) ⁻¹' D
  have hcomp (k j : ℤ) (x : ℤ → S) :
      shiftPath (S := S) k (shiftPath (S := S) j x) = shiftPath (S := S) (k + j) x := by
    funext r
    simp only [shiftPath]
    rw [add_assoc]
  have hI_meas : MeasurableSet I := by
    exact MeasurableSet.iInter fun k ↦ (measurable_shiftPath (S := S) k) hD
  have hI_inv : ∀ j : ℤ, (shiftPath (S := S) j) ⁻¹' I = I := by
    intro j
    ext x
    simp only [Set.mem_preimage, Set.mem_iInter, I]
    constructor
    · intro hx l
      have h := hx (l - j)
      rwa [hcomp (l - j) j x, sub_add_cancel] at h
    · intro hx k
      have h := hx (k + j)
      simpa only [hcomp k j x] using h
  have hI_joint :
      MeasurableSet[MeasurableSpace.jointInvariants (fun k : ℤ ↦ shiftPath (S := S) k)] I := by
    rw [measurableSet_jointInvariants_iff]
    exact ⟨hI_meas, hI_inv⟩
  have hI_ae : D =ᵐ[μ] I := by
    have h1 : (⋂ k : ℤ, (shiftPath (S := S) k) ⁻¹' D) =ᵐ[μ] (⋂ _k : ℤ, D) :=
      EventuallyEqSet.countable_iInter (fun k ↦ hD_ae k)
    simpa only [Set.iInter_const] using h1.symm
  exact ⟨I, hI_joint, hI_ae⟩

/-- For a measurable flow of maps indexed by `ℝ`, every measurable almost invariant set is almost
everywhere equal to a measurable exactly invariant set. -/
private theorem exists_measurableSet_jointInvariants_ae_eq_flow_real {S : Type*} [MeasurableSpace S]
    {T : ℝ → S → S} (hT : IsMeasurableFlow T) {μ : Measure S} [SFinite μ] {D : Set S}
    (hD : MeasurableSet D) (hD_ae : ∀ s : ℝ, T s ⁻¹' D =ᵐ[μ] D) :
    ∃ I : Set S, MeasurableSet[MeasurableSpace.jointInvariants T] I ∧ D =ᵐ[μ] I := by
  have hT' : IsMeasurableFlow fun v : EuclideanSpace ℝ (Fin 1) ↦ T (v 0) :=
    ⟨fun v w ↦ hT.add (v 0) (w 0), hT.measurable_uncurry.comp (f := fun p : S × EuclideanSpace ℝ (Fin 1) ↦ (p.1, p.2 0)) (by fun_prop)⟩
  obtain ⟨I, hI, hDI⟩ := exists_measurableSet_jointInvariants_ae_eq_of_forall_preimage_ae_eq hT' hD fun v ↦ hD_ae (v 0)
  rw [measurableSet_jointInvariants_iff] at hI
  refine ⟨I, ?_, hDI⟩
  rw [measurableSet_jointInvariants_iff]
  exact ⟨hI.1, fun s ↦ by simpa using hI.2 (EuclideanSpace.single 0 s)⟩

/-- A conditional law given the exactly invariant σ-field is also a conditional law given the
almost invariant σ-field, along a random element, provided every almost invariant measurable set
is almost everywhere equal to an exactly invariant measurable set. -/
private theorem hasConditionalLaw_comap_measurableJointAEInvariants
    {Ω V S' : Type*} {m : MeasurableSpace Ω} [MeasurableSpace V] [MeasurableSpace S']
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Type*} {T : A → V → V} {χ : Ω → V}
    (hχ : Measurable χ) {Y : Ω → S'} {η : Ω → Measure S'}
    (hcover : ∀ D : Set V,
      MeasurableSet[MeasurableSpace.measurableJointAEInvariants T (P.map χ)] D →
        ∃ I : Set V, MeasurableSet[MeasurableSpace.jointInvariants T] I ∧ D =ᵐ[P.map χ] I)
    (hη : HasConditionalLaw ((MeasurableSpace.jointInvariants T).comap χ) Y η P) :
    HasConditionalLaw
      ((MeasurableSpace.measurableJointAEInvariants T (P.map χ)).comap χ) Y η P := by
  refine ⟨hη.aemeasurable, fun B hB ↦ ?_⟩
  have h₁₂ :
      (MeasurableSpace.jointInvariants T).comap χ ≤
        (MeasurableSpace.measurableJointAEInvariants T (P.map χ)).comap χ := by
    refine MeasurableSpace.comap_mono ?_
    intro D hD
    rw [MeasurableSpace.measurableJointAEInvariants, MeasurableSpace.measurableSet_inf]
    rw [measurableSet_jointInvariants_iff] at hD
    refine ⟨hD.1, ?_⟩
    change NullMeasurableSet D (P.map χ) ∧ ∀ t, T t ⁻¹' D =ᵐ[P.map χ] D
    refine ⟨hD.1.nullMeasurableSet, fun t ↦ ?_⟩
    rw [hD.2 t]
  have h₂ :
      (MeasurableSpace.measurableJointAEInvariants T (P.map χ)).comap χ ≤ m := by
    have hJ : MeasurableSpace.measurableJointAEInvariants T (P.map χ) ≤ (inferInstance : MeasurableSpace V) :=
      inf_le_left
    exact (MeasurableSpace.comap_mono hJ).trans hχ.comap_le
  have hcov : ∀ s : Set Ω,
      MeasurableSet[(MeasurableSpace.measurableJointAEInvariants T (P.map χ)).comap χ] s →
        ∃ t : Set Ω, MeasurableSet[(MeasurableSpace.jointInvariants T).comap χ] t ∧ s =ᵐ[P] t := by
    intro s hs
    rcases hs with ⟨D, hD, rfl⟩
    obtain ⟨I, hI, hDI⟩ := hcover D hD
    refine ⟨χ ⁻¹' I, ⟨I, hI, rfl⟩, ?_⟩
    exact (hχ.quasiMeasurePreserving P).preimage_ae_eq hDI
  have hE := condExp_eq_of_forall_measurableSet_ae_eq (P := P) (m := m)
    (𝓖₁ := (MeasurableSpace.jointInvariants T).comap χ)
    (𝓖₂ := (MeasurableSpace.measurableJointAEInvariants T (P.map χ)).comap χ)
    h₁₂ h₂ hcov ((Y ⁻¹' B).indicator fun _ ↦ (1 : ℝ))
  exact hE.symm.trans (hη.condExp_eq B hB)

/-- [kallenberg2021], Lemma 27.1, for a stationary sequence `X` indexed by `ℤ`: samples from `X`
with asymptotically invariant sampling laws converge in distribution to `E η^∞`, where `η` is the
conditional law of `X 0` given the exactly invariant sets of sequences. -/
theorem tendstoInDistribution_sample_int {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S]
    [BorelSpace S] {Ω' : ℕ → Type*} {m' : ∀ n, MeasurableSpace (Ω' n)} {P' : ∀ n, Measure (Ω' n)}
    [∀ n, IsProbabilityMeasure (P' n)] {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {X : ℤ → Ω → S} (hX : ∀ k, Measurable (X k))
    (hst : IsStationaryProcess X P) {μ : ℕ → Measure (ℕ → ℤ)} [∀ n, IsProbabilityMeasure (μ n)]
    (hμ : Measure.IsAsymptoticallyInvariantOnSequences μ atTop)
    {ξ : ∀ n, ℕ → Ω' n → S} (hξ : ∀ n, HasLaw (fun ω i ↦ ξ n i ω) (sampleLaw X P (μ n)) (P' n))
    {η : Ω → Measure S} (hη : Measurable η)
    (hη' : HasConditionalLaw
      ((MeasurableSpace.jointInvariants fun k : ℤ ↦ shiftPath (S := S) k).comap fun ω k ↦ X k ω)
      (X 0) η P)
    {ζ : ℕ → Ω₀ → S}
    (hζ : HasLaw (fun ω i ↦ ζ i ω) (P.bind fun ω ↦ Measure.infinitePi fun _ : ℕ ↦ η ω) P₀) :
    TendstoInDistribution (fun n ω i ↦ ξ n i ω) atTop (fun ω i ↦ ζ i ω) P' P₀ := by
  let χ : Ω → ℤ → S := fun ω k ↦ X k ω
  let T : ℤ → (ℤ → S) → ℤ → S := fun k ↦ shiftPath (S := S) k
  let φ : (ℤ → S) → S := fun x ↦ x 0
  have hχ : Measurable χ := measurable_pi_iff.mpr hX
  have hadd : ∀ s t : ℤ, T (s + t) = T s ∘ T t := by
    intro s t
    funext x r
    simp only [T, Function.comp_apply, shiftPath]
    rw [add_assoc]
  have hTχ : ∀ k : ℤ, MeasurePreserving (T k) (P.map χ) (P.map χ) := by
    intro k
    refine ⟨measurable_shiftPath (S := S) k, ?_⟩
    rw [Measure.map_map (measurable_shiftPath (S := S) k) hχ]
    simpa only [T, χ, Function.comp_def] using (hst k).map_eq
  have hφ : Measurable φ := measurable_pi_apply 0
  have hfun : (fun s ω ↦ φ (T s (χ ω))) = X := by
    funext s ω
    simp only [φ, T, χ, shiftPath, zero_add]
  have hfun_pair : (fun q : ℤ × Ω ↦ φ (T q.1 (χ q.2))) = fun q : ℤ × Ω ↦ X q.1 q.2 := by
    funext q
    exact congrFun (congrFun hfun q.1) q.2
  have hXjoint : Measurable fun q : ℤ × Ω ↦ φ (T q.1 (χ q.2)) := by
    have h1 : Measurable fun q : ℤ × Ω ↦ X q.1 q.2 :=
      measurable_from_prod_countable_right (fun k ↦ hX k)
    simpa only [hfun_pair] using h1
  have hξ' : ∀ n, HasLaw (fun ω i ↦ ξ n i ω)
      (sampleLaw (fun s ω ↦ φ (T s (χ ω))) P (μ n)) (P' n) := by
    intro n
    simpa only [hfun] using hξ n
  have hcover : ∀ D : Set (ℤ → S),
      MeasurableSet[MeasurableSpace.measurableJointAEInvariants T (P.map χ)] D →
        ∃ I : Set (ℤ → S),
          MeasurableSet[MeasurableSpace.jointInvariants T] I ∧ D =ᵐ[P.map χ] I := by
    intro D hD
    rw [MeasurableSpace.measurableJointAEInvariants, MeasurableSpace.measurableSet_inf] at hD
    exact exists_measurableSet_jointInvariants_ae_eq_shiftPath hD.1 hD.2.2
  have hη'_ae : HasConditionalLaw
      ((MeasurableSpace.measurableJointAEInvariants T (P.map χ)).comap χ)
      (fun ω ↦ φ (χ ω)) η P :=
    hasConditionalLaw_comap_measurableJointAEInvariants (T := T) (χ := χ) hχ hcover hη'
  exact tendstoInDistribution_sample_of_measurePreserving (χ := χ) (T := T) (φ := φ)
    hχ hadd hTχ hφ hXjoint hμ hξ' hη hη'_ae hζ

/-- [kallenberg2021], Lemma 27.1, for `T = ℝ` and a process `X_s = f(T_s χ)`, where the measurable
flow `(T_s)`, `s ∈ ℝ`, preserves the law of `χ`: here `η` is the conditional law of `f(χ)` given the
exactly invariant σ-field of the flow. -/
theorem tendstoInDistribution_sample_flow {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S]
    [BorelSpace S] {Ω' : ℕ → Type*} {m' : ∀ n, MeasurableSpace (Ω' n)} {P' : ∀ n, Measure (Ω' n)}
    [∀ n, IsProbabilityMeasure (P' n)] {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {V : Type*} [MeasurableSpace V] {χ : Ω → V} (hχ : Measurable χ)
    {T : ℝ → V → V} (hT : IsMeasurableFlow T)
    (hTχ : ∀ s, MeasurePreserving (T s) (P.map χ) (P.map χ)) {f : V → S} (hf : Measurable f)
    {μ : ℕ → Measure (ℕ → ℝ)} [∀ n, IsProbabilityMeasure (μ n)]
    (hμ : Measure.IsAsymptoticallyInvariantOnSequences μ atTop) {ξ : ∀ n, ℕ → Ω' n → S}
    (hξ : ∀ n, HasLaw (fun ω i ↦ ξ n i ω) (sampleLaw (fun s ω ↦ f (T s (χ ω))) P (μ n)) (P' n))
    {η : Ω → Measure S} (hη : Measurable η)
    (hη' : HasConditionalLaw ((MeasurableSpace.jointInvariants T).comap χ) (fun ω ↦ f (χ ω)) η P)
    {ζ : ℕ → Ω₀ → S}
    (hζ : HasLaw (fun ω i ↦ ζ i ω) (P.bind fun ω ↦ Measure.infinitePi fun _ : ℕ ↦ η ω) P₀) :
    TendstoInDistribution (fun n ω i ↦ ξ n i ω) atTop (fun ω i ↦ ζ i ω) P' P₀ := by
  have hX : Measurable fun q : ℝ × Ω ↦ f (T q.1 (χ q.2)) :=
    hf.comp (hT.measurable_uncurry.comp ((hχ.comp measurable_snd).prodMk measurable_fst))
  have hcover : ∀ D : Set V,
      MeasurableSet[MeasurableSpace.measurableJointAEInvariants T (P.map χ)] D →
        ∃ I : Set V, MeasurableSet[MeasurableSpace.jointInvariants T] I ∧ D =ᵐ[P.map χ] I := by
    intro D hD
    rw [MeasurableSpace.measurableJointAEInvariants, MeasurableSpace.measurableSet_inf] at hD
    exact exists_measurableSet_jointInvariants_ae_eq_flow_real hT hD.1 hD.2.2
  exact tendstoInDistribution_sample_of_measurePreserving hχ hT.add hTχ hf hX hμ hξ hη
    (hasConditionalLaw_comap_measurableJointAEInvariants hχ hcover hη') hζ

end Kallenberg.Internal.ErgodicTheory
