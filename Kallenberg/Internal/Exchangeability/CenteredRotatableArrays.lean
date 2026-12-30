/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.RotatableArrayMoments
public import Kallenberg.Internal.Exchangeability.CodedArrayShellIndependence
public import Kallenberg.Internal.Exchangeability.RotatableGaussianMoments
public import Mathlib.Probability.Kernel.Representation

/-! # Auxiliary results: Dissociated rotatable arrays centered given the shell σ-field

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.RotatableArrays`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v w

local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

/-- The property of being centered on the shell σ-field is a property of the law of the array: if
two arrays have the same law and the entries of the first are integrable and centered given their
shell σ-field, then so are the entries of the second. -/
private theorem condExp_shellField_eq_zero_of_identDistrib {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℕ → ℕ → Ω → ℝ} {Y : ℕ → ℕ → Ω' → ℝ}
    (hX : ∀ i j, Measurable (X i j)) (hY : ∀ i j, Measurable (Y i j))
    (hident : IdentDistrib (fun ω (k : Fin 2 → ℕ) ↦ finTwoArray X k ω)
      (fun ω' (k : Fin 2 → ℕ) ↦ finTwoArray Y k ω') P P')
    (hXint : ∀ i j, Integrable (X i j) P)
    (h0 : ∀ i j, P[X i j | shellField (finTwoArray X)] =ᵐ[P] 0) :
    ∀ i j, P'[Y i j | shellField (finTwoArray Y)] =ᵐ[P'] 0 := by
  intro i j
  let φX : Ω → ((Fin 2 → ℕ) → ℝ) := fun ω k ↦ finTwoArray X k ω
  let φY : Ω' → ((Fin 2 → ℕ) → ℝ) := fun ω' k ↦ finTwoArray Y k ω'
  have hφX : AEMeasurable φX P := hident.aemeasurable_fst
  have hφY : AEMeasurable φY P' := hident.aemeasurable_snd
  have hmap : P'.map φY = P.map φX := hident.map_eq.symm
  have hYint : Integrable (Y i j) P' := by
    have hcoord : IdentDistrib (fun ω ↦ X i j ω) (fun ω' ↦ Y i j ω') P P' :=
      hident.comp (measurable_pi_apply ![i, j])
    exact hcoord.integrable_snd (hXint i j)
  let S : ℕ → Type := fun n ↦ {k : Fin 2 → ℕ // ∃ i, n ≤ k i}
  let GY : ℕ → MeasurableSpace Ω' := fun n ↦
    ⨆ k : S n, MeasurableSpace.comap (finTwoArray Y k.1) inferInstance
  let GX : ℕ → MeasurableSpace Ω := fun n ↦
    ⨆ k : S n, MeasurableSpace.comap (finTwoArray X k.1) inferInstance
  let GA : ℕ → MeasurableSpace ((Fin 2 → ℕ) → ℝ) := fun n ↦
    ⨆ k : S n, MeasurableSpace.comap (fun f : (Fin 2 → ℕ) → ℝ ↦ f k.1) inferInstance
  let farY : ∀ n, Ω' → (S n → ℝ) := fun n ω' k ↦ finTwoArray Y k.1 ω'
  let farX : ∀ n, Ω → (S n → ℝ) := fun n ω k ↦ finTwoArray X k.1 ω
  let restrictArray : ∀ n, ((Fin 2 → ℕ) → ℝ) → (S n → ℝ) :=
    fun n f k ↦ f k.1
  have hshellX : shellField (finTwoArray X) = ⨅ n, GX n := by
    simp only [shellField, finTwoArray, GX, S]
    refine iInf_congr fun n ↦ ?_
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun k hk ↦ ?_
      exact le_iSup (fun k : {k : Fin 2 → ℕ // ∃ i, n ≤ k i} ↦
        MeasurableSpace.comap (X (k.1 0) (k.1 1)) inferInstance) ⟨k, hk⟩
    · refine iSup_le fun k ↦ ?_
      exact le_iSup₂ (f := fun k (_ : ∃ i, n ≤ k i) ↦
        MeasurableSpace.comap (X (k 0) (k 1)) inferInstance) k.1 k.2
  have hshellY : shellField (finTwoArray Y) = ⨅ n, GY n := by
    simp only [shellField, finTwoArray, GY, S]
    refine iInf_congr fun n ↦ ?_
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun k hk ↦ ?_
      exact le_iSup (fun k : {k : Fin 2 → ℕ // ∃ i, n ≤ k i} ↦
        MeasurableSpace.comap (Y (k.1 0) (k.1 1)) inferInstance) ⟨k, hk⟩
    · refine iSup_le fun k ↦ ?_
      exact le_iSup₂ (f := fun k (_ : ∃ i, n ≤ k i) ↦
        MeasurableSpace.comap (Y (k 0) (k 1)) inferInstance) k.1 k.2
  have hGY_comap : ∀ n, GY n = (inferInstance : MeasurableSpace (S n → ℝ)).comap (farY n) := by
    intro n
    rw [show (inferInstance : MeasurableSpace (S n → ℝ)) =
      ⨆ k : S n, MeasurableSpace.comap (fun f : S n → ℝ ↦ f k) inferInstance from rfl]
    rw [MeasurableSpace.comap_iSup]
    refine iSup_congr fun k ↦ ?_
    rw [MeasurableSpace.comap_comp]
    rfl
  have hGX_comap : ∀ n, GX n = (inferInstance : MeasurableSpace (S n → ℝ)).comap (farX n) := by
    intro n
    rw [show (inferInstance : MeasurableSpace (S n → ℝ)) =
      ⨆ k : S n, MeasurableSpace.comap (fun f : S n → ℝ ↦ f k) inferInstance from rfl]
    rw [MeasurableSpace.comap_iSup]
    refine iSup_congr fun k ↦ ?_
    rw [MeasurableSpace.comap_comp]
    rfl
  have hGA_comap : ∀ n, GA n = (inferInstance : MeasurableSpace (S n → ℝ)).comap (restrictArray n) := by
    intro n
    rw [show (inferInstance : MeasurableSpace (S n → ℝ)) =
      ⨆ k : S n, MeasurableSpace.comap (fun f : S n → ℝ ↦ f k) inferInstance from rfl]
    rw [MeasurableSpace.comap_iSup]
    refine iSup_congr fun k ↦ ?_
    rw [MeasurableSpace.comap_comp]
    rfl
  have hGA_anti : ∀ {n m : ℕ}, n ≤ m → GA m ≤ GA n := by
    intro n m hnm
    refine iSup_le fun k ↦ ?_
    have hk : ∃ i, n ≤ k.1 i := by
      obtain ⟨i, hi⟩ := k.2
      exact ⟨i, hnm.trans hi⟩
    exact le_iSup (fun k : S n ↦ MeasurableSpace.comap (fun f : (Fin 2 → ℕ) → ℝ ↦ f k.1) inferInstance) ⟨k.1, hk⟩
  let arrayShell : Unit → MeasurableSpace ((Fin 2 → ℕ) → ℝ) := fun _ ↦ ⨅ n, GA n
  have hGA_le_pi : ∀ n, GA n ≤ (inferInstance : MeasurableSpace ((Fin 2 → ℕ) → ℝ)) := by
    intro n
    refine iSup_le fun k ↦ ?_
    exact le_iSup (fun k : Fin 2 → ℕ ↦
      MeasurableSpace.comap (fun f : (Fin 2 → ℕ) → ℝ ↦ f k) inferInstance) k.1
  have harrayShell_le_pi : arrayShell () ≤ (inferInstance : MeasurableSpace ((Fin 2 → ℕ) → ℝ)) :=
    (iInf_le _ 0).trans (hGA_le_pi 0)
  have hleX : (arrayShell ()).comap φX ≤ shellField (finTwoArray X) := by
    rw [hshellX]
    refine le_iInf fun n ↦ ?_
    have h1 : (arrayShell ()).comap φX ≤ (GA n).comap φX :=
      MeasurableSpace.comap_mono (iInf_le _ n)
    have h2 : (GA n).comap φX = GX n := by
      rw [hGA_comap n, MeasurableSpace.comap_comp]
      have hfun : restrictArray n ∘ φX = farX n := rfl
      rw [hfun, ← hGX_comap n]
    exact h1.trans_eq h2
  -- construct for each shell event A a set B of arrays in the array shell σ-field with A = φY ⁻¹' B
  have hkey : ∀ A : Set Ω', MeasurableSet[shellField (finTwoArray Y)] A →
      ∃ B : Set ((Fin 2 → ℕ) → ℝ), MeasurableSet[arrayShell ()] B ∧ φY ⁻¹' B = A := by
    intro A hA
    have hA' : MeasurableSet[⨅ n, GY n] A := hshellY ▸ hA
    have hA_G : ∀ n, MeasurableSet[GY n] A := fun n ↦ MeasurableSpace.measurableSet_iInf.1 hA' n
    have hC : ∀ n, ∃ C : Set (S n → ℝ), MeasurableSet C ∧ farY n ⁻¹' C = A := by
      intro n
      have h := hA_G n
      rw [hGY_comap n] at h
      exact MeasurableSpace.measurableSet_comap.1 h
    choose C hCmeas hCpre using hC
    let Bn : ℕ → Set ((Fin 2 → ℕ) → ℝ) := fun n ↦ {f | restrictArray n f ∈ C n}
    have hBn_meas : ∀ n, MeasurableSet[GA n] (Bn n) := by
      intro n
      rw [hGA_comap n]
      exact ⟨C n, hCmeas n, rfl⟩
    have hBn_pre : ∀ n, φY ⁻¹' Bn n = A := by
      intro n
      ext ω'
      rw [Set.mem_preimage]
      change (fun k : S n ↦ finTwoArray Y k.1 ω') ∈ C n ↔ ω' ∈ A
      rw [← hCpre n]
      rfl
    let K : ℕ → Set ((Fin 2 → ℕ) → ℝ) := fun N ↦ ⋃ n : {n : ℕ // N ≤ n}, Bn n.1
    let B : Set ((Fin 2 → ℕ) → ℝ) := ⋂ N : ℕ, K N
    have hB_meas : MeasurableSet[arrayShell ()] B := by
      rw [MeasurableSpace.measurableSet_iInf]
      intro N0
      have hidentify : B = ⋂ N : {N : ℕ // N0 ≤ N}, K N.1 := by
        apply Set.ext
        intro f
        have hB : f ∈ B ↔ ∀ N : ℕ, f ∈ K N := Set.mem_iInter (s := K) (x := f)
        have hC : f ∈ (⋂ N : {N : ℕ // N0 ≤ N}, K N.1) ↔
            ∀ N : {N : ℕ // N0 ≤ N}, f ∈ K N.1 :=
          Set.mem_iInter (s := fun N : {N : ℕ // N0 ≤ N} ↦ K N.1) (x := f)
        rw [hB, hC]
        constructor
        · intro hf N
          exact hf N.1
        · intro hf N
          by_cases hN : N0 ≤ N
          · exact hf ⟨N, hN⟩
          · have h0 : f ∈ K N0 := hf ⟨N0, le_rfl⟩
            have hsub : K N0 ⊆ K N := by
              intro g hg
              dsimp only [K] at hg ⊢
              rw [Set.mem_iUnion] at hg ⊢
              obtain ⟨n, hgn⟩ := hg
              exact ⟨⟨n.1, le_trans (le_of_not_ge hN) n.2⟩, hgn⟩
            exact hsub h0
      rw [hidentify]
      refine MeasurableSet.iInter fun N ↦ ?_
      refine MeasurableSet.iUnion fun n ↦ ?_
      have hle : GA n.1 ≤ GA N0 := hGA_anti (le_trans N.2 n.2)
      exact hle _ (hBn_meas n.1)
    have hB_pre : φY ⁻¹' B = A := by
      apply Set.ext
      intro ω'
      have hB : φY ω' ∈ B ↔ ∀ N : ℕ, φY ω' ∈ K N := Set.mem_iInter (s := K) (x := φY ω')
      rw [Set.mem_preimage, hB]
      constructor
      · intro hω
        have h0 : φY ω' ∈ K 0 := hω 0
        dsimp only [K] at h0
        rw [Set.mem_iUnion] at h0
        obtain ⟨n, hn⟩ := h0
        exact (Set.ext_iff.mp (hBn_pre n.1) ω').1 hn
      · intro hAω N
        have hmem : φY ω' ∈ Bn N := (Set.ext_iff.mp (hBn_pre N) ω').2 hAω
        dsimp only [K]
        exact Set.mem_iUnion.2 ⟨⟨N, le_rfl⟩, hmem⟩
    exact ⟨B, hB_meas, hB_pre⟩
  -- integral comparison
  have hzero : ∀ A : Set Ω', MeasurableSet[shellField (finTwoArray Y)] A →
      ∫ ω' in A, Y i j ω' ∂P' = 0 := by
    intro A hA
    obtain ⟨B, hB_meas, hB_pre⟩ := hkey A hA
    have hB_meas_pi : MeasurableSet B := harrayShell_le_pi B hB_meas
    let kij : Fin 2 → ℕ := ![i, j]
    have hcoordY : AEStronglyMeasurable (fun f : (Fin 2 → ℕ) → ℝ ↦ f kij) (P'.map φY) :=
      (measurable_pi_apply kij).aestronglyMeasurable
    have hcoordX : AEStronglyMeasurable (fun f : (Fin 2 → ℕ) → ℝ ↦ f kij) (P.map φX) :=
      (measurable_pi_apply kij).aestronglyMeasurable
    have h1 : ∫ ω' in φY ⁻¹' B, Y i j ω' ∂P' =
        ∫ f in B, f kij ∂(P'.map φY) := by
      have h := setIntegral_map (μ := P') hB_meas_pi hcoordY hφY
      simpa [φY, finTwoArray, kij] using h.symm
    have h2 : ∫ f in B, f kij ∂(P.map φX) =
        ∫ ω in φX ⁻¹' B, X i j ω ∂P := by
      have h := setIntegral_map (μ := P) hB_meas_pi hcoordX hφX
      simpa [φX, finTwoArray, kij] using h
    have hA_comap : MeasurableSet[(arrayShell ()).comap φX] (φX ⁻¹' B) := ⟨B, hB_meas, rfl⟩
    have hA_meas_X : MeasurableSet[shellField (finTwoArray X)] (φX ⁻¹' B) := hleX _ hA_comap
    have hzeroX : ∫ ω in φX ⁻¹' B, X i j ω ∂P = 0 := by
      rw [← setIntegral_condExp (shellField_le fun k ↦ hX (k 0) (k 1)) (hXint i j) hA_meas_X]
      have hmeas_m : MeasurableSet (φX ⁻¹' B) :=
        shellField_le (fun k ↦ hX (k 0) (k 1)) _ hA_meas_X
      calc ∫ ω in φX ⁻¹' B, (P[X i j | shellField (finTwoArray X)]) ω ∂P
          = ∫ ω in φX ⁻¹' B, (0 : ℝ) ∂P :=
            setIntegral_congr_ae hmeas_m ((h0 i j).mono fun ω hω _ ↦ hω)
        _ = 0 := by simp
    rw [← hB_pre]
    calc ∫ ω' in φY ⁻¹' B, Y i j ω' ∂P'
        = ∫ f in B, f kij ∂(P'.map φY) := h1
      _ = ∫ f in B, f kij ∂(P.map φX) := by rw [hmap]
      _ = ∫ ω in φX ⁻¹' B, X i j ω ∂P := h2
      _ = 0 := hzeroX
  have hle : shellField (finTwoArray Y) ≤ m' := shellField_le fun k ↦ hY (k 0) (k 1)
  apply (ae_eq_condExp_of_forall_setIntegral_eq hle hYint (fun s _ _ ↦ integrableOn_zero) ?_ ?_).symm
  · intro s hs _
    rw [hzero s hs]
    simp
  · exact stronglyMeasurable_const.aestronglyMeasurable

/-! ### The canonical uniform space and its Gaussian image -/

/-- A measurable map from `[0, 1]` with Lebesgue measure to the standard centered Gaussian law. -/
private noncomputable def uniformToGaussianReal : I → ℝ :=
  (Measure.exists_measurable_map_eq (μ := gaussianReal 0 1)).choose

private lemma uniformToGaussianReal_measurable : Measurable uniformToGaussianReal :=
  (Measure.exists_measurable_map_eq (μ := gaussianReal 0 1)).choose_spec.1

private lemma uniformToGaussianReal_map :
    volume.map uniformToGaussianReal = gaussianReal 0 1 :=
  (Measure.exists_measurable_map_eq (μ := gaussianReal 0 1)).choose_spec.2

/-- A measurable map from `[0, 1]` with Lebesgue measure to the infinite product of standard
centered Gaussian laws. -/
private noncomputable def uniformToGaussianSeq : I → (ℕ → ℝ) :=
  (Measure.exists_measurable_map_eq
    (μ := Measure.infinitePi fun _ : ℕ ↦ (gaussianReal 0 1 : Measure ℝ))).choose

private lemma uniformToGaussianSeq_measurable : Measurable uniformToGaussianSeq :=
  (Measure.exists_measurable_map_eq
    (μ := Measure.infinitePi fun _ : ℕ ↦ (gaussianReal 0 1 : Measure ℝ))).choose_spec.1

private lemma uniformToGaussianSeq_map :
    volume.map uniformToGaussianSeq = Measure.infinitePi fun _ : ℕ ↦ (gaussianReal 0 1 : Measure ℝ) :=
  (Measure.exists_measurable_map_eq
    (μ := Measure.infinitePi fun _ : ℕ ↦ (gaussianReal 0 1 : Measure ℝ))).choose_spec.2

/-- The index set of the canonical uniform family: one variable `α`, two sequences `u`, `v`, and a
double sequence `w`. -/
private abbrev CanonicalIndex : Type := Option (ℕ ⊕ ℕ ⊕ ℕ × ℕ)

/-- The canonical product space of an i.i.d. uniform family. -/
private abbrev CanonicalSpace : Type := CanonicalIndex → I

/-- The product measure of the canonical uniform family. -/
private noncomputable abbrev canonicalMeasure : Measure CanonicalSpace :=
  Measure.infinitePi fun _ : CanonicalIndex ↦ (volume : Measure I)

/-- The coordinate functions of the canonical uniform family are an i.i.d. uniform family. -/
private lemma isUniformFamily_canonical :
    IsUniformFamily (fun o : CanonicalIndex ↦ fun ω : CanonicalSpace ↦ ω o) canonicalMeasure := by
  refine ⟨fun o ↦ measurable_pi_apply o, fun o ↦ ?_, ?_⟩
  · exact (measurePreserving_eval_infinitePi (fun _ : CanonicalIndex ↦ (volume : Measure I)) o).hasLaw
  · exact iIndepFun_infinitePi (X := fun (_ : CanonicalIndex) (x : I) ↦ x) fun _ ↦ measurable_id

/-- The canonical variable `α`. -/
private def canonicalAlpha (ω : CanonicalSpace) : I := ω none

/-- The canonical row variables `u_i`. -/
private def canonicalRow (i : ℕ) (ω : CanonicalSpace) : I := ω (some (Sum.inl i))

/-- The canonical column variables `v_j`. -/
private def canonicalCol (j : ℕ) (ω : CanonicalSpace) : I := ω (some (Sum.inr (Sum.inl j)))

/-- The canonical cell variables `w_{ij}`. -/
private def canonicalCell (i j : ℕ) (ω : CanonicalSpace) : I := ω (some (Sum.inr (Sum.inr (i, j))))

/-- The canonical Gaussian row array `ξ_{ki} = Γ(u_i)_k`. -/
private noncomputable def canonicalRowGaussian (k i : ℕ) (ω : CanonicalSpace) : ℝ :=
  uniformToGaussianSeq (canonicalRow i ω) k

/-- The canonical Gaussian column array `η_{kj} = Γ(v_j)_k`. -/
private noncomputable def canonicalColGaussian (k j : ℕ) (ω : CanonicalSpace) : ℝ :=
  uniformToGaussianSeq (canonicalCol j ω) k

/-- The canonical Gaussian cell array `ζ_{ij} = γ(w_{ij})`. -/
private noncomputable def canonicalCellGaussian (i j : ℕ) (ω : CanonicalSpace) : ℝ :=
  uniformToGaussianReal (canonicalCell i j ω)

/-- For a uniform variable `u`, the sequence `k ↦ Γ(u)_k` is i.i.d. standard Gaussian. -/
private lemma hasLaw_uniformToGaussianSeq_eval {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {u : Ω → I} (hu : HasLaw u volume P) (k : ℕ) :
    HasLaw (fun ω ↦ uniformToGaussianSeq (u ω) k) (gaussianReal 0 1) P := by
  have heval : HasLaw (fun x : ℕ → ℝ ↦ x k) (gaussianReal 0 1)
      (Measure.infinitePi fun _ : ℕ ↦ (gaussianReal 0 1 : Measure ℝ)) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (gaussianReal 0 1 : Measure ℝ)) k).hasLaw
  have hseq : HasLaw uniformToGaussianSeq
      (Measure.infinitePi fun _ : ℕ ↦ (gaussianReal 0 1 : Measure ℝ)) volume :=
    ⟨uniformToGaussianSeq_measurable.aemeasurable, uniformToGaussianSeq_map⟩
  have hcomp : HasLaw (fun x : I ↦ uniformToGaussianSeq x k) (gaussianReal 0 1) volume :=
    heval.comp hseq
  simpa [Function.comp_def] using hcomp.comp hu

/-- For a uniform variable `u`, the sequence `k ↦ Γ(u)_k` is independent. -/
private lemma iIndepFun_uniformToGaussianSeq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {u : Ω → I} (hu : HasLaw u volume P) :
    iIndepFun (fun k ω ↦ uniformToGaussianSeq (u ω) k) P := by
  have hseq : HasLaw uniformToGaussianSeq
      (Measure.infinitePi fun _ : ℕ ↦ (gaussianReal 0 1 : Measure ℝ)) volume :=
    ⟨uniformToGaussianSeq_measurable.aemeasurable, uniformToGaussianSeq_map⟩
  have hlaw : HasLaw (fun ω k ↦ uniformToGaussianSeq (u ω) k)
      (Measure.infinitePi fun _ : ℕ ↦ (gaussianReal 0 1 : Measure ℝ)) P :=
    hseq.comp hu
  refine (iIndepFun_iff_hasLaw_Pi_infinitePi (μ := fun _ : ℕ ↦ (gaussianReal 0 1 : Measure ℝ)) ?_ hlaw.aemeasurable).2 hlaw
  intro k
  exact hasLaw_uniformToGaussianSeq_eval hu k

/-- The fiber of Gaussian coordinates associated with one coordinate of the uniform family. -/
@[reducible] private def GaussFiber : CanonicalIndex → Type
  | none => Empty
  | some (Sum.inl _) => ℕ
  | some (Sum.inr (Sum.inl _)) => ℕ
  | some (Sum.inr (Sum.inr _)) => Unit

/-- The Gaussian coordinates associated with one uniform coordinate: the sequence `Γ(u)` for a row
or column, the single variable `γ(w)` for a cell, and nothing for `α`. -/
private noncomputable def uniformToGaussianFiber (o : CanonicalIndex) (x : I) : GaussFiber o → ℝ :=
  match o with
  | none => fun j ↦ j.elim
  | some (Sum.inl _) => fun k ↦ uniformToGaussianSeq x k
  | some (Sum.inr (Sum.inl _)) => fun k ↦ uniformToGaussianSeq x k
  | some (Sum.inr (Sum.inr _)) => fun _ ↦ uniformToGaussianReal x

/-- The canonical Gaussian coordinate family, indexed by a uniform coordinate and a fiber
coordinate. -/
private noncomputable def canonicalGaussianFiber :
    (o : CanonicalIndex) → GaussFiber o → CanonicalSpace → ℝ :=
  fun o j ω ↦ uniformToGaussianFiber o (ω o) j

private lemma measurable_canonicalCell (i j : ℕ) : Measurable (canonicalCell i j) :=
  measurable_pi_apply (some (Sum.inr (Sum.inr (i, j))))

private lemma measurable_uniformToGaussianFiber (o : CanonicalIndex) :
    Measurable (uniformToGaussianFiber o) := by
  cases o with
  | none =>
    rw [measurable_pi_iff]
    intro j
    cases j
  | some o =>
    rcases o with i | j | ⟨i, j⟩
    · rw [measurable_pi_iff]
      intro k
      exact (measurable_pi_apply k).comp uniformToGaussianSeq_measurable
    · rw [measurable_pi_iff]
      intro k
      exact (measurable_pi_apply k).comp uniformToGaussianSeq_measurable
    · rw [measurable_pi_iff]
      intro u
      exact uniformToGaussianReal_measurable

private lemma measurable_canonicalGaussianFiber (o : CanonicalIndex) (j : GaussFiber o) :
    Measurable (canonicalGaussianFiber o j) := by
  have hU : Measurable (fun ω : CanonicalSpace ↦ ω o) := measurable_pi_apply o
  exact ((measurable_pi_apply j).comp (measurable_uniformToGaussianFiber o)).comp hU

private lemma hasLaw_canonicalGaussianFiber (o : CanonicalIndex) (r : GaussFiber o) :
    HasLaw (canonicalGaussianFiber o r) (gaussianReal 0 1) canonicalMeasure := by
  cases o with
  | none => cases r
  | some o =>
    rcases o with i | jcol | ⟨icell, jcell⟩
    · have hu : HasLaw (canonicalRow i) volume canonicalMeasure :=
        isUniformFamily_canonical.hasLaw (some (Sum.inl i))
      change HasLaw (fun ω ↦ uniformToGaussianSeq (canonicalRow i ω) r) (gaussianReal 0 1) canonicalMeasure
      exact hasLaw_uniformToGaussianSeq_eval hu r
    · have hu : HasLaw (canonicalCol jcol) volume canonicalMeasure :=
        isUniformFamily_canonical.hasLaw (some (Sum.inr (Sum.inl jcol)))
      change HasLaw (fun ω ↦ uniformToGaussianSeq (canonicalCol jcol ω) r) (gaussianReal 0 1) canonicalMeasure
      exact hasLaw_uniformToGaussianSeq_eval hu r
    · have hu : HasLaw (canonicalCell icell jcell) volume canonicalMeasure :=
        isUniformFamily_canonical.hasLaw (some (Sum.inr (Sum.inr (icell, jcell))))
      have hγ : HasLaw uniformToGaussianReal (gaussianReal 0 1) volume :=
        ⟨uniformToGaussianReal_measurable.aemeasurable, uniformToGaussianReal_map⟩
      change HasLaw (fun ω ↦ uniformToGaussianReal (canonicalCell icell jcell ω)) (gaussianReal 0 1) canonicalMeasure
      exact hγ.comp hu

private lemma iIndepFun_canonicalGaussianFiber (o : CanonicalIndex) :
    iIndepFun (canonicalGaussianFiber o) canonicalMeasure := by
  cases o with
  | none => exact iIndepFun.of_subsingleton
  | some o =>
    rcases o with i | jcol | ⟨icell, jcell⟩
    · have hu : HasLaw (canonicalRow i) volume canonicalMeasure :=
        isUniformFamily_canonical.hasLaw (some (Sum.inl i))
      change iIndepFun (fun k ω ↦ uniformToGaussianSeq (canonicalRow i ω) k) canonicalMeasure
      exact iIndepFun_uniformToGaussianSeq hu
    · have hu : HasLaw (canonicalCol jcol) volume canonicalMeasure :=
        isUniformFamily_canonical.hasLaw (some (Sum.inr (Sum.inl jcol)))
      change iIndepFun (fun k ω ↦ uniformToGaussianSeq (canonicalCol jcol ω) k) canonicalMeasure
      exact iIndepFun_uniformToGaussianSeq hu
    · exact iIndepFun.of_subsingleton

/-- All canonical Gaussian coordinates are mutually independent. -/
private lemma iIndepFun_canonicalGaussianSigma :
    iIndepFun (fun (p : (o : CanonicalIndex) × GaussFiber o) ω ↦
      canonicalGaussianFiber p.1 p.2 ω) canonicalMeasure := by
  refine iIndepFun_uncurry (X := canonicalGaussianFiber) ?_ ?_ ?_
  · intro o j
    exact measurable_canonicalGaussianFiber o j
  · have hfib : (fun o ω ↦ (fun j ↦ canonicalGaussianFiber o j ω)) =
        (fun o ω ↦ uniformToGaussianFiber o (ω o)) := rfl
    rw [hfib]
    exact isUniformFamily_canonical.iIndepFun.comp (fun o ↦ uniformToGaussianFiber o)
      measurable_uniformToGaussianFiber
  · intro o
    exact iIndepFun_canonicalGaussianFiber o

/-- The index set of the three Gaussian blocks `ξ`, `η`, `ζ`. -/
private abbrev GaussianBlockIndex : Type :=
  (ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ))

/-- The injection of the Gaussian block indices into the dependent sum of canonical Gaussian
coordinates. -/
private def gaussianBlockIndexMap :
    GaussianBlockIndex → (o : CanonicalIndex) × GaussFiber o
  | Sum.inl (k, i) => ⟨some (Sum.inl i), k⟩
  | Sum.inr (Sum.inl (k, j)) => ⟨some (Sum.inr (Sum.inl j)), k⟩
  | Sum.inr (Sum.inr (i, j)) => ⟨some (Sum.inr (Sum.inr (i, j))), ()⟩

private lemma gaussianBlockIndexMap_injective :
    Function.Injective gaussianBlockIndexMap := by
  intro a b hab
  cases a with
  | inl a =>
    rcases a with ⟨k, i⟩
    cases b with
    | inl b =>
      rcases b with ⟨k', i'⟩
      simp only [gaussianBlockIndexMap, Sigma.mk.injEq, Option.some.injEq,
        Sum.inl.injEq, heq_eq_eq] at hab
      obtain ⟨rfl, rfl⟩ := hab
      rfl
    | inr b =>
      rcases b with b | b
      · rcases b with ⟨k', j'⟩
        have hfst := congrArg Sigma.fst hab
        simp [gaussianBlockIndexMap] at hfst
      · rcases b with ⟨i', j'⟩
        have hfst := congrArg Sigma.fst hab
        simp [gaussianBlockIndexMap] at hfst
  | inr a =>
    rcases a with a | a
    · rcases a with ⟨k, j⟩
      cases b with
      | inl b =>
        rcases b with ⟨k', i'⟩
        have hfst := congrArg Sigma.fst hab
        simp [gaussianBlockIndexMap] at hfst
      | inr b =>
        rcases b with b | b
        · rcases b with ⟨k', j'⟩
          simp only [gaussianBlockIndexMap, Sigma.mk.injEq, Option.some.injEq,
            Sum.inl.injEq, Sum.inr.injEq, heq_eq_eq] at hab
          obtain ⟨rfl, rfl⟩ := hab
          rfl
        · rcases b with ⟨i', j'⟩
          have hfst := congrArg Sigma.fst hab
          simp [gaussianBlockIndexMap] at hfst
    · rcases a with ⟨i, j⟩
      cases b with
      | inl b =>
        rcases b with ⟨k', i'⟩
        have hfst := congrArg Sigma.fst hab
        simp [gaussianBlockIndexMap] at hfst
      | inr b =>
        rcases b with b | b
        · rcases b with ⟨k', j'⟩
          have hfst := congrArg Sigma.fst hab
          simp [gaussianBlockIndexMap] at hfst
        · rcases b with ⟨i', j'⟩
          simp only [gaussianBlockIndexMap, Sigma.mk.injEq, Option.some.injEq,
            Sum.inr.injEq, Prod.mk.injEq, heq_eq_eq] at hab
          rcases hab with ⟨⟨rfl, rfl⟩, _⟩
          rfl

/-- The family `(ξ_{ki}, η_{kj}, ζ_{ij})` of the canonical construction is a standard Gaussian
family. -/
private lemma isStandardGaussianFamily_canonical :
    IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ canonicalRowGaussian t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ canonicalColGaussian t.1 t.2)
          fun t : ℕ × ℕ ↦ canonicalCellGaussian t.1 t.2)) canonicalMeasure := by
  let f : GaussianBlockIndex → CanonicalSpace → ℝ := fun t ω ↦
    canonicalGaussianFiber (gaussianBlockIndexMap t).1 (gaussianBlockIndexMap t).2 ω
  have hf_ind : iIndepFun f canonicalMeasure :=
    iIndepFun_canonicalGaussianSigma.precomp gaussianBlockIndexMap_injective
  have hf_eq : f = Sum.elim (fun t : ℕ × ℕ ↦ canonicalRowGaussian t.1 t.2)
      (Sum.elim (fun t : ℕ × ℕ ↦ canonicalColGaussian t.1 t.2)
        fun t : ℕ × ℕ ↦ canonicalCellGaussian t.1 t.2) := by
    funext t ω
    cases t with
    | inl t =>
      rcases t with ⟨k, i⟩
      rfl
    | inr t =>
      rcases t with t | t
      · rcases t with ⟨k, j⟩
        rfl
      · rcases t with ⟨i, j⟩
        rfl
  rw [← hf_eq]
  refine ⟨fun t ↦ measurable_canonicalGaussianFiber _ _, ?_, hf_ind⟩
  intro t
  have h := hasLaw_canonicalGaussianFiber (gaussianBlockIndexMap t).1 (gaussianBlockIndexMap t).2
  simpa [f] using h

/-! ### Moments of products of the canonical Gaussian arrays -/

/-- The row and column noise at a fixed column `0`: `ξ_{k0}` and `η_{k0}`. -/
private noncomputable def canonicalEntryNoise : ℕ ⊕ ℕ → CanonicalSpace → ℝ
  | Sum.inl k => fun ω ↦ canonicalRowGaussian k 0 ω
  | Sum.inr k => fun ω ↦ canonicalColGaussian k 0 ω

private lemma isStandardGaussianFamily_canonicalEntryNoise : IsStandardGaussianFamily canonicalEntryNoise canonicalMeasure := by
  have hinj : Function.Injective (Sum.map (fun k : ℕ ↦ (k, (0 : ℕ))) fun k : ℕ ↦ (Sum.inl (k, (0 : ℕ)) : (ℕ × ℕ) ⊕ (ℕ × ℕ))) := by
    intro a b h
    cases a <;> cases b <;> simp_all
  convert isStandardGaussianFamily_of_injective isStandardGaussianFamily_canonical hinj using 1
  funext s
  cases s <;> rfl

/-- The product `c_k ξ_{k0} η_{k0}` of a row and a column standard Gaussian variable. -/
private noncomputable def canonicalZ (c : ℕ → ℝ) (k : ℕ) (ω : CanonicalSpace) : ℝ :=
  c k * canonicalEntryNoise (Sum.inl k) ω * canonicalEntryNoise (Sum.inr k) ω

private lemma canonicalZ_eq (c : ℕ → ℝ) (k : ℕ) :
    canonicalZ c k = fun ω ↦ c k * (canonicalEntryNoise (Sum.inl k) ω * canonicalEntryNoise (Sum.inr k) ω) :=
  funext fun _ ↦ mul_assoc _ _ _

private lemma integrable_sq_canonicalZ (c : ℕ → ℝ) (k : ℕ) :
    Integrable (fun ω ↦ canonicalZ c k ω ^ 2) canonicalMeasure := by
  rw [canonicalZ_eq]
  exact ((memLp_mul_of_isStandardGaussianFamily isStandardGaussianFamily_canonicalEntryNoise
    (s := Sum.inl k) (t := Sum.inr k) (by simp)).const_mul (c k)).integrable_sq

private lemma integral_mul_canonicalEntryNoise (k : ℕ) :
    ∫ ω, canonicalEntryNoise (Sum.inl k) ω * canonicalEntryNoise (Sum.inr k) ω ∂canonicalMeasure = 0 :=
  have h := isStandardGaussianFamily_canonicalEntryNoise
  integral_mul_eq_zero_of_indepFun_of_integral_eq_zero (h.iIndepFun.indepFun (by simp))
    (h.measurable _).aestronglyMeasurable (h.measurable _).aestronglyMeasurable (integral_eq_zero_of_isStandardGaussianFamily h _)

private lemma integral_sq_canonicalZ (c : ℕ → ℝ) (k : ℕ) :
    ∫ ω, canonicalZ c k ω ^ 2 ∂canonicalMeasure = c k ^ 2 := by
  have h := isStandardGaussianFamily_canonicalEntryNoise
  have hvar := variance_mul_of_isStandardGaussianFamily h (s := Sum.inl k) (t := Sum.inr k) (by simp)
  rw [variance_of_integral_eq_zero (X := fun ω ↦ canonicalEntryNoise (Sum.inl k) ω * canonicalEntryNoise (Sum.inr k) ω)
    ((h.measurable _).mul (h.measurable _)).aemeasurable (integral_mul_canonicalEntryNoise k)] at hvar
  simp only [canonicalZ_eq, mul_pow (c k), integral_const_mul, hvar, mul_one]

private lemma integral_canonicalZ_eq_zero (c : ℕ → ℝ) (k : ℕ) :
    ∫ ω, canonicalZ c k ω ∂canonicalMeasure = 0 := by
  simp only [canonicalZ_eq, integral_const_mul, integral_mul_canonicalEntryNoise, mul_zero]

private lemma integrable_canonicalZ (c : ℕ → ℝ) (k : ℕ) :
    Integrable (canonicalZ c k) canonicalMeasure := by
  have hmeas : AEStronglyMeasurable (canonicalZ c k) canonicalMeasure := by
    change AEStronglyMeasurable
      (fun ω ↦ c k * canonicalEntryNoise (Sum.inl k) ω * canonicalEntryNoise (Sum.inr k) ω) canonicalMeasure
    exact ((isStandardGaussianFamily_canonicalEntryNoise.measurable (Sum.inl k)).const_mul (c k) |>.mul
      (isStandardGaussianFamily_canonicalEntryNoise.measurable (Sum.inr k))).aestronglyMeasurable
  have hmem : MemLp (canonicalZ c k) 2 canonicalMeasure :=
    (memLp_two_iff_integrable_sq hmeas).2 (integrable_sq_canonicalZ c k)
  exact hmem.integrable one_le_two

private lemma indepFun_canonicalZ {c : ℕ → ℝ} {k l : ℕ} (hkl : k ≠ l) :
    canonicalZ c k ⟂ᵢ[canonicalMeasure] canonicalZ c l := by
  have hpair : (fun ω ↦ (canonicalEntryNoise (Sum.inl k) ω, canonicalEntryNoise (Sum.inr k) ω)) ⟂ᵢ[canonicalMeasure]
      (fun ω ↦ (canonicalEntryNoise (Sum.inl l) ω, canonicalEntryNoise (Sum.inr l) ω)) := by
    refine isStandardGaussianFamily_canonicalEntryNoise.iIndepFun.indepFun_prodMk_prodMk
      (fun s ↦ isStandardGaussianFamily_canonicalEntryNoise.measurable s) (Sum.inl k) (Sum.inr k) (Sum.inl l) (Sum.inr l)
      ?_ ?_ ?_ ?_
    · intro h; exact hkl (Sum.inl.inj h)
    · simp
    · simp
    · intro h; exact hkl (Sum.inr.inj h)
  have hcomp := hpair.comp (φ := fun p : ℝ × ℝ ↦ c k * p.1 * p.2)
    (ψ := fun p : ℝ × ℝ ↦ c l * p.1 * p.2)
    (by fun_prop) (by fun_prop)
  change (fun ω ↦ c k * canonicalEntryNoise (Sum.inl k) ω * canonicalEntryNoise (Sum.inr k) ω) ⟂ᵢ[canonicalMeasure]
    (fun ω ↦ c l * canonicalEntryNoise (Sum.inl l) ω * canonicalEntryNoise (Sum.inr l) ω)
  simpa [Function.comp_def] using hcomp

private lemma integrable_mul_canonicalZ {c : ℕ → ℝ} {k l : ℕ} (hkl : k ≠ l) :
    Integrable (fun ω ↦ canonicalZ c k ω * canonicalZ c l ω) canonicalMeasure :=
  (indepFun_canonicalZ hkl).integrable_mul (integrable_canonicalZ c k) (integrable_canonicalZ c l)

private lemma integral_mul_canonicalZ_eq_zero {c : ℕ → ℝ} {k l : ℕ} (hkl : k ≠ l) :
    ∫ ω, canonicalZ c k ω * canonicalZ c l ω ∂canonicalMeasure = 0 := by
  have h := (indepFun_canonicalZ hkl).integral_fun_mul_eq_mul_integral
    (integrable_canonicalZ c k).aestronglyMeasurable (integrable_canonicalZ c l).aestronglyMeasurable
  rw [integral_canonicalZ_eq_zero c l] at h
  simpa using h

private lemma integrable_sq_sum_finset_canonicalZ (c : ℕ → ℝ) (s : Finset ℕ) :
    Integrable (fun ω ↦ (∑ k ∈ s, canonicalZ c k ω) ^ 2) canonicalMeasure := by
  have h : (fun ω ↦ (∑ k ∈ s, canonicalZ c k ω) ^ 2) =
      fun ω ↦ ∑ k ∈ s, ∑ l ∈ s, canonicalZ c k ω * canonicalZ c l ω := by
    funext ω
    rw [sq, Finset.sum_mul_sum]
  rw [h]
  refine integrable_finsetSum s fun k hk ↦ integrable_finsetSum s fun l hl ↦ ?_
  by_cases hkl : k = l
  · subst hkl
    simpa [sq] using integrable_sq_canonicalZ c k
  · exact integrable_mul_canonicalZ hkl

private lemma integral_sq_sum_finset_canonicalZ (c : ℕ → ℝ) (s : Finset ℕ) :
    ∫ ω, (∑ k ∈ s, canonicalZ c k ω) ^ 2 ∂canonicalMeasure = ∑ k ∈ s, c k ^ 2 := by
  have hsq : (fun ω ↦ (∑ k ∈ s, canonicalZ c k ω) ^ 2) =
      fun ω ↦ ∑ k ∈ s, ∑ l ∈ s, canonicalZ c k ω * canonicalZ c l ω := by
    funext ω
    rw [sq, Finset.sum_mul_sum]
  rw [hsq]
  rw [integral_finsetSum s (fun k hk ↦ integrable_finsetSum s fun l hl ↦ by
    by_cases hkl : k = l
    · subst hkl; simpa [sq] using integrable_sq_canonicalZ c k
    · exact integrable_mul_canonicalZ hkl)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_finsetSum s (fun l hl ↦ by
    by_cases hkl : k = l
    · subst hkl; simpa [sq] using integrable_sq_canonicalZ c k
    · exact integrable_mul_canonicalZ hkl)]
  have hpoint : ∀ l ∈ s, ∫ ω, canonicalZ c k ω * canonicalZ c l ω ∂canonicalMeasure =
      if l = k then c k ^ 2 else 0 := by
    intro l hl
    by_cases hlk : l = k
    · rw [hlk]
      have h := integral_sq_canonicalZ c k
      simp only [sq] at h ⊢
      exact h
    · have hkl : k ≠ l := fun h ↦ hlk h.symm
      rw [ite_eq_right hlk]
      exact integral_mul_canonicalZ_eq_zero hkl
  rw [Finset.sum_congr rfl hpoint, Finset.sum_eq_single k]
  · simp
  · intro l hl hlk
    simp [hlk]
  · intro hknot
    exact absurd hk hknot

private lemma measurable_canonicalZ (c : ℕ → ℝ) (k : ℕ) :
    Measurable (canonicalZ c k) := by
  change Measurable (fun ω ↦ c k * canonicalEntryNoise (Sum.inl k) ω * canonicalEntryNoise (Sum.inr k) ω)
  exact ((isStandardGaussianFamily_canonicalEntryNoise.measurable (Sum.inl k)).const_mul (c k)).mul
    (isStandardGaussianFamily_canonicalEntryNoise.measurable (Sum.inr k))

/-- If the partial sums `∑_{k < n} c_k ξ_{k0} η_{k0}` converge to `0` almost surely and
`∑ c_k² < ∞`, then all the coefficients `c_k` vanish. -/
private lemma canonicalZ_eq_zero_of_ae_tendsto_sum_range {c : ℕ → ℝ}
    (hc : Summable fun k ↦ c k ^ 2)
    (hconv : ∀ᵐ ω ∂canonicalMeasure,
      Tendsto (fun n ↦ ∑ k ∈ Finset.range n, canonicalZ c k ω) atTop (𝓝 0)) :
    ∀ k, c k = 0 := by
  let S : ℕ → CanonicalSpace → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, canonicalZ c k ω
  have hSmeas : ∀ n, Measurable (S n) :=
    fun n ↦ Finset.measurable_sum _ fun k _ ↦ measurable_canonicalZ c k
  have hFatou : ∀ m, ∑ k ∈ Finset.range m, c k ^ 2 ≤ ∑' r, c (m + r) ^ 2 := by
    intro m
    let F : ℕ → CanonicalSpace → ℝ≥0∞ := fun r ω ↦
      ENNReal.ofReal ((S (m + r) ω - S m ω) ^ 2)
    have hFmeas : ∀ r, Measurable (F r) := by
      intro r
      exact ENNReal.measurable_ofReal.comp (((hSmeas (m + r)).sub (hSmeas m)).pow_const 2)
    have hF_tendsto : ∀ᵐ ω ∂canonicalMeasure,
        Tendsto (fun r ↦ F r ω) atTop (𝓝 (ENNReal.ofReal ((S m ω) ^ 2))) := by
      filter_upwards [hconv] with ω hω
      have hshift : Tendsto (fun r ↦ S (m + r) ω) atTop (𝓝 0) := by
        have hcomp := hω.comp (tendsto_add_atTop_nat m)
        simpa [Function.comp_def, add_comm] using hcomp
      have hsub : Tendsto (fun r ↦ S (m + r) ω - S m ω) atTop (𝓝 (-(S m ω))) := by
        simpa [sub_eq_add_neg] using hshift.add_const (-(S m ω))
      have hcont : Continuous (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2)) :=
        ENNReal.continuous_ofReal.comp (continuous_pow 2)
      have := (hcont.tendsto (-(S m ω))).comp hsub
      simpa [F, Function.comp_def, neg_sq] using this
    have hliminf : ∫⁻ ω, ENNReal.ofReal ((S m ω) ^ 2) ∂canonicalMeasure =
        ∫⁻ ω, liminf (fun r ↦ F r ω) atTop ∂canonicalMeasure := by
      refine lintegral_congr_ae ?_
      filter_upwards [hF_tendsto] with ω hω
      exact hω.liminf_eq.symm
    have hshift_summable : Summable (fun i ↦ c (m + i) ^ 2) :=
      hc.comp_injective (fun a b h ↦ Nat.add_left_cancel h)
    have hboundF : ∀ r, ∫⁻ ω, F r ω ∂canonicalMeasure ≤
        ENNReal.ofReal (∑' i, c (m + i) ^ 2) := by
      intro r
      let sf : Finset ℕ := (Finset.range r).image (fun i ↦ m + i)
      have hdiff_fun : (fun ω ↦ S (m + r) ω - S m ω) =
          fun ω ↦ ∑ k ∈ sf, canonicalZ c k ω := by
        funext ω
        dsimp only [S, sf]
        rw [Finset.sum_range_add, add_sub_cancel_left]
        exact (Finset.sum_image (s := Finset.range r) (g := fun i ↦ m + i)
          (f := fun k ↦ canonicalZ c k ω)
          (by intro x _ y _ hxy; exact Nat.add_left_cancel hxy)).symm
      have hsq_fun : (fun ω ↦ (S (m + r) ω - S m ω) ^ 2) =
          fun ω ↦ (∑ k ∈ sf, canonicalZ c k ω) ^ 2 := by
        funext ω
        rw [show S (m + r) ω - S m ω = ∑ k ∈ sf, canonicalZ c k ω from congrFun hdiff_fun ω]
      have hsq_int : Integrable (fun ω ↦ (S (m + r) ω - S m ω) ^ 2) canonicalMeasure := by
        rw [hsq_fun]
        exact integrable_sq_sum_finset_canonicalZ c sf
      have hlin : ∫⁻ ω, F r ω ∂canonicalMeasure =
          ENNReal.ofReal (∫ ω, (S (m + r) ω - S m ω) ^ 2 ∂canonicalMeasure) := by
        symm
        exact ofReal_integral_eq_lintegral_ofReal hsq_int (Eventually.of_forall fun ω ↦ sq_nonneg _)
      have hint_eq : ∫ ω, (S (m + r) ω - S m ω) ^ 2 ∂canonicalMeasure =
          ∫ ω, (∑ k ∈ sf, canonicalZ c k ω) ^ 2 ∂canonicalMeasure := by
        rw [hsq_fun]
      rw [hlin, hint_eq, integral_sq_sum_finset_canonicalZ c sf]
      have hsum_shift : ∑ k ∈ sf, c k ^ 2 = ∑ i ∈ Finset.range r, c (m + i) ^ 2 :=
        Finset.sum_image (s := Finset.range r) (g := fun i ↦ m + i) (f := fun k ↦ c k ^ 2)
          (by intro x _ y _ hxy; exact Nat.add_left_cancel hxy)
      rw [hsum_shift]
      exact ENNReal.ofReal_le_ofReal
        (hshift_summable.sum_le_tsum (Finset.range r) (fun i _ ↦ sq_nonneg (c (m + i))))
    have hle : ∫⁻ ω, ENNReal.ofReal ((S m ω) ^ 2) ∂canonicalMeasure ≤
        ENNReal.ofReal (∑' i, c (m + i) ^ 2) := by
      rw [hliminf]
      refine (lintegral_liminf_le hFmeas).trans ?_
      refine Filter.liminf_le_of_le (hf := by isBoundedDefault) ?_
      intro b hb
      obtain ⟨r, hr⟩ := hb.exists
      exact hr.trans (hboundF r)
    have hA_eq : ∫⁻ ω, ENNReal.ofReal ((S m ω) ^ 2) ∂canonicalMeasure =
        ENNReal.ofReal (∑ k ∈ Finset.range m, c k ^ 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_sq_sum_finset_canonicalZ c (Finset.range m))
        (Eventually.of_forall fun ω ↦ sq_nonneg _)]
      congr 1
      exact integral_sq_sum_finset_canonicalZ c (Finset.range m)
    rw [hA_eq] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun i ↦ sq_nonneg (c (m + i)))).1 hle
  have htotal : (∑' k, c k ^ 2) = 0 := by
    have hlimA : Tendsto (fun m ↦ ∑ k ∈ Finset.range m, c k ^ 2) atTop (𝓝 (∑' k, c k ^ 2)) :=
      hc.hasSum.tendsto_sum_nat
    have h2 : ∀ m, 2 * (∑ k ∈ Finset.range m, c k ^ 2) ≤ ∑' k, c k ^ 2 := by
      intro m
      have hsplit := hc.sum_add_tsum_nat_add m
      have hFat' : ∑ k ∈ Finset.range m, c k ^ 2 ≤ ∑' r, c (r + m) ^ 2 := by
        have heq : (∑' r, c (m + r) ^ 2) = ∑' r, c (r + m) ^ 2 :=
          tsum_congr fun r ↦ by rw [add_comm m r]
        have hm := hFatou m
        rwa [heq] at hm
      linarith
    have hlim2 : Tendsto (fun m ↦ 2 * (∑ k ∈ Finset.range m, c k ^ 2)) atTop
        (𝓝 (2 * ∑' k, c k ^ 2)) :=
      hlimA.const_mul 2
    have hle : 2 * (∑' k, c k ^ 2) ≤ ∑' k, c k ^ 2 :=
      le_of_tendsto hlim2 (Eventually.of_forall h2)
    have hnonneg : 0 ≤ ∑' k, c k ^ 2 := tsum_nonneg fun k ↦ sq_nonneg (c k)
    linarith
  intro k
  have hk_le : c k ^ 2 ≤ ∑' j, c j ^ 2 := by
    simpa using hc.sum_le_tsum {k} (fun _ _ ↦ sq_nonneg _)
  rw [htotal] at hk_le
  exact sq_eq_zero_iff.mp (le_antisymm hk_le (sq_nonneg (c k)))

/-- The limit of the Gaussian series `∑_{k < n} c_k Γ(x)_k Γ(y)_k`, defined everywhere as a
`limUnder`. -/
private noncomputable def canonicalLimitFunction (c : ℕ → ℝ) : I × I → ℝ :=
  fun p ↦ limUnder atTop fun n ↦
    ∑ k ∈ Finset.range n, c k * uniformToGaussianSeq p.1 k * uniformToGaussianSeq p.2 k

/-- The coding function of the Gaussian array on the canonical uniform space. -/
private noncomputable def canonicalCoding (s : ℝ) (c : ℕ → ℝ) : I × I × I × I → ℝ :=
  fun p ↦ s * uniformToGaussianReal p.2.2.2 + canonicalLimitFunction c (p.2.1, p.2.2.1)

/-- The Gaussian-series array on the canonical uniform space. -/
private noncomputable def canonicalY (s : ℝ) (c : ℕ → ℝ) : ℕ → ℕ → CanonicalSpace → ℝ :=
  fun i j ω ↦ s * canonicalCellGaussian i j ω +
    canonicalLimitFunction c (canonicalRow i ω, canonicalCol j ω)

private lemma measurable_canonicalLimitFunction (c : ℕ → ℝ) :
    Measurable (canonicalLimitFunction c) := by
  refine (StronglyMeasurable.limUnder ?_).measurable
  intro n
  refine Measurable.stronglyMeasurable ?_
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  have h1 : Measurable fun p : I × I ↦ uniformToGaussianSeq p.1 k :=
    (measurable_pi_apply k).comp (uniformToGaussianSeq_measurable.comp measurable_fst)
  have h2 : Measurable fun p : I × I ↦ uniformToGaussianSeq p.2 k :=
    (measurable_pi_apply k).comp (uniformToGaussianSeq_measurable.comp measurable_snd)
  exact (h1.const_mul (c k)).mul h2

private lemma measurable_canonicalCoding (s : ℝ) (c : ℕ → ℝ) :
    Measurable (canonicalCoding s c) := by
  have hproj : Measurable fun p : I × I × I × I ↦ p.2.2.2 := by fun_prop
  have hproj2 : Measurable fun p : I × I × I × I ↦ (p.2.1, p.2.2.1) := by fun_prop
  have h1 : Measurable fun p : I × I × I × I ↦ uniformToGaussianReal p.2.2.2 :=
    uniformToGaussianReal_measurable.comp hproj
  have h2 : Measurable fun p : I × I × I × I ↦ canonicalLimitFunction c (p.2.1, p.2.2.1) :=
    (measurable_canonicalLimitFunction c).comp hproj2
  exact (h1.const_mul s).add h2

private lemma isUniformFamily_canonicalCodingCoordinates :
    IsUniformFamily (fun o : CanonicalIndex ↦
      o.elim canonicalAlpha (Sum.elim canonicalRow (Sum.elim canonicalCol fun t : ℕ × ℕ ↦ canonicalCell t.1 t.2)))
      canonicalMeasure := by
  have hUeq : (fun o : CanonicalIndex ↦ fun ω : CanonicalSpace ↦ ω o) =
      fun o ↦ o.elim canonicalAlpha (Sum.elim canonicalRow (Sum.elim canonicalCol fun t : ℕ × ℕ ↦ canonicalCell t.1 t.2)) := by
    funext o ω
    cases o with
    | none => rfl
    | some o =>
      rcases o with i | j | ⟨i, j⟩ <;> rfl
  rw [← hUeq]
  exact isUniformFamily_canonical

private lemma isSeparateCoding_canonicalY (s : ℝ) (c : ℕ → ℝ) :
    IsSeparateCoding (canonicalY s c) (canonicalCoding s c)
      canonicalAlpha canonicalRow canonicalCol canonicalCell canonicalMeasure := by
  refine ⟨measurable_canonicalCoding s c, isUniformFamily_canonicalCodingCoordinates, ?_⟩
  intro i j
  refine Eventually.of_forall fun ω ↦ ?_
  simp only [canonicalY, canonicalCoding, canonicalCellGaussian, canonicalLimitFunction]

private lemma measurable_canonicalY (s : ℝ) (c : ℕ → ℝ) (i j : ℕ) :
    Measurable (canonicalY s c i j) :=
  measurable_codedEntry (isSeparateCoding_canonicalY s c) i j

private lemma measurable_canonicalCellGaussian (i j : ℕ) :
    Measurable (canonicalCellGaussian i j) :=
  uniformToGaussianReal_measurable.comp (measurable_canonicalCell i j)

private lemma hasLaw_canonicalCellGaussian (i j : ℕ) :
    HasLaw (canonicalCellGaussian i j) (gaussianReal 0 1) canonicalMeasure := by
  have hu : HasLaw (canonicalCell i j) volume canonicalMeasure :=
    isUniformFamily_canonical.hasLaw (some (Sum.inr (Sum.inr (i, j))))
  have hγ : HasLaw uniformToGaussianReal (gaussianReal 0 1) volume :=
    ⟨uniformToGaussianReal_measurable.aemeasurable, uniformToGaussianReal_map⟩
  change HasLaw (fun ω ↦ uniformToGaussianReal (canonicalCell i j ω)) (gaussianReal 0 1) canonicalMeasure
  exact hγ.comp hu

/-- If a canonical Gaussian-series array is centered given `σ(α, u, v)`, then the limit of its
series vanishes almost surely. -/
private lemma canonicalLimitFunction_ae_eq_zero (s : ℝ) {c : ℕ → ℝ}
    (hcond_row : canonicalMeasure[canonicalY s c 0 0 |
      rowColumnField canonicalAlpha canonicalRow canonicalCol] =ᵐ[canonicalMeasure] 0)
    (hYint : Integrable (canonicalY s c 0 0) canonicalMeasure) :
    (fun ω ↦ canonicalLimitFunction c (canonicalRow 0 ω, canonicalCol 0 ω)) =ᵐ[canonicalMeasure] 0 := by
  let R : Unit → MeasurableSpace CanonicalSpace := fun _ ↦
    rowColumnField canonicalAlpha canonicalRow canonicalCol
  let yζ : CanonicalSpace → ℝ := fun ω ↦ s * canonicalCellGaussian 0 0 ω
  let G00 : CanonicalSpace → ℝ := fun ω ↦
    canonicalLimitFunction c (canonicalRow 0 ω, canonicalCol 0 ω)
  have hcod : IsSeparateCoding (canonicalY s c) (canonicalCoding s c)
      canonicalAlpha canonicalRow canonicalCol canonicalCell canonicalMeasure :=
    isSeparateCoding_canonicalY s c
  have hRle : R () ≤ (inferInstance : MeasurableSpace CanonicalSpace) := by
    change rowColumnField canonicalAlpha canonicalRow canonicalCol ≤ _
    refine sup_le (sup_le ?_ ?_) ?_
    · have h : Measurable canonicalAlpha := by simpa using hcod.isUniformFamily.measurable none
      exact h.comap_le
    · refine iSup_le fun i ↦ ?_
      have h : Measurable (canonicalRow i) := by
        simpa using hcod.isUniformFamily.measurable (some (Sum.inl i))
      exact h.comap_le
    · refine iSup_le fun j ↦ ?_
      have h : Measurable (canonicalCol j) := by
        simpa using hcod.isUniformFamily.measurable (some (Sum.inr (Sum.inl j)))
      exact h.comap_le
  have hζ_law : HasLaw (canonicalCellGaussian 0 0) (gaussianReal 0 1) canonicalMeasure :=
    hasLaw_canonicalCellGaussian 0 0
  have hζ_int : Integrable (canonicalCellGaussian 0 0) canonicalMeasure :=
    integrable_of_isStandardGaussianFamily isStandardGaussianFamily_canonical (Sum.inr (Sum.inr (0, 0)))
  have hζ_mean : ∫ ω, canonicalCellGaussian 0 0 ω ∂canonicalMeasure = 0 :=
    integral_eq_zero_of_isStandardGaussianFamily isStandardGaussianFamily_canonical (Sum.inr (Sum.inr (0, 0)))
  have hζs_int : Integrable yζ canonicalMeasure := hζ_int.const_mul s
  have hG_int : Integrable G00 canonicalMeasure := by
    have hsub := hYint.sub hζs_int
    refine hsub.congr (Eventually.of_forall fun ω ↦ ?_)
    change (s * canonicalCellGaussian 0 0 ω +
      canonicalLimitFunction c (canonicalRow 0 ω, canonicalCol 0 ω)) -
      s * canonicalCellGaussian 0 0 ω = canonicalLimitFunction c (canonicalRow 0 ω, canonicalCol 0 ω)
    ring
  have hrow_le : MeasurableSpace.comap (canonicalRow 0) inferInstance ≤ R () := by
    refine (le_iSup (fun i : ℕ ↦ MeasurableSpace.comap (canonicalRow i) inferInstance) 0).trans ?_
    exact le_sup_right.trans le_sup_left
  have hcol_le : MeasurableSpace.comap (canonicalCol 0) inferInstance ≤ R () := by
    refine (le_iSup (fun j : ℕ ↦ MeasurableSpace.comap (canonicalCol j) inferInstance) 0).trans ?_
    exact le_sup_right
  have hrow_meas : Measurable[R ()] (canonicalRow 0) := measurable_iff_comap_le.mpr hrow_le
  have hcol_meas : Measurable[R ()] (canonicalCol 0) := measurable_iff_comap_le.mpr hcol_le
  have hG_meas : Measurable[R ()] G00 :=
    (measurable_canonicalLimitFunction c).comp (hrow_meas.prodMk hcol_meas)
  have hG_sm : StronglyMeasurable[R ()] G00 := hG_meas.stronglyMeasurable
  have hG_cond : canonicalMeasure[G00 | R ()] =ᵐ[canonicalMeasure] G00 := by
    rw [condExp_of_stronglyMeasurable (μ := canonicalMeasure) hRle hG_sm hG_int]
  -- independence of the cell noise from `σ(α, u, v)`
  have hcell_indep : Indep (R ()) (MeasurableSpace.comap
      (fun ω (t : ℕ × ℕ) ↦ canonicalCell t.1 t.2 ω) inferInstance) canonicalMeasure :=
    indep_rowColumnField_comap hcod
  let cellMap : CanonicalSpace → (ℕ × ℕ → I) := fun ω t ↦ canonicalCell t.1 t.2 ω
  have hcell00_meas : Measurable[MeasurableSpace.comap cellMap inferInstance]
      (fun ω ↦ canonicalCell 0 0 ω) :=
    (measurable_pi_apply (0, 0)).comp (comap_measurable cellMap)
  have hζ_meas_cell : Measurable[MeasurableSpace.comap cellMap inferInstance]
      (canonicalCellGaussian 0 0) :=
    uniformToGaussianReal_measurable.comp hcell00_meas
  have hζ_comap_le : MeasurableSpace.comap (canonicalCellGaussian 0 0) inferInstance ≤
      MeasurableSpace.comap cellMap inferInstance := hζ_meas_cell.comap_le
  have hζ_indep : Indep (MeasurableSpace.comap (canonicalCellGaussian 0 0) inferInstance) (R ())
      canonicalMeasure :=
    indep_of_indep_of_le_left hcell_indep.symm hζ_comap_le
  have hζ_comap_le_ambient : MeasurableSpace.comap (canonicalCellGaussian 0 0) inferInstance ≤
      (inferInstance : MeasurableSpace CanonicalSpace) :=
    (measurable_canonicalCellGaussian 0 0).comap_le
  have hζ_sm : StronglyMeasurable[MeasurableSpace.comap (canonicalCellGaussian 0 0) inferInstance]
      (canonicalCellGaussian 0 0) :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  have hζ_cond : canonicalMeasure[canonicalCellGaussian 0 0 | R ()] =ᵐ[canonicalMeasure] 0 := by
    filter_upwards [condExp_indep_eq hζ_comap_le_ambient hRle hζ_sm hζ_indep] with ω hω
    simpa [hζ_mean] using hω
  have hζs_cond : canonicalMeasure[yζ | R ()] =ᵐ[canonicalMeasure] 0 := by
    have h := condExp_mul_of_stronglyMeasurable_left (μ := canonicalMeasure) (m := R ())
      (f := fun _ : CanonicalSpace ↦ s) (g := canonicalCellGaussian 0 0)
      stronglyMeasurable_const hζs_int hζ_int
    filter_upwards [h, hζ_cond] with ω h1 h2
    change canonicalMeasure[(fun _ : CanonicalSpace ↦ s) * canonicalCellGaussian 0 0 | R ()] ω = 0
    rw [h1]
    simp [h2]
  have hYdecomp : canonicalY s c 0 0 = yζ + G00 := rfl
  have hY_cond_G : canonicalMeasure[canonicalY s c 0 0 | R ()] =ᵐ[canonicalMeasure] G00 := by
    rw [hYdecomp]
    have h := condExp_add (μ := canonicalMeasure) (m := R ()) (f := yζ) (g := G00) hζs_int hG_int
    filter_upwards [h, hζs_cond, hG_cond] with ω h1 h2 h3
    simpa [Pi.add_apply, h2, h3] using h1
  filter_upwards [hcond_row, hY_cond_G] with ω h1 h2
  exact h2.symm.trans h1

private lemma isStandardGaussianFamily_canonicalRowCol :
    IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ canonicalRowGaussian t.1 t.2)
        (fun t : ℕ × ℕ ↦ canonicalColGaussian t.1 t.2)) canonicalMeasure := by
  let e : (ℕ × ℕ) ⊕ (ℕ × ℕ) → GaussianBlockIndex := fun s ↦
    match s with
    | Sum.inl t => Sum.inl t
    | Sum.inr t => Sum.inr (Sum.inl t)
  have he : Function.Injective e := by
    intro a b h
    cases a <;> cases b <;> simp_all [e]
  let G : GaussianBlockIndex → CanonicalSpace → ℝ :=
    Sum.elim (fun t : ℕ × ℕ ↦ canonicalRowGaussian t.1 t.2)
      (Sum.elim (fun t : ℕ × ℕ ↦ canonicalColGaussian t.1 t.2)
        fun t : ℕ × ℕ ↦ canonicalCellGaussian t.1 t.2)
  have hstd : IsStandardGaussianFamily G canonicalMeasure := isStandardGaussianFamily_canonical
  have hfun : (fun s ↦ G (e s)) = Sum.elim (fun t : ℕ × ℕ ↦ canonicalRowGaussian t.1 t.2)
      (fun t : ℕ × ℕ ↦ canonicalColGaussian t.1 t.2) := by
    funext s
    cases s <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · intro s
    rw [← congrFun hfun s]
    exact hstd.measurable (e s)
  · intro s
    rw [← congrFun hfun s]
    exact hstd.hasLaw (e s)
  · have h := hstd.iIndepFun.precomp he
    rwa [hfun] at h

private lemma ae_eq_canonicalY_limUnder (s : ℝ) {c : ℕ → ℝ}
    (hc : Summable fun k ↦ c k ^ 2) :
    (fun ω (t : ℕ × ℕ) ↦ canonicalY s c t.1 t.2 ω) =ᵐ[canonicalMeasure]
      fun ω (t : ℕ × ℕ) ↦ limUnder atTop fun n ↦
        separateGaussianSum (fun _ : CanonicalSpace ↦ s) (fun k _ ↦ c k)
          canonicalRowGaussian canonicalColGaussian canonicalCellGaussian n t.1 t.2 ω := by
  simp only [Filter.EventuallyEq, funext_iff]
  refine ae_all_iff.2 fun t ↦ ?_
  rcases t with ⟨i, j⟩
  have hconv := ae_exists_tendsto_sum_mul_of_summable_sq
    isStandardGaussianFamily_canonicalRowCol c hc i j
  filter_upwards [hconv] with ω hω
  have hpart : Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
      c k * canonicalRowGaussian k i ω * canonicalColGaussian k j ω) atTop
      (𝓝 (canonicalLimitFunction c (canonicalRow i ω, canonicalCol j ω))) :=
    tendsto_nhds_limUnder hω
  have hYlim : Tendsto (fun n ↦ separateGaussianSum (fun _ : CanonicalSpace ↦ s) (fun k _ ↦ c k)
      canonicalRowGaussian canonicalColGaussian canonicalCellGaussian n i j ω) atTop
      (𝓝 (canonicalY s c i j ω)) := by
    have h := (tendsto_const_nhds (x := s * canonicalCellGaussian i j ω)).add hpart
    simpa [separateGaussianSum, canonicalY, canonicalLimitFunction, canonicalRowGaussian,
      canonicalColGaussian] using h
  have hL : Tendsto (fun n ↦ separateGaussianSum (fun _ : CanonicalSpace ↦ s) (fun k _ ↦ c k)
      canonicalRowGaussian canonicalColGaussian canonicalCellGaussian n i j ω) atTop
      (𝓝 (limUnder atTop fun n ↦ separateGaussianSum (fun _ : CanonicalSpace ↦ s) (fun k _ ↦ c k)
      canonicalRowGaussian canonicalColGaussian canonicalCellGaussian n i j ω)) :=
    tendsto_nhds_limUnder ⟨canonicalY s c i j ω, hYlim⟩
  exact (tendsto_nhds_unique hL hYlim).symm

/-- [kallenberg2021], Lemma 28.22 (Aldous): let `X` be a dissociated, separately rotatable array on
`ℕ²` with `E(X_{ij} | 𝓢) = 0` for its shell σ-field `𝓢`. Then the `X_{ij}` are i.i.d. centered
Gaussian. The variance `v` may be `0`. -/
theorem exists_hasLaw_gaussianReal_and_iIndepFun_of_condExp_shellField_eq_zero
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → ℕ → Ω → ℝ} [IsProbabilityMeasure P]
    (hX : ∀ i j, Measurable (X i j)) (hdis : IsDissociated X P) (hrot : IsSeparatelyRotatable X P)
    (h0 : ∀ i j, P[X i j | shellField (finTwoArray X)] =ᵐ[P] 0) :
    ∃ v : ℝ≥0, (∀ i j, HasLaw (X i j) (gaussianReal 0 v) P) ∧
      iIndepFun (fun t : ℕ × ℕ ↦ X t.1 t.2) P := by
  have hXint : ∀ i j, Integrable (X i j) P := by
    intro i j
    have h := integrable_abs_rpow_of_isDissociated_of_isSeparatelyRotatable hX hdis hrot
      (by norm_num : (0 : ℝ) < 1) i j
    simp only [Real.rpow_one] at h
    exact ⟨(hX i j).aestronglyMeasurable,
      h.2.congr' (Eventually.of_forall fun ω ↦ by simp [Real.norm_eq_abs])⟩
  obtain ⟨s, c, hc, hlaw⟩ := exists_law_const_of_isDissociated hX hdis hrot
  let ξ : ℕ → ℕ → CanonicalSpace → ℝ := canonicalRowGaussian
  let η : ℕ → ℕ → CanonicalSpace → ℝ := canonicalColGaussian
  let ζ : ℕ → ℕ → CanonicalSpace → ℝ := canonicalCellGaussian
  have hStd : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) canonicalMeasure :=
    isStandardGaussianFamily_canonical
  have hidentXL :
      IdentDistrib (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω)
        (fun ω (t : ℕ × ℕ) ↦ limUnder atTop fun n ↦
          separateGaussianSum (fun _ : CanonicalSpace ↦ s) (fun k _ ↦ c k)
            canonicalRowGaussian canonicalColGaussian canonicalCellGaussian n t.1 t.2 ω) P canonicalMeasure :=
    hlaw (ξ := canonicalRowGaussian) (η := canonicalColGaussian) (ζ := canonicalCellGaussian) hStd
  have hY_ae : (fun ω (t : ℕ × ℕ) ↦ canonicalY s c t.1 t.2 ω) =ᵐ[canonicalMeasure]
      fun ω (t : ℕ × ℕ) ↦ limUnder atTop fun n ↦
        separateGaussianSum (fun _ : CanonicalSpace ↦ s) (fun k _ ↦ c k)
          canonicalRowGaussian canonicalColGaussian canonicalCellGaussian n t.1 t.2 ω :=
    ae_eq_canonicalY_limUnder s hc
  have hidentXY_ℕ : IdentDistrib (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω)
      (fun ω (t : ℕ × ℕ) ↦ canonicalY s c t.1 t.2 ω) P canonicalMeasure := by
    refine hidentXL.trans ?_
    exact IdentDistrib.of_ae_eq hidentXL.aemeasurable_snd hY_ae.symm
  have hcurry : Measurable (fun f : ℕ × ℕ → ℝ ↦ fun k : Fin 2 → ℕ ↦ f (k 0, k 1)) :=
    measurable_pi_iff.2 fun k ↦ measurable_pi_apply (k 0, k 1)
  have hidentXY : IdentDistrib (fun ω (k : Fin 2 → ℕ) ↦ finTwoArray X k ω)
      (fun ω (k : Fin 2 → ℕ) ↦ finTwoArray (canonicalY s c) k ω) P canonicalMeasure := by
    have hcomp := hidentXY_ℕ.comp hcurry
    simpa [finTwoArray, Function.comp_def] using hcomp
  have hYint : ∀ i j, Integrable (canonicalY s c i j) canonicalMeasure := by
    intro i j
    have hcoord := hidentXY_ℕ.comp (measurable_pi_apply (i, j))
    exact hcoord.integrable_snd (hXint i j)
  have hYcenter : ∀ i j, canonicalMeasure[canonicalY s c i j |
      shellField (finTwoArray (canonicalY s c))] =ᵐ[canonicalMeasure] 0 :=
    condExp_shellField_eq_zero_of_identDistrib hX (measurable_canonicalY s c)
      hidentXY hXint h0
  have hY00_sm : StronglyMeasurable[⨆ t : ℕ × ℕ,
      MeasurableSpace.comap (canonicalY s c t.1 t.2) inferInstance]
      (canonicalY s c 0 0) := by
    have hle : MeasurableSpace.comap (canonicalY s c 0 0) inferInstance ≤
        ⨆ t : ℕ × ℕ, MeasurableSpace.comap (canonicalY s c t.1 t.2) inferInstance :=
      le_iSup (fun t : ℕ × ℕ ↦ MeasurableSpace.comap (canonicalY s c t.1 t.2) inferInstance) (0, 0)
    exact ((measurable_iff_comap_le.mpr le_rfl :
      Measurable[MeasurableSpace.comap (canonicalY s c 0 0) inferInstance] (canonicalY s c 0 0)).mono hle le_rfl).stronglyMeasurable
  have hcond_shell_row : canonicalMeasure[canonicalY s c 0 0 |
      shellField (finTwoArray (canonicalY s c))] =ᵐ[canonicalMeasure]
      canonicalMeasure[canonicalY s c 0 0 | rowColumnField canonicalAlpha canonicalRow canonicalCol] :=
    condExp_shellField_ae_eq_condExp_rowColumnField_of_integrable
      (measurable_canonicalY s c) (isSeparateCoding_canonicalY s c) hY00_sm (hYint 0 0)
  have hcond_row : canonicalMeasure[canonicalY s c 0 0 |
      rowColumnField canonicalAlpha canonicalRow canonicalCol] =ᵐ[canonicalMeasure] 0 := by
    filter_upwards [hcond_shell_row, hYcenter 0 0] with ω h1 h2
    exact h1.symm.trans h2
  have hG00_zero : (fun ω ↦ canonicalLimitFunction c (canonicalRow 0 ω, canonicalCol 0 ω)) =ᵐ[canonicalMeasure] 0 :=
    canonicalLimitFunction_ae_eq_zero s hcond_row (hYint 0 0)
  have hconv_sum : ∀ᵐ ω ∂canonicalMeasure,
      Tendsto (fun n ↦ ∑ k ∈ Finset.range n, canonicalZ c k ω) atTop (𝓝 0) := by
    have hconv := ae_exists_tendsto_sum_mul_of_summable_sq
      isStandardGaussianFamily_canonicalRowCol c hc 0 0
    filter_upwards [hconv, hG00_zero] with ω hω hG
    have hlim : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, canonicalZ c k ω) atTop
        (𝓝 (canonicalLimitFunction c (canonicalRow 0 ω, canonicalCol 0 ω))) := by
      have h := tendsto_nhds_limUnder hω
      simpa [canonicalZ, canonicalEntryNoise, canonicalLimitFunction, canonicalRowGaussian,
        canonicalColGaussian] using h
    rwa [hG] at hlim
  have hc0 : ∀ k, c k = 0 := canonicalZ_eq_zero_of_ae_tendsto_sum_range hc hconv_sum
  have hlim_zero : ∀ p : I × I, canonicalLimitFunction c p = 0 := by
    intro p
    have hsum_zero : (fun n ↦ ∑ k ∈ Finset.range n,
        c k * uniformToGaussianSeq p.1 k * uniformToGaussianSeq p.2 k) = fun _ ↦ (0 : ℝ) := by
      funext n
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [hc0 k]
      ring
    have hconst : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    have h := tendsto_nhds_limUnder ⟨0, hconst⟩
    have h' : (0 : ℝ) = limUnder atTop (fun _ : ℕ ↦ (0 : ℝ)) := by simpa using h
    simpa [canonicalLimitFunction, hsum_zero] using h'.symm
  have hY_eq_scale : ∀ i j, canonicalY s c i j = fun ω ↦ s * canonicalCellGaussian i j ω := by
    intro i j
    funext ω
    simp [canonicalY, hlim_zero]
  let v : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
  have hY_hasLaw : ∀ i j, HasLaw (canonicalY s c i j) (gaussianReal 0 v) canonicalMeasure := by
    intro i j
    rw [hY_eq_scale i j]
    have h := gaussianReal_const_mul (hasLaw_canonicalCellGaussian i j) s
    have hv : gaussianReal (s * 0) (NNReal.mk (s ^ 2) (sq_nonneg s) * 1) = gaussianReal 0 v := by
      have h1 : (s * 0 : ℝ) = 0 := mul_zero s
      have h2 : (NNReal.mk (s ^ 2) (sq_nonneg s) * 1 : ℝ≥0) = v := by
        apply Subtype.ext
        simp [v]
      rw [h1, h2]
    rw [hv] at h
    exact h
  have hcellInd : iIndepFun (fun t : ℕ × ℕ ↦ canonicalCellGaussian t.1 t.2) canonicalMeasure := by
    let idx : ℕ × ℕ → GaussianBlockIndex := fun t ↦ Sum.inr (Sum.inr t)
    have hidx : Function.Injective idx := by
      intro a b h
      simpa [idx] using h
    have h := isStandardGaussianFamily_canonical.iIndepFun.precomp hidx
    have hfun : (fun t : ℕ × ℕ ↦
        (Sum.elim (fun t : ℕ × ℕ ↦ canonicalRowGaussian t.1 t.2)
          (Sum.elim (fun t : ℕ × ℕ ↦ canonicalColGaussian t.1 t.2)
            fun t : ℕ × ℕ ↦ canonicalCellGaussian t.1 t.2)) (idx t)) =
        fun t : ℕ × ℕ ↦ canonicalCellGaussian t.1 t.2 := by
      funext t
      rfl
    rwa [hfun] at h
  have hY_ind : iIndepFun (fun t : ℕ × ℕ ↦ canonicalY s c t.1 t.2) canonicalMeasure := by
    have hcomp := hcellInd.comp (g := fun _ : ℕ × ℕ ↦ fun x : ℝ ↦ s * x)
      (fun _ ↦ measurable_const.mul measurable_id)
    have hfun : (fun t : ℕ × ℕ ↦ canonicalY s c t.1 t.2) =
        fun t : ℕ × ℕ ↦ (fun x : ℝ ↦ s * x) ∘ (fun ω ↦ canonicalCellGaussian t.1 t.2 ω) := by
      funext t ω
      simp [hY_eq_scale t.1 t.2]
    rwa [hfun]
  have hX_hasLaw : ∀ i j, HasLaw (X i j) (gaussianReal 0 v) P := by
    intro i j
    have hcoord := hidentXY_ℕ.comp (measurable_pi_apply (i, j))
    exact hcoord.symm.hasLaw (hY_hasLaw i j)
  have hY_array_law : HasLaw (fun ω (t : ℕ × ℕ) ↦ canonicalY s c t.1 t.2 ω)
      (Measure.infinitePi fun _ : ℕ × ℕ ↦ gaussianReal 0 v) canonicalMeasure := by
    have hmeas : AEMeasurable (fun ω (t : ℕ × ℕ) ↦ canonicalY s c t.1 t.2 ω) canonicalMeasure :=
      (measurable_pi_iff.2 fun (t : ℕ × ℕ) ↦ measurable_canonicalY s c t.1 t.2).aemeasurable
    exact hY_ind.hasLaw_infinitePi (fun (t : ℕ × ℕ) ↦ hY_hasLaw t.1 t.2) hmeas
  have hX_array_law : HasLaw (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω)
      (Measure.infinitePi fun _ : ℕ × ℕ ↦ gaussianReal 0 v) P :=
    hidentXY_ℕ.symm.hasLaw hY_array_law
  have hX_ind : iIndepFun (fun t : ℕ × ℕ ↦ X t.1 t.2) P :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi (μ := fun _ : ℕ × ℕ ↦ gaussianReal 0 v)
      (fun (t : ℕ × ℕ) ↦ hX_hasLaw t.1 t.2) hX_array_law.aemeasurable).2 hX_array_law
  exact ⟨v, hX_hasLaw, hX_ind⟩

end Kallenberg.Internal.Exchangeability
