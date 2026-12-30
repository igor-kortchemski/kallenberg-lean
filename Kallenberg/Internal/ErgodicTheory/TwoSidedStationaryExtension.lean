/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Conditioning.Disintegration
public import Kallenberg.Conditioning.ProjectiveLimits
public import Kallenberg.Internal.ErgodicTheory.StationaryProcess
public import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! # Auxiliary results ([kallenberg2021], 25.2: two-sided extension of a stationary sequence)

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.StationarySequences`.

A stationary sequence on `ℕ` extends to a stationary sequence on `ℤ` on an extension of the
probability space. The law of the two-sided extension is built by Kolmogorov's projective limit
theorem, from the finite-dimensional laws of the given sequence, and transferred to an extension by
the stochastic equation theorem. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.ErgodicTheory

/-- The shift associated with a finite set `J ⊆ ℤ`: the sum of the absolute values of its elements,
which makes all positions `j + N` with `j ∈ J` nonnegative. -/
private def marginalShift (J : Finset ℤ) : ℕ := ∑ j ∈ J, j.natAbs

/-- A natural number `N` is valid for a finite set `J ⊆ ℤ` if `j + N ≥ 0` for every `j ∈ J`. -/
private def IsValidShift (J : Finset ℤ) (N : ℕ) : Prop := ∀ j ∈ J, 0 ≤ j + (N : ℤ)

/-- The shift `∑_{j ∈ J} |j|` is valid for `J`. -/
private theorem isValidShift_marginalShift (J : Finset ℤ) :
    IsValidShift J (marginalShift J) := by
  intro j hj
  have hsum : j.natAbs ≤ marginalShift J :=
    Finset.single_le_sum (f := fun i : ℤ ↦ i.natAbs) (fun i _ ↦ Nat.zero_le _) hj
  have h1 : (j.natAbs : ℤ) ≤ (marginalShift J : ℤ) := by exact_mod_cast hsum
  have h2 : -(j.natAbs : ℤ) ≤ j := by
    rw [Int.natCast_natAbs]
    exact neg_abs_le j
  linarith

section PathMarginalMap

variable {S : Type v}

/-- The finite-dimensional marginal map of a path over `ℕ` at the positions `j + N`, `j ∈ J`. -/
private def pathMarginalMap (J : Finset ℤ) (N : ℕ) : (ℕ → S) → (J → S) :=
  fun x j ↦ x ((j.1 + N).toNat)

/-- The marginal map at shift `N'` is the marginal map at shift `N` composed with a shift of the
path, when `N ≤ N'`. -/
private theorem pathMarginalMap_comp_shiftPath {J : Finset ℤ} {N N' : ℕ}
    (hN : IsValidShift J N) (hNN' : N ≤ N') :
    pathMarginalMap (S := S) J N' = pathMarginalMap J N ∘ shiftPath (N' - N) := by
  funext x j
  simp only [Function.comp_apply, pathMarginalMap, shiftPath]
  congr 1
  have h1 : 0 ≤ j.1 + (N : ℤ) := hN j j.2
  have h3 : j.1 + (N' : ℤ) = (j.1 + (N : ℤ)) + ((N' - N : ℕ) : ℤ) := by
    have hsub : ((N' - N : ℕ) : ℤ) + (N : ℤ) = (N' : ℤ) := by
      rw [← Int.natCast_add, Nat.sub_add_cancel hNN']
    omega
  rw [h3, Int.toNat_add h1 (by positivity), Int.toNat_natCast]

end PathMarginalMap

section MarginalMaps

variable {S : Type v} [MeasurableSpace S]

/-- The finite-dimensional marginal map is measurable. -/
private theorem measurable_pathMarginalMap (J : Finset ℤ) (N : ℕ) :
    Measurable (pathMarginalMap (S := S) J N) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- The law of a marginal does not depend on the valid shift. -/
private theorem marginalMap_map_eq_of_valid {ν : Measure (ℕ → S)}
    (hν : ∀ t : ℕ, ν.map (shiftPath t) = ν) {J : Finset ℤ} {N N' : ℕ}
    (hN : IsValidShift J N) (hN' : IsValidShift J N') :
    ν.map (pathMarginalMap J N) = ν.map (pathMarginalMap J N') := by
  rcases le_total N N' with hle | hle
  · rw [pathMarginalMap_comp_shiftPath hN hle,
      ← Measure.map_map (measurable_pathMarginalMap J N) (measurable_shiftPath (N' - N)),
      hν]
  · rw [pathMarginalMap_comp_shiftPath hN' hle,
      ← Measure.map_map (measurable_pathMarginalMap J N') (measurable_shiftPath (N - N')),
      hν]

/-- The law of the finite-dimensional marginal of a path at `J ⊆ ℤ`. -/
private noncomputable abbrev pathMarginalMeasure (ν : Measure (ℕ → S)) (J : Finset ℤ) :
    Measure (J → S) :=
  ν.map (pathMarginalMap J (marginalShift J))

/-- The finite-dimensional marginals of a shift-invariant path law form a projective family. -/
private theorem isProjectiveMeasureFamily_pathMarginalMeasure {ν : Measure (ℕ → S)}
    (hν : ∀ t : ℕ, ν.map (shiftPath t) = ν) :
    IsProjectiveMeasureFamily (α := fun _ : ℤ ↦ S) (pathMarginalMeasure (S := S) ν) := by
  intro I J hJI
  let N := marginalShift I + marginalShift J
  have hI : IsValidShift I (marginalShift I) := isValidShift_marginalShift I
  have hJ : IsValidShift J (marginalShift J) := isValidShift_marginalShift J
  have hIN : IsValidShift I N := by
    intro j hj
    have h0 : 0 ≤ j + (marginalShift I : ℤ) := hI j hj
    have h0' : (0 : ℤ) ≤ (marginalShift J : ℤ) := by positivity
    have hNcast : (N : ℤ) = (marginalShift I : ℤ) + (marginalShift J : ℤ) := by
      simp [N]
    rw [hNcast]
    omega
  have hJN : IsValidShift J N := by
    intro j hj
    have h0 : 0 ≤ j + (marginalShift J : ℤ) := hJ j hj
    have h0' : (0 : ℤ) ≤ (marginalShift I : ℤ) := by positivity
    have hNcast : (N : ℤ) = (marginalShift I : ℤ) + (marginalShift J : ℤ) := by
      simp [N]
    rw [hNcast]
    omega
  have hμI : pathMarginalMeasure (S := S) ν I = ν.map (pathMarginalMap I N) :=
    marginalMap_map_eq_of_valid hν hI hIN
  have hμJ : pathMarginalMeasure (S := S) ν J = ν.map (pathMarginalMap J N) :=
    marginalMap_map_eq_of_valid hν hJ hJN
  rw [hμI, hμJ]
  have hcomp : pathMarginalMap (S := S) J N =
      Finset.restrict₂ (π := fun _ : ℤ ↦ S) hJI ∘ pathMarginalMap I N := by
    funext x j
    rfl
  rw [hcomp, Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : ℤ ↦ S) hJI)
    (measurable_pathMarginalMap I N)]

/-- Precomposition with a function of index sets. -/
private def precomp {ι κ : Type*} (h : ι → κ) : (κ → S) → (ι → S) :=
  fun f i ↦ f (h i)

/-- Precomposition with any function of index sets is measurable. -/
private theorem measurable_precomp {ι κ : Type*} (h : ι → κ) :
    Measurable (precomp (S := S) h) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- The restriction of a path over `ℤ` to `ℕ`. -/
private def restrictIntNat : (ℤ → S) → (ℕ → S) := fun y n ↦ y (n : ℤ)

/-- The restriction of a path over `ℤ` to `ℕ` is measurable. -/
private theorem measurable_restrictIntNat : Measurable (restrictIntNat (S := S)) :=
  Measurable.of_eval fun n ↦ measurable_pi_apply (n : ℤ)

/-- The marginal at a shifted finite set `J = I + t` of `ℤ` is the marginal at `I`. This is the
finite-dimensional translation invariance of the marginal family. -/
private theorem map_precomp_pathMarginalMeasure {ν : Measure (ℕ → S)}
    (hν : ∀ t : ℕ, ν.map (shiftPath t) = ν) {I : Finset ℤ} (t : ℤ) :
    let J : Finset ℤ := I.image (fun i : ℤ ↦ i + t)
    let hIJ : I → J := fun i ↦ ⟨i.1 + t, Finset.mem_image_of_mem (fun i : ℤ ↦ i + t) i.2⟩
    (pathMarginalMeasure (S := S) ν J).map (precomp (S := S) hIJ) =
      pathMarginalMeasure (S := S) ν I := by
  intro J hIJ
  let N := marginalShift J + t.natAbs + marginalShift I
  let M := ((N : ℤ) + t).toNat
  have hI : IsValidShift I (marginalShift I) := isValidShift_marginalShift I
  have hJ : IsValidShift J (marginalShift J) := isValidShift_marginalShift J
  have hJN : IsValidShift J N := by
    intro j hj
    have h0 : 0 ≤ j + (marginalShift J : ℤ) := hJ j hj
    have h0' : (0 : ℤ) ≤ (marginalShift I : ℤ) := by positivity
    have h0'' : (0 : ℤ) ≤ (t.natAbs : ℤ) := by positivity
    have hNcast : (N : ℤ) = (marginalShift J : ℤ) + (t.natAbs : ℤ) +
        (marginalShift I : ℤ) := by
      simp [N]
    rw [hNcast]
    omega
  have hNt : 0 ≤ (N : ℤ) + t := by
    have hNat : t.natAbs ≤ N := by
      dsimp [N]
      omega
    have hNcast : (t.natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast hNat
    rw [Int.natCast_natAbs] at hNcast
    linarith [neg_abs_le t]
  have hIM : IsValidShift I M := by
    intro i hi
    have hji : i + t ∈ J := Finset.mem_image_of_mem (fun i : ℤ ↦ i + t) hi
    have h0 : 0 ≤ (i + t) + (N : ℤ) := hJN (i + t) hji
    have hMcast : (M : ℤ) = (N : ℤ) + t := Int.toNat_of_nonneg hNt
    rw [hMcast]
    omega
  have hcomp : precomp (S := S) hIJ ∘ pathMarginalMap (S := S) J N =
      pathMarginalMap (S := S) I M := by
    funext x i
    simp only [Function.comp_apply, precomp, pathMarginalMap]
    congr 1
    have hMcast : (M : ℤ) = (N : ℤ) + t := Int.toNat_of_nonneg hNt
    have h_eq : (i.1 + t) + (N : ℤ) = i.1 + (M : ℤ) := by
      rw [hMcast]
      ring
    rw [h_eq]
  rw [show pathMarginalMeasure (S := S) ν J = ν.map (pathMarginalMap J N) from
    marginalMap_map_eq_of_valid hν hJ hJN]
  rw [Measure.map_map (measurable_precomp hIJ) (measurable_pathMarginalMap J N)]
  rw [hcomp]
  exact (marginalMap_map_eq_of_valid hν hI hIM).symm

/-- If `ρ` is the projective limit of the marginals of a shift-invariant path law, then `ρ` is
invariant under every shift of `ℤ`. -/
private theorem map_shiftPath_int_eq_of_isProjectiveLimit {ν : Measure (ℕ → S)}
    [IsProbabilityMeasure ν] (hν : ∀ t : ℕ, ν.map (shiftPath t) = ν) {ρ : Measure (ℤ → S)}
    (hρ : IsProjectiveLimit ρ (pathMarginalMeasure (S := S) ν)) (t : ℤ) :
    ρ.map (shiftPath t) = ρ := by
  have hfin : ∀ I : Finset ℤ, IsFiniteMeasure (pathMarginalMeasure (S := S) ν I) :=
    fun _ ↦ inferInstance
  have hshift : IsProjectiveLimit (ρ.map (shiftPath t)) (pathMarginalMeasure (S := S) ν) := by
    intro I
    let J : Finset ℤ := I.image (fun i : ℤ ↦ i + t)
    let hIJ : I → J := fun i ↦ ⟨i.1 + t, Finset.mem_image_of_mem (fun i : ℤ ↦ i + t) i.2⟩
    have hpre : (I.restrict (π := fun _ : ℤ ↦ S)) ∘ shiftPath t =
        precomp (S := S) hIJ ∘ J.restrict := by
      funext y i
      rfl
    calc
      (ρ.map (shiftPath t)).map (I.restrict (π := fun _ : ℤ ↦ S))
          = ρ.map ((I.restrict (π := fun _ : ℤ ↦ S)) ∘ shiftPath t) := by
              rw [Measure.map_map (Finset.measurable_restrict (X := fun _ : ℤ ↦ S) I)
                (measurable_shiftPath t)]
      _ = ρ.map (precomp (S := S) hIJ ∘ J.restrict) := by rw [hpre]
      _ = (ρ.map J.restrict).map (precomp (S := S) hIJ) := by
              rw [Measure.map_map (measurable_precomp hIJ)
                (Finset.measurable_restrict (X := fun _ : ℤ ↦ S) J)]
      _ = (pathMarginalMeasure (S := S) ν J).map (precomp (S := S) hIJ) := by rw [hρ J]
      _ = pathMarginalMeasure (S := S) ν I :=
              map_precomp_pathMarginalMeasure hν t
  exact (hρ.unique hshift).symm

/-- The restriction to `ℕ` of a projective limit of the marginals of a path law is the path law
itself. -/
private theorem map_restrictIntNat_eq_of_isProjectiveLimit {ν : Measure (ℕ → S)}
    [IsProbabilityMeasure ν] (hν : ∀ t : ℕ, ν.map (shiftPath t) = ν) {ρ : Measure (ℤ → S)}
    (hρ : IsProjectiveLimit ρ (pathMarginalMeasure (S := S) ν)) :
    ρ.map restrictIntNat = ν := by
  have hfin : ∀ I : Finset ℕ, IsFiniteMeasure (ν.map (I.restrict (π := fun _ : ℕ ↦ S))) :=
    fun _ ↦ inferInstance
  have huniq : IsProjectiveLimit (ρ.map restrictIntNat)
      (fun I : Finset ℕ ↦ ν.map (I.restrict (π := fun _ : ℕ ↦ S))) := by
    intro I
    let J : Finset ℤ := I.image (fun n : ℕ ↦ (n : ℤ))
    let hIJ : I → J := fun i ↦ ⟨(i.1 : ℤ), Finset.mem_image_of_mem (fun n : ℕ ↦ (n : ℤ)) i.2⟩
    have hpre : (I.restrict (π := fun _ : ℕ ↦ S)) ∘ restrictIntNat =
        precomp (S := S) hIJ ∘ J.restrict := by
      funext y i
      rfl
    calc
      (ρ.map restrictIntNat).map (I.restrict (π := fun _ : ℕ ↦ S))
          = ρ.map ((I.restrict (π := fun _ : ℕ ↦ S)) ∘ restrictIntNat) := by
              rw [Measure.map_map (Finset.measurable_restrict (X := fun _ : ℕ ↦ S) I)
                measurable_restrictIntNat]
      _ = ρ.map (precomp (S := S) hIJ ∘ J.restrict) := by rw [hpre]
      _ = (ρ.map J.restrict).map (precomp (S := S) hIJ) := by
              rw [Measure.map_map (measurable_precomp hIJ)
                (Finset.measurable_restrict (X := fun _ : ℤ ↦ S) J)]
      _ = (pathMarginalMeasure (S := S) ν J).map (precomp (S := S) hIJ) := by rw [hρ J]
      _ = ν.map (I.restrict (π := fun _ : ℕ ↦ S)) := by
              have hJ0 : IsValidShift J 0 := by
                intro j hj
                obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 hj
                simp
              rw [show pathMarginalMeasure (S := S) ν J = ν.map (pathMarginalMap J 0) from
                marginalMap_map_eq_of_valid hν (isValidShift_marginalShift J) hJ0]
              rw [Measure.map_map (measurable_precomp hIJ) (measurable_pathMarginalMap J 0)]
              rfl
  have hproj : IsProjectiveLimit ν
      (fun I : Finset ℕ ↦ ν.map (I.restrict (π := fun _ : ℕ ↦ S))) :=
    fun _ ↦ rfl
  exact huniq.unique hproj

end MarginalMaps

section Main

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type v} [MeasurableSpace S]

/-- [kallenberg2021], Lemma 25.2: a stationary sequence `ξ_0, ξ_1, …` in a Borel space extends to a
stationary sequence `η` indexed by `ℤ`. The book assumes that randomization variables exist. Here
`η` is defined on an extension `Ω'` of the probability space, with projection `π`, and
`η_n = ξ_n ∘ π` everywhere for `n ≥ 0`. -/
theorem exists_extension_isStationaryProcess_int [IsProbabilityMeasure P] [StandardBorelSpace S] {ξ : ℕ → Ω → S}
    (hξ : ∀ n, Measurable (ξ n)) (h : IsStationaryProcess ξ P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (η : ℤ → Ω' → S),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ n, Measurable (η n)) ∧
        IsStationaryProcess η P' ∧ ∀ (n : ℕ) (ω : Ω'), η n ω = ξ n (π ω) := by
  classical
  let path : Ω → (ℕ → S) := fun ω n ↦ ξ n ω
  have hpath : Measurable path := Measurable.of_eval hξ
  let ν : Measure (ℕ → S) := P.map path
  have hν_shift : ∀ t : ℕ, ν.map (shiftPath t) = ν := by
    intro t
    change (P.map path).map (shiftPath t) = P.map path
    rw [Measure.map_map (measurable_shiftPath t) hpath]
    exact (h t).map_eq
  have hμ_prob : ∀ J : Finset ℤ, IsProbabilityMeasure (pathMarginalMeasure (S := S) ν J) :=
    fun _ ↦ inferInstance
  have hμ_proj : IsProjectiveMeasureFamily (α := fun _ : ℤ ↦ S) (pathMarginalMeasure (S := S) ν) :=
    isProjectiveMeasureFamily_pathMarginalMeasure hν_shift
  obtain ⟨ρ, hρ_prob, hρ⟩ :=
    exists_isProjectiveLimit (T := ℤ) (X := fun _ : ℤ ↦ S) (pathMarginalMeasure (S := S) ν) hμ_proj
  have hρ_inv : ∀ t : ℤ, ρ.map (shiftPath t) = ρ :=
    fun t ↦ map_shiftPath_int_eq_of_isProjectiveLimit hν_shift hρ t
  have hρr : ρ.map restrictIntNat = ν :=
    map_restrictIntNat_eq_of_isProjectiveLimit hν_shift hρ
  have hident_path : IdentDistrib path (restrictIntNat ∘ id) P ρ := by
    refine ⟨hpath.aemeasurable, (measurable_restrictIntNat.comp measurable_id).aemeasurable, ?_⟩
    simpa [ν, Function.comp_def] using hρr.symm
  obtain ⟨Ω', mΩ', P', π, η', hP', hπ, hsurj, hη', hident_η', hae⟩ :=
    exists_extension_eq_comp (Ω := Ω) (P := P) (S := ℕ → S) (T := ℤ → S)
      (Ω₀ := ℤ → S) (P₀ := ρ) (ξ := path) (η := id) (f := restrictIntNat)
      hpath measurable_id measurable_restrictIntNat hident_path
  let η : ℤ → Ω' → S := fun n ω ↦ if h : 0 ≤ n then ξ n.toNat (π ω) else η' ω n
  have hη_meas : ∀ n : ℤ, Measurable (η n) := by
    intro n
    by_cases hn : 0 ≤ n
    · have hη_eq : η n = fun ω ↦ ξ n.toNat (π ω) := by
        funext ω
        simp [η, hn]
      rw [hη_eq]
      exact (hξ n.toNat).comp hπ.measurable
    · have hη_eq : η n = fun ω ↦ η' ω n := by
        funext ω
        simp [η, hn]
      rw [hη_eq]
      exact (measurable_pi_apply n).comp hη'
  have hη_nonneg : ∀ (n : ℕ) (ω : Ω'), η (n : ℤ) ω = ξ n (π ω) := by
    intro n ω
    have h0 : 0 ≤ (n : ℤ) := Int.natCast_nonneg n
    simp only [η, dite_eq_left h0, Int.toNat_natCast]
  have hη_ae : ∀ n : ℤ, η n =ᵐ[P'] fun ω ↦ η' ω n := by
    intro n
    by_cases hn : 0 ≤ n
    · have hξ_eq : ∀ᵐ ω ∂P', ξ n.toNat (π ω) = η' ω n := by
        filter_upwards [hae] with ω hω
        have hncast : ((n.toNat : ℤ)) = n := Int.toNat_of_nonneg hn
        have hfun := congrFun hω n.toNat
        simpa [path, restrictIntNat, hncast] using hfun
      filter_upwards [hξ_eq] with ω hω
      simpa [η, hn] using hω
    · filter_upwards with ω
      simp [η, hn]
  have hη_path_ae : (fun ω s ↦ η s ω) =ᵐ[P'] (fun ω s ↦ η' ω s) := by
    have h_all : ∀ᵐ ω ∂P', ∀ n : ℤ, η n ω = η' ω n := ae_all_iff.2 hη_ae
    filter_upwards [h_all] with ω hω
    ext n
    exact hω n
  have hη_map : P'.map (fun ω s ↦ η s ω) = ρ := by
    rw [Measure.map_congr hη_path_ae, hident_η'.map_eq, Measure.map_id]
  have hη_stationary : IsStationaryProcess η P' := by
    intro t
    have hmeas_pathη : Measurable (fun ω s ↦ η s ω) := Measurable.of_eval hη_meas
    have hmeas_comp : Measurable (shiftPath t ∘ fun ω s ↦ η s ω) :=
      (measurable_shiftPath t).comp hmeas_pathη
    refine ⟨hmeas_comp.aemeasurable, hmeas_pathη.aemeasurable, ?_⟩
    change P'.map (shiftPath t ∘ fun ω s ↦ η s ω) = P'.map (fun ω s ↦ η s ω)
    rw [← Measure.map_map (measurable_shiftPath t) hmeas_pathη, hη_map, hρ_inv t]
  exact ⟨Ω', mΩ', P', π, η, hP', hπ, hsurj, hη_meas, hη_stationary, hη_nonneg⟩

end Main

end Kallenberg.Internal.ErgodicTheory
