/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PalmMeasures.PalmDeletion

/-! # Independence of the deletions from the enumeration of the points

The measure `Measure.finiteDeletions μ` can be computed with any enumeration of the points of `μ`.
The file proves statements of `Kallenberg.PalmMeasures.CompoundCampbell`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-- The measure `deletionsOfAtoms` is invariant under a bijection of the index sets. -/
theorem deletionsOfAtoms_comp_equiv {S : Type*} [MeasurableSpace S] [Bornology S]
    {ι ι' : Type*} [Countable ι] [Countable ι'] (e : ι ≃ ι') (σ' : ι' → S) :
    Measure.deletionsOfAtoms (σ' ∘ e) = Measure.deletionsOfAtoms σ' := by
  classical
  let f : Finset ι → Measure (BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S) :=
    fun J ↦ Measure.dirac
      ((∑ i ∈ J, Measure.dirac ((σ' ∘ e) i)).boundedlyFiniteVersion,
        (Measure.sum fun i : {i // i ∉ J} ↦ Measure.dirac ((σ' ∘ e) i)).boundedlyFiniteVersion)
  let g : Finset ι' → Measure (BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S) :=
    fun J ↦ Measure.dirac
      ((∑ j ∈ J, Measure.dirac (σ' j)).boundedlyFiniteVersion,
        (Measure.sum fun j : {j // j ∉ J} ↦ Measure.dirac (σ' j)).boundedlyFiniteVersion)
  have hf : Measure.deletionsOfAtoms (σ' ∘ e) = Measure.sum f := rfl
  have hg : Measure.deletionsOfAtoms σ' = Measure.sum g := rfl
  have hfun : f = g ∘ e.finsetCongr := by
    funext J
    simp only [Function.comp_apply, f, g, Equiv.finsetCongr_apply]
    apply congrArg Measure.dirac
    apply Prod.ext
    · apply congrArg Measure.boundedlyFiniteVersion
      rw [Finset.sum_map]
      simp only [Equiv.toEmbedding_apply]
    · apply congrArg Measure.boundedlyFiniteVersion
      let eJ : {i : ι // i ∉ J} ≃ {j : ι' // j ∉ J.map e.toEmbedding} :=
        Equiv.subtypeEquiv e (by
          intro i
          constructor
          · intro hi hmem
            obtain ⟨k, hk, hke⟩ := Finset.mem_map.1 hmem
            exact hi ((e.injective hke) ▸ hk)
          · intro hne hi
            exact hne (Finset.mem_map.2 ⟨i, hi, rfl⟩))
      have hsum : Measure.sum (fun i : {i : ι // i ∉ J} ↦ Measure.dirac (σ' (e i))) =
          Measure.sum (fun j : {j : ι' // j ∉ J.map e.toEmbedding} ↦ Measure.dirac (σ' j)) := by
        have hcomp : (fun i : {i : ι // i ∉ J} ↦ Measure.dirac (σ' (e i))) =
            (fun j : {j : ι' // j ∉ J.map e.toEmbedding} ↦ Measure.dirac (σ' j)) ∘ eJ := by
          funext i
          rfl
        rw [hcomp]
        exact Measure.sum_comp_equiv eJ _
      exact hsum
  rw [hf, hfun, Measure.sum_comp_equiv e.finsetCongr g, hg]

/-- Two bounded finite enumerations of the same sum of Dirac masses differ by a bijection of
their index types. -/
theorem exists_equiv_comp_eq_of_sum_dirac_eq {S : Type*} [MeasurableSpace S] [Bornology S]
    [MeasurableSingletonClass S] {ι ι' : Type*} [Countable ι] [Countable ι']
    (σ : ι → S) (σ' : ι' → S)
    (hbf : (Measure.sum fun i ↦ Measure.dirac (σ i)).IsBoundedlyFinite)
    (hμ : Measure.sum (fun i ↦ Measure.dirac (σ i)) = Measure.sum fun j ↦ Measure.dirac (σ' j)) :
    ∃ e : ι ≃ ι', σ = σ' ∘ e := by
  classical
  have hbf' : (Measure.sum fun j ↦ Measure.dirac (σ' j)).IsBoundedlyFinite := by
    rw [← hμ]
    exact hbf
  have hfin (s : S) : ({i : ι | σ i = s} : Set ι).Finite := by
    simpa only [Set.mem_singleton_iff] using
      finite_setOf_mem_of_isBoundedlyFinite hbf (measurableSet_singleton s) Bornology.isBounded_singleton
  have hfin' (s : S) : ({j : ι' | σ' j = s} : Set ι').Finite := by
    simpa only [Set.mem_singleton_iff] using
      finite_setOf_mem_of_isBoundedlyFinite hbf' (measurableSet_singleton s) Bornology.isBounded_singleton
  have hcard (s : S) (h1 : Fintype {i : ι // σ i = s}) (h2 : Fintype {j : ι' // σ' j = s}) :
      @Fintype.card {i : ι // σ i = s} h1 = @Fintype.card {j : ι' // σ' j = s} h2 := by
    have henc' : (({i : ι | σ i ∈ ({s} : Set S)} : Set ι).encard : ℝ≥0∞) =
        (({j : ι' | σ' j ∈ ({s} : Set S)} : Set ι').encard : ℝ≥0∞) := by
      rw [← Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard σ (measurableSet_singleton s),
        ← Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard σ' (measurableSet_singleton s), ← hμ]
    have henc : ({i : ι | σ i = s} : Set ι).encard = ({j : ι' | σ' j = s} : Set ι').encard := by
      have h : (({i : ι | σ i = s} : Set ι).encard : ℝ≥0∞) =
          (({j : ι' | σ' j = s} : Set ι').encard : ℝ≥0∞) := by
        simpa only [Set.mem_singleton_iff] using henc'
      exact ENat.toENNReal_inj.mp h
    have h1' : (@Fintype.card {i : ι // σ i = s} h1 : ℕ∞) =
        ({i : ι | σ i = s} : Set ι).encard :=
      @Set.coe_fintypeCard ι {i | σ i = s} h1
    have h2' : (@Fintype.card {j : ι' // σ' j = s} h2 : ℕ∞) =
        ({j : ι' | σ' j = s} : Set ι').encard :=
      @Set.coe_fintypeCard ι' {j | σ' j = s} h2
    exact ENat.natCast_inj.mp (h1'.trans (henc.trans h2'.symm))
  let e_s : ∀ s : S, {i : ι // σ i = s} ≃ {j : ι' // σ' j = s} := fun s ↦
    @Fintype.equivOfCardEq {i : ι // σ i = s} {j : ι' // σ' j = s}
      (hfin s).fintype (hfin' s).fintype (hcard s (hfin s).fintype (hfin' s).fintype)
  let e : ι ≃ ι' :=
    ((Equiv.sigmaFiberEquiv σ).symm.trans (Equiv.sigmaCongrRight e_s)).trans (Equiv.sigmaFiberEquiv σ')
  refine ⟨e, ?_⟩
  funext i
  change σ i = σ' (e i)
  rw [show e i = (e_s (σ i) ⟨i, rfl⟩).1 from rfl]
  exact (e_s (σ i) ⟨i, rfl⟩).2.symm

/-- The integral against `deletionsOfAtoms` is the sum over finite sets of indices of the values
at the corresponding deleted and remaining measures. -/
theorem lintegral_deletionsOfAtoms {S : Type*} [MeasurableSpace S] [Bornology S]
    {ι : Type*} [Countable ι] (σ : ι → S)
    {F : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂(Measure.deletionsOfAtoms σ) =
      ∑' J : Finset ι, F ((∑ i ∈ J, Measure.dirac (σ i)).boundedlyFiniteVersion,
        (Measure.sum fun i : {i // i ∉ J} ↦ Measure.dirac (σ i)).boundedlyFiniteVersion) := by
  rw [Measure.deletionsOfAtoms, lintegral_sum_measure]
  refine tsum_congr fun J ↦ ?_
  exact lintegral_dirac' _ hF

/-- [kallenberg2021], before Theorem 31.14: the first marginal of `deletionsOfAtoms` has the
factorial-measure integral representation:
`∫ f(μ') deletionsOfAtoms σ = ∑ₙ (n!)⁻¹ ∫ f(∑ δ_{x_i}) factorialOfAtoms σ n`. -/
theorem lintegral_fst_deletionsOfAtoms {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {ι : Type*} [Countable ι] (σ : ι → S)
    {f : BoundedlyFiniteMeasure S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z.1 ∂(Measure.deletionsOfAtoms σ) =
      ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ x, f (∑ i, Measure.dirac (x i)).boundedlyFiniteVersion ∂(Measure.factorialOfAtoms σ n) := by
  classical
  let G : Finset ι → ℝ≥0∞ := fun J ↦
    f (∑ i ∈ J, Measure.dirac (σ i)).boundedlyFiniteVersion
  have hL : ∫⁻ z, f z.1 ∂(Measure.deletionsOfAtoms σ) = ∑' J : Finset ι, G J :=
    lintegral_deletionsOfAtoms σ (F := fun z ↦ f z.1) (hf.comp measurable_fst)
  have key : ∀ n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ x, f (∑ i, Measure.dirac (x i)).boundedlyFiniteVersion ∂(Measure.factorialOfAtoms σ n) =
      ∑' J : {J : Finset ι // J.card = n}, G J.1 := by
    intro n
    have hmeas : Measurable (fun x : Fin n → S ↦
        f (∑ i, Measure.dirac (x i)).boundedlyFiniteVersion) :=
      hf.comp (Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp
        (Kallenberg.Internal.Measure.measurable_sum_dirac n))
    have h1 : ∫⁻ x, f (∑ i, Measure.dirac (x i)).boundedlyFiniteVersion
        ∂(Measure.factorialOfAtoms σ n) =
        ∑' x : {x : Fin n → ι // Function.Injective x}, G (Finset.univ.image x.1) := by
      simp only [Measure.factorialOfAtoms, lintegral_sum_measure]
      refine tsum_congr fun x ↦ ?_
      rw [lintegral_dirac' _ hmeas]
      simp only [G]
      rw [Finset.sum_image x.2.injOn]
    rw [h1, Kallenberg.Internal.Measure.tsum_injective_image_eq, ← mul_assoc,
      ENNReal.inv_mul_cancel (by exact_mod_cast n.factorial_ne_zero) (ENNReal.natCast_ne_top _),
      one_mul]
  rw [hL]
  simp_rw [key]
  exact (Kallenberg.Internal.Measure.tsum_tsum_card_eq G).symm

/-- Check of `Measure.finiteDeletions`: for a sum of Dirac masses that is finite on bounded sets, it
does not depend on the enumeration of the points. -/
theorem finiteDeletions_sum_dirac {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    [StandardBorelSpace S] {ι : Type*} [Countable ι] (σ : ι → S)
    (hσ : (Measure.sum fun i ↦ Measure.dirac (σ i)).IsBoundedlyFinite) :
    (Measure.sum fun i ↦ Measure.dirac (σ i)).finiteDeletions = Measure.deletionsOfAtoms σ := by
  classical
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ι
  let N : Set ℕ := Set.range f
  let e : ι ≃ N := Equiv.ofInjective f hf
  let σN : N → S := fun j ↦ σ (e.symm j)
  have hσN : σ = σN ∘ e := by
    funext i
    simp [σN, e]
  have hμ : (Measure.sum fun i ↦ Measure.dirac (σ i)) =
      Measure.sum fun j : N ↦ Measure.dirac (σN j) := by
    have hfun : (fun i : ι ↦ Measure.dirac (σ i)) =
        (fun j : N ↦ Measure.dirac (σN j)) ∘ e := by
      funext i
      rw [Function.comp_apply, hσN, Function.comp_apply]
    rw [hfun]
    exact Measure.sum_comp_equiv e (fun j : N ↦ Measure.dirac (σN j))
  have hcond : (Measure.sum fun i ↦ Measure.dirac (σ i)).IsBoundedlyFinite ∧
      ∃ (M : Set ℕ) (τ : M → S),
        Measure.sum (fun i ↦ Measure.dirac (σ i)) = Measure.sum fun j ↦ Measure.dirac (τ j) :=
    ⟨hσ, N, σN, hμ⟩
  let M : Set ℕ := hcond.2.choose
  let τ : M → S := hcond.2.choose_spec.choose
  have hτ : Measure.sum (fun i ↦ Measure.dirac (σ i)) =
      Measure.sum (fun j : M ↦ Measure.dirac (τ j)) := hcond.2.choose_spec.choose_spec
  have hbfτ : (Measure.sum fun j : M ↦ Measure.dirac (τ j)).IsBoundedlyFinite := by
    rw [← hτ]
    exact hσ
  obtain ⟨eM, heM⟩ := exists_equiv_comp_eq_of_sum_dirac_eq τ σ hbfτ hτ.symm
  rw [Measure.finiteDeletions, dite_eq_left hcond]
  change Measure.deletionsOfAtoms τ = Measure.deletionsOfAtoms σ
  rw [heM]
  exact deletionsOfAtoms_comp_equiv eM σ

end Kallenberg.Internal.PalmMeasures
