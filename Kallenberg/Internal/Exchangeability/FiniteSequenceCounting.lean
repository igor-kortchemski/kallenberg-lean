/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Measure.Definitions
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsSequence
public import Kallenberg.Internal.Exchangeability.ConditionalProductLaws
public import Kallenberg.Internal.Exchangeability.InvarianceLawChecks

/-! # Auxiliary results: Finite exchangeable sequences

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.FiniteExchangeable`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.Exchangeability

/-- [kallenberg2021], before Lemma 27.5: the factorial measure of a finite family of atoms is the
sum of the Dirac masses over all permutations. -/
theorem factorialOfAtoms_eq_sum_perm {S : Type*} [MeasurableSpace S] {n : ℕ} (s : Fin n → S) :
    Measure.factorialOfAtoms s n = ∑ p : Equiv.Perm (Fin n), Measure.dirac (s ∘ p) := by
  rw [Measure.factorialOfAtoms, Measure.sum_fintype]
  let e : {x : Fin n → Fin n // Function.Injective x} ≃ Equiv.Perm (Fin n) :=
    { toFun := fun x ↦ Equiv.ofBijective x.1 (Finite.injective_iff_bijective.1 x.2)
      invFun := fun p ↦ ⟨p, p.injective⟩
      left_inv := fun x ↦ Subtype.ext rfl
      right_inv := fun p ↦ Equiv.ext fun k ↦ rfl }
  exact Fintype.sum_equiv e _ _ fun x ↦ by rfl

section FiniteAtoms

variable {S : Type*} [MeasurableSpace S] {n : ℕ}

/-- The type of a point `x` with respect to a finite family of measurable sets `A i`: the set of
indices `i` such that `x ∈ A i`. -/
private noncomputable def cellType (A : Fin n → Set S) (x : S) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => x ∈ A i

/-- The set of points of type `T` with respect to `A`. -/
private def cell (A : Fin n → Set S) (T : Finset (Fin n)) : Set S :=
  {x | ∀ i, x ∈ A i ↔ i ∈ T}

omit [MeasurableSpace S] in
/-- `i` lies in the type of `x` iff `x ∈ A i`. -/
private lemma mem_cellType_iff (A : Fin n → Set S) (x : S) (i : Fin n) :
    i ∈ cellType A x ↔ x ∈ A i := by
  classical
  simp [cellType]

omit [MeasurableSpace S] in
/-- `cellType A x = T` is equivalent to the defining condition of `cell A T`. -/
private lemma mem_cell_iff_cellType_eq (A : Fin n → Set S) (x : S) (T : Finset (Fin n)) :
    x ∈ cell A T ↔ cellType A x = T := by
  classical
  simp [cell, cellType, Finset.ext_iff]

/-- The cells `cell A T` are measurable. -/
private lemma measurableSet_cell (A : Fin n → Set S) (hA : ∀ i, MeasurableSet (A i)) (T : Finset (Fin n)) :
    MeasurableSet (cell A T) := by
  classical
  have h : cell A T = ⋂ i : Fin n, if i ∈ T then A i else (A i)ᶜ := by
    ext x
    simp only [cell, Set.mem_iInter, Set.mem_ofPred_eq]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ T <;> simp [hi]
  rw [h]
  exact MeasurableSet.iInter fun i => by split_ifs <;> measurability

/-- The mass of a cell under a sum of Dirac masses is the cardinality of its fiber in the indexing
family. -/
private lemma sum_dirac_apply_cell (A : Fin n → Set S) (hA : ∀ i, MeasurableSet (A i)) (s : Fin n → S)
    (T : Finset (Fin n)) :
    (∑ k, Measure.dirac (s k)) (cell A T) =
      (Fintype.card {k : Fin n // cellType A (s k) = T} : ℝ≥0∞) := by
  have hmeas : MeasurableSet (cell A T) := measurableSet_cell A hA T
  rw [Measure.finsetSum_apply]
  have hterm : ∀ k : Fin n, Measure.dirac (s k) (cell A T) =
      if cellType A (s k) = T then (1 : ℝ≥0∞) else 0 := by
    intro k
    rw [Measure.dirac_apply' _ hmeas]
    by_cases hk : cellType A (s k) = T
    · have hmem : s k ∈ cell A T := (mem_cell_iff_cellType_eq A (s k) T).mpr hk
      simp [hmem, hk]
    · have hmem : s k ∉ cell A T := fun h => hk ((mem_cell_iff_cellType_eq A (s k) T).mp h)
      simp [hmem, hk]
  simp_rw [hterm]
  rw [Fintype.card_subtype]
  simp

/-- Equal sums of Dirac masses give equal fiber cardinalities for every cell type. -/
private lemma fiber_card_eq_of_sum_dirac_eq (A : Fin n → Set S) (hA : ∀ i, MeasurableSet (A i))
    {s t : Fin n → S} (hst : (∑ k, Measure.dirac (s k)) = (∑ k, Measure.dirac (t k)))
    (T : Finset (Fin n)) :
    Fintype.card {k : Fin n // cellType A (s k) = T} =
      Fintype.card {k : Fin n // cellType A (t k) = T} := by
  have hs := sum_dirac_apply_cell A hA s T
  have ht := sum_dirac_apply_cell A hA t T
  rw [hst] at hs
  exact_mod_cast hs.symm.trans ht

/-- Two families with the same fiber cardinalities are related by a permutation of the domain. -/
private lemma exists_perm_eq_of_fiber_card_eq {α β : Type*} [Fintype α] [DecidableEq β]
    (y z : α → β)
    (h : ∀ c : β, Fintype.card {a : α // y a = c} = Fintype.card {a : α // z a = c}) :
    ∃ q : Equiv.Perm α, ∀ a, z (q a) = y a := by
  let e : ∀ c : β, {a : α // y a = c} ≃ {b : α // z b = c} :=
    fun c => Fintype.equivOfCardEq (h c)
  refine ⟨Equiv.ofFiberEquiv e, fun a => ?_⟩
  exact Equiv.ofFiberEquiv_map e a

open Classical in
/-- The mass of a box under the factorial measure is the number of permutations whose permuted
indices all fall in the box. -/
private lemma factorialOfAtoms_pi_apply (s : Fin n → S) (A : Fin n → Set S) (hA : ∀ i, MeasurableSet (A i)) :
    Measure.factorialOfAtoms s n (Set.univ.pi A) =
      ∑ p : Equiv.Perm (Fin n), if (∀ i, s (p i) ∈ A i) then (1 : ℝ≥0∞) else 0 := by
  rw [factorialOfAtoms_eq_sum_perm]
  have hpi : MeasurableSet (Set.univ.pi A) :=
    MeasurableSet.pi Set.countable_univ fun i _ => hA i
  rw [Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Measure.dirac_apply' _ hpi]
  by_cases hp : ∀ i, s (p i) ∈ A i
  · have hmem : (s ∘ p) ∈ Set.univ.pi A := by simpa [Set.mem_pi] using hp
    rw [Set.indicator_of_mem hmem]
    simp [hp]
  · have hmem : (s ∘ p) ∉ Set.univ.pi A := by simpa [Set.mem_pi] using hp
    rw [Set.indicator_of_notMem hmem]
    simp [hp]

/-- The factorial measure of a box is invariant under replacing the family by another one with the
same cell fiber cardinalities. -/
private lemma factorialOfAtoms_pi_eq_of_fiber_card_eq (A : Fin n → Set S) (hA : ∀ i, MeasurableSet (A i))
    {s t : Fin n → S}
    (hN : ∀ T : Finset (Fin n), Fintype.card {k : Fin n // cellType A (s k) = T} =
      Fintype.card {k : Fin n // cellType A (t k) = T}) :
    Measure.factorialOfAtoms s n (Set.univ.pi A) =
      Measure.factorialOfAtoms t n (Set.univ.pi A) := by
  classical
  obtain ⟨q, hq⟩ := exists_perm_eq_of_fiber_card_eq
    (fun k : Fin n => cellType A (s k)) (fun k : Fin n => cellType A (t k)) hN
  rw [factorialOfAtoms_pi_apply s A hA, factorialOfAtoms_pi_apply t A hA]
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun p' => q * p'
      invFun := fun p => q⁻¹ * p
      left_inv := fun p' => by simp
      right_inv := fun p => by simp }
  refine Fintype.sum_equiv e _ _ ?_
  intro p'
  change (if (∀ i, s (p' i) ∈ A i) then (1 : ℝ≥0∞) else 0) =
    if (∀ i, t (q (p' i)) ∈ A i) then 1 else 0
  have hcond : (∀ i, t (q (p' i)) ∈ A i) ↔ (∀ i, s (p' i) ∈ A i) := by
    refine forall_congr' fun i => ?_
    rw [← mem_cellType_iff A, hq (p' i), mem_cellType_iff A]
  by_cases hc : (∀ i, s (p' i) ∈ A i)
  · have hc' : ∀ i, t (q (p' i)) ∈ A i := hcond.mpr hc
    simp [hc, hc']
  · have hc' : ¬ ∀ i, t (q (p' i)) ∈ A i := fun h => hc (hcond.mp h)
    simp [hc, hc']

/-- The numbers of points of each cell type in a finite family. -/
private noncomputable def fiberCount (A : Fin n → Set S) (s : Fin n → S) : Finset (Fin n) → ℕ :=
  fun T => Fintype.card {k : Fin n // cellType A (s k) = T}

/-- The total mass of the factorial measure is `n!`. -/
private lemma factorialOfAtoms_univ_eq_factorial (s : Fin n → S) :
    Measure.factorialOfAtoms s n Set.univ = (n.factorial : ℝ≥0∞) := by
  rw [factorialOfAtoms_eq_sum_perm, Measure.finsetSum_apply]
  simp [Fintype.card_perm]

/-- The factorial measure of a box depends measurably on the empirical measure, through the cell
fiber counts. -/
private lemma measurable_factorialOfAtoms_pi (A : Fin n → Set S) (hA : ∀ i, MeasurableSet (A i)) :
    Measurable[MeasurableSpace.comap (fun s : Fin n → S => ∑ k, Measure.dirac (s k)) inferInstance]
      (fun s => Measure.factorialOfAtoms s n (Set.univ.pi A)) := by
  have hμ : Measurable[MeasurableSpace.comap (fun s : Fin n → S => ∑ k, Measure.dirac (s k)) inferInstance]
      (fun s : Fin n → S => ∑ k, Measure.dirac (s k)) := comap_measurable _
  have hcoord : ∀ T : Finset (Fin n),
      Measurable[MeasurableSpace.comap (fun s : Fin n → S => ∑ k, Measure.dirac (s k)) inferInstance]
        (fun s => fiberCount A s T) := by
    intro T
    refine @measurable_to_countable' ℕ (Fin n → S) _ _
      (MeasurableSpace.comap (fun s : Fin n → S => ∑ k, Measure.dirac (s k)) inferInstance)
      (fun s => fiberCount A s T) ?_
    intro m
    have hpre : (fun s : Fin n → S => fiberCount A s T) ⁻¹' {m} =
        (fun s : Fin n → S => (∑ k, Measure.dirac (s k)) (cell A T)) ⁻¹' {(m : ℝ≥0∞)} := by
      ext s
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [sum_dirac_apply_cell A hA s T]
      norm_cast
    rw [hpre]
    exact (Measure.measurable_coe (measurableSet_cell A hA T)).comp hμ (measurableSet_singleton (m : ℝ≥0∞))
  have hN : Measurable[MeasurableSpace.comap (fun s : Fin n → S => ∑ k, Measure.dirac (s k)) inferInstance]
      (fiberCount A) := by
    exact (@measurable_pi_iff (Fin n → S) (Finset (Fin n)) (fun _ => ℕ)
      (MeasurableSpace.comap (fun s : Fin n → S => ∑ k, Measure.dirac (s k)) inferInstance) _
      (fiberCount A)).mpr hcoord
  have hfactor : Function.FactorsThrough
      (fun s : Fin n → S => Measure.factorialOfAtoms s n (Set.univ.pi A)) (fiberCount A) := by
    intro s t hst
    exact factorialOfAtoms_pi_eq_of_fiber_card_eq A hA (fun T => congr_fun hst T)
  obtain ⟨Φ, hΦ⟩ := (Function.factorsThrough_iff _).mp hfactor
  rw [hΦ]
  exact Measurable.of_discrete.comp hN

omit [MeasurableSpace S] in
/-- A square cylinder is a box in which the coordinates outside a finite set are unconstrained. -/
private lemma squareCylinder_eq_pi_univ {u : Finset (Fin n)} {t : Fin n → Set S} :
    (u : Set (Fin n)).pi t =
      Set.univ.pi (fun i => if i ∈ u then t i else Set.univ) := by
  ext x
  constructor
  · intro h
    simp only [Set.mem_pi, Set.mem_univ, true_implies] at h ⊢
    intro i
    by_cases hi : i ∈ u
    · simpa [hi] using h i hi
    · simp [hi]
  · intro h
    simp only [Set.mem_pi, Set.mem_univ, true_implies] at h ⊢
    intro i hi
    have hhi : i ∈ u := hi
    have := h i
    have hset : (if i ∈ u then t i else Set.univ) = t i := by simp [hhi]
    rwa [hset] at this

/-- The factorial measure of a square cylinder is measurable for the σ-field generated by the
empirical measure. -/
private lemma measurable_factorialOfAtoms_squareCylinder
    (u : Finset (Fin n)) (t : Fin n → Set S) (ht : ∀ i, MeasurableSet (t i)) :
    Measurable[MeasurableSpace.comap (fun s : Fin n → S => ∑ k, Measure.dirac (s k)) inferInstance]
      (fun s => Measure.factorialOfAtoms s n ((u : Set (Fin n)).pi t)) := by
  let B : Fin n → Set S := fun i => if i ∈ u then t i else Set.univ
  have hB : ∀ i, MeasurableSet (B i) := fun i => by
    by_cases hi : i ∈ u <;> simp [B, hi, ht i]
  have hbox : (u : Set (Fin n)).pi t = Set.univ.pi B := squareCylinder_eq_pi_univ
  rw [hbox]
  exact measurable_factorialOfAtoms_pi B hB

end FiniteAtoms

/-- [kallenberg2021], before Lemma 27.5: the factorial measure `μ^(n)` depends measurably on
`μ = ∑ k, δ_{s k}`, as a function of the family `s`, and only on `μ`, not on the order of the
points. -/
theorem measurable_factorialOfAtoms_comap_sum_dirac {S : Type*} [MeasurableSpace S] (n : ℕ) :
    Measurable[MeasurableSpace.comap (fun s : Fin n → S => ∑ k, Measure.dirac (s k)) inferInstance]
        (fun s : Fin n → S => Measure.factorialOfAtoms s n) ∧
      ∀ s t : Fin n → S, (∑ k, Measure.dirac (s k)) = (∑ k, Measure.dirac (t k)) →
        Measure.factorialOfAtoms s n = Measure.factorialOfAtoms t n := by
  have hfin : ∀ s : Fin n → S, IsFiniteMeasure (Measure.factorialOfAtoms s n) := fun s => by
    rw [factorialOfAtoms_eq_sum_perm]
    infer_instance
  have hmeas : Measurable[MeasurableSpace.comap (fun s : Fin n → S => ∑ k, Measure.dirac (s k)) inferInstance]
      (fun s : Fin n → S => Measure.factorialOfAtoms s n) := by
    refine @Measurable.measure_of_isPiSystem (Fin n → S) (Fin n → S)
      (MeasurableSpace.comap (fun s : Fin n → S => ∑ k, Measure.dirac (s k)) inferInstance)
      inferInstance (fun s : Fin n → S => Measure.factorialOfAtoms s n) hfin
      (squareCylinders fun _ : Fin n => {s : Set S | MeasurableSet s})
      generateFrom_squareCylinders.symm
      (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) fun _ => MeasurableSet.univ)
      ?_ ?_
    · rintro B ⟨u, t, ht, rfl⟩
      simp only [Set.mem_univ_pi, Set.mem_ofPred_eq] at ht
      exact measurable_factorialOfAtoms_squareCylinder (n := n) (S := S) u t ht
    · have hconst : (fun s : Fin n → S => Measure.factorialOfAtoms s n Set.univ) =
          fun _ => (n.factorial : ℝ≥0∞) := by
        funext s
        exact factorialOfAtoms_univ_eq_factorial s
      rw [hconst]
      exact measurable_const
  refine ⟨hmeas, fun s t hst => ?_⟩
  refine @ext_of_generate_finite (Fin n → S) inferInstance
    (Measure.factorialOfAtoms s n) (Measure.factorialOfAtoms t n)
    (squareCylinders fun _ : Fin n => {s : Set S | MeasurableSet s})
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) fun _ => MeasurableSet.univ)
    (hfin s) ?_ ?_
  · rintro B ⟨u, t, ht, rfl⟩
    simp only [Set.mem_univ_pi, Set.mem_ofPred_eq] at ht
    have hA : ∀ i, MeasurableSet (if i ∈ u then t i else Set.univ) := fun i => by
      by_cases hi : i ∈ u <;> simp [hi, ht i]
    have hbox : (u : Set (Fin n)).pi t = Set.univ.pi (fun i => if i ∈ u then t i else Set.univ) :=
      squareCylinder_eq_pi_univ
    rw [hbox]
    exact factorialOfAtoms_pi_eq_of_fiber_card_eq _ hA
      (fun T => fiber_card_eq_of_sum_dirac_eq _ hA hst T)
  · exact (factorialOfAtoms_univ_eq_factorial s).trans (factorialOfAtoms_univ_eq_factorial t).symm

section ConditionalLawHelpers

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {n : ℕ}

/-- Integrating an indicator of a preimage over a set gives the measure of the intersection. -/
private lemma setLIntegral_indicator_preimage {T : Type*} [MeasurableSpace T] {P : Measure Ω}
    {f : Ω → T} (hf : Measurable f) {B : Set T} (hB : MeasurableSet B) (G : Set Ω) :
    ∫⁻ ω in G, (f ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P = P (G ∩ f ⁻¹' B) := by
  rw [setLIntegral_indicator (hf hB), setLIntegral_one, Set.inter_comm]

/-- The integral over `G` of the mass of `B` under the normalized factorial measure of `ξ` is the
mean over the permutations `π` of the measures of `G ∩ {ξ ∘ π ∈ B}`. -/
private lemma setLIntegral_factorialOfAtoms_apply {P : Measure Ω} {ξ : Fin n → Ω → S}
    (hξ : ∀ k, Measurable (ξ k)) {B : Set (Fin n → S)} (hB : MeasurableSet B) (G : Set Ω) :
    ∫⁻ ω in G, ((n.factorial : ℝ≥0∞)⁻¹ • Measure.factorialOfAtoms (fun k => ξ k ω) n) B ∂P =
      (n.factorial : ℝ≥0∞)⁻¹ *
        ∑ π : Equiv.Perm (Fin n), P (G ∩ (fun ω k => ξ (π k) ω) ⁻¹' B) := by
  classical
  have h0 : (n.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hνB : ∀ ω, ((n.factorial : ℝ≥0∞)⁻¹ • Measure.factorialOfAtoms (fun k => ξ k ω) n) B =
      (n.factorial : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin n),
        ((fun ω k => ξ (π k) ω) ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    intro ω
    rw [Measure.smul_apply, smul_eq_mul, factorialOfAtoms_eq_sum_perm, Measure.finsetSum_apply]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Measure.dirac_apply' _ hB]
    by_cases h : (fun k => ξ k ω) ∘ π ∈ B
    · have h' : (fun ω k => ξ (π k) ω) ω ∈ B := h
      simp [Set.indicator, h, h']
    · have h' : (fun ω k => ξ (π k) ω) ω ∉ B := h
      simp [Set.indicator, h, h']
  simp_rw [hνB]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr h0)]
  congr 1
  rw [lintegral_finsetSum]
  · refine Finset.sum_congr rfl fun π _ => ?_
    exact setLIntegral_indicator_preimage (measurable_pi_iff.mpr fun k => hξ (π k)) hB G
  · intro π _
    exact measurable_const.indicator ((measurable_pi_iff.mpr fun k => hξ (π k)) hB)

/-- The normalized factorial measure of a family of `n` points is a probability measure. -/
private lemma isProbabilityMeasure_factorialOfAtoms_smul (s : Fin n → S) :
    IsProbabilityMeasure ((n.factorial : ℝ≥0∞)⁻¹ • Measure.factorialOfAtoms s n) := by
  refine ⟨?_⟩
  rw [Measure.smul_apply, smul_eq_mul, factorialOfAtoms_univ_eq_factorial]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (ENNReal.natCast_ne_top _)

/-- The normalized factorial measure depends measurably on the empirical measure. -/
private lemma measurable_factorialOfAtoms_smul_comap :
    Measurable[MeasurableSpace.comap (fun s : Fin n → S => ∑ k, Measure.dirac (s k)) inferInstance]
      (fun s => (n.factorial : ℝ≥0∞)⁻¹ • Measure.factorialOfAtoms s n) :=
  (Kallenberg.Internal.PointProcesses.measurable_smul_measure _).comp (measurable_factorialOfAtoms_comap_sum_dirac n).1

omit [MeasurableSpace Ω] in
/-- For a finite family `ξ`, the normalized factorial measure is measurable for the σ-field
generated by `∑ k, δ_{ξ k}`. -/
private lemma measurable_factorialOfAtoms_smul_comap_comp {ξ : Fin n → Ω → S} :
    Measurable[MeasurableSpace.comap (fun ω : Ω => ∑ k, Measure.dirac (ξ k ω)) inferInstance]
      (fun ω => (n.factorial : ℝ≥0∞)⁻¹ • Measure.factorialOfAtoms (fun k => ξ k ω) n) := by
  let F : (Fin n → S) → Measure S := fun s => ∑ k, Measure.dirac (s k)
  let Y : Ω → Fin n → S := fun ω k => ξ k ω
  have hfact : Measurable[MeasurableSpace.comap F inferInstance]
      (fun s : Fin n → S => (n.factorial : ℝ≥0∞)⁻¹ • Measure.factorialOfAtoms s n) :=
    measurable_factorialOfAtoms_smul_comap
  have hY : @Measurable Ω (Fin n → S) ((MeasurableSpace.comap F inferInstance).comap Y)
      (MeasurableSpace.comap F inferInstance) Y :=
    comap_measurable (m := MeasurableSpace.comap F inferInstance) Y
  have hcomp := hfact.comp hY
  have hdom : (MeasurableSpace.comap F inferInstance).comap Y =
      MeasurableSpace.comap (fun ω : Ω => ∑ k, Measure.dirac (ξ k ω)) inferInstance := by
    rw [MeasurableSpace.comap_comp]
    rfl
  rw [hdom] at hcomp
  exact hcomp

end ConditionalLawHelpers

section FiniteExchangeable

variable {Ω S : Type*} [m : MeasurableSpace Ω] [MeasurableSpace S] {n : ℕ}
variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- Step for [kallenberg2021], Lemma 27.5: an exchangeable family has the normalized factorial
measure as its conditional law given the empirical measure. -/
private lemma hasConditionalLaw_of_isExchangeable_finite {ξ : Fin n → Ω → S}
    (hξ : ∀ k, Measurable (ξ k)) (hEx : IsExchangeable ξ P) :
    HasConditionalLaw (MeasurableSpace.comap (fun ω : Ω => ∑ k, Measure.dirac (ξ k ω)) inferInstance)
      (fun ω k => ξ k ω)
      (fun ω => (n.factorial : ℝ≥0∞)⁻¹ • Measure.factorialOfAtoms (fun k => ξ k ω) n) P := by
  classical
  let Y : Ω → Fin n → S := fun ω k => ξ k ω
  let F : (Fin n → S) → Measure S := fun s => ∑ k, Measure.dirac (s k)
  let η : Ω → Measure S := fun ω => F (Y ω)
  let ν : Ω → Measure (Fin n → S) :=
    fun ω => (n.factorial : ℝ≥0∞)⁻¹ • Measure.factorialOfAtoms (Y ω) n
  have hY : Measurable Y := measurable_pi_iff.mpr hξ
  have hF : Measurable F := Kallenberg.Internal.Measure.measurable_sum_dirac n
  have hη : Measurable η := hF.comp hY
  have hν : Measurable[MeasurableSpace.comap η inferInstance] ν := by
    simpa [ν, Y, η, F] using
      (measurable_factorialOfAtoms_smul_comap_comp (Ω := Ω) (S := S) (n := n) (ξ := ξ))
  have hν1 : ∀ᵐ ω ∂P, IsProbabilityMeasure (ν ω) :=
    Eventually.of_forall fun ω => isProbabilityMeasure_factorialOfAtoms_smul (Y ω)
  change HasConditionalLaw (MeasurableSpace.comap η inferInstance) Y ν P
  rw [hasConditionalLaw_iff_measure_inter_eq (𝓖 := MeasurableSpace.comap η inferInstance) (m := m) (P := P)
    hη.comap_le hY.aemeasurable hν hν1]
  intro B hB G hG
  rcases MeasurableSpace.measurableSet_comap.mp hG with ⟨D, hD, hDG⟩
  have hHs : MeasurableSet (F ⁻¹' D) := hF hD
  have hG_eq : G = Y ⁻¹' (F ⁻¹' D) := by
    rw [← hDG]
    rfl
  have hterm : ∀ π : Equiv.Perm (Fin n),
      P (G ∩ (fun ω k => ξ (π k) ω) ⁻¹' B) = P (G ∩ Y ⁻¹' B) := by
    intro π
    let Yp : Ω → Fin n → S := fun ω k => ξ (π k) ω
    have hYp : Measurable Yp := measurable_pi_iff.mpr fun k => hξ (π k)
    have hdist : IdentDistrib Yp Y P P := (isExchangeable_iff_forall_perm.mp hEx) π
    have hGp : G = Yp ⁻¹' (F ⁻¹' D) := by
      rw [hG_eq]
      ext ω
      simp only [Set.mem_preimage]
      dsimp [F, Yp, Y]
      rw [Equiv.sum_comp π fun k => Measure.dirac (ξ k ω)]
    calc
      P (G ∩ Yp ⁻¹' B) = P (Yp ⁻¹' (F ⁻¹' D) ∩ Yp ⁻¹' B) := by rw [hGp]
      _ = P (Yp ⁻¹' ((F ⁻¹' D) ∩ B)) := by rw [Set.preimage_inter]
      _ = (P.map Yp) ((F ⁻¹' D) ∩ B) := by
            rw [Measure.map_apply_of_aemeasurable hYp.aemeasurable (hHs.inter hB)]
      _ = (P.map Y) ((F ⁻¹' D) ∩ B) := by rw [hdist.map_eq]
      _ = P (Y ⁻¹' ((F ⁻¹' D) ∩ B)) := by
            rw [Measure.map_apply_of_aemeasurable hY.aemeasurable (hHs.inter hB)]
      _ = P (Y ⁻¹' (F ⁻¹' D) ∩ Y ⁻¹' B) := by rw [Set.preimage_inter]
      _ = P (G ∩ Y ⁻¹' B) := by rw [hG_eq]
  have h0 : (n.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have ht : (n.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hsum : (∑ π : Equiv.Perm (Fin n),
        P (G ∩ (fun ω k => ξ (π k) ω) ⁻¹' B)) =
      (n.factorial : ℝ≥0∞) * P (G ∩ Y ⁻¹' B) := by
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm]
    simp [nsmul_eq_mul]
  have hint : ∫⁻ ω in G, ν ω B ∂P =
      (n.factorial : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin n),
        P (G ∩ (fun ω k => ξ (π k) ω) ⁻¹' B) := by
    simpa [ν, Y] using setLIntegral_factorialOfAtoms_apply (P := P) hξ hB G
  rw [hint, hsum, ← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul]

/-- Step for [kallenberg2021], Lemma 27.5, the converse: the normalized factorial measure as
conditional law given the empirical measure implies exchangeability. -/
private lemma isExchangeable_of_hasConditionalLaw_finite {ξ : Fin n → Ω → S}
    (hξ : ∀ k, Measurable (ξ k))
    (hCL : HasConditionalLaw (MeasurableSpace.comap (fun ω : Ω => ∑ k, Measure.dirac (ξ k ω)) inferInstance)
      (fun ω k => ξ k ω)
      (fun ω => (n.factorial : ℝ≥0∞)⁻¹ • Measure.factorialOfAtoms (fun k => ξ k ω) n) P) :
    IsExchangeable ξ P := by
  classical
  let Y : Ω → Fin n → S := fun ω k => ξ k ω
  let F : (Fin n → S) → Measure S := fun s => ∑ k, Measure.dirac (s k)
  let η : Ω → Measure S := fun ω => F (Y ω)
  let ν : Ω → Measure (Fin n → S) :=
    fun ω => (n.factorial : ℝ≥0∞)⁻¹ • Measure.factorialOfAtoms (Y ω) n
  have hY : Measurable Y := measurable_pi_iff.mpr hξ
  have hF : Measurable F := Kallenberg.Internal.Measure.measurable_sum_dirac n
  have hη : Measurable η := hF.comp hY
  have hν : Measurable[MeasurableSpace.comap η inferInstance] ν := by
    simpa [ν, Y, η, F] using
      (measurable_factorialOfAtoms_smul_comap_comp (Ω := Ω) (S := S) (n := n) (ξ := ξ))
  have hν1 : ∀ᵐ ω ∂P, IsProbabilityMeasure (ν ω) :=
    Eventually.of_forall fun ω => isProbabilityMeasure_factorialOfAtoms_smul (Y ω)
  change HasConditionalLaw (MeasurableSpace.comap η inferInstance) Y ν P at hCL
  have hInt := (hasConditionalLaw_iff_measure_inter_eq (𝓖 := MeasurableSpace.comap η inferInstance) (m := m) (P := P)
    hη.comap_le hY.aemeasurable hν hν1).mp hCL
  have hTot : ∀ B : Set (Fin n → S), MeasurableSet B →
      P (Y ⁻¹' B) = (n.factorial : ℝ≥0∞)⁻¹ *
        ∑ π : Equiv.Perm (Fin n), P ((fun ω k => ξ (π k) ω) ⁻¹' B) := by
    intro B hB
    have h1 := hInt B hB Set.univ MeasurableSet.univ
    have hright : ∫⁻ ω in Set.univ, ν ω B ∂P =
        (n.factorial : ℝ≥0∞)⁻¹ *
          ∑ π : Equiv.Perm (Fin n), P (Set.univ ∩ (fun ω k => ξ (π k) ω) ⁻¹' B) := by
      simpa [ν, Y] using setLIntegral_factorialOfAtoms_apply (P := P) hξ hB Set.univ
    rw [hright] at h1
    simpa using h1
  have hInv : ∀ (π : Equiv.Perm (Fin n)) (B : Set (Fin n → S)), MeasurableSet B →
      P ((fun ω k => ξ (π k) ω) ⁻¹' B) = P (Y ⁻¹' B) := by
    intro π B hB
    let coordπ : (Fin n → S) → (Fin n → S) := fun x i => x (π i)
    have hcoordπ : Measurable coordπ := measurable_pi_iff.mpr fun i => measurable_pi_apply (π i)
    let C : Set (Fin n → S) := coordπ ⁻¹' B
    have hC : MeasurableSet C := hcoordπ hB
    have hYpiC : (fun ω k => ξ (π k) ω) ⁻¹' B = Y ⁻¹' C := by
      ext ω
      simp [C, coordπ, Y]
    have hqC : ∀ q : Equiv.Perm (Fin n),
        (fun ω k => ξ (q k) ω) ⁻¹' C =
          (fun ω k => ξ ((q * π) k) ω) ⁻¹' B := by
      intro q
      ext ω
      simp [C, coordπ, Equiv.Perm.mul_apply]
    have hsum_eq : (∑ q : Equiv.Perm (Fin n), P ((fun ω k => ξ (q k) ω) ⁻¹' C)) =
        ∑ q : Equiv.Perm (Fin n), P ((fun ω k => ξ (q k) ω) ⁻¹' B) := by
      simp_rw [hqC]
      exact Equiv.sum_comp (Equiv.mulRight π)
        (fun q : Equiv.Perm (Fin n) => P ((fun ω k => ξ (q k) ω) ⁻¹' B))
    calc
      P ((fun ω k => ξ (π k) ω) ⁻¹' B) = P (Y ⁻¹' C) := by rw [hYpiC]
      _ = (n.factorial : ℝ≥0∞)⁻¹ *
            ∑ q : Equiv.Perm (Fin n), P ((fun ω k => ξ (q k) ω) ⁻¹' C) := hTot C hC
      _ = (n.factorial : ℝ≥0∞)⁻¹ *
            ∑ q : Equiv.Perm (Fin n), P ((fun ω k => ξ (q k) ω) ⁻¹' B) := by rw [hsum_eq]
      _ = P (Y ⁻¹' B) := (hTot B hB).symm
  rw [isExchangeable_iff_forall_perm]
  intro π
  refine ⟨(measurable_pi_iff.mpr fun k => hξ (π k)).aemeasurable, hY.aemeasurable, ?_⟩
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply (measurable_pi_iff.mpr fun k => hξ (π k)) hB, Measure.map_apply hY hB]
  exact hInv π B hB

end FiniteExchangeable

/-- [kallenberg2021], Lemma 27.5: a finite sequence is exchangeable iff its conditional law given
its empirical measure is the normalized factorial measure. -/
theorem isExchangeable_iff_hasConditionalLaw_factorialOfAtoms {S : Type*} [MeasurableSpace S] {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {ξ : Fin n → Ω → S}
    (hξ : ∀ k, Measurable (ξ k)) :
    IsExchangeable ξ P ↔
      HasConditionalLaw (MeasurableSpace.comap (fun ω ↦ ∑ k, Measure.dirac (ξ k ω)) inferInstance)
        (fun ω k ↦ ξ k ω)
        (fun ω ↦ (n.factorial : ℝ≥0∞)⁻¹ • Measure.factorialOfAtoms (fun k ↦ ξ k ω) n) P := by
  constructor
  · exact hasConditionalLaw_of_isExchangeable_finite hξ
  · exact isExchangeable_of_hasConditionalLaw_finite hξ

end Kallenberg.Internal.Exchangeability
