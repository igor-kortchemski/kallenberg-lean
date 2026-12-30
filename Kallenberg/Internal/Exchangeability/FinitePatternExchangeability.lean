/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Finset.Sort

/-! # Auxiliary results: Reduction to finite patterns

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.SymmetriesInLaw`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Kallenberg.Internal.Exchangeability

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ι κ S : Type*} [MeasurableSpace S]

/-- Two a.e. measurable families with the same laws on every finite set of indices have the same
law, for a finite measure. -/
theorem identDistrib_pi_of_forall_finset [IsFiniteMeasure P] {X Y : ι → Ω → S}
    (hX : AEMeasurable (fun ω i ↦ X i ω) P) (hY : AEMeasurable (fun ω i ↦ Y i ω) P)
    (h : ∀ I : Finset ι, IdentDistrib (fun ω (i : I) ↦ X i ω) (fun ω (i : I) ↦ Y i ω) P P) :
    IdentDistrib (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P P := by
  rw [identDistrib_iff_forall_finset_identDistrib hX hY]
  intro I
  simpa [Finset.restrict_def] using h I

private lemma exists_perm_agree_on_finset_of_finite_support (π : Equiv.Perm ι) (I : Finset ι) :
    ∃ σ : Equiv.Perm ι, {i | σ i ≠ i}.Finite ∧ ∀ i ∈ I, σ i = π i := by
  classical
  let J : Finset ι := I ∪ I.image π
  let f : I → J := fun x => ⟨x.1, by simp [J]⟩
  let g : I → J := fun x => ⟨π x.1, by simp [J]⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : J => (z : ι)) h)
  have hg : Function.Injective g := by
    intro x y h
    have h' : π x.1 = π y.1 := congrArg (fun z : J => (z : ι)) h
    exact Subtype.ext (π.injective h')
  obtain ⟨σJ, hσJ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  let σ : Equiv.Perm ι := Equiv.Perm.ofSubtype (p := fun i => i ∈ J) σJ
  refine ⟨σ, ?_, ?_⟩
  · refine (J.finite_toSet).subset ?_
    intro i hi
    by_contra hiJ
    have hfix : σ i = i := Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun i => i ∈ J) σJ hiJ
    exact hi (by rw [hfix])
  · intro i hi
    have hiJ : i ∈ J := by simp [J, hi]
    have hσ : σ i = σJ ⟨i, hiJ⟩ :=
      Equiv.Perm.ofSubtype_apply_of_mem (p := fun i => i ∈ J) σJ hiJ
    rw [hσ]
    have hval := congrArg (fun z : J => (z : ι)) (hσJ ⟨i, hi⟩)
    simpa [f, g] using hval

/-- The finite-measure form of `isExchangeable_iff_forall_finite_support`: it suffices to test the
permutations that move finitely many indices. -/
theorem isExchangeable_iff_forall_finite_support_of_isFiniteMeasure [IsFiniteMeasure P]
    {X : ι → Ω → S} (hX : AEMeasurable (fun ω i ↦ X i ω) P) :
    IsExchangeable X P ↔
      ∀ π : Equiv.Perm ι, {i | π i ≠ i}.Finite →
        IdentDistrib (fun ω i ↦ X (π i) ω) (fun ω i ↦ X i ω) P P := by
  constructor
  · intro hEx π _
    simpa using hEx π ⟨π, rfl⟩ (Equiv.refl ι) ⟨Equiv.refl ι, rfl⟩
  · intro hπ
    have hperm : ∀ π : Equiv.Perm ι,
        IdentDistrib (fun ω i ↦ X (π i) ω) (fun ω i ↦ X i ω) P P := by
      intro π
      have hcomp : Measurable (fun (s : ι → S) (i : ι) ↦ s (π i)) := by
        rw [measurable_pi_iff]
        intro i
        exact measurable_pi_apply (π i)
      have hXπ : AEMeasurable (fun ω i ↦ X (π i) ω) P := by
        have := hcomp.comp_aemeasurable hX
        simpa [Function.comp_def] using this
      refine identDistrib_pi_of_forall_finset hXπ hX ?_
      intro I
      obtain ⟨σ, hσfin, hσ⟩ := exists_perm_agree_on_finset_of_finite_support π I
      have hdist : IdentDistrib (fun ω i ↦ X (σ i) ω) (fun ω i ↦ X i ω) P P :=
        hπ σ hσfin
      have hres := hdist.comp (Finset.measurable_restrict (X := fun _ : ι ↦ S) I)
      have hres' : IdentDistrib (fun ω (i : I) ↦ X (σ i) ω)
          (fun ω (i : I) ↦ X i ω) P P := by
        simpa [Function.comp_def, Finset.restrict_def] using hres
      have hfun : (fun ω (i : I) ↦ X (σ i) ω) = (fun ω (i : I) ↦ X (π i) ω) := by
        funext ω i
        rw [hσ i.1 i.2]
      rw [← hfun]
      exact hres'
    intro f hf g hg
    rcases hf with ⟨π, rfl⟩
    rcases hg with ⟨τ, rfl⟩
    exact (hperm π).trans (hperm τ).symm

/-- The finite-measure form of `isExchangeable_iff_forall_injective`: exchangeability is checked
on the finite subfamilies with distinct indices. -/
theorem isExchangeable_iff_forall_injective_of_isFiniteMeasure [IsFiniteMeasure P]
    {X : ι → Ω → S} (hX : ∀ i, Measurable (X i)) :
    IsExchangeable X P ↔ ∀ n : ℕ, IsInvariantInLaw X {k : Fin n → ι | Function.Injective k} P := by
  constructor
  · intro hEx n k hk k' hk'
    let ke : Fin n ↪ ι := ⟨k, hk⟩
    let ke' : Fin n ↪ ι := ⟨k', hk'⟩
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_smul_eq_embedding ke ke'
    have hdist : IdentDistrib (fun ω i ↦ X (σ i) ω) (fun ω i ↦ X i ω) P P := by
      simpa using hEx σ ⟨σ, rfl⟩ (Equiv.refl ι) ⟨Equiv.refl ι, rfl⟩
    have hu : Measurable (fun (s : ι → S) (j : Fin n) ↦ s (k j)) := by
      rw [measurable_pi_iff]
      intro j
      exact measurable_pi_apply (k j)
    have hcomp := hdist.comp hu
    have hfun : (fun ω (j : Fin n) ↦ X (σ (k j)) ω) =
        (fun ω (j : Fin n) ↦ X (k' j) ω) := by
      funext ω j
      have hσj : σ (k j) = k' j := by
        have := congrArg (fun e : Fin n ↪ ι => e j) hσ
        simpa [ke, ke', Function.Embedding.smul_apply] using this
      rw [hσj]
    have hcomp' : IdentDistrib (fun ω (j : Fin n) ↦ X (k' j) ω)
        (fun ω (j : Fin n) ↦ X (k j) ω) P P := by
      rw [← hfun]
      simpa [Function.comp_def] using hcomp
    exact hcomp'.symm
  · intro h
    have hperm : ∀ π : Equiv.Perm ι,
        IdentDistrib (fun ω i ↦ X (π i) ω) (fun ω i ↦ X i ω) P P := by
      intro π
      have hmeasX : Measurable (fun ω i ↦ X i ω) := measurable_pi_iff.mpr hX
      have hmeasXπ : Measurable (fun ω i ↦ X (π i) ω) := by
        rw [measurable_pi_iff]
        intro i
        exact hX (π i)
      refine identDistrib_pi_of_forall_finset hmeasXπ.aemeasurable hmeasX.aemeasurable ?_
      intro I
      let n := Fintype.card I
      let e : I ≃ Fin n := Fintype.equivFin I
      let k : Fin n → ι := fun j => ((e.symm j : I) : ι)
      have hk : Function.Injective k := by
        intro j1 j2 hj
        have h1 : e.symm j1 = e.symm j2 := Subtype.ext hj
        exact e.symm.injective h1
      have hk' : Function.Injective (π ∘ k) := fun a b hj => hk (π.injective hj)
      have hdist : IdentDistrib (fun ω j ↦ X (k j) ω)
          (fun ω j ↦ X (π (k j)) ω) P P := h n k hk (π ∘ k) hk'
      have hsymm : IdentDistrib (fun ω j ↦ X (π (k j)) ω)
          (fun ω j ↦ X (k j) ω) P P := hdist.symm
      let u : (Fin n → S) → (I → S) := fun s i => s (e i)
      have hu : Measurable u := by
        rw [measurable_pi_iff]
        intro i
        exact measurable_pi_apply (e i)
      have hcomp := hsymm.comp hu
      have hke : ∀ i : I, k (e i) = (i : ι) := by
        intro i
        dsimp only [k]
        rw [e.symm_apply_apply]
      have hfun1 : (fun ω (i : I) ↦ X (π i) ω) =
          (fun ω (i : I) ↦ X (π (k (e i))) ω) := by
        funext ω i
        rw [hke i]
      have hfun2 : (fun ω (i : I) ↦ X i ω) =
          (fun ω (i : I) ↦ X (k (e i)) ω) := by
        funext ω i
        rw [hke i]
      rw [hfun1, hfun2]
      simpa [Function.comp_def, u] using hcomp
    intro f hf g hg
    rcases hf with ⟨π, rfl⟩
    rcases hg with ⟨τ, rfl⟩
    exact (hperm π).trans (hperm τ).symm

private lemma exists_strictMono_extend_fin (n : ℕ) (k : Fin n → ℕ) (hk : StrictMono k) :
    ∃ K : ℕ → ℕ, StrictMono K ∧ ∀ j : Fin n, K j = k j := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨id, fun a b hab => hab, fun j => Fin.elim0 j⟩
  · let m := n - 1
    have hm : m < n := Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.one_pos
    let c := k ⟨m, hm⟩
    let K : ℕ → ℕ := fun i => if hi : i < n then k ⟨i, hi⟩ else c + (i - m)
    have hK : StrictMono K := by
      intro a b hab
      by_cases ha : a < n <;> by_cases hb : b < n
      · simp [K, ha, hb]
        exact hk (show (⟨a, ha⟩ : Fin n) < ⟨b, hb⟩ from hab)
      · have h1 : k ⟨a, ha⟩ ≤ c := by
          apply hk.monotone
          exact Fin.le_def.mpr (Nat.le_sub_one_of_lt ha)
        have h2 : 0 < b - m := by omega
        simp [K, ha, hb]
        exact lt_of_le_of_lt h1 (Nat.lt_add_of_pos_right h2)
      · exfalso
        omega
      · simp [K, ha, hb]
        omega
    refine ⟨K, hK, ?_⟩
    intro j
    simp [K, j.2]

/-- The finite-measure form of `isContractable_iff_forall_strictMono`: contractability is
equivalent to invariance under all strictly monotone subsequences. -/
theorem isContractable_iff_forall_strictMono_of_isFiniteMeasure [IsFiniteMeasure P]
    {X : ℕ → Ω → S} :
    IsContractable X P ↔
      ∀ k : ℕ → ℕ, StrictMono k →
        IdentDistrib (fun ω i ↦ X (k i) ω) (fun ω i ↦ X i ω) P P := by
  constructor
  · intro hC k hk
    have hXi : ∀ i : ℕ, AEMeasurable (fun ω ↦ X i ω) P := by
      intro i
      let f : Fin 1 → ℕ := fun _ => i
      let g : Fin 1 → ℕ := fun _ => 0
      have hf : StrictMono f := Subsingleton.strictMono f
      have hg : StrictMono g := Subsingleton.strictMono g
      have hd := hC 1 f hf g hg
      simpa [f] using hd.aemeasurable_fst.eval (0 : Fin 1)
    have hX : AEMeasurable (fun (ω : Ω) (i : ℕ) ↦ X i ω) P := aemeasurable_pi_iff.mpr hXi
    have hXk : AEMeasurable (fun (ω : Ω) (i : ℕ) ↦ X (k i) ω) P :=
      aemeasurable_pi_iff.mpr (fun i => hXi (k i))
    refine identDistrib_pi_of_forall_finset hXk hX ?_
    intro I
    let m := I.card
    let j : Fin m → ℕ := I.orderEmbOfFin rfl
    let e : Fin m ≃o I := I.orderIsoOfFin rfl
    let j' : Fin m → ℕ := fun t => k (j t)
    have hj : StrictMono j := (I.orderEmbOfFin rfl).strictMono
    have hj' : StrictMono j' := hk.comp hj
    have hd : IdentDistrib (fun ω t ↦ X (j' t) ω) (fun ω t ↦ X (j t) ω) P P :=
      hC m j' hj' j hj
    let u : (Fin m → S) → (I → S) := fun s i => s (e.symm i)
    have hu : Measurable u := by
      rw [measurable_pi_iff]
      intro i
      exact measurable_pi_apply (e.symm i)
    have hcomp := hd.comp hu
    have hji : ∀ i : I, j (e.symm i) = (i : ℕ) := by
      intro i
      change (I.orderEmbOfFin rfl) (e.symm i) = (i : ℕ)
      rw [← Finset.coe_orderIsoOfFin_apply I rfl (e.symm i)]
      change ((e (e.symm i) : I) : ℕ) = (i : ℕ)
      rw [e.apply_symm_apply]
    have hfun1 : (fun ω (i : I) ↦ X (k i) ω) =
        (fun ω (i : I) ↦ X (j' (e.symm i)) ω) := by
      funext ω i
      dsimp only [j']
      rw [hji i]
    have hfun2 : (fun ω (i : I) ↦ X i ω) =
        (fun ω (i : I) ↦ X (j (e.symm i)) ω) := by
      funext ω i
      rw [hji i]
    rw [hfun1, hfun2]
    simpa [Function.comp_def, u] using hcomp
  · intro h n k hk k' hk'
    obtain ⟨K, hK, hKk⟩ := exists_strictMono_extend_fin n k hk
    obtain ⟨K', hK', hKk'⟩ := exists_strictMono_extend_fin n k' hk'
    have hd : IdentDistrib (fun ω i ↦ X (K i) ω) (fun ω i ↦ X i ω) P P := h K hK
    have hd' : IdentDistrib (fun ω i ↦ X (K' i) ω) (fun ω i ↦ X i ω) P P := h K' hK'
    let u : (ℕ → S) → (Fin n → S) := fun s j => s j
    have hu : Measurable u := by
      rw [measurable_pi_iff]
      intro j
      exact measurable_pi_apply (j : ℕ)
    have h1 : IdentDistrib (fun ω (j : Fin n) ↦ X (K j) ω)
        (fun ω (j : Fin n) ↦ X j ω) P P := by
      simpa [Function.comp_def, u] using hd.comp hu
    have h2 : IdentDistrib (fun ω (j : Fin n) ↦ X (K' j) ω)
        (fun ω (j : Fin n) ↦ X j ω) P P := by
      simpa [Function.comp_def, u] using hd'.comp hu
    have hfun1 : (fun ω (j : Fin n) ↦ X (K j) ω) =
        (fun ω (j : Fin n) ↦ X (k j) ω) := by
      funext ω j
      rw [hKk j]
    have hfun2 : (fun ω (j : Fin n) ↦ X (K' j) ω) =
        (fun ω (j : Fin n) ↦ X (k' j) ω) := by
      funext ω j
      rw [hKk' j]
    rw [hfun1] at h1
    rw [hfun2] at h2
    exact h1.trans h2.symm

/-- [kallenberg2021], formula (1) of Chapter 27: it is enough to consider the permutations that move
finitely many indices. The measure `P` must be finite, since the law of `X` is then determined by
its finite-dimensional marginals. -/
theorem isExchangeable_iff_forall_finite_support [IsProbabilityMeasure P] {X : ι → Ω → S}
    (hX : AEMeasurable (fun ω i ↦ X i ω) P) :
    IsExchangeable X P ↔
      ∀ π : Equiv.Perm ι, {i | π i ≠ i}.Finite →
        IdentDistrib (fun ω i ↦ X (π i) ω) (fun ω i ↦ X i ω) P P :=
  isExchangeable_iff_forall_finite_support_of_isFiniteMeasure hX

/-- Check of `IsExchangeable`, by finite patterns: all the subfamilies `(X (k 0), …, X (k (n - 1)))`
with distinct indices have the same law. Compare `IsContractable`. -/
theorem isExchangeable_iff_forall_injective [IsProbabilityMeasure P] {X : ι → Ω → S}
    (hX : ∀ i, Measurable (X i)) :
    IsExchangeable X P ↔ ∀ n : ℕ, IsInvariantInLaw X {k : Fin n → ι | Function.Injective k} P :=
  isExchangeable_iff_forall_injective_of_isFiniteMeasure hX

/-- Check of `IsContractable`, for sequences: every subsequence has the law of the sequence. This is
the definition of the book. -/
theorem isContractable_iff_forall_strictMono [IsProbabilityMeasure P] {X : ℕ → Ω → S} :
    IsContractable X P ↔
      ∀ k : ℕ → ℕ, StrictMono k →
        IdentDistrib (fun ω i ↦ X (k i) ω) (fun ω i ↦ X i ω) P P :=
  isContractable_iff_forall_strictMono_of_isFiniteMeasure

/-- Comparison of `IsExchangeable`, for infinite sequences, with `MeasurableSpace.permInvariants`:
if `X` is exchangeable, then it remains so on every event `{X ∈ B}` with `B` in the
permutation-invariant σ-field. Conversely `B = univ` gives the exchangeability. -/
theorem isExchangeable_iff_forall_measurableSet_permInvariants [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hX : ∀ i, Measurable (X i)) :
    IsExchangeable X P ↔ ∀ B, MeasurableSet[MeasurableSpace.permInvariants S] B →
      IsExchangeable X (P.restrict ((fun ω i ↦ X i ω) ⁻¹' B)) := by
  have hF : Measurable (fun (ω : Ω) (i : ℕ) ↦ X i ω) := measurable_pi_iff.mpr hX
  constructor
  · intro hEx B hB
    let A : Set Ω := (fun (ω : Ω) (i : ℕ) ↦ X i ω) ⁻¹' B
    have hFred : AEMeasurable (fun (ω : Ω) (i : ℕ) ↦ X i ω) (P.restrict A) :=
      hF.aemeasurable.mono_measure Measure.restrict_le_self
    rw [isExchangeable_iff_forall_finite_support_of_isFiniteMeasure (P := P.restrict A) hFred]
    intro π hπfin
    let g : Ω → ℕ → S := fun ω i ↦ X (π i) ω
    have hg : Measurable g := by
      rw [measurable_pi_iff]
      intro i
      exact hX (π i)
    have hπ : IdentDistrib g (fun ω i ↦ X i ω) P P :=
      (isExchangeable_iff_forall_finite_support_of_isFiniteMeasure (P := P) hF.aemeasurable).mp hEx π hπfin
    have hg_ae : AEMeasurable g (P.restrict A) :=
      hg.aemeasurable.mono_measure Measure.restrict_le_self
    refine ⟨hg_ae, hFred, Measure.ext fun C hC ↦ ?_⟩
    have hpreB : (fun s : ℕ → S ↦ s ∘ π) ⁻¹' B = B := hB.2 π hπfin
    have hg_preB : g ⁻¹' B = A := by
      have hcomp : g = (fun s : ℕ → S ↦ s ∘ π) ∘ (fun (ω : Ω) (i : ℕ) ↦ X i ω) := by
        funext ω i
        rfl
      rw [hcomp, Set.preimage_comp, hpreB]
    rw [Measure.map_apply_of_aemeasurable hg_ae hC, Measure.map_apply_of_aemeasurable hFred hC]
    calc
      (P.restrict A) (g ⁻¹' C) = P (g ⁻¹' C ∩ A) := Measure.restrict_apply (hg hC)
      _ = P (g ⁻¹' C ∩ g ⁻¹' B) := by rw [← hg_preB]
      _ = P (g ⁻¹' (C ∩ B)) := by rw [Set.preimage_inter]
      _ = (Measure.map g P) (C ∩ B) := by
        rw [Measure.map_apply_of_aemeasurable hg.aemeasurable (hC.inter hB.1)]
      _ = (Measure.map (fun ω i ↦ X i ω) P) (C ∩ B) := by rw [hπ.map_eq]
      _ = P ((fun ω i ↦ X i ω) ⁻¹' (C ∩ B)) := by
        rw [Measure.map_apply_of_aemeasurable hF.aemeasurable (hC.inter hB.1)]
      _ = P ((fun ω i ↦ X i ω) ⁻¹' C ∩ (fun ω i ↦ X i ω) ⁻¹' B) := by rw [Set.preimage_inter]
      _ = P ((fun ω i ↦ X i ω) ⁻¹' C ∩ A) := rfl
      _ = (P.restrict A) ((fun ω i ↦ X i ω) ⁻¹' C) :=
        (Measure.restrict_apply (hF hC)).symm
  · intro h
    simpa using h Set.univ MeasurableSet.univ

/-- A contractable sequence is stationary. -/
theorem isStationaryProcess_of_isContractable [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hX : IsContractable X P) : IsStationaryProcess X P := by
  intro t
  have h := (isContractable_iff_forall_strictMono.mp hX) (fun i => i + t)
    (fun a b hab => Nat.add_lt_add_right hab t)
  change IdentDistrib (fun (ω : Ω) (i : ℕ) ↦ X (i + t) ω)
    (fun (ω : Ω) (i : ℕ) ↦ X i ω) P P
  exact h

/-! ### A contractable non-exchangeable law on three variables -/

private def fin3Third (a b : Fin 3) : Fin 3 :=
  ⟨(a.val + 2 * b.val) % 3, Nat.mod_lt _ (by decide)⟩

private def symTriple (a b : Fin 3) : Fin 3 → ℝ :=
  fun i => if i = 0 then (a : ℝ) else if i = 1 then (b : ℝ) else (fin3Third a b : ℝ)

private noncomputable def symMeasure : Measure (Fin 3 → ℝ) :=
  (9 : ℝ≥0∞)⁻¹ • ∑ p : Fin 3 × Fin 3, Measure.dirac (symTriple p.1 p.2)

private lemma symTriple_apply_zero (a b : Fin 3) : symTriple a b 0 = (a : ℝ) := by
  simp [symTriple]

private lemma symTriple_apply_one (a b : Fin 3) : symTriple a b 1 = (b : ℝ) := by
  simp [symTriple]

private lemma symTriple_apply_two (a b : Fin 3) : symTriple a b 2 = (fin3Third a b : ℝ) := by
  simp [symTriple]

private lemma symTriple_injective :
    Function.Injective (fun p : Fin 3 × Fin 3 => symTriple p.1 p.2) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [symTriple_apply_zero] at h0
  simp only [symTriple_apply_one] at h1
  have ha : a = a' := Fin.ext (Nat.cast_injective h0)
  have hb : b = b' := Fin.ext (Nat.cast_injective h1)
  exact Prod.ext ha hb

private lemma isProbabilityMeasure_symMeasure : IsProbabilityMeasure symMeasure := by
  constructor
  rw [symMeasure, Measure.smul_apply, smul_eq_mul]
  have hsum : (∑ p : Fin 3 × Fin 3, Measure.dirac (symTriple p.1 p.2)) Set.univ = 9 := by
    simp [Finset.card_univ]
  rw [hsum]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma map_symMeasure {β : Type*} [MeasurableSpace β]
    (g : (Fin 3 → ℝ) → β) (hg : Measurable g) :
    Measure.map g symMeasure =
      (9 : ℝ≥0∞)⁻¹ • ∑ p : Fin 3 × Fin 3, Measure.dirac (g (symTriple p.1 p.2)) := by
  rw [symMeasure, Measure.map_smul (c := (9 : ℝ≥0∞)⁻¹) (f := g) (hf := hg.aemeasurable),
    Measure.map_finset_sum' hg.aemeasurable]
  simp_rw [Measure.map_dirac' hg]

private def fin3Sub (x y : Fin 3) : Fin 3 :=
  ⟨(x.val + 3 - y.val) % 3, Nat.mod_lt _ (by decide)⟩

private def fin3Mul2 (x : Fin 3) : Fin 3 :=
  ⟨(2 * x.val) % 3, Nat.mod_lt _ (by decide)⟩

private def equivPairZeroTwo : Fin 3 × Fin 3 ≃ Fin 3 × Fin 3 where
  toFun p := (p.1, fin3Third p.1 p.2)
  invFun q := (q.1, fin3Mul2 (fin3Sub q.2 q.1))
  left_inv := by
    rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> decide
  right_inv := by
    rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> decide

private def equivPairOneTwo : Fin 3 × Fin 3 ≃ Fin 3 × Fin 3 where
  toFun p := (p.2, fin3Third p.1 p.2)
  invFun q := (fin3Sub q.2 (fin3Mul2 q.1), q.1)
  left_inv := by
    rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> decide
  right_inv := by
    rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> decide

private def equivUnitTwo : Fin 3 × Fin 3 ≃ Fin 3 × Fin 3 where
  toFun p := (fin3Third p.1 p.2, p.2)
  invFun q := (fin3Sub q.1 (fin3Mul2 q.2), q.2)
  left_inv := by
    rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> decide
  right_inv := by
    rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> decide

private def pairVec (p : Fin 3 × Fin 3) : Fin 2 → ℝ :=
  fun j => if j = 0 then (p.1 : ℝ) else (p.2 : ℝ)

private def unitVec (a : Fin 3) : Fin 1 → ℝ := fun _ => (a : ℝ)

private noncomputable def uniformPair : Measure (Fin 2 → ℝ) :=
  (9 : ℝ≥0∞)⁻¹ • ∑ p : Fin 3 × Fin 3, Measure.dirac (pairVec p)

private noncomputable def uniformUnit : Measure (Fin 1 → ℝ) :=
  (9 : ℝ≥0∞)⁻¹ • ∑ p : Fin 3 × Fin 3, Measure.dirac (unitVec p.1)

private lemma measurable_coord (n : ℕ) (k : Fin n → Fin 3) :
    Measurable (fun (x : Fin 3 → ℝ) (j : Fin n) => x (k j)) := by
  rw [measurable_pi_iff]
  intro j
  exact measurable_pi_apply (k j)

private lemma strictMono_fin2_cases (k : Fin 2 → Fin 3) (hk : StrictMono k) :
    (k 0 = 0 ∧ k 1 = 1) ∨ (k 0 = 0 ∧ k 1 = 2) ∨ (k 0 = 1 ∧ k 1 = 2) := by
  have h01 : (k 0).val < (k 1).val := hk (show (0 : Fin 2) < 1 by decide)
  have h0 : (k 0).val < 3 := (k 0).isLt
  have h1 : (k 1).val < 3 := (k 1).isLt
  have hcases : ((k 0).val = 0 ∧ (k 1).val = 1) ∨
      ((k 0).val = 0 ∧ (k 1).val = 2) ∨ ((k 0).val = 1 ∧ (k 1).val = 2) := by omega
  rcases hcases with ⟨h0', h1'⟩ | ⟨h0', h1'⟩ | ⟨h0', h1'⟩
  · left; exact ⟨Fin.ext h0', Fin.ext h1'⟩
  · right; left; exact ⟨Fin.ext h0', Fin.ext h1'⟩
  · right; right; exact ⟨Fin.ext h0', Fin.ext h1'⟩

private lemma map_symMeasure_pair (k : Fin 2 → Fin 3) (hk : StrictMono k) :
    Measure.map (fun (x : Fin 3 → ℝ) (j : Fin 2) => x (k j)) symMeasure = uniformPair := by
  rw [map_symMeasure _ (measurable_coord 2 k)]
  have hsum : (∑ p : Fin 3 × Fin 3,
        Measure.dirac ((fun (x : Fin 3 → ℝ) (j : Fin 2) => x (k j)) (symTriple p.1 p.2))) =
      ∑ q : Fin 3 × Fin 3, Measure.dirac (pairVec q) := by
    rcases strictMono_fin2_cases k hk with ⟨hk0, hk1⟩ | ⟨hk0, hk1⟩ | ⟨hk0, hk1⟩
    · refine Fintype.sum_equiv (Equiv.refl (Fin 3 × Fin 3)) _ _ ?_
      rintro ⟨a, b⟩
      congr 1
      funext j
      fin_cases j <;> simp [symTriple, pairVec, hk0, hk1]
    · refine Fintype.sum_equiv equivPairZeroTwo _ _ ?_
      rintro ⟨a, b⟩
      congr 1
      funext j
      fin_cases j <;> simp [symTriple, pairVec, equivPairZeroTwo, hk0, hk1]
    · refine Fintype.sum_equiv equivPairOneTwo _ _ ?_
      rintro ⟨a, b⟩
      congr 1
      funext j
      fin_cases j <;> simp [symTriple, pairVec, equivPairOneTwo, hk0, hk1]
  rw [hsum, uniformPair]

private lemma sum_unit_coord (c : Fin 3) :
    (∑ p : Fin 3 × Fin 3, Measure.dirac (fun _ : Fin 1 => symTriple p.1 p.2 c)) =
      ∑ p : Fin 3 × Fin 3, Measure.dirac (unitVec p.1) := by
  fin_cases c
  · refine Finset.sum_congr rfl ?_
    rintro p _
    congr 1
  · refine Fintype.sum_equiv (Equiv.prodComm (Fin 3) (Fin 3)) _ _ ?_
    rintro ⟨a, b⟩
    congr 1
  · refine Fintype.sum_equiv equivUnitTwo _ _ ?_
    rintro ⟨a, b⟩
    congr 1

private lemma map_symMeasure_unit (k : Fin 1 → Fin 3) :
    Measure.map (fun (x : Fin 3 → ℝ) (j : Fin 1) => x (k j)) symMeasure = uniformUnit := by
  rw [map_symMeasure _ (measurable_coord 1 k)]
  have hsum : (∑ p : Fin 3 × Fin 3,
        Measure.dirac ((fun (x : Fin 3 → ℝ) (j : Fin 1) => x (k j)) (symTriple p.1 p.2))) =
      ∑ p : Fin 3 × Fin 3, Measure.dirac (fun _ : Fin 1 => symTriple p.1 p.2 (k 0)) := by
    refine Finset.sum_congr rfl ?_
    rintro p _
    congr 1
    funext j
    rw [Subsingleton.elim j (0 : Fin 1)]
  rw [hsum, sum_unit_coord (k 0), uniformUnit]

private lemma isContractable_symMeasure :
    IsContractable (fun (i : Fin 3) (x : Fin 3 → ℝ) ↦ x i) symMeasure := by
  intro n f hf g hg
  by_cases hn : n ≤ 3
  · interval_cases n
    · have hfg : f = g := by
        funext j
        exact Fin.elim0 j
      rw [hfg]
      exact IdentDistrib.refl (measurable_coord 0 g).aemeasurable
    · refine ⟨(measurable_coord 1 f).aemeasurable, (measurable_coord 1 g).aemeasurable, ?_⟩
      rw [map_symMeasure_unit f, map_symMeasure_unit g]
    · refine ⟨(measurable_coord 2 f).aemeasurable, (measurable_coord 2 g).aemeasurable, ?_⟩
      rw [map_symMeasure_pair f hf, map_symMeasure_pair g hg]
    · have hfid : f = id := hf.eq_id
      have hgid : g = id := hg.eq_id
      rw [hfid, hgid]
      exact IdentDistrib.refl (measurable_coord 3 id).aemeasurable
  · exfalso
    have hcard : n ≤ 3 := by
      simpa using Fintype.card_le_of_injective f hf.injective
    omega

private def swappedPoint : Fin 3 → ℝ :=
  fun i => if i = 0 then (1 : ℝ) else if i = 1 then (0 : ℝ) else (2 : ℝ)

private lemma symTriple_ne_swappedPoint (a b : Fin 3) : symTriple a b ≠ swappedPoint := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [symTriple_apply_zero] at h0
  simp only [symTriple_apply_one] at h1
  simp only [symTriple_apply_two] at h2
  simp only [swappedPoint, ↓reduceIte, Fin.reduceEq] at h0 h1 h2
  have ha_val : a.val = 1 := (Nat.cast_eq_one (R := ℝ)).mp h0
  have hb_val : b.val = 0 := (Nat.cast_eq_zero (R := ℝ)).mp h1
  have ha : a = 1 := Fin.ext ha_val
  have hb : b = 0 := Fin.ext hb_val
  rw [ha, hb] at h2
  norm_num [fin3Third] at h2

private lemma symMeasure_singleton_pair :
    symMeasure {symTriple 0 1} = (9 : ℝ≥0∞)⁻¹ := by
  rw [symMeasure, Measure.smul_apply, smul_eq_mul]
  have hsum : (∑ p : Fin 3 × Fin 3, Measure.dirac (symTriple p.1 p.2))
      {symTriple 0 1} = 1 := by
    rw [Measure.finsetSum_apply]
    simp only [Measure.dirac_apply, Set.indicator_apply, Set.mem_singleton_iff]
    rw [Finset.sum_eq_single (0, 1)]
    · simp
    · intro p _ hp
      rw [ite_eq_right]
      intro h
      exact hp (symTriple_injective h)
    · simp
  rw [hsum, mul_one]

private lemma symMeasure_singleton_swapped :
    symMeasure {swappedPoint} = 0 := by
  rw [symMeasure, Measure.smul_apply, smul_eq_mul]
  have hsum : (∑ p : Fin 3 × Fin 3, Measure.dirac (symTriple p.1 p.2))
      {swappedPoint} = 0 := by
    rw [Measure.finsetSum_apply]
    refine Finset.sum_eq_zero ?_
    intro p _
    simp only [Measure.dirac_apply, Set.indicator_apply, Set.mem_singleton_iff]
    rw [ite_eq_right]
    exact symTriple_ne_swappedPoint p.1 p.2
  rw [hsum, mul_zero]

private lemma fin3Third_zero_one : fin3Third 0 1 = 2 := by decide

private lemma preimage_swap_pair :
    (fun x : Fin 3 → ℝ => fun i : Fin 3 => x (Equiv.swap 0 1 i)) ⁻¹'
        {symTriple 0 1} = {swappedPoint} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    funext i
    fin_cases i
    · simpa [swappedPoint, symTriple, Equiv.swap_apply_right] using h1
    · simpa [swappedPoint, symTriple, Equiv.swap_apply_left] using h0
    · simpa [swappedPoint, symTriple, Equiv.swap_apply_of_ne_of_ne, fin3Third_zero_one] using h2
  · intro hx
    rw [hx]
    funext i
    fin_cases i <;>
      simp [swappedPoint, symTriple, Equiv.swap_apply_of_ne_of_ne, fin3Third_zero_one]

private lemma preimage_id_pair :
    (fun x : Fin 3 → ℝ => fun i : Fin 3 => x i) ⁻¹' {symTriple 0 1} = {symTriple 0 1} := by
  ext x
  simp

private lemma not_isExchangeable_symMeasure :
    ¬ IsExchangeable (fun (i : Fin 3) (x : Fin 3 → ℝ) ↦ x i) symMeasure := by
  intro hEx
  have hdist : IdentDistrib (fun (x : Fin 3 → ℝ) (i : Fin 3) => x (Equiv.swap 0 1 i))
      (fun (x : Fin 3 → ℝ) (i : Fin 3) => x i) symMeasure symMeasure := by
    simpa using hEx (Equiv.swap 0 1) ⟨Equiv.swap 0 1, rfl⟩
      (Equiv.refl (Fin 3)) ⟨Equiv.refl (Fin 3), rfl⟩
  let g : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x i => x (Equiv.swap 0 1 i)
  let F : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x i => x i
  have hg : Measurable g := measurable_coord 3 (Equiv.swap 0 1)
  have hF : Measurable F := measurable_coord 3 id
  have hmap : Measure.map g symMeasure = Measure.map F symMeasure := hdist.map_eq
  have hS : MeasurableSet ({symTriple 0 1} : Set (Fin 3 → ℝ)) := measurableSet_singleton _
  have h1 : (Measure.map g symMeasure) {symTriple 0 1} = 0 := by
    rw [Measure.map_apply hg hS]
    change symMeasure ((fun x : Fin 3 → ℝ => fun i : Fin 3 => x (Equiv.swap 0 1 i)) ⁻¹'
      {symTriple 0 1}) = 0
    rw [preimage_swap_pair, symMeasure_singleton_swapped]
  have h2 : (Measure.map F symMeasure) {symTriple 0 1} = (9 : ℝ≥0∞)⁻¹ := by
    rw [Measure.map_apply hF hS]
    change symMeasure ((fun x : Fin 3 → ℝ => fun i : Fin 3 => x i) ⁻¹' {symTriple 0 1}) = _
    rw [preimage_id_pair, symMeasure_singleton_pair]
  rw [hmap] at h1
  rw [h2] at h1
  have hne : (9 : ℝ≥0∞)⁻¹ ≠ 0 := by norm_num
  exact hne h1

/-- Check of `IsContractable`: for finite sequences it is weaker than exchangeability. There are
three random variables that form a contractable sequence and not an exchangeable one. -/
theorem exists_isContractable_not_isExchangeable :
    ∃ (Q : Measure (Fin 3 → ℝ)), IsProbabilityMeasure Q ∧ IsContractable (fun (i : Fin 3) (x : Fin 3 → ℝ) ↦ x i) Q ∧
      ¬ IsExchangeable (fun (i : Fin 3) (x : Fin 3 → ℝ) ↦ x i) Q :=
  ⟨symMeasure, isProbabilityMeasure_symMeasure, isContractable_symMeasure, not_isExchangeable_symMeasure⟩

end Kallenberg.Internal.Exchangeability
