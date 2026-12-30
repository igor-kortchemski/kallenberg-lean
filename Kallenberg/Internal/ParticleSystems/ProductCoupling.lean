/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.ArrayLaws
public import Kallenberg.Internal.PointProcesses.AtomicMarkMeasure
-- `import all` for the private `measurable_measure_sum`
import all Kallenberg.Internal.PointProcesses.AtomicMarkMeasure
import Kallenberg.Internal.Measure.TotalVariation

/-! # Auxiliary results: Countable products of labelled couplings

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.PoissonSuperpositions`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Kallenberg.Internal.ParticleSystems.ProductCoupling

/-- The law of a countable superposition changes by at most twice the total probability of the
events on which a coordinate can differ from the target coordinate. -/
theorem change {Ω S J : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Countable J] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : J → Ω → Measure S} (hx : ∀ j, Measurable (X j))
    (hy : ∀ j, Measurable (Y j)) (E : J → Set Ω)
    (h : ∀ j, ∀ᵐ ω ∂P, ω ∉ E j → X j ω = Y j ω) :
    etvDist (P.map fun ω ↦ Measure.sum fun j ↦ X j ω)
        (P.map fun ω ↦ Measure.sum fun j ↦ Y j ω) ≤ 2 * ∑' j, P (E j) := by
  have hX : Measurable fun ω ↦ Measure.sum fun j ↦ X j ω :=
    Kallenberg.Internal.PointProcesses.measurable_measure_sum hx
  have hY : Measurable fun ω ↦ Measure.sum fun j ↦ Y j ω :=
    Kallenberg.Internal.PointProcesses.measurable_measure_sum hy
  let U : Set Ω := ⋃ j, E j
  have hU : P U ≤ ∑' j, P (E j) := measure_iUnion_le E
  have hall : ∀ᵐ ω ∂P, ∀ j, ω ∉ E j → X j ω = Y j ω := by
    rw [ae_all_iff]
    exact h
  have hsum : ∀ᵐ ω ∂P, ω ∉ U → (Measure.sum fun j ↦ X j ω) = Measure.sum fun j ↦ Y j ω := by
    filter_upwards [hall] with ω hω hωU
    have hfun : (fun j ↦ X j ω) = fun j ↦ Y j ω := by
      funext j
      exact hω j fun hj ↦ hωU (Set.mem_iUnion.mpr ⟨j, hj⟩)
    rw [hfun]
  refine Kallenberg.Internal.Measure.etvDist_le_two_mul_of_forall_le ?_ ?_
  · intro s hs
    rw [Measure.map_apply hX hs, Measure.map_apply hY hs]
    have hsplit : P ((fun ω ↦ Measure.sum fun j ↦ X j ω) ⁻¹' s) ≤
        P ((fun ω ↦ Measure.sum fun j ↦ X j ω) ⁻¹' s ∩ U) +
          P ((fun ω ↦ Measure.sum fun j ↦ X j ω) ⁻¹' s ∩ Uᶜ) := by
      have hsub : (fun ω ↦ Measure.sum fun j ↦ X j ω) ⁻¹' s ⊆
          ((fun ω ↦ Measure.sum fun j ↦ X j ω) ⁻¹' s ∩ U) ∪
            ((fun ω ↦ Measure.sum fun j ↦ X j ω) ⁻¹' s ∩ Uᶜ) := by
        intro ω hω
        by_cases hωU : ω ∈ U
        · exact Or.inl ⟨hω, hωU⟩
        · exact Or.inr ⟨hω, hωU⟩
      exact (measure_mono hsub).trans (measure_union_le _ _)
    have hbad : P ((fun ω ↦ Measure.sum fun j ↦ X j ω) ⁻¹' s ∩ U) ≤ ∑' j, P (E j) :=
      (measure_mono Set.inter_subset_right).trans hU
    have hgood : P ((fun ω ↦ Measure.sum fun j ↦ X j ω) ⁻¹' s ∩ Uᶜ) ≤
        P ((fun ω ↦ Measure.sum fun j ↦ Y j ω) ⁻¹' s) := by
      have hae : ((fun ω ↦ Measure.sum fun j ↦ X j ω) ⁻¹' s ∩ Uᶜ) ≤ᵐ[P]
          ((fun ω ↦ Measure.sum fun j ↦ Y j ω) ⁻¹' s ∩ Uᶜ) := by
        filter_upwards [hsum] with ω hω hmem
        refine ⟨?_, hmem.2⟩
        have hEq : Measure.sum (fun j ↦ X j ω) = Measure.sum (fun j ↦ Y j ω) := hω hmem.2
        have hmem' : Measure.sum (fun j ↦ Y j ω) ∈ s := by
          rw [← hEq]
          exact hmem.1
        exact hmem'
      exact (measure_mono_ae hae).trans (measure_mono Set.inter_subset_left)
    calc P ((fun ω ↦ Measure.sum fun j ↦ X j ω) ⁻¹' s)
        ≤ P ((fun ω ↦ Measure.sum fun j ↦ X j ω) ⁻¹' s ∩ U) +
            P ((fun ω ↦ Measure.sum fun j ↦ X j ω) ⁻¹' s ∩ Uᶜ) := hsplit
      _ ≤ (∑' j, P (E j)) + P ((fun ω ↦ Measure.sum fun j ↦ Y j ω) ⁻¹' s) :=
          add_le_add hbad hgood
      _ = P ((fun ω ↦ Measure.sum fun j ↦ Y j ω) ⁻¹' s) + ∑' j, P (E j) := add_comm _ _
  · intro s hs
    rw [Measure.map_apply hX hs, Measure.map_apply hY hs]
    have hsplit : P ((fun ω ↦ Measure.sum fun j ↦ Y j ω) ⁻¹' s) ≤
        P ((fun ω ↦ Measure.sum fun j ↦ Y j ω) ⁻¹' s ∩ U) +
          P ((fun ω ↦ Measure.sum fun j ↦ Y j ω) ⁻¹' s ∩ Uᶜ) := by
      have hsub : (fun ω ↦ Measure.sum fun j ↦ Y j ω) ⁻¹' s ⊆
          ((fun ω ↦ Measure.sum fun j ↦ Y j ω) ⁻¹' s ∩ U) ∪
            ((fun ω ↦ Measure.sum fun j ↦ Y j ω) ⁻¹' s ∩ Uᶜ) := by
        intro ω hω
        by_cases hωU : ω ∈ U
        · exact Or.inl ⟨hω, hωU⟩
        · exact Or.inr ⟨hω, hωU⟩
      exact (measure_mono hsub).trans (measure_union_le _ _)
    have hbad : P ((fun ω ↦ Measure.sum fun j ↦ Y j ω) ⁻¹' s ∩ U) ≤ ∑' j, P (E j) :=
      (measure_mono Set.inter_subset_right).trans hU
    have hgood : P ((fun ω ↦ Measure.sum fun j ↦ Y j ω) ⁻¹' s ∩ Uᶜ) ≤
        P ((fun ω ↦ Measure.sum fun j ↦ X j ω) ⁻¹' s) := by
      have hae : ((fun ω ↦ Measure.sum fun j ↦ Y j ω) ⁻¹' s ∩ Uᶜ) ≤ᵐ[P]
          ((fun ω ↦ Measure.sum fun j ↦ X j ω) ⁻¹' s ∩ Uᶜ) := by
        filter_upwards [hsum] with ω hω hmem
        refine ⟨?_, hmem.2⟩
        have hEq : Measure.sum (fun j ↦ X j ω) = Measure.sum (fun j ↦ Y j ω) := hω hmem.2
        have hmem' : Measure.sum (fun j ↦ X j ω) ∈ s := by
          rw [hEq]
          exact hmem.1
        exact hmem'
      exact (measure_mono_ae hae).trans (measure_mono Set.inter_subset_left)
    calc P ((fun ω ↦ Measure.sum fun j ↦ Y j ω) ⁻¹' s)
        ≤ P ((fun ω ↦ Measure.sum fun j ↦ Y j ω) ⁻¹' s ∩ U) +
            P ((fun ω ↦ Measure.sum fun j ↦ Y j ω) ⁻¹' s ∩ Uᶜ) := hsplit
      _ ≤ (∑' j, P (E j)) + P ((fun ω ↦ Measure.sum fun j ↦ X j ω) ⁻¹' s) :=
          add_le_add hbad hgood
      _ = P ((fun ω ↦ Measure.sum fun j ↦ X j ω) ⁻¹' s) + ∑' j, P (E j) := add_comm _ _

/-- Two probability measures with a common lower bound admit a coupling as a probability measure
on `E ⊕ (E × E)` whose left part is the common bound and whose right part couples the remaining
masses. -/
theorem couple {E : Type*} [MeasurableSpace E] {L Q R : Measure E} [IsProbabilityMeasure L]
    [IsProbabilityMeasure Q] (hl : R ≤ L) (hq : R ≤ Q) :
    ∃ γ : Measure (E ⊕ (E × E)), IsProbabilityMeasure γ ∧
      γ.map (Sum.elim id Prod.fst) = L ∧ γ.map (Sum.elim id Prod.snd) = Q ∧
      γ (Set.range (Sum.inr : E × E → E ⊕ (E × E))) = 1 - R Set.univ := by
  have : IsFiniteMeasure R := isFiniteMeasure_of_le L hl
  let d : ℝ≥0∞ := 1 - R Set.univ
  let f : E ⊕ (E × E) → E := Sum.elim id Prod.fst
  let g : E ⊕ (E × E) → E := Sum.elim id Prod.snd
  have hf : Measurable f := Measurable.sumElim measurable_id measurable_fst
  have hg : Measurable g := Measurable.sumElim measurable_id measurable_snd
  let γ : Measure (E ⊕ (E × E)) :=
    R.map Sum.inl + d⁻¹ • ((L - R).prod (Q - R)).map Sum.inr
  have hLuniv : (L - R) Set.univ = d := by
    rw [Measure.sub_apply MeasurableSet.univ hl, measure_univ]
  have hQuniv : (Q - R) Set.univ = d := by
    rw [Measure.sub_apply MeasurableSet.univ hq, measure_univ]
  have hdtop : d ≠ ∞ := by
    have hdle : d ≤ 1 := tsub_le_self
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hdle
  have hdd : d⁻¹ * (d * d) = d := by
    by_cases hd0 : d = 0
    · simp [hd0]
    · rw [← mul_assoc, ENNReal.inv_mul_cancel hd0 hdtop, one_mul]
  have hproduniv : ((L - R).prod (Q - R)) Set.univ = d * d := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, hLuniv, hQuniv]
  have hmapL : γ.map f = L := by
    change (R.map Sum.inl + d⁻¹ • ((L - R).prod (Q - R)).map Sum.inr).map f = L
    rw [Measure.map_add (R.map Sum.inl) _ hf, Measure.map_smul d⁻¹ hf.aemeasurable]
    have h1 : (R.map Sum.inl).map f = R := by
      have hcomp : f ∘ Sum.inl = id := by funext x; rfl
      rw [Measure.map_map hf measurable_inl, hcomp, Measure.map_id]
    have h2 : (((L - R).prod (Q - R)).map Sum.inr).map f = d • (L - R) := by
      have hcomp : f ∘ Sum.inr = Prod.fst := by funext x; rfl
      rw [Measure.map_map hf measurable_inr, hcomp, Measure.map_fst_prod, hQuniv]
    rw [h1, h2]
    have hscaled : d⁻¹ • (d • (L - R)) = L - R := by
      by_cases hd0 : d = 0
      · have hLR0 : L - R = 0 := by
          rw [← Measure.measure_univ_eq_zero, hLuniv, hd0]
        rw [hLR0, smul_zero, smul_zero]
      · rw [smul_smul, ENNReal.inv_mul_cancel hd0 hdtop, one_smul]
    rw [hscaled, add_comm]
    exact Measure.sub_add_cancel_of_le hl
  have hmapQ : γ.map g = Q := by
    change (R.map Sum.inl + d⁻¹ • ((L - R).prod (Q - R)).map Sum.inr).map g = Q
    rw [Measure.map_add (R.map Sum.inl) _ hg, Measure.map_smul d⁻¹ hg.aemeasurable]
    have h1 : (R.map Sum.inl).map g = R := by
      have hcomp : g ∘ Sum.inl = id := by funext x; rfl
      rw [Measure.map_map hg measurable_inl, hcomp, Measure.map_id]
    have h2 : (((L - R).prod (Q - R)).map Sum.inr).map g = d • (Q - R) := by
      have hcomp : g ∘ Sum.inr = Prod.snd := by funext x; rfl
      rw [Measure.map_map hg measurable_inr, hcomp, Measure.map_snd_prod, hLuniv]
    rw [h1, h2]
    have hscaled : d⁻¹ • (d • (Q - R)) = Q - R := by
      by_cases hd0 : d = 0
      · have hQR0 : Q - R = 0 := by
          rw [← Measure.measure_univ_eq_zero, hQuniv, hd0]
        rw [hQR0, smul_zero, smul_zero]
      · rw [smul_smul, ENNReal.inv_mul_cancel hd0 hdtop, one_smul]
    rw [hscaled, add_comm]
    exact Measure.sub_add_cancel_of_le hq
  have hprob : γ Set.univ = 1 := by
    have h := Measure.map_apply (μ := γ) hf (s := Set.univ) MeasurableSet.univ
    rw [hmapL] at h
    simpa using h.symm
  have hlabel : γ (Set.range (Sum.inr : E × E → E ⊕ (E × E))) = d := by
    have hmeas : MeasurableSet (Set.range (Sum.inr : E × E → E ⊕ (E × E))) := by
      rw [measurableSet_sum_iff]
      exact ⟨by simp, by simp⟩
    dsimp only [γ]
    rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    have e1 : (R.map (Sum.inl : E → E ⊕ (E × E))) (Set.range (Sum.inr : E × E → E ⊕ (E × E))) = 0 := by
      rw [Measure.map_apply measurable_inl hmeas]
      simp
    have e2 : (((L - R).prod (Q - R)).map (Sum.inr : E × E → E ⊕ (E × E)))
        (Set.range (Sum.inr : E × E → E ⊕ (E × E))) = d * d := by
      rw [Measure.map_apply measurable_inr hmeas]
      have hrange : (Sum.inr ⁻¹' Set.range (Sum.inr : E × E → E ⊕ (E × E))) = Set.univ := by
        ext p
        simp
      rw [hrange, hproduniv]
    rw [e1, e2, zero_add, hdd]
  exact ⟨γ, ⟨hprob⟩, hmapL, hmapQ, hlabel⟩

/-- The total-variation distance between the laws of two countable superpositions of probability
measures is at most twice the sum of the missing masses of a common lower bound. -/
theorem bound {S J : Type*} [MeasurableSpace S] [Countable J]
    (L Q R : J → Measure (Measure S)) [∀ j, IsProbabilityMeasure (L j)]
    [∀ j, IsProbabilityMeasure (Q j)] (hl : ∀ j, R j ≤ L j) (hq : ∀ j, R j ≤ Q j) :
    etvDist ((Measure.infinitePi L).map Measure.sum) ((Measure.infinitePi Q).map Measure.sum)
      ≤ 2 * ∑' j, (1 - R j Set.univ) := by
  choose γ hγ using fun j ↦ couple (hl j) (hq j)
  have : ∀ j, IsProbabilityMeasure (γ j) := fun j ↦ (hγ j).1
  let f : Measure S ⊕ (Measure S × Measure S) → Measure S := Sum.elim id Prod.fst
  let g : Measure S ⊕ (Measure S × Measure S) → Measure S := Sum.elim id Prod.snd
  have hf : Measurable f := Measurable.sumElim measurable_id measurable_fst
  have hg : Measurable g := Measurable.sumElim measurable_id measurable_snd
  let P : Measure (J → Measure S ⊕ (Measure S × Measure S)) := Measure.infinitePi γ
  have hsum : Measurable (fun x : J → Measure S ↦ Measure.sum x) :=
    Kallenberg.Internal.PointProcesses.measurable_measure_sum (fun k ↦ measurable_pi_apply k)
  let X : J → (J → Measure S ⊕ (Measure S × Measure S)) → Measure S := fun j ω ↦ f (ω j)
  let Y : J → (J → Measure S ⊕ (Measure S × Measure S)) → Measure S := fun j ω ↦ g (ω j)
  let E : J → Set (J → Measure S ⊕ (Measure S × Measure S)) :=
    fun j ↦ {ω | ω j ∈ Set.range (Sum.inr : Measure S × Measure S → Measure S ⊕ (Measure S × Measure S))}
  have hX : ∀ j, Measurable (X j) := fun j ↦ hf.comp (measurable_pi_apply j)
  have hY : ∀ j, Measurable (Y j) := fun j ↦ hg.comp (measurable_pi_apply j)
  have hpoint : ∀ j, ∀ ω, ω ∉ E j → X j ω = Y j ω := by
    intro j ω hω
    have hnot : ω j ∉ Set.range
        (Sum.inr : Measure S × Measure S → Measure S ⊕ (Measure S × Measure S)) := hω
    cases h : ω j with
    | inl μ =>
        dsimp only [X, Y, f, g]
        rw [h]
        rfl
    | inr p => exact absurd ⟨p, h.symm⟩ hnot
  have hmapL : P.map (fun ω ↦ Measure.sum fun j ↦ X j ω) =
      (Measure.infinitePi L).map Measure.sum := by
    have hpi : P.map (fun ω : J → Measure S ⊕ (Measure S × Measure S) ↦ fun j ↦ f (ω j)) =
        Measure.infinitePi L := by
      dsimp only [P]
      rw [Measure.infinitePi_map_pi (μ := γ) (hf := fun _ ↦ hf)]
      congr 1
      funext j
      exact (hγ j).2.1
    have hF : Measurable
        (fun ω : J → Measure S ⊕ (Measure S × Measure S) ↦ fun j ↦ f (ω j)) :=
      measurable_pi_iff.2 fun j ↦ hf.comp (measurable_pi_apply j)
    have hcomp : (fun ω ↦ Measure.sum fun j ↦ X j ω) =
        (fun x : J → Measure S ↦ Measure.sum x) ∘
          (fun ω : J → Measure S ⊕ (Measure S × Measure S) ↦ fun j ↦ f (ω j)) := by
      rfl
    rw [hcomp, ← Measure.map_map hsum hF, hpi]
  have hmapQ : P.map (fun ω ↦ Measure.sum fun j ↦ Y j ω) =
      (Measure.infinitePi Q).map Measure.sum := by
    have hpi : P.map (fun ω : J → Measure S ⊕ (Measure S × Measure S) ↦ fun j ↦ g (ω j)) =
        Measure.infinitePi Q := by
      dsimp only [P]
      rw [Measure.infinitePi_map_pi (μ := γ) (hf := fun _ ↦ hg)]
      congr 1
      funext j
      exact (hγ j).2.2.1
    have hF : Measurable
        (fun ω : J → Measure S ⊕ (Measure S × Measure S) ↦ fun j ↦ g (ω j)) :=
      measurable_pi_iff.2 fun j ↦ hg.comp (measurable_pi_apply j)
    have hcomp : (fun ω ↦ Measure.sum fun j ↦ Y j ω) =
        (fun x : J → Measure S ↦ Measure.sum x) ∘
          (fun ω : J → Measure S ⊕ (Measure S × Measure S) ↦ fun j ↦ g (ω j)) := by
      rfl
    rw [hcomp, ← Measure.map_map hsum hF, hpi]
  have hterm : ∀ j, P (E j) = 1 - R j Set.univ := by
    intro j
    have hmeas : MeasurableSet (Set.range
        (Sum.inr : Measure S × Measure S → Measure S ⊕ (Measure S × Measure S))) := by
      rw [measurableSet_sum_iff]
      exact ⟨by simp, by simp⟩
    have hpre : E j = (fun ω : J → Measure S ⊕ (Measure S × Measure S) ↦ ω j) ⁻¹'
        Set.range (Sum.inr : Measure S × Measure S → Measure S ⊕ (Measure S × Measure S)) := rfl
    rw [hpre]
    dsimp only [P]
    rw [← Measure.map_apply (measurable_pi_apply j) hmeas, Measure.infinitePi_map_eval]
    exact (hγ j).2.2.2
  have hch : etvDist (P.map fun ω ↦ Measure.sum fun j ↦ X j ω)
      (P.map fun ω ↦ Measure.sum fun j ↦ Y j ω) ≤ 2 * ∑' j, P (E j) :=
    Kallenberg.Internal.ParticleSystems.ProductCoupling.change (P := P) (X := X) (Y := Y) (E := E)
      hX hY (fun j ↦ Filter.Eventually.of_forall fun ω hω ↦ hpoint j ω hω)
  calc etvDist ((Measure.infinitePi L).map Measure.sum) ((Measure.infinitePi Q).map Measure.sum)
      = etvDist (P.map fun ω ↦ Measure.sum fun j ↦ X j ω)
          (P.map fun ω ↦ Measure.sum fun j ↦ Y j ω) := by
        rw [hmapL, hmapQ]
    _ ≤ 2 * ∑' j, P (E j) := hch
    _ = 2 * ∑' j, (1 - R j Set.univ) := by rw [tsum_congr hterm]

end Kallenberg.Internal.ParticleSystems.ProductCoupling
