/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.VoidProbabilityUniqueness
public import Kallenberg.Internal.PointProcesses.SimplePointMeasureVersion
public import Kallenberg.Internal.PointProcesses.MarkingFiltrationChecks

/-! # SimplePointProcess

Basic properties of simple point measures and the binomial process law: finite sums of distinct
Dirac masses, almost sure simplicity, restriction, and conditional distributions. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval Asymptotics

namespace Kallenberg.Internal.PointProcesses

/-- A boundedly finite simple point measure of total mass `k` is a sum of `k` Dirac measures at
distinct points. -/
lemma exists_fin_sum_dirac_of_isSimplePointMeasure {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] {ρ : Measure S}
    (hbf : ρ.IsBoundedlyFinite) (hs : ρ.IsSimplePointMeasure) {k : ℕ}
    (huniv : ρ Set.univ = (k : ℝ≥0∞)) :
    ∃ x : Fin k → S, Function.Injective x ∧ ρ = ∑ i, Measure.dirac (x i) := by
  classical
  let μ' : BoundedlyFiniteMeasure S := ⟨ρ, hbf⟩
  obtain ⟨D, hD0, hDn⟩ :=
    (Kallenberg.isPointMeasure_iff_atomicDecomposition μ').1 hs.1
  have hρeq : ρ = D.atomic.1 := by
    have h := D.decompose
    simp only [μ'] at h
    rw [hD0, zero_add] at h
    exact h
  have hρeq_sum : ρ = D.diffuse.1 + Measure.sum (fun n =>
      Sum.elim (fun _ : Unit => (0 : Measure S))
        (fun s : S => (D.mass n : ℝ≥0∞) • Measure.dirac s) (D.position n)) := by
    have h := D.decompose
    simp only [μ'] at h
    calc ρ = D.diffuse.1 + D.atomic.1 := h
      _ = D.diffuse.1 + Measure.sum (fun n =>
          Sum.elim (fun _ : Unit => (0 : Measure S))
            (fun s : S => (D.mass n : ℝ≥0∞) • Measure.dirac s) (D.position n)) := by
            rw [D.atomic_eq_sum]
  have hinj := Kallenberg.Internal.Measure.inr_inj_of_injOn D.position_active
    D.position_injOn
  let m : ℕ → ℕ := fun n => if h : (n : ℕ∞) < D.card then (hDn n h).choose else 0
  have hm_eq : ∀ (n : ℕ) (h : (n : ℕ∞) < D.card), D.mass n = (m n : ℝ≥0) := by
    intro n h
    dsimp [m]
    rw [dite_eq_left h]
    exact (hDn n h).choose_spec.2
  have hm_one : ∀ (n : ℕ) (h : (n : ℕ∞) < D.card), m n = 1 := by
    intro n h
    obtain ⟨s, hpn⟩ := (D.position_active n).2 h
    have hsing := Kallenberg.Internal.Measure.apply_singleton_of_eq_inr
      (μ := ρ) (d := D.diffuse.1) (m := D.mass) (p := D.position)
      D.diffuse_null hρeq_sum hinj hpn
    have hρs : ρ {s} = 1 := by
      rcases hs.2 s with h0 | h1
      · have hpos : (0 : ℝ≥0∞) < (D.mass n : ℝ≥0∞) := by
          exact_mod_cast D.mass_pos n h
        rw [hsing] at h0
        exact absurd h0 (ne_of_gt hpos)
      · exact h1
    have hmval : D.mass n = (1 : ℝ≥0) := by
      have h1 : (D.mass n : ℝ≥0∞) = 1 := by rw [← hsing, hρs]
      exact_mod_cast h1
    have hmn : (m n : ℝ≥0) = 1 := by rw [← hm_eq n h, hmval]
    exact_mod_cast hmn
  have hterm_univ : ∀ n : ℕ,
      (Sum.elim (fun _ : Unit => (0 : Measure S))
        (fun s : S => (D.mass n : ℝ≥0∞) • Measure.dirac s) (D.position n)) Set.univ =
        if (n : ℕ∞) < D.card then (D.mass n : ℝ≥0∞) else 0 := by
    intro n
    by_cases hn : (n : ℕ∞) < D.card
    · obtain ⟨s, hps⟩ := (D.position_active n).2 hn
      simp [hps, hn]
    · have hm0 : D.mass n = 0 := D.mass_zero n hn
      have hp : D.position n = Sum.inl () := by
        cases hpn : D.position n with
        | inl u => rfl
        | inr s => exact absurd ((D.position_active n).1 ⟨s, hpn⟩) hn
      simp [hp, hn]
  have hρuniv : ρ Set.univ =
      ∑' n : ℕ, if (n : ℕ∞) < D.card then (D.mass n : ℝ≥0∞) else 0 := by
    rw [hρeq_sum, Measure.add_apply, hD0, Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.coe_zero, Pi.zero_apply, zero_add]
    exact tsum_congr fun n => hterm_univ n
  have hcard_ne_top : D.card ≠ ⊤ := by
    intro htop
    have hall : ∀ n : ℕ, (n : ℕ∞) < D.card := fun n => by
      rw [htop]; exact ENat.natCast_lt_top n
    have hmass_ge : ∀ n : ℕ, (1 : ℝ≥0∞) ≤ (D.mass n : ℝ≥0∞) := by
      intro n
      rw [hm_eq n (hall n)]
      have h1 : m n = 1 := hm_one n (hall n)
      simp [h1]
    have hge : ∀ N : ℕ, (N : ℝ≥0∞) ≤ ρ Set.univ := by
      intro N
      rw [hρuniv]
      calc
        (N : ℝ≥0∞) = ∑ n ∈ Finset.range N, (1 : ℝ≥0∞) := by simp
        _ ≤ ∑ n ∈ Finset.range N, (D.mass n : ℝ≥0∞) := by
          exact Finset.sum_le_sum fun n _ => hmass_ge n
        _ ≤ ∑ n ∈ Finset.range N,
              (if (n : ℕ∞) < D.card then (D.mass n : ℝ≥0∞) else 0) := by
          exact Finset.sum_le_sum fun n _ => by simp [hall n]
        _ ≤ ∑' n : ℕ, (if (n : ℕ∞) < D.card then (D.mass n : ℝ≥0∞) else 0) :=
          ENNReal.sum_le_tsum _
    have hcontra := hge (k + 1)
    rw [huniv] at hcontra
    have hnat : k + 1 ≤ k := by exact_mod_cast hcontra
    omega
  cases hcard : D.card with
  | top => exact absurd hcard hcard_ne_top
  | coe mD =>
    have hlt_iff : ∀ n : ℕ, ((n : ℕ∞) < D.card ↔ n < mD) := by
      intro n
      rw [hcard]
      exact ENat.natCast_lt_natCast
    let pos : Fin mD → S := fun i =>
      Classical.choose ((D.position_active i.val).2 ((hlt_iff i.val).2 i.isLt))
    have hpos : ∀ i : Fin mD, D.position i.val = Sum.inr (pos i) := fun i =>
      Classical.choose_spec ((D.position_active i.val).2 ((hlt_iff i.val).2 i.isLt))
    have hpos_inj : Function.Injective pos := by
      intro i j hij
      apply Fin.ext
      exact hinj i.val j.val (pos i) (hpos i) (by rw [hij]; exact hpos j)
    have htermB : ∀ (B : Set S) (hB : MeasurableSet B) (n : ℕ),
        (Sum.elim (fun _ : Unit => (0 : Measure S))
          (fun s : S => (D.mass n : ℝ≥0∞) • Measure.dirac s) (D.position n)) B =
          if h : n < mD then (Measure.dirac (pos ⟨n, h⟩)) B else 0 := by
      intro B hB n
      by_cases hn : n < mD
      · have hlt : (n : ℕ∞) < D.card := (hlt_iff n).2 hn
        have hpn : D.position n = Sum.inr (pos ⟨n, hn⟩) := hpos ⟨n, hn⟩
        have hm1 : D.mass n = (1 : ℝ≥0) := by
          rw [hm_eq n hlt]
          have h1 : m n = 1 := hm_one n hlt
          simp [h1]
        simp [hpn, hn, hm1]
      · have hlt : ¬ (n : ℕ∞) < D.card := by rwa [hlt_iff n]
        have hm0 : D.mass n = 0 := D.mass_zero n hlt
        simp [hn, hm0]
    have hρ_fin : ρ = ∑ i : Fin mD, Measure.dirac (pos i) := by
      apply Measure.ext
      intro B hB
      rw [hρeq_sum, Measure.add_apply, hD0, Measure.sum_apply _ hB]
      simp only [Measure.coe_zero, Pi.zero_apply, zero_add]
      have hfun : (fun n : ℕ =>
          (Sum.elim (fun _ : Unit => (0 : Measure S))
            (fun s : S => (D.mass n : ℝ≥0∞) • Measure.dirac s) (D.position n)) B) =
          fun n : ℕ => if h : n < mD then (Measure.dirac (pos ⟨n, h⟩)) B else 0 := by
        funext n; exact htermB B hB n
      rw [hfun]
      rw [tsum_eq_sum (s := Finset.range mD) (f := fun n : ℕ =>
        if h : n < mD then (Measure.dirac (pos ⟨n, h⟩)) B else 0)]
      · rw [← Finset.sum_fin_eq_sum_range (fun i : Fin mD => (Measure.dirac (pos i)) B)]
        rw [Measure.finsetSum_apply]
      · intro n hn
        simp only [Finset.mem_range, not_lt] at hn
        simp [hn]
    have hmD_eq_k : mD = k := by
      have h := congrArg (fun ν : Measure S => ν Set.univ) hρ_fin
      simp only [Measure.finsetSum_apply, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one] at h
      rw [huniv] at h
      exact_mod_cast h.symm
    let e : Fin mD ≃ Fin k := finCongr hmD_eq_k
    refine ⟨fun i => pos (e.symm i), ?_, ?_⟩
    · intro i j hij
      have hpos_eq : e.symm i = e.symm j := hpos_inj hij
      exact e.symm.injective hpos_eq
    · rw [hρ_fin]
      exact Fintype.sum_equiv e (fun i : Fin mD => Measure.dirac (pos i))
        (fun i : Fin k => Measure.dirac (pos (e.symm i))) (fun i => by simp [e])

private lemma isSimplePointMeasure_sum_dirac_of_injective {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] [Bornology S] {n : ℕ} {x : Fin n → S}
    (hinj : Function.Injective x) :
    (∑ i, Measure.dirac (x i)).IsSimplePointMeasure := by
  classical
  constructor
  · intro B hB _
    rw [Measure.finsetSum_apply]
    have hterm : ∀ i : Fin n, (Measure.dirac (x i)) B = if x i ∈ B then (1 : ℝ≥0∞) else 0 := by
      intro i
      rw [Measure.dirac_apply' _ hB]
      by_cases h : x i ∈ B <;> simp [h]
    have hsum : (∑ i : Fin n, (Measure.dirac (x i)) B) =
        ((Finset.univ.filter fun i : Fin n => x i ∈ B).card : ℝ≥0∞) := by
      simp_rw [hterm]
      simp [Finset.sum_boole]
    exact ⟨(Finset.univ.filter fun i : Fin n => x i ∈ B).card, hsum⟩
  · intro s
    rw [Kallenberg.Internal.Measure.sum_dirac_singleton x s]
    by_cases h : ∃ i, x i = s
    · obtain ⟨i, hi⟩ := h
      have huniq : ∀ j : {j : Fin n // x j = s}, j = ⟨i, hi⟩ := by
        intro j
        apply Subtype.ext
        exact hinj (j.2.trans hi.symm)
      have : Unique {j : Fin n // x j = s} := ⟨⟨i, hi⟩, huniq⟩
      have hcard : Nat.card {j : Fin n // x j = s} = 1 := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_unique
      simp
    · have : IsEmpty {j : Fin n // x j = s} := ⟨fun j => h ⟨j.1, j.2⟩⟩
      have hcard : Nat.card {j : Fin n // x j = s} = 0 := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_eq_zero
      simp

private lemma measure_pi_eval_eq_eval_zero {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {ν : Measure S} [IsProbabilityMeasure ν] [NullSingletonClass ν] {k : ℕ}
    {i j : Fin k} (hij : i ≠ j) :
    (Measure.pi fun _ : Fin k => ν) {x : Fin k → S | x i = x j} = 0 := by
  classical
  let p : Fin k → Prop := fun l => l = i
  let _ : Fintype (Subtype p) := Subtype.fintype p
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k => S) p
  let μ1 : Measure (∀ l : {l : Fin k // p l}, S) := Measure.pi (fun _ => ν)
  let μ2 : Measure (∀ l : {l : Fin k // ¬ p l}, S) := Measure.pi (fun _ => ν)
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin k => ν) (μ1.prod μ2) := by
    simpa [e, μ1, μ2] using
      measurePreserving_piEquivPiSubtypeProd (μ := fun _ : Fin k => ν) p
  let E : Set (Fin k → S) := {x | x i = x j}
  have hEm : MeasurableSet E :=
    measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
  let j' : {l : Fin k // ¬ p l} := ⟨j, by dsimp [p]; exact hij.symm⟩
  let A : Set ((∀ l : {l : Fin k // p l}, S) × (∀ l : {l : Fin k // ¬ p l}, S)) :=
    {q | q.1 ⟨i, rfl⟩ = q.2 j'}
  have hAm : MeasurableSet A :=
    measurableSet_eq_fun ((measurable_pi_apply (⟨i, rfl⟩ : {l : Fin k // p l})).comp measurable_fst)
      ((measurable_pi_apply j').comp measurable_snd)
  have hEimg : e '' E = A := by
    ext q
    constructor
    · rintro ⟨x, hxE, rfl⟩
      have hx := hxE
      change x i = x j at hx
      have h1 : (e x).1 ⟨i, rfl⟩ = x i := rfl
      have h2 : (e x).2 j' = x j := rfl
      change (e x).1 ⟨i, rfl⟩ = (e x).2 j'
      rw [h1, h2]
      exact hx
    · intro hq
      refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      have h1 : (e.symm q) i = q.1 ⟨i, rfl⟩ := by
        change (Equiv.piEquivPiSubtypeProd p (fun _ : Fin k => S)).symm q i = _
        simp [Equiv.piEquivPiSubtypeProd, p]
      have h2 : (e.symm q) j = q.2 j' := by
        change (Equiv.piEquivPiSubtypeProd p (fun _ : Fin k => S)).symm q j = _
        simp [Equiv.piEquivPiSubtypeProd, p, j', hij.symm]
      change (e.symm q) i = (e.symm q) j
      rw [h1, h2]
      exact hq
  have hmap : (Measure.pi fun _ : Fin k => ν) E = (μ1.prod μ2) A := by
    have hEpre : e ⁻¹' A = E := by rw [← hEimg, Set.preimage_image_eq _ e.injective]
    calc (Measure.pi fun _ : Fin k => ν) E
        = (Measure.pi fun _ : Fin k => ν) (e ⁻¹' A) := by rw [hEpre]
      _ = ((Measure.pi fun _ : Fin k => ν).map e) A := (Measure.map_apply e.measurable hAm).symm
      _ = (μ1.prod μ2) A := by rw [hmp.map_eq]
  have hsec : ∀ s : (∀ l : {l : Fin k // p l}, S), μ2 (Prod.mk s ⁻¹' A) = 0 := by
    intro s
    have hpre : Prod.mk s ⁻¹' A = (Function.eval j') ⁻¹' ({s ⟨i, rfl⟩} : Set S) := by
      ext g; simp [A, eq_comm]
    rw [hpre]
    have hmp2 : MeasurePreserving (Function.eval j') μ2 ν :=
      measurePreserving_eval (fun _ : {l : Fin k // ¬ p l} => ν) j'
    have hsingle : ν ({s ⟨i, rfl⟩} : Set S) = 0 := measure_singleton _
    have hmap_apply : μ2 (Function.eval j' ⁻¹' ({s ⟨i, rfl⟩} : Set S)) = 0 := by
      have h := congrArg (fun m : Measure S => m ({s ⟨i, rfl⟩} : Set S)) hmp2.map_eq
      rw [Measure.map_apply (measurable_pi_apply j') (measurableSet_singleton _)] at h
      rwa [hsingle] at h
    exact hmap_apply
  rw [hmap, Measure.prod_apply hAm]
  simp [hsec]

/-- A sample from the binomial process law with an atomless probability intensity is almost surely a
simple point measure. -/
lemma ae_isSimplePointMeasure_binomialProcessLaw {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] {ν : Measure S}
    [IsProbabilityMeasure ν] [NullSingletonClass ν] (k : ℕ) :
    ∀ᵐ m ∂(binomialProcessLaw ν k), m.IsSimplePointMeasure := by
  classical
  let F : (Fin k → S) → Measure S := fun x => ∑ i, Measure.dirac (x i)
  have hF : Measurable F := Kallenberg.Internal.Measure.measurable_sum_dirac k
  have hmeas : MeasurableSet {m : Measure S | m.IsSimplePointMeasure} :=
    measurableSet_isSimplePointMeasure
  rw [show binomialProcessLaw ν k = (Measure.pi fun _ : Fin k => ν).map F from rfl]
  rw [MeasureTheory.ae_map_iff hF.aemeasurable hmeas]
  have hpair_ne : ∀ (p : Fin k × Fin k), p.1 ≠ p.2 →
      ∀ᵐ x : Fin k → S ∂(Measure.pi fun _ : Fin k => ν), x p.1 ≠ x p.2 := by
    intro p hp
    rw [ae_iff]
    have hset : {x : Fin k → S | ¬ x p.1 ≠ x p.2} = {x : Fin k → S | x p.1 = x p.2} := by
      ext x; simp
    rw [hset]
    exact measure_pi_eval_eq_eval_zero hp
  have hpair_ae : ∀ p : Fin k × Fin k,
      ∀ᵐ x : Fin k → S ∂(Measure.pi fun _ : Fin k => ν), p.1 ≠ p.2 → x p.1 ≠ x p.2 := by
    intro p
    by_cases hp : p.1 ≠ p.2
    · filter_upwards [hpair_ne p hp] with x hx
      intro _; exact hx
    · exact Eventually.of_forall fun x hp' => absurd hp' hp
  have hall : ∀ᵐ x : Fin k → S ∂(Measure.pi fun _ : Fin k => ν),
      ∀ p : Fin k × Fin k, p.1 ≠ p.2 → x p.1 ≠ x p.2 :=
    ae_all_iff.mpr hpair_ae
  have hinj_ae : ∀ᵐ x : Fin k → S ∂(Measure.pi fun _ : Fin k => ν), Function.Injective x := by
    filter_upwards [hall] with x hx a b hab
    by_contra hne
    exact hx (a, b) hne hab
  filter_upwards [hinj_ae] with x hx
  exact isSimplePointMeasure_sum_dirac_of_injective hx

/-- A finite law on simple boundedly finite measures is determined by its void probabilities on
bounded measurable sets. -/
lemma measure_eq_of_void_eq_on_bounded_of_simpleSupport {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {r s : Measure (Measure S)}
    (hrfin : r Set.univ ≠ ∞) (_hsfin : s Set.univ ≠ ∞)
    (hrpt : ∀ᵐ m ∂r, m.IsBoundedlyFinite ∧ m.IsSimplePointMeasure)
    (hspt : ∀ᵐ m ∂s, m.IsBoundedlyFinite ∧ m.IsSimplePointMeasure)
    (hvoid : ∀ U : Set S, MeasurableSet U → Bornology.IsBounded U →
      r {m | m U = 0} = s {m | m U = 0}) :
    r = s := by
  classical
  have htot : r Set.univ = s Set.univ := by
    have h := hvoid ∅ MeasurableSet.empty Bornology.isBounded_empty
    have hset : {m : Measure S | m ∅ = 0} = Set.univ := by ext m; simp
    simpa [hset] using h
  let c : ℝ≥0∞ := r Set.univ
  have hc_eq : c = s Set.univ := htot
  by_cases hc0 : c = 0
  · have hr0 : r = 0 := Measure.measure_univ_eq_zero.mp hc0
    have hs0 : s = 0 := Measure.measure_univ_eq_zero.mp (by rw [← hc_eq, hc0])
    rw [hr0, hs0]
  · have hcfin : c ≠ ∞ := hrfin
    let P1 : Measure (Measure S) := c⁻¹ • r
    let P2 : Measure (Measure S) := c⁻¹ • s
    have : IsProbabilityMeasure P1 := ⟨by
      dsimp [P1]
      exact ENNReal.inv_mul_cancel hc0 hcfin⟩
    have : IsProbabilityMeasure P2 := ⟨by
      dsimp [P2]
      rw [← hc_eq]
      exact ENNReal.inv_mul_cancel hc0 hcfin⟩
    have hae1 : ∀ᵐ m ∂P1, m.IsBoundedlyFinite ∧ m.IsSimplePointMeasure := by
      rw [ae_iff] at hrpt ⊢
      dsimp [P1]
      rw [hrpt, mul_zero]
    have hae2 : ∀ᵐ m ∂P2, m.IsBoundedlyFinite ∧ m.IsSimplePointMeasure := by
      rw [ae_iff] at hspt ⊢
      dsimp [P2]
      rw [hspt, mul_zero]
    have hP1pp : IsPointProcess (id : Measure S → Measure S) P1 :=
      { measurable := measurable_id
        ae_isBoundedlyFinite := hae1.mono fun m hm => hm.1
        ae_isPointMeasure := hae1.mono fun m hm => hm.2.1 }
    have hP2pp : IsPointProcess (id : Measure S → Measure S) P2 :=
      { measurable := measurable_id
        ae_isBoundedlyFinite := hae2.mono fun m hm => hm.1
        ae_isPointMeasure := hae2.mono fun m hm => hm.2.1 }
    let C : Set (Set S) := {U : Set S | MeasurableSet U ∧ Bornology.IsBounded U}
    have hC : IsDissectingRing C := (isDissectingRing_isBounded_and_supClosure (S := S)).1
    have hvoid' : ∀ U ∈ C, P1 {m | (id m) U = 0} = P2 {m | (id m) U = 0} := by
      rintro U ⟨hUm, hUb⟩
      dsimp [P1, P2]
      rw [hvoid U hUm hUb]
    have hId : IdentDistrib (fun m : Measure S => m.simpleVersion)
        (fun m : Measure S => m.simpleVersion) P1 P2 := by
      have h := (identDistrib_simpleVersion_iff (C := C) hC hP1pp hP2pp).2 hvoid'
      simpa using h
    have hsv1 : (fun m : Measure S => m.simpleVersion) =ᵐ[P1] id := by
      filter_upwards [hae1] with m hm
      exact (simpleVersion_spec hm.2.1).2.2.2 hm.2
    have hsv2 : (fun m : Measure S => m.simpleVersion) =ᵐ[P2] id := by
      filter_upwards [hae2] with m hm
      exact (simpleVersion_spec hm.2.1).2.2.2 hm.2
    have hP1eqP2 : P1 = P2 := by
      have hmap1 : P1.map (fun m : Measure S => m.simpleVersion) = P1 := by
        rw [Measure.map_congr hsv1, Measure.map_id]
      have hmap2 : P2.map (fun m : Measure S => m.simpleVersion) = P2 := by
        rw [Measure.map_congr hsv2, Measure.map_id]
      rw [← hmap1, ← hmap2]
      exact hId.map_eq
    have hmul : c • (c⁻¹ • r) = c • (c⁻¹ • s) := by
      simpa [P1, P2] using congrArg (fun μ => c • μ) hP1eqP2
    rw [smul_smul, smul_smul, ENNReal.mul_inv_cancel hc0 hcfin, one_smul, one_smul] at hmul
    exact hmul

/-- Restricting a simple point measure to a measurable set preserves simplicity. -/
lemma isSimplePointMeasure_restrict {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] [Bornology S] {m : Measure S} {K : Set S} (hKm : MeasurableSet K) (hm : m.IsSimplePointMeasure) :
    (m.restrict K).IsSimplePointMeasure := by
  constructor
  · intro B hB hBb
    rw [Measure.restrict_apply hB]
    exact hm.1 (B ∩ K) (hB.inter hKm) (hBb.subset Set.inter_subset_left)
  · intro s
    rw [Measure.restrict_apply (measurableSet_singleton s)]
    have hle : m ({s} ∩ K) ≤ 1 := by
      calc m ({s} ∩ K) ≤ m {s} := measure_mono Set.inter_subset_left
        _ ≤ 1 := by
          rcases hm.2 s with h0 | h1
          · rw [h0]; simp
          · rw [h1]
    obtain ⟨n, hn⟩ := hm.1 ({s} ∩ K) (measurableSet_singleton s |>.inter hKm)
      (Bornology.isBounded_singleton.subset Set.inter_subset_left)
    rw [hn] at hle ⊢
    have hnat : n ≤ 1 := by exact_mod_cast hle
    have hcases : n = 0 ∨ n = 1 := by omega
    rcases hcases with h0 | h1 <;> simp [*]

/-- Under the binomial process law, the probability that a measurable set `U` is empty is
`(1 - ν U)^n`. -/
lemma binomialProcessLaw_apply_zero_eq {S : Type*} [MeasurableSpace S]
    {ν : Measure S} [IsProbabilityMeasure ν] (n : ℕ) {U : Set S} (hU : MeasurableSet U) :
    binomialProcessLaw ν n {m : Measure S | m U = 0} = (1 - ν U) ^ n := by
  classical
  let F : (Fin n → S) → Measure S := fun y => ∑ i, Measure.dirac (y i)
  have hF : Measurable F := Kallenberg.Internal.Measure.measurable_sum_dirac n
  have hset : MeasurableSet {m : Measure S | m U = 0} :=
    (Measure.measurable_coe hU) (measurableSet_singleton (0 : ℝ≥0∞))
  rw [binomialProcessLaw, Measure.map_apply hF hset]
  have hpre : F ⁻¹' {m : Measure S | m U = 0} = Set.univ.pi (fun _ : Fin n => Uᶜ) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, F, Set.mem_univ_pi, Set.mem_compl_iff]
    constructor
    · intro h i hi
      rw [Measure.finsetSum_apply] at h
      have hterm : (Measure.dirac (y i)) U = 1 := by
        rw [Measure.dirac_apply' _ hU]; simp [hi]
      have hle : (Measure.dirac (y i)) U ≤ ∑ j : Fin n, (Measure.dirac (y j)) U :=
        Finset.single_le_sum (f := fun j : Fin n => (Measure.dirac (y j)) U)
          (fun j _ => zero_le) (Finset.mem_univ i)
      rw [hterm] at hle
      have : (1 : ℝ≥0∞) ≤ 0 := hle.trans_eq h
      norm_num at this
    · intro h
      rw [Measure.finsetSum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Measure.dirac_apply' _ hU]
      have hi : y i ∉ U := h i
      simp [hi]
  rw [hpre, Measure.pi_pi]
  have hcompl : ν Uᶜ = 1 - ν U := by
    simpa using measure_compl hU (measure_ne_top ν U)
  simp [hcompl]

/-- If the joint probabilities of the slices of `(X, Y)` factor through a kernel `K`, then `K` is a
conditional distribution of `Y` given `X`. -/
lemma hasCondDistrib_of_slice_prob {Ω A B : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace A] [MeasurableSpace B] [Countable A] [MeasurableSingletonClass A]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → A} {Y : Ω → B} {K : Kernel A B}
    [IsSFiniteKernel K] (hX : Measurable X) (hY : Measurable Y)
    (hslice : ∀ (n : A) {E : Set B}, MeasurableSet E →
      P {ω | X ω = n ∧ Y ω ∈ E} = K n E * P {ω | X ω = n}) :
    HasCondDistrib Y X K P := by
  refine ⟨(Measurable.prodMk hX hY).aemeasurable, ?_⟩
  have hmeq : (P.map (fun ω => (X ω, Y ω))) = (P.map X) ⊗ₘ K := by
    apply Measure.ext
    -- We'll show using slices and countable decomposition
    intro S hS
    have hdisj : Pairwise (Function.onFun Disjoint fun n : A =>
        ({n} ×ˢ {b : B | (n, b) ∈ S})) := by
      intro n m hnm
      rw [Function.onFun, Set.disjoint_left]
      rintro ⟨a, b⟩ ⟨ha1, _⟩ ⟨ha2, _⟩
      simp only [Set.mem_singleton_iff] at ha1 ha2
      exact hnm (ha1.symm.trans ha2)
    have hmeas_sec : ∀ n : A, MeasurableSet {b : B | (n, b) ∈ S} := fun n =>
      measurableSet_singleton n |> fun _ => hS.preimage (measurable_prodMk_left (x := n))
    have hmeas_slice : ∀ n : A, MeasurableSet ({n} ×ˢ {b : B | (n, b) ∈ S}) := fun n =>
      (measurableSet_singleton n).prod (hmeas_sec n)
    have hdecomp : S = ⋃ n : A, ({n} ×ˢ {b : B | (n, b) ∈ S}) := by
      ext ⟨a, b⟩
      simp
    rw [hdecomp, measure_iUnion hdisj hmeas_slice, measure_iUnion hdisj hmeas_slice]
    refine tsum_congr fun n => ?_
    rw [Measure.map_apply (Measurable.prodMk hX hY) (hmeas_slice n)]
    have hpre : (fun ω => (X ω, Y ω)) ⁻¹' ({n} ×ˢ {b : B | (n, b) ∈ S}) =
        {ω | X ω = n ∧ Y ω ∈ {b : B | (n, b) ∈ S}} := by
      ext ω; simp [eq_comm]
    rw [hpre, hslice n (hmeas_sec n)]
    rw [Measure.compProd_apply_prod (measurableSet_singleton n) (hmeas_sec n)]
    rw [lintegral_singleton]
    rw [Measure.map_apply hX (measurableSet_singleton n)]
    rfl
  exact hmeq

end Kallenberg.Internal.PointProcesses
