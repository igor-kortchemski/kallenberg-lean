/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.RandomWalk.RenewalDefinitions
public import Kallenberg.Markov.Basic
public import Kallenberg.Markov.Recurrence
public import Kallenberg.Markov.ProcessLaws
public import Kallenberg.RandomWalk.Recurrence
public import Kallenberg.Internal.RandomWalk.Returns

/-! # Auxiliary results: walks with an initial law

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.RenewalBasic`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

-- These results keep all the binders of the main statements.
set_option linter.unusedSectionVars false

universe u

namespace Kallenberg.Internal.Renewal

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A random walk based on `μ` and `ν` is almost surely the initial value plus the partial sums of
an i.i.d. sequence of law `μ` independent of the initial value. This checks `IsRandomWalkFrom`. -/
theorem isRandomWalkFrom_iff_exists_iid_sum {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → E} {μ ν : Measure E} :
    IsRandomWalkFrom X μ ν P ↔ HasLaw (X 0) ν P ∧ ∃ ξ : ℕ → Ω → E, iIndepFun ξ P ∧
      (∀ n, HasLaw (ξ n) μ P) ∧
      IndepFun (X 0) (fun ω n ↦ ξ n ω) P ∧
        ∀ᵐ ω ∂P, ∀ n, X n ω = X 0 ω + ∑ k ∈ Finset.range n, ξ k ω := by
  constructor
  · rintro ⟨h0, hW, hstep, hind⟩
    obtain ⟨ξ, hξi, hξd, hξsum⟩ :=
      (Kallenberg.isRandomWalk_iff_exists_iid_sum
        (X := fun n ω ↦ X n ω - X 0 ω) (P := P)).1 hW
    have hξ0law : HasLaw (ξ 0) μ P := by
      refine hstep.congr ?_
      filter_upwards [hξsum] with ω hω
      have h1 := hω 1
      simp only [Finset.sum_range_one] at h1
      exact h1.symm
    have hξlaw : ∀ n, HasLaw (ξ n) μ P := fun n ↦
      ⟨(hξd n).aemeasurable_fst, (hξd n).map_eq.trans hξ0law.map_eq⟩
    have hindξ : IndepFun (X 0) (fun ω n ↦ ξ n ω) P := by
      have hψ : Measurable (fun (y : ℕ → E) (n : ℕ) ↦ y (n + 1) - y n) :=
        measurable_pi_iff.2 fun n ↦ (measurable_pi_apply (n + 1)).sub (measurable_pi_apply n)
      have hcomp : IndepFun (X 0)
          ((fun (y : ℕ → E) (n : ℕ) ↦ y (n + 1) - y n) ∘
            fun ω n ↦ X n ω - X 0 ω) P :=
        hind.comp measurable_id hψ
      refine hcomp.congr (EventuallyEq.refl _ _) ?_
      filter_upwards [hξsum] with ω hω
      funext n
      dsimp only [Function.comp_apply]
      rw [hω (n + 1), hω n, Finset.sum_range_succ, add_sub_cancel_left]
    have hpath : ∀ᵐ ω ∂P, ∀ n, X n ω = X 0 ω + ∑ k ∈ Finset.range n, ξ k ω := by
      filter_upwards [hξsum] with ω hω n
      rw [← hω n]
      abel
    exact ⟨h0, ξ, hξi, hξlaw, hindξ, hpath⟩
  · rintro ⟨h0, ξ, hξi, hξlaw, hind, hsum⟩
    have hξd : ∀ n, IdentDistrib (ξ n) (ξ 0) P P := fun n ↦
      ⟨(hξlaw n).aemeasurable, (hξlaw 0).aemeasurable,
        (hξlaw n).map_eq.trans (hξlaw 0).map_eq.symm⟩
    have hYsum : ∀ᵐ ω ∂P, ∀ n, (fun n ω ↦ X n ω - X 0 ω) n ω =
        ∑ k ∈ Finset.range n, ξ k ω := by
      filter_upwards [hsum] with ω hω n
      rw [hω n]
      abel
    refine ⟨h0, ?_, ?_, ?_⟩
    · exact (Kallenberg.isRandomWalk_iff_exists_iid_sum
        (X := fun n ω ↦ X n ω - X 0 ω) (P := P)).2 ⟨ξ, hξi, hξd, hYsum⟩
    · refine (hξlaw 0).congr ?_
      filter_upwards [hsum] with ω hω
      have h1 := hω 1
      simp only [Finset.sum_range_one] at h1
      rw [h1]
      abel
    · have hψ' : Measurable (fun (x : ℕ → E) (n : ℕ) ↦ ∑ k ∈ Finset.range n, x k) :=
        Measurable.of_eval fun n ↦ Finset.measurable_fun_sum _ fun k _ ↦ measurable_pi_apply k
      have hcomp : IndepFun (X 0)
          ((fun (x : ℕ → E) (n : ℕ) ↦ ∑ k ∈ Finset.range n, x k) ∘
            fun ω n ↦ ξ n ω) P :=
        hind.comp measurable_id hψ'
      refine hcomp.congr (EventuallyEq.refl _ _) ?_
      filter_upwards [hsum] with ω hω
      funext n
      rw [Function.comp_apply, hω n]
      abel

/-- A random walk based on the law of its first step and the Dirac mass at zero is an ordinary
random walk, and conversely. This checks `IsRandomWalkFrom`. -/
theorem isRandomWalk_iff_isRandomWalkFrom_dirac {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → E} :
    IsRandomWalk X P ↔ IsRandomWalkFrom X (P.map (X 1)) (Measure.dirac 0) P := by
  constructor
  · intro hX
    have h0 : (fun ω ↦ X 0 ω) =ᵐ[P] fun _ => (0 : E) := hX.zero_ae
    have hX1m : AEMeasurable (X 1) P := by
      have hstep := (hX.identDistrib_step 0).aemeasurable_fst
      have h_eq : (fun ω ↦ X 1 ω) =ᵐ[P] (fun ω ↦ X (0 + 1) ω - X 0 ω) := by
        filter_upwards [h0] with ω hω
        simp [hω]
      exact hstep.congr h_eq.symm
    refine ⟨hasLaw_dirac_of_ae_eq h0, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · filter_upwards [] with ω
        simp
      · refine hX.iIndepFun_step.congr ?_
        intro n
        filter_upwards [] with ω
        abel
      · intro n
        refine Kallenberg.Internal.RandomWalk.identDistrib_congr_ae (hX.identDistrib_step n) ?_ ?_
        · filter_upwards [] with ω
          abel
        · filter_upwards [] with ω
          abel
    · refine (hasLaw_map hX1m).congr ?_
      filter_upwards [h0] with ω hω
      rw [hω, sub_zero]
    · refine (indepFun_const_left (0 : E) (fun ω (n : ℕ) ↦ X n ω - X 0 ω)).congr
        h0.symm (EventuallyEq.refl _ _)
  · rintro h
    have h0 : (fun ω ↦ X 0 ω) =ᵐ[P] fun _ => (0 : E) := h.hasLaw_zero.ae_eq_of_dirac
    refine ⟨h0, ?_, ?_⟩
    · refine h.isRandomWalk_sub.iIndepFun_step.congr ?_
      intro n
      filter_upwards [] with ω
      abel
    · intro n
      refine Kallenberg.Internal.RandomWalk.identDistrib_congr_ae (h.isRandomWalk_sub.identDistrib_step n) ?_ ?_
      · filter_upwards [] with ω
        abel
      · filter_upwards [] with ω
        abel

/-- Additive convolution distributes over a countable sum of measures. -/
theorem Measure.sum_conv {ι : Type*} [Countable ι] (ν : Measure E) (f : ι → Measure E)
    [∀ n, SFinite (f n)] [SFinite ν] :
    (Measure.sum fun n ↦ ν.conv (f n)) = ν.conv (Measure.sum f) := by
  rw [Measure.conv, Measure.prod_sum_right, Measure.map_sum measurable_add.aemeasurable]
  rfl

/-- The law of a finite sum of independent variables of law `μ` is a convolution power of `μ`. -/
theorem hasLaw_sum_range_convPower {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → E} {μ : Measure E} [IsProbabilityMeasure μ]
    (hξ : ∀ n, HasLaw (ξ n) μ P) (hind : iIndepFun ξ P) (n : ℕ) :
    HasLaw (fun ω ↦ ∑ k ∈ Finset.range n, ξ k ω) (μ.convPower n) P := by
  induction n with
  | zero =>
      have h : (fun ω ↦ ∑ k ∈ Finset.range 0, ξ k ω) = fun _ => (0 : E) := by
        funext ω; simp
      rw [h]
      exact hasLaw_dirac_of_ae_eq (ae_of_all P fun _ => rfl)
  | succ n ih =>
      have hprob : IsProbabilityMeasure (μ.convPower n) := isProbabilityMeasure_convPower μ n
      have hsum : (fun ω ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω) =
          fun ω ↦ (∑ k ∈ Finset.range n, ξ k ω) + ξ n ω := by
        funext ω; rw [Finset.sum_range_succ]
      rw [hsum]
      have hind2 : IndepFun (fun ω ↦ ∑ k ∈ Finset.range n, ξ k ω) (ξ n) P := by
        have h := hind.indepFun_finsetSum_of_notMem₀ (s := Finset.range n) (i := n)
          (fun k => (hξ k).aemeasurable) (by simp)
        have heq : (∑ j ∈ Finset.range n, ξ j) = (fun ω ↦ ∑ k ∈ Finset.range n, ξ k ω) := by
          funext ω
          rw [Finset.sum_apply]
        rwa [heq] at h
      have hlaw := hind2.hasLaw_add ih (hξ n)
      rwa [show (μ.convPower n).conv μ = μ.convPower (n + 1) from rfl] at hlaw

/-- For a random walk, the law of the vertex at time `n` is the `n`-fold convolution power of the
step law. -/
theorem isRandomWalk_hasLaw_convPower {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → E} {μ : Measure E}
    (hX : IsRandomWalk X P) (hμ : HasLaw (X 1) μ P) (n : ℕ) :
    HasLaw (X n) (μ.convPower n) P := by
  have hμprob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure_iff.1 inferInstance
  obtain ⟨ξ, hξi, hξd, hξsum⟩ :=
    (Kallenberg.isRandomWalk_iff_exists_iid_sum (X := X) (P := P)).1 hX
  have hξ0 : HasLaw (ξ 0) μ P := by
    refine hμ.congr ?_
    filter_upwards [hξsum] with ω hω
    have h1 := hω 1
    simp only [Finset.sum_range_one] at h1
    exact h1.symm
  have hξlaw : ∀ k, HasLaw (ξ k) μ P := fun k ↦
    ⟨(hξd k).aemeasurable_fst, (hξd k).map_eq.trans hξ0.map_eq⟩
  have hsumlaw := hasLaw_sum_range_convPower hξlaw hξi n
  refine hsumlaw.congr ?_
  filter_upwards [hξsum] with ω hω
  exact hω n

/-- For every pair of probability laws `μ` and `ν`, there is a random walk based on `μ` and `ν`. -/
theorem exists_isRandomWalkFrom (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → E),
      IsProbabilityMeasure P ∧ (∀ n, Measurable (X n)) ∧ IsRandomWalkFrom X μ ν P := by
  let Ω := E × (ℕ → E)
  let P : Measure Ω := ν.prod (Measure.infinitePi fun _ : ℕ => μ)
  let ξ : ℕ → Ω → E := fun n p => p.2 n
  let X : ℕ → Ω → E := fun n p => p.1 + ∑ k ∈ Finset.range n, p.2 k
  have hP : IsProbabilityMeasure P := inferInstance
  have hXm : ∀ n, Measurable (X n) := fun n ↦ by
    refine measurable_fst.add ?_
    exact Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).comp measurable_snd
  have hρ : P.map Prod.snd = Measure.infinitePi (fun _ : ℕ => μ) := by
    simp [P]
  have hξlaw (n : ℕ) : HasLaw (ξ n) μ P := by
    refine ⟨((measurable_pi_apply n).comp measurable_snd).aemeasurable, ?_⟩
    have hm : P.map (ξ n) = (P.map Prod.snd).map (fun z : ℕ → E => z n) := by
      calc P.map (ξ n) = P.map ((fun z : ℕ → E => z n) ∘ Prod.snd) := rfl
        _ = (P.map Prod.snd).map (fun z : ℕ → E => z n) :=
            (Measure.map_map (measurable_pi_apply n) measurable_snd).symm
    rw [hm, hρ, Measure.infinitePi_map_eval]
  have hξi : iIndepFun ξ P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' (fun n => (hξlaw n).aemeasurable)]
    simp_rw [(hξlaw _).map_eq]
    calc P.map (fun p n => ξ n p) = P.map Prod.snd := by rfl
      _ = Measure.infinitePi (fun _ : ℕ => μ) := hρ
  have hX0law : HasLaw (X 0) ν P := by
    have hf : X 0 = Prod.fst := by funext p; simp [X]
    refine ⟨(hXm 0).aemeasurable, ?_⟩
    rw [hf, show P = ν.prod (Measure.infinitePi fun _ : ℕ => μ) from rfl,
      Measure.map_fst_prod]
    simp
  have hindep : IndepFun (X 0) (fun p n => ξ n p) P := by
    have hprod : IndepFun (fun p : Ω => p.1) (fun p : Ω => p.2) P :=
      indepFun_prod (μ := ν) (ν := Measure.infinitePi fun _ : ℕ => μ)
        measurable_id measurable_id
    have hcomp : IndepFun (fun p : Ω => p.1)
        ((fun (z : ℕ → E) (n : ℕ) => z n) ∘ fun p : Ω => p.2) P :=
      hprod.comp measurable_id (measurable_pi_iff.2 fun n => measurable_pi_apply n)
    refine hcomp.congr ?_ ?_
    · filter_upwards [] with p
      simp [X]
    · exact Eventually.of_forall fun p => rfl
  have hsum : ∀ᵐ p ∂P, ∀ n, X n p = X 0 p + ∑ k ∈ Finset.range n, ξ k p := by
    refine Eventually.of_forall fun p n => ?_
    simp [X, ξ]
  refine ⟨Ω, inferInstance, P, X, hP, hXm, ?_⟩
  exact isRandomWalkFrom_iff_exists_iid_sum.2 ⟨hX0law, ξ, hξi, hξlaw, hindep, hsum⟩

/-- The intensity of the occupation measure of a walk based on `μ` and `ν` is the convolution of `ν`
with the renewal measure of `μ`. -/
theorem occupationIntensity_eq_conv_renewalMeasure {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → E} {μ ν : Measure E} (hX : IsRandomWalkFrom X μ ν P) :
    occupationIntensity X P = ν.conv μ.renewalMeasure := by
  let Y : ℕ → Ω → E := fun n ω ↦ X n ω - X 0 ω
  have hY : IsRandomWalk Y P := hX.isRandomWalk_sub
  have hμprob : IsProbabilityMeasure μ := hX.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
  have hνprob : IsProbabilityMeasure ν := hX.hasLaw_zero.isProbabilityMeasure_iff.1 inferInstance
  have hYm (n : ℕ) : AEMeasurable (Y n) P :=
    Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hY n
  have hXm (n : ℕ) : AEMeasurable (X n) P := by
    have hxy : X n =ᵐ[P] fun ω => X 0 ω + Y n ω :=
      Eventually.of_forall fun ω => by simp [Y]
    exact (hX.hasLaw_zero.aemeasurable.add (hYm n)).congr hxy.symm
  have hlawY (n : ℕ) : HasLaw (Y n) (μ.convPower n) P :=
    isRandomWalk_hasLaw_convPower hY (by simpa [Y] using hX.hasLaw_step) n
  have hlawXn (n : ℕ) : P.map (X n) = ν.conv (μ.convPower n) := by
    have hprob : IsProbabilityMeasure (μ.convPower n) := isProbabilityMeasure_convPower μ n
    have hind : IndepFun (X 0) (Y n) P :=
      hX.indepFun.comp measurable_id (measurable_pi_apply n)
    have hlaw := hind.hasLaw_add hX.hasLaw_zero (hlawY n)
    have hxy : X n =ᵐ[P] fun ω => X 0 ω + Y n ω :=
      Eventually.of_forall fun ω => by simp [Y]
    exact (hlaw.congr hxy).map_eq
  rw [(Kallenberg.lintegral_occupationIntensity hXm).2]
  simp_rw [hlawXn]
  have hsf : ∀ n, SFinite (μ.convPower n) := fun n => by
    have hprob : IsProbabilityMeasure (μ.convPower n) := isProbabilityMeasure_convPower μ n
    infer_instance
  rw [Measure.sum_conv ν (fun n => μ.convPower n)]
  rfl

/-! ### The walk on the space of steps -/

section Path

/-- The walk with the steps `x 0, x 1, …`, started at `0`. -/
def nodePathWalk (n : ℕ) (x : ℕ → E) : E := ∑ i ∈ Finset.range n, x i

private lemma measurable_nodePathWalk (n : ℕ) :
    Measurable (nodePathWalk n : (ℕ → E) → E) :=
  Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma nodePathWalk_add (k n : ℕ) (x : ℕ → E) :
    nodePathWalk (k + n) x = nodePathWalk k x + nodePathWalk n fun i ↦ x (k + i) :=
  Finset.sum_range_add _ _ _

/-- The law of an i.i.d. sequence of steps. -/
noncomputable abbrev nodeStepLaw (μ : Measure E) : Measure (ℕ → E) :=
  Measure.infinitePi fun _ : ℕ ↦ μ

variable {μ : Measure E} [IsProbabilityMeasure μ]

/-- The first entrance estimate on the space of steps: if the differences of points of `A` belong to
`B`, the expected number of visits to `A` is at most the one for `B`. -/
private lemma tsum_nodeStepLaw_mem_le {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : ∀ x ∈ A, ∀ y ∈ A, y - x ∈ B) :
    ∑' n, nodeStepLaw μ {x | nodePathWalk n x ∈ A} ≤
      ∑' n, nodeStepLaw μ {x | nodePathWalk n x ∈ B} := by
  let T : ℕ → Set (ℕ → E) := fun k ↦
    {x | nodePathWalk k x ∈ A ∧ ∀ j < k, nodePathWalk j x ∉ A}
  have hT k : MeasurableSet[pastSteps E k] (T k) := by
    have : T k = nodePathWalk k ⁻¹' A ∩ ⋂ j ∈ Set.Iio k, (nodePathWalk j ⁻¹' A)ᶜ := by
      ext x; simp [T]
    rw [this]
    refine MeasurableSet.inter (measurable_sum_range_pastSteps le_rfl hA) ?_
    exact MeasurableSet.biInter (Set.to_countable _) fun j hj ↦
      (measurable_sum_range_pastSteps (le_of_lt hj) hA).compl
  have hle k : pastSteps E k ≤ MeasurableSpace.pi :=
    iSup₂_le fun i _ ↦ (measurable_pi_apply i).comap_le
  have hT1 : ∑' k, nodeStepLaw μ (T k) ≤ 1 := by
    refine (tsum_measure_le_measure_univ
      (fun k ↦ (hle k _ (hT k)).nullMeasurableSet) ?_).trans prob_le_one
    refine fun j k hjk ↦ Disjoint.aedisjoint (Set.disjoint_left.2 fun x hj hk ↦ ?_)
    rcases lt_or_gt_of_ne hjk with h | h
    · exact hk.2 j h hj.1
    · exact hj.2 k h hk.1
  have h1 n : nodeStepLaw μ {x | nodePathWalk n x ∈ A} ≤
      ∑' k, nodeStepLaw μ (T k ∩ {x | nodePathWalk n x ∈ A}) := by
    refine (measure_mono fun x hx ↦ ?_).trans (measure_iUnion_le _)
    classical
    have hex : ∃ k, nodePathWalk k x ∈ A := ⟨n, hx⟩
    exact Set.mem_iUnion.2 ⟨Nat.find hex,
      ⟨Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj⟩, hx⟩
  have h2 k : ∑' n, nodeStepLaw μ (T k ∩ {x | nodePathWalk n x ∈ A}) ≤
      nodeStepLaw μ (T k) * ∑' n, nodeStepLaw μ {x | nodePathWalk n x ∈ B} := by
    rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := k), ← ENNReal.tsum_mul_left]
    have h0 : ∑ n ∈ Finset.range k,
        nodeStepLaw μ (T k ∩ {x | nodePathWalk n x ∈ A}) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have : T k ∩ {x | nodePathWalk n x ∈ A} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx ↦ hx.1.2 n (Finset.mem_range.1 hn) hx.2
      rw [this, measure_empty]
    rw [h0, zero_add]
    refine ENNReal.tsum_le_tsum fun n ↦ ?_
    rw [← infinitePi_inter_preimage_shift (μ := μ) k (B := {x | nodePathWalk n x ∈ B})
      (hT k) (measurable_nodePathWalk n hB)]
    refine measure_mono fun x hx ↦ ⟨hx.1, ?_⟩
    have h3 : nodePathWalk (n + k) x ∈ A := hx.2
    have h4 := hAB _ hx.1.1 _ h3
    rw [add_comm n k, nodePathWalk_add, add_sub_cancel_left] at h4
    exact h4
  calc ∑' n, nodeStepLaw μ {x | nodePathWalk n x ∈ A}
      ≤ ∑' n, ∑' k, nodeStepLaw μ (T k ∩ {x | nodePathWalk n x ∈ A}) :=
        ENNReal.tsum_le_tsum h1
    _ = ∑' k, ∑' n, nodeStepLaw μ (T k ∩ {x | nodePathWalk n x ∈ A}) := ENNReal.tsum_comm
    _ ≤ ∑' k, nodeStepLaw μ (T k) * ∑' n, nodeStepLaw μ {x | nodePathWalk n x ∈ B} :=
        ENNReal.tsum_le_tsum h2
    _ = (∑' k, nodeStepLaw μ (T k)) * ∑' n, nodeStepLaw μ {x | nodePathWalk n x ∈ B} :=
        ENNReal.tsum_mul_right
    _ ≤ 1 * ∑' n, nodeStepLaw μ {x | nodePathWalk n x ∈ B} := by gcongr
    _ = _ := one_mul _

end Path

/-- A random walk has the law of the walk on the space of its steps. -/
theorem isRandomWalk_exists_identDistrib_pathWalk {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → E} (hX : IsRandomWalk X P) :
    ∃ μ : Measure E, IsProbabilityMeasure μ ∧
      IdentDistrib (fun ω n ↦ X n ω) (fun x n ↦ nodePathWalk n x) P (nodeStepLaw μ) := by
  let ξ : ℕ → Ω → E := fun n ω ↦ X (n + 1) ω - X n ω
  have hξ n : AEMeasurable (ξ n) P := (hX.identDistrib_step n).aemeasurable_fst
  let μ : Measure E := P.map (ξ 0)
  have hμ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (P.map (ξ 0)))
  refine ⟨μ, hμ, ?_⟩
  have h1 : IdentDistrib (fun ω n ↦ ξ n ω) (fun (x : ℕ → E) n ↦ x n) P (nodeStepLaw μ) := by
    refine IdentDistrib.pi (Y := fun n (x : ℕ → E) ↦ x n)
      (fun n ↦ ⟨hξ n, (measurable_pi_apply n).aemeasurable, ?_⟩) hX.iIndepFun_step
      (iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id)
    rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) n).map_eq]
    exact (hX.identDistrib_step n).map_eq
  have h2 := h1.comp (u := fun x n ↦ nodePathWalk n x)
    (Measurable.of_eval measurable_nodePathWalk)
  refine IdentDistrib.trans (IdentDistrib.symm (IdentDistrib.of_ae_eq h2.aemeasurable_fst ?_)) h2
  filter_upwards [hX.zero_ae] with ω hω
  funext n
  simp only [Function.comp_apply, nodePathWalk, ξ]
  rw [Finset.sum_range_sub (fun i ↦ X i ω), hω, sub_zero]

/-- Two processes with the same path law have the same occupation intensity. -/
theorem occupationIntensity_eq_of_identDistrib {Ω Ω' : Type*} {m : MeasurableSpace Ω}
    {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {X : ℕ → Ω → E} {Y : ℕ → Ω' → E}
    (h : IdentDistrib (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P P') :
    occupationIntensity X P = occupationIntensity Y P' := by
  have h' n : IdentDistrib (X n) (Y n) P P' := h.comp (measurable_pi_apply n)
  rw [(Kallenberg.lintegral_occupationIntensity fun n ↦ (h' n).aemeasurable_fst).2,
    (Kallenberg.lintegral_occupationIntensity fun n ↦ (h' n).aemeasurable_snd).2]
  congr 1
  funext n
  exact (h' n).map_eq

/-- First entrance estimate for a random walk: if the differences of points of `A` belong to `C`,
the intensity of visits of the walk to `A` is at most the intensity of visits to `C`. -/
theorem occupationIntensity_le_of_sub_mem {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → E} (hX : IsRandomWalk X P) {A C : Set E}
    (hA : MeasurableSet A) (hC : MeasurableSet C) (hAC : ∀ x ∈ A, ∀ y ∈ A, y - x ∈ C) :
    occupationIntensity X P A ≤ occupationIntensity X P C := by
  obtain ⟨μ, hμ, hident⟩ := isRandomWalk_exists_identDistrib_pathWalk hX
  let Z : ℕ → (ℕ → E) → E := fun n x ↦ nodePathWalk n x
  have hZ (n : ℕ) : Measurable (Z n) := measurable_nodePathWalk n
  have hpath (S : Set E) (hS : MeasurableSet S) :
      occupationIntensity Z (nodeStepLaw μ) S =
        ∑' n, nodeStepLaw μ {x | nodePathWalk n x ∈ S} := by
    rw [(Kallenberg.lintegral_occupationIntensity
      (fun n ↦ (hZ n).aemeasurable)).2, Measure.sum_apply _ hS]
    exact tsum_congr fun n ↦ Measure.map_apply (measurable_nodePathWalk n) hS
  rw [occupationIntensity_eq_of_identDistrib hident, hpath A hA, hpath C hC]
  exact tsum_nodeStepLaw_mem_le (μ := μ) hA hC hAC

/-- Translating a path by a fixed vector does not change whether its norm tends to infinity. -/
private lemma tendsto_norm_sub_iff (x : ℕ → E) (v : E) :
    Tendsto (fun n ↦ ‖x n - v‖) atTop atTop ↔ Tendsto (fun n ↦ ‖x n‖) atTop atTop := by
  constructor
  · intro h
    refine tendsto_atTop.2 fun R ↦ ?_
    filter_upwards [h.eventually_gt_atTop (R + ‖v‖)] with n hn
    have h1 : ‖x n - v‖ ≤ ‖x n‖ + ‖v‖ := norm_sub_le (x n) v
    linarith
  · intro h
    refine tendsto_atTop.2 fun R ↦ ?_
    filter_upwards [h.eventually_gt_atTop (R + ‖v‖)] with n hn
    have h1 : ‖x n‖ - ‖v‖ ≤ ‖x n - v‖ := (abs_le.1 (abs_norm_sub_norm_le (x n) v)).2
    linarith

/-- A walk with an arbitrary initial law is transient iff the walk started at zero is, and
transience implies that the intensity of its occupation measure is locally finite. -/
theorem isTransientWalk_iff_sub_and_isBoundedlyFinite {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → E} {μ ν : Measure E} (hX : IsRandomWalkFrom X μ ν P) :
    (IsTransientWalk X P ↔ IsTransientWalk (fun n ω ↦ X n ω - X 0 ω) P) ∧
      (IsTransientWalk X P → (occupationIntensity X P).IsBoundedlyFinite) := by
  let Y : ℕ → Ω → E := fun n ω ↦ X n ω - X 0 ω
  have hiff : IsTransientWalk X P ↔ IsTransientWalk Y P := by
    constructor
    · intro h
      filter_upwards [h] with ω hω
      exact (tendsto_norm_sub_iff (fun n ↦ X n ω) (X 0 ω)).2 hω
    · intro h
      filter_upwards [h] with ω hω
      exact (tendsto_norm_sub_iff (fun n ↦ X n ω) (X 0 ω)).1 hω
  refine ⟨hiff, fun ht => ?_⟩
  have hY : IsRandomWalk Y P := hX.isRandomWalk_sub
  have hμprob : IsProbabilityMeasure μ := hX.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
  have hνprob : IsProbabilityMeasure ν := hX.hasLaw_zero.isProbabilityMeasure_iff.1 inferInstance
  have htY : IsTransientWalk Y P := hiff.1 ht
  have hVbf : (occupationIntensity Y P).IsBoundedlyFinite :=
    (Kallenberg.isTransientWalk_iff_not_isRecurrentWalk_and_iff_isBoundedlyFinite hY).2.1 htY
  have hYm (n : ℕ) : AEMeasurable (Y n) P :=
    Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hY n
  have hV : occupationIntensity Y P = μ.renewalMeasure := by
    rw [(Kallenberg.lintegral_occupationIntensity hYm).2]
    have hlawY : ∀ n, P.map (Y n) = μ.convPower n := fun n =>
      (isRandomWalk_hasLaw_convPower hY (by simpa [Y] using hX.hasLaw_step) n).map_eq
    simp_rw [hlawY]
    rfl
  have hocc : occupationIntensity X P = ν.conv (occupationIntensity Y P) := by
    rw [occupationIntensity_eq_conv_renewalMeasure hX, ← hV]
  rw [hocc]
  refine ⟨fun B hBnd => ?_⟩
  obtain ⟨R, hR⟩ := hBnd.subset_closedBall 0
  refine (measure_mono hR).trans_lt ?_
  let C : Set E := Metric.closedBall 0 (2 * |R| + 2)
  have hCmeas : MeasurableSet C := Metric.isClosed_closedBall.measurableSet
  have hCbdd : Bornology.IsBounded C := Metric.isBounded_closedBall
  have hCfin : (occupationIntensity Y P) C < ∞ :=
    hVbf.measure_lt_top_of_isBounded hCbdd
  have hmeas_add : Measurable (fun p : E × E ↦ p.1 + p.2) := measurable_add
  have hballmeas : MeasurableSet (Metric.closedBall (0 : E) R) :=
    Metric.isClosed_closedBall.measurableSet
  have hconv : (ν.conv (occupationIntensity Y P)) (Metric.closedBall 0 R)
      ≤ ∫⁻ x, (occupationIntensity Y P) ((fun y : E => x + y) ⁻¹' Metric.closedBall 0 R) ∂ν := by
    rw [Measure.conv, Measure.map_apply hmeas_add hballmeas]
    exact Measure.prod_apply_le (hmeas_add hballmeas)
  have hbound (x : E) :
      (occupationIntensity Y P) ((fun y : E => x + y) ⁻¹' Metric.closedBall 0 R) ≤
        (occupationIntensity Y P) C := by
    refine occupationIntensity_le_of_sub_mem hY ?_ hCmeas ?_
    · exact (measurable_const_add x) hballmeas
    · intro y1 hy1 y2 hy2
      have h1 : ‖x + y1‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_eq_norm, add_comm] using hy1
      have h2 : ‖x + y2‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_eq_norm, add_comm] using hy2
      rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
      have htri : ‖(x + y2) - (x + y1)‖ ≤ ‖x + y2‖ + ‖x + y1‖ := norm_sub_le _ _
      have hsub : y2 - y1 = (x + y2) - (x + y1) := by abel
      rw [hsub]
      linarith [le_abs_self R]
  have hconst : ∫⁻ _ : E, (occupationIntensity Y P) C ∂ν = (occupationIntensity Y P) C := by
    rw [lintegral_const, measure_univ, mul_one]
  calc (ν.conv (occupationIntensity Y P)) (Metric.closedBall 0 R)
      ≤ ∫⁻ x, (occupationIntensity Y P) ((fun y : E => x + y) ⁻¹' Metric.closedBall 0 R) ∂ν := hconv
    _ ≤ ∫⁻ _ : E, (occupationIntensity Y P) C ∂ν := lintegral_mono hbound
    _ = (occupationIntensity Y P) C := hconst
    _ < ∞ := hCfin

/-! ### Transition kernels of walks -/

/-- The kernel `x ↦ μ.map (y ↦ y + x)` composed with a measure `ρ` is the image of `ρ ⊗ μ` by
addition. -/
private lemma kernel_comp_eq_map_prod_add {μ : Measure E} [IsProbabilityMeasure μ] (κ : Kernel E E)
    (hκ : ∀ x, κ x = μ.map fun y ↦ y + x) (ρ : Measure E) :
    κ ∘ₘ ρ = (ρ.prod μ).map (fun p : E × E => p.1 + p.2) := by
  ext B hB
  rw [Measure.map_apply measurable_add hB, Measure.bind_apply hB κ.aemeasurable,
    Measure.prod_apply (measurable_add hB)]
  refine lintegral_congr fun x => ?_
  rw [hκ x, Measure.map_apply (measurable_add_const x) hB]
  congr 1
  ext y
  simp [add_comm]

/-- If `U` is independent of `(W, V)` and `W` is independent of `V`, then `(U, W)` is independent of
`V`. -/
private theorem indepFun_prodMk_left' {Ω α β γ : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {U : Ω → α} {W : Ω → β} {V : Ω → γ} (hU : Measurable U) (hW : Measurable W)
    (hV : Measurable V) (h1 : IndepFun U (fun ω ↦ (W ω, V ω)) P) (h2 : IndepFun W V P) :
    IndepFun (fun ω ↦ (U ω, W ω)) V P := by
  refine (indepFun_iff_map_prod_eq_prod_map_map (hU.prodMk hW).aemeasurable hV.aemeasurable).2 ?_
  refine Measure.ext_prod₃_iff'.2 fun {a b c} ha hb hc ↦ ?_
  rw [Measure.prod_prod, Measure.map_apply ((hU.prodMk hW).prodMk hV) ((ha.prod hb).prod hc),
    Measure.map_apply (hU.prodMk hW) (ha.prod hb), Measure.map_apply hV hc]
  have e1 := h1.measure_inter_preimage_eq_mul _ _ ha (hb.prod hc)
  have e2 := h2.measure_inter_preimage_eq_mul _ _ hb hc
  have e3 := h1.measure_inter_preimage_eq_mul _ _ ha (hb.prod MeasurableSet.univ)
  simp only [Set.mk_preimage_prod, Set.preimage_univ, Set.inter_univ] at e1 e2 e3 ⊢
  rw [Set.inter_assoc, e1, e2, e3, mul_assoc]

/-- On an event of a σ-field `𝓖`, the joint law of `(F, G)` is the product of the law of `F` and the
law of `G` when `G` is independent of `𝓖` and `F` is `𝓖`-measurable. -/
private lemma map_pair_eq_prod_of_indep {Ω : Type*} {𝓖 : MeasurableSpace Ω} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F G : Ω → E} {μ : Measure E} {A : Set Ω}
    (hA : MeasurableSet[𝓖] A) (hFm : Measurable[𝓖] F) (hF : Measurable F) (hG : Measurable G)
    (hGlaw : HasLaw G μ P) (hIndep : Indep 𝓖 (MeasurableSpace.comap G inferInstance) P) :
    (P.restrict A).map (fun ω => (F ω, G ω)) = ((P.restrict A).map F).prod μ := by
  have hμprob : IsProbabilityMeasure μ := hGlaw.isProbabilityMeasure_iff.1 inferInstance
  refine (Measure.prod_eq fun S T hS hT => ?_).symm
  have hpre : MeasurableSet ((fun ω => (F ω, G ω)) ⁻¹' (S ×ˢ T)) :=
    (hF.prodMk hG) (hS.prod hT)
  have hAevent : MeasurableSet[𝓖] (A ∩ F ⁻¹' S) := hA.inter (hFm hS)
  have hDmeas : MeasurableSet[MeasurableSpace.comap G inferInstance] (G ⁻¹' T) :=
    ⟨T, hT, rfl⟩
  have hgl : P (G ⁻¹' T) = μ T := by
    rw [← Measure.map_apply_of_aemeasurable hGlaw.aemeasurable hT, hGlaw.map_eq]
  have hL : (P.restrict A).map (fun ω => (F ω, G ω)) (S ×ˢ T) =
      P (A ∩ (F ⁻¹' S ∩ G ⁻¹' T)) := by
    rw [Measure.map_apply (hF.prodMk hG) (hS.prod hT), Measure.restrict_apply hpre]
    congr 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
    tauto
  have hR : ((P.restrict A).map F) S = P (A ∩ F ⁻¹' S) := by
    rw [Measure.map_apply hF hS, Measure.restrict_apply (hF hS), Set.inter_comm (F ⁻¹' S) A]
  rw [hL, hR]
  have hind := (Indep_iff _ _ _).1 hIndep (A ∩ F ⁻¹' S) (G ⁻¹' T) hAevent hDmeas
  rw [show A ∩ (F ⁻¹' S ∩ G ⁻¹' T) = (A ∩ F ⁻¹' S) ∩ G ⁻¹' T by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage]; tauto, hind, ← hgl]

/-- A walk based on `μ` and `ν` has the Markov transition kernels `x ↦ μ.map (y ↦ y + x)`. -/
private lemma isRandomWalkFrom_to_hasTransitionKernels {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E} (hXm : ∀ n, Measurable (X n))
    {μ ν : Measure E} {κ : Kernel E E} (hκ : ∀ x, κ x = μ.map fun y ↦ y + x)
    (hX : IsRandomWalkFrom X μ ν P) :
    HasLaw (X 0) ν P ∧
      HasTransitionKernels X (Filtration.induced X hXm) (fun k n ↦ κ ^ (n - k)) P := by
  have hμprob : IsProbabilityMeasure μ := hX.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
  have hκmarkov : IsMarkovKernel κ := ⟨fun x => by rw [hκ x]; infer_instance⟩
  let 𝓕 := Filtration.induced X hXm
  have hadapted : Adapted 𝓕 X := (Filtration.induced_le_iff hXm).1 le_rfl
  let Y : ℕ → Ω → E := fun n ω => X n ω - X 0 ω
  have hY : IsRandomWalk Y P := hX.isRandomWalk_sub
  have hYm (n : ℕ) : Measurable (Y n) := (hXm n).sub (hXm 0)
  let D : ℕ → Ω → E := fun k ω => X (k + 1) ω - X k ω
  have hDm (k : ℕ) : Measurable (D k) := (hXm (k + 1)).sub (hXm k)
  have hD0law : HasLaw (D 0) μ P := by simpa [D] using hX.hasLaw_step
  have hDd : ∀ k, IdentDistrib (D k) (D 0) P P := by
    intro k
    refine Kallenberg.Internal.RandomWalk.identDistrib_congr_ae (hX.isRandomWalk_sub.identDistrib_step k) ?_ ?_
    · filter_upwards [] with ω
      simp only [D]
      abel
    · filter_upwards [] with ω
      simp only [D]
      abel
  have hDlaw (k : ℕ) : HasLaw (D k) μ P :=
    ⟨(hDd k).aemeasurable_fst, (hDd k).map_eq.trans hD0law.map_eq⟩
  have hX0indepD : IndepFun (X 0) (fun ω k => D k ω) P := by
    have hψ : Measurable (fun (y : ℕ → E) (k : ℕ) => y (k + 1) - y k) :=
      measurable_pi_iff.2 fun k => (measurable_pi_apply (k + 1)).sub (measurable_pi_apply k)
    have hcomp := hX.indepFun.comp measurable_id hψ
    refine hcomp.congr (EventuallyEq.refl _ _) (Eventually.of_forall fun ω => ?_)
    funext k
    simp only [Function.comp_apply, D]
    abel
  have hYfor := Kallenberg.isRandomWalkFor_induced hYm hY
  have hIndep_n (n : ℕ) : Indep (𝓕 n) (MeasurableSpace.comap (D n) inferInstance) P := by
    let T : Ω → E × (Fin (n + 1) → E) :=
      fun ω => (X 0 ω, fun j : Fin (n + 1) => Y j.val ω)
    have h𝓕eq : 𝓕 n = MeasurableSpace.comap T inferInstance := by
      apply le_antisymm
      · refine iSup₂_le fun k hk => ?_
        have hTmeas_k : Measurable[MeasurableSpace.comap T inferInstance] (X k) := by
          have hF : Measurable (fun p : E × (Fin (n + 1) → E) =>
              p.1 + p.2 ⟨k, Nat.lt_succ_of_le hk⟩) :=
            measurable_fst.add ((measurable_pi_apply _).comp measurable_snd)
          have hcomp := hF.comp (comap_measurable T)
          convert hcomp using 1
          funext ω
          simp only [Function.comp_apply, T, Y]
          abel
        exact hTmeas_k.comap_le
      · have hX0𝓕 : Measurable[𝓕 n] (X 0) :=
          (hadapted 0).mono (𝓕.mono (Nat.zero_le n)) le_rfl
        have hYrel (j : Fin (n + 1)) : Measurable[𝓕 n] (Y j.val) :=
          ((hadapted j.val).mono (𝓕.mono (Nat.le_of_lt_succ j.isLt)) le_rfl).sub hX0𝓕
        have hWrel : Measurable[𝓕 n] (fun ω (j : Fin (n + 1)) => Y j.val ω) := by
          refine Measurable.of_comap_le ?_
          rw [MeasurableSpace.comap_process_pi
            (fun (j : Fin (n + 1)) (ω : Ω) => Y j.val ω)]
          exact iSup_le fun j => (hYrel j).comap_le
        exact (hX0𝓕.prodMk hWrel).comap_le
    let W : Ω → Fin (n + 1) → E := fun ω j => Y j.val ω
    have hWm : Measurable W := measurable_pi_iff.2 fun j => hYm j.val
    have h1 : IndepFun (X 0) (fun ω => (W ω, D n ω)) P := by
      let φ : (ℕ → E) → (Fin (n + 1) → E) × E :=
        fun y => (fun j : Fin (n + 1) => y j.val, y (n + 1) - y n)
      have hφ₁ : Measurable (fun y : ℕ → E => fun j : Fin (n + 1) => y j.val) :=
        measurable_pi_iff.2 fun j => measurable_pi_apply j.val
      have hφ₂ : Measurable (fun y : ℕ → E => y (n + 1) - y n) :=
        (measurable_pi_apply (n + 1)).sub (measurable_pi_apply n)
      have hφ : Measurable φ := hφ₁.prodMk hφ₂
      have hcomp := hX.indepFun.comp measurable_id hφ
      refine hcomp.congr (EventuallyEq.refl _ _) (Eventually.of_forall fun ω => ?_)
      simp only [Function.comp_apply, φ, W, D]
      apply Prod.ext
      · rfl
      · abel_nf
    have h2 : IndepFun W (D n) P := by
      have hWle : MeasurableSpace.comap W inferInstance ≤ Filtration.induced Y hYm n := by
        have hYad : Adapted (Filtration.induced Y hYm) Y :=
          (Filtration.induced_le_iff hYm).1 le_rfl
        have hWrel : Measurable[Filtration.induced Y hYm n] W := by
          refine Measurable.of_comap_le ?_
          rw [MeasurableSpace.comap_process_pi
            (fun (j : Fin (n + 1)) (ω : Ω) => Y j.val ω)]
          exact iSup_le fun j =>
            (((hYad j.val).mono ((Filtration.induced Y hYm).mono
              (Nat.le_of_lt_succ j.isLt)) le_rfl).comap_le)
        exact hWrel.comap_le
      have hindY : Indep (Filtration.induced Y hYm n)
          (MeasurableSpace.comap (D n) inferInstance) P := by
        have hstep := hYfor.indep_step n
        have heq : MeasurableSpace.comap (fun ω => Y (n + 1) ω - Y n ω) inferInstance =
            MeasurableSpace.comap (D n) inferInstance := by
          congr 1
          funext ω
          simp only [Y, D]
          abel
        rwa [heq] at hstep
      exact (IndepFun_iff_Indep W (D n) P).2
        (indep_of_indep_of_le_left hindY hWle)
    have hind_pair : IndepFun (fun ω => (X 0 ω, W ω)) (D n) P :=
      indepFun_prodMk_left' (hXm 0) hWm (hDm n) h1 h2
    have hindT : Indep (MeasurableSpace.comap T inferInstance)
        (MeasurableSpace.comap (D n) inferInstance) P := by
      have := (IndepFun_iff_Indep (fun ω => (X 0 ω, W ω)) (D n) P).1 hind_pair
      simpa [T, W] using this
    rwa [← h𝓕eq] at hindT
  have hcond (n : ℕ) : ∀ ⦃B⦄, MeasurableSet B →
      P⟦X (n + 1) ⁻¹' B | 𝓕 n⟧ =ᵐ[P] fun ω => (κ (X n ω)).real B := by
    refine (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict
      (𝓕.le n) (hadapted n) (hXm (n + 1)) κ).2 fun A hA => ?_
    have hpair := map_pair_eq_prod_of_indep (𝓖 := 𝓕 n) (hA := hA) (hFm := hadapted n)
      (hF := hXm n) (hG := hDm n) (hGlaw := hDlaw n) (hIndep := hIndep_n n)
    calc (P.restrict A).map (X (n + 1))
        = (P.restrict A).map ((fun p : E × E => p.1 + p.2) ∘
            fun ω => (X n ω, D n ω)) := by
          congr 1
          funext ω
          simp only [D, Function.comp_apply]
          abel
      _ = ((P.restrict A).map (fun ω => (X n ω, D n ω))).map (fun p : E × E => p.1 + p.2) :=
          (Measure.map_map measurable_add ((hXm n).prodMk (hDm n))).symm
      _ = (((P.restrict A).map (X n)).prod μ).map (fun p : E × E => p.1 + p.2) := by rw [hpair]
      _ = κ ∘ₘ ((P.restrict A).map (X n)) := (kernel_comp_eq_map_prod_add κ hκ _).symm
  refine ⟨hX.hasLaw_zero, ?_⟩
  rw [Kallenberg.hasTransitionKernels_pow_iff κ]
  exact ⟨hadapted, fun n B hB => hcond n hB⟩

/-- Being a walk based on `μ` and `ν` depends only on the law of the path. -/
theorem isRandomWalkFrom_of_identDistrib_path {Ω Ω' : Type*} {m : MeasurableSpace Ω}
    {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {X : ℕ → Ω → E} {X' : ℕ → Ω' → E} {μ ν : Measure E}
    (h : IdentDistrib (fun ω n ↦ X n ω) (fun ω' n ↦ X' n ω') P P')
    (hX' : IsRandomWalkFrom X' μ ν P') :
    IsRandomWalkFrom X μ ν P := by
  let Y : ℕ → Ω → E := fun n ω => X n ω - X 0 ω
  let Y' : ℕ → Ω' → E := fun n ω => X' n ω - X' 0 ω
  have h0 : IdentDistrib (X 0) (X' 0) P P' := h.comp (measurable_pi_apply 0)
  have hlaw0 : HasLaw (X 0) ν P :=
    ⟨h0.aemeasurable_fst, h0.map_eq.trans hX'.hasLaw_zero.map_eq⟩
  have hstep : IdentDistrib (fun ω => X 1 ω - X 0 ω)
      (fun ω' => X' 1 ω' - X' 0 ω') P P' :=
    h.comp ((measurable_pi_apply 1).sub (measurable_pi_apply 0))
  have hlawstep : HasLaw (fun ω => X 1 ω - X 0 ω) μ P :=
    ⟨hstep.aemeasurable_fst, hstep.map_eq.trans hX'.hasLaw_step.map_eq⟩
  have hYpath : IdentDistrib (fun ω n => Y n ω) (fun ω' n => Y' n ω') P P' := by
    refine Kallenberg.Internal.RandomWalk.identDistrib_congr_ae
      (h.comp (measurable_pi_iff.2 fun n => (measurable_pi_apply n).sub (measurable_pi_apply 0)))
      ?_ ?_
    · filter_upwards [] with ω
      funext n
      simp [Y]
    · filter_upwards [] with ω
      funext n
      simp [Y']
  have hYsteps : IdentDistrib (fun ω n => Y (n + 1) ω - Y n ω)
      (fun ω' n => Y' (n + 1) ω' - Y' n ω') P P' :=
    hYpath.comp (measurable_pi_iff.2 fun n =>
      (measurable_pi_apply (n + 1)).sub (measurable_pi_apply n))
  have hYstep_i : iIndepFun (fun n ω => Y (n + 1) ω - Y n ω) P :=
    Kallenberg.Internal.RandomWalk.iIndepFun_of_identDistrib hYsteps.symm
      hX'.isRandomWalk_sub.iIndepFun_step
  have hYstep_one (n : ℕ) : IdentDistrib (fun ω => Y (n + 1) ω - Y n ω)
      (fun ω => Y 1 ω - Y 0 ω) P P := by
    have h1 := hYsteps.comp (measurable_pi_apply n)
    have h2 := hX'.isRandomWalk_sub.identDistrib_step n
    have h0 := hYsteps.comp (measurable_pi_apply 0)
    exact h1.trans (h2.trans h0.symm)
  have hYrw : IsRandomWalk Y P := by
    refine ⟨?_, hYstep_i, hYstep_one⟩
    filter_upwards [] with ω
    simp [Y]
  have hpair : IdentDistrib (fun ω => (X 0 ω, fun n => Y n ω))
      (fun ω' => (X' 0 ω', fun n => Y' n ω')) P P' := by
    refine Kallenberg.Internal.RandomWalk.identDistrib_congr_ae
      (h.comp ((measurable_pi_apply 0).prodMk
        (measurable_pi_iff.2 fun n => (measurable_pi_apply n).sub (measurable_pi_apply 0))))
      ?_ ?_
    · filter_upwards [] with ω
      simp only [Function.comp_apply, Y]
      rfl
    · filter_upwards [] with ω
      simp only [Function.comp_apply, Y']
      rfl
  have hU : IdentDistrib (X 0) (X' 0) P P' := hpair.comp (measurable_fst)
  have hV : IdentDistrib (fun ω n => Y n ω) (fun ω' n => Y' n ω') P P' :=
    hpair.comp (measurable_snd)
  have hU' : AEMeasurable (X' 0) P' := hX'.hasLaw_zero.aemeasurable
  have hV' : AEMeasurable (fun ω' n => Y' n ω') P' := hYpath.aemeasurable_snd
  have hUVprod : P.map (fun ω => (X 0 ω, fun n => Y n ω)) =
      (P.map (X 0)).prod (P.map fun ω n => Y n ω) := by
    rw [hpair.map_eq, hU.map_eq, hV.map_eq]
    exact hX'.indepFun.map_prod_eq_prod_map_map hU' hV'
  have hindep : IndepFun (X 0) (fun ω n => Y n ω) P :=
    (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable_fst hV.aemeasurable_fst).2 hUVprod
  exact ⟨hlaw0, hYrw, hlawstep, hindep⟩

/-- For measurable variables, a walk based on `μ` and `ν` is a Markov chain with initial law `ν` and
transition kernel `x ↦ law of x + y`, where `y` has law `μ`. -/
theorem isRandomWalkFrom_iff_hasTransitionKernels {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → E} (hXm : ∀ n, Measurable (X n)) {μ ν : Measure E}
    {κ : Kernel E E} (hκ : ∀ x, κ x = μ.map fun y ↦ y + x) :
    IsRandomWalkFrom X μ ν P ↔
      HasLaw (X 0) ν P ∧
        HasTransitionKernels X (Filtration.induced X hXm) (fun k n ↦ κ ^ (n - k)) P := by
  constructor
  · intro hX
    exact isRandomWalkFrom_to_hasTransitionKernels hXm hκ hX
  · rintro ⟨h0, hTK⟩
    have hκmarkov : IsMarkovKernel κ := by
      simpa using hTK.isMarkovKernel (s := 0) (t := 1) (by omega)
    have hμprob : IsProbabilityMeasure μ := by
      have h0κ : IsProbabilityMeasure (κ 0) := hκmarkov.isProbabilityMeasure 0
      have hfun : (fun y : E => y + (0 : E)) = id := by funext y; simp
      rw [hκ 0, hfun, Measure.map_id] at h0κ
      exact h0κ
    have hνprob : IsProbabilityMeasure ν := h0.isProbabilityMeasure_iff.1 inferInstance
    obtain ⟨Ω', m', P', X', hP', hX'm, hX'from⟩ := exists_isRandomWalkFrom μ ν
    have hTK' : HasTransitionKernels X' (Filtration.induced X' hX'm)
        (fun k n => κ ^ (n - k)) P' :=
      (isRandomWalkFrom_to_hasTransitionKernels hX'm hκ hX'from).2
    have hinit : P.map (X 0) = P'.map (X' 0) := by
      rw [h0.map_eq, hX'from.hasLaw_zero.map_eq]
    have hpath_eq : P.map (fun ω n => X n ω) = P'.map (fun ω' n => X' n ω') :=
      Kallenberg.map_path_eq_of_hasTransitionKernels hTK hTK' hinit
    have hpath : IdentDistrib (fun ω n => X n ω) (fun ω' n => X' n ω') P P' :=
      ⟨(measurable_pi_iff.2 hXm).aemeasurable, (measurable_pi_iff.2 hX'm).aemeasurable, hpath_eq⟩
    exact isRandomWalkFrom_of_identDistrib_path hpath hX'from
