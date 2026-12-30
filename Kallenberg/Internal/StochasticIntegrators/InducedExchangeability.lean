/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticIntegrators.PredictableEqualLaws
public import Kallenberg.Internal.StochasticIntegrators.UnitIntervalExtension
public import Kallenberg.Internal.Exchangeability.IncrementSymmetryChecks
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.Order.SuccPred.IntervalSucc

/-! # Stochastic integrators and predictable transformations helpers: `𝓕`-exchangeable processes and exchangeable processes

Lemmas for the proofs of the statements of
`Kallenberg.StochasticIntegrators.FiltrationExchangeability`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Kallenberg.Internal.Exchangeability
open scoped ENNReal NNReal Topology

local notation "I" => unitInterval

namespace Kallenberg.Internal.StochasticIntegrators

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

/-- An `𝓕`-exchangeable process is exchangeable. -/
theorem isExchangeableProcess_of_isFiltrationExchangeableProcess {T E : Type*} [PseudoMetricSpace T] [PartialOrder T] [OrderBot T] [Zero T]
    [NormedAddCommGroup E] [MeasurableSpace E] {𝓕 : Filtration T m} {X : T → Ω → E} (hX : IsFiltrationExchangeableProcess 𝓕 X P) :
    IsExchangeableProcess X P := by
  refine ⟨hX.zero, hX.isContinuousInProbability, fun n s t h hst ↦ ?_⟩
  have h := hX.isExchangeableGiven ⊥ n s t h hst (fun i ↦ bot_le) Set.univ MeasurableSet.univ
  simpa only [Measure.restrict_univ] using h

private lemma nnreal_eq_add_of_dist_eq {s t : ℝ≥0} {h : ℝ} (hst : s ≤ t)
    (hdist : dist s t = h) : (t : ℝ) = (s : ℝ) + h := by
  rw [← hdist, NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.2 hst))]
  ring

private noncomputable def cellStart {n N M : ℕ} (s : Fin n → ℝ≥0) (δ : ℝ≥0) :
    Fin N ⊕ (Fin n × Fin (M + 1)) → ℝ≥0
  | .inl k => (k : ℕ) • δ
  | .inr q => s q.1 + (q.2 : ℕ) • δ

private noncomputable def cellEnd {n N M : ℕ} (s : Fin n → ℝ≥0) (δ : ℝ≥0) :
    Fin N ⊕ (Fin n × Fin (M + 1)) → ℝ≥0
  | .inl k => ((k : ℕ) + 1) • δ
  | .inr q => s q.1 + ((q.2 : ℕ) + 1) • δ

private lemma cellEnd_eq_cellStart_add {n N M : ℕ} (s : Fin n → ℝ≥0) (δ : ℝ≥0)
    (a : Fin N ⊕ (Fin n × Fin (M + 1))) :
    cellEnd s δ a = cellStart s δ a + δ := by
  cases a <;> simp [cellStart, cellEnd, add_smul, add_assoc]

private lemma cellStart_le_cellEnd {n N M : ℕ} (s : Fin n → ℝ≥0) (δ : ℝ≥0)
    (a : Fin N ⊕ (Fin n × Fin (M + 1))) : cellStart s δ a ≤ cellEnd s δ a := by
  rw [cellEnd_eq_cellStart_add]
  exact le_add_right le_rfl

private lemma cell_dist_eq {n N M : ℕ} (s : Fin n → ℝ≥0) (δ : ℝ≥0)
    (a : Fin N ⊕ (Fin n × Fin (M + 1))) :
    dist (cellStart s δ a) (cellEnd s δ a) = (δ : ℝ) := by
  rw [NNReal.dist_eq, cellEnd_eq_cellStart_add, NNReal.coe_add]
  simp [abs_of_nonneg δ.coe_nonneg]

private lemma cell_disjoint {n N M : ℕ} {s : Fin n → ℝ≥0} {t : Fin n → ℝ≥0} {δ : ℝ≥0}
    (hδ : 0 < δ) (hst : Pairwise fun i j ↦ Disjoint (Set.Ioc (s i) (t i)) (Set.Ioc (s j) (t j)))
    (ht : ∀ i, t i = s i + (M + 1) • δ) {r : ℝ≥0} (hrs : ∀ i, r ≤ s i) (hNr : N • δ ≤ r) :
    Pairwise fun a b : Fin N ⊕ (Fin n × Fin (M + 1)) ↦
      Disjoint (Set.Ioc (cellStart s δ a) (cellEnd s δ a))
        (Set.Ioc (cellStart s δ b) (cellEnd s δ b)) := by
  intro a b hab
  have hfuture (i : Fin n) (j : Fin (M + 1)) :
      Set.Ioc (s i + (j : ℕ) • δ) (s i + ((j : ℕ) + 1) • δ) ⊆ Set.Ioc (s i) (t i) := by
    rw [ht i]
    exact Set.Ioc_subset_Ioc (le_add_right le_rfl) (by gcongr; omega)
  cases a with
  | inl k =>
    cases b with
    | inl l =>
      exact Monotone.pairwise_disjoint_on_Ioc_succ (f := fun j : ℕ ↦ j • δ) (fun i j h ↦ nsmul_le_nsmul_left (by positivity) h)
        fun h ↦ hab (congrArg Sum.inl (Fin.ext h))
    | inr q =>
      apply Set.Ioc_disjoint_Ioc_of_le
      exact ((nsmul_le_nsmul_left (by positivity) (show (k : ℕ) + 1 ≤ N by omega)).trans hNr).trans ((hrs q.1).trans (le_add_right le_rfl))
  | inr q =>
    cases b with
    | inl l =>
      symm
      apply Set.Ioc_disjoint_Ioc_of_le
      exact ((nsmul_le_nsmul_left (by positivity) (show (l : ℕ) + 1 ≤ N by omega)).trans hNr).trans
        ((hrs q.1).trans (le_add_right le_rfl))
    | inr q' =>
      by_cases hi : q.1 = q'.1
      · have hj : q.2 ≠ q'.2 := by
          intro h
          exact hab (congrArg Sum.inr (Prod.ext hi h))
        rcases q with ⟨i, j⟩
        rcases q' with ⟨i', j'⟩
        dsimp only at hi hj hab ⊢
        subst i'
        rcases lt_or_gt_of_ne hj with h | h
        · exact Set.Ioc_disjoint_Ioc_of_le (by dsimp [cellStart, cellEnd]; gcongr; omega)
        · exact (Set.Ioc_disjoint_Ioc_of_le (by dsimp [cellStart, cellEnd]; gcongr; omega)).symm
      · exact (hst hi).mono (hfuture q.1 q.2) (hfuture q'.1 q'.2)

private noncomputable def cellSums {E κ : Type*} [AddCommMonoid E] {n N M : ℕ}
    (K : κ → ℕ) (hK : ∀ j, K j ≤ N)
    (c : Fin N ⊕ (Fin n × Fin (M + 1)) → E) : κ ⊕ Fin n → E
  | .inl j => ∑ k : Fin (K j), c (.inl (Fin.castLE (hK j) k))
  | .inr i => ∑ k : Fin (M + 1), c (.inr (i, k))

private lemma measurable_cellSums {E κ : Type*} [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E] {n N M : ℕ} (K : κ → ℕ) (hK : ∀ j, K j ≤ N) :
    Measurable (cellSums (E := E) (n := n) (N := N) (M := M) K hK) := by
  classical
  rw [measurable_pi_iff]
  intro a
  cases a with
  | inl j => exact Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply _
  | inr i => exact Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply _

private noncomputable def cellIncrement {Ω E : Type*} {n N M : ℕ} [Sub E]
    (X : ℝ≥0 → Ω → E) (s : Fin n → ℝ≥0) (δ : ℝ≥0)
    (a : Fin N ⊕ (Fin n × Fin (M + 1))) (ω : Ω) : E :=
  X (cellEnd s δ a) ω - X (cellStart s δ a) ω

private lemma cellSums_cellIncrement_inl {Ω E : Type*} [AddCommGroup E]
    {κ : Type*} {n N M : ℕ} (X : ℝ≥0 → Ω → E) (s : Fin n → ℝ≥0) (δ : ℝ≥0)
    (K : κ → ℕ) (hK : ∀ j, K j ≤ N) (j : κ) (ω : Ω) :
    cellSums (M := M) K hK (fun a ↦ cellIncrement (M := M) X s δ a ω) (.inl j) =
      X (K j • δ) ω - X 0 ω := by
  classical
  simp only [cellSums, cellIncrement, cellStart, cellEnd, Fin.val_castLE]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ X ((k + 1) • δ) ω - X (k • δ) ω) (K j)]
  simpa using
    (Finset.sum_range_sub (fun k ↦ X (k • δ) ω) (K j))

private lemma cellSums_cellIncrement_inr {Ω E : Type*} [AddCommGroup E]
    {κ : Type*} {n N M : ℕ} (X : ℝ≥0 → Ω → E) (s t : Fin n → ℝ≥0) (δ : ℝ≥0)
    (ht : ∀ i, t i = s i + (M + 1) • δ) (K : κ → ℕ) (hK : ∀ j, K j ≤ N) (i : Fin n) (ω : Ω) :
    cellSums (M := M) K hK (fun a ↦ cellIncrement (M := M) X s δ a ω) (.inr i) = X (t i) ω - X (s i) ω := by
  classical
  simp only [cellSums, cellIncrement, cellStart, cellEnd]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ X (s i + (k + 1) • δ) ω - X (s i + k • δ) ω) (M + 1)]
  rw [Finset.sum_range_sub (fun k ↦ X (s i + k • δ) ω) (M + 1), ht i]
  simp

private lemma cellSums_permutedCellIncrement_inl {Ω E : Type*} [AddCommGroup E]
    {κ : Type*} {n N M : ℕ} (X : ℝ≥0 → Ω → E) (s : Fin n → ℝ≥0) (δ : ℝ≥0)
    (K : κ → ℕ) (hK : ∀ j, K j ≤ N) (π : Equiv.Perm (Fin n)) (j : κ) (ω : Ω) :
    cellSums (M := M) K hK (fun a ↦ cellIncrement (M := M) X s δ
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr π (Equiv.refl _))) a) ω) (.inl j) =
      X (K j • δ) ω - X 0 ω := by
  classical
  simp only [cellSums, cellIncrement, Equiv.sumCongr_apply, Equiv.refl_apply,
    Sum.map_inl, Equiv.prodCongr_apply]
  exact cellSums_cellIncrement_inl X s δ K hK j ω

private lemma cellSums_permutedCellIncrement_inr {Ω E : Type*} [AddCommGroup E]
    {κ : Type*} {n N M : ℕ} (X : ℝ≥0 → Ω → E) (s t : Fin n → ℝ≥0) (δ : ℝ≥0)
    (ht : ∀ i, t i = s i + (M + 1) • δ) (K : κ → ℕ) (hK : ∀ j, K j ≤ N)
    (π : Equiv.Perm (Fin n)) (i : Fin n) (ω : Ω) :
    cellSums (M := M) K hK (fun a ↦ cellIncrement (M := M) X s δ
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr π (Equiv.refl _))) a) ω) (.inr i) =
      X (t (π i)) ω - X (s (π i)) ω := by
  classical
  simp only [cellSums, cellIncrement, cellStart, cellEnd, Equiv.sumCongr_apply,
    Sum.map_inr, Equiv.prodCongr_apply]
  change (∑ k : Fin (M + 1),
      (X (s (π i) + ((k : ℕ) + 1) • δ) ω - X (s (π i) + (k : ℕ) • δ) ω)) = _
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ X (s (π i) + (k + 1) • δ) ω - X (s (π i) + k • δ) ω) (M + 1)]
  rw [Finset.sum_range_sub (fun k ↦ X (s (π i) + k • δ) ω) (M + 1), ht (π i)]
  simp

private lemma identDistrib_cellSums {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] {κ : Type*} {n N M : ℕ}
    {X : ℝ≥0 → Ω → E} {s t : Fin n → ℝ≥0} {δ : ℝ≥0} (hδ : 0 < δ)
    (hX : HasExchangeableIncrements X P) (hst : IsDisjointEqualLength s t ((M + 1) • (δ : ℝ)))
    (ht : ∀ i, t i = s i + (M + 1) • δ) {r : ℝ≥0} (hrs : ∀ i, r ≤ s i) (hNr : N • δ ≤ r)
    (K : κ → ℕ) (hK : ∀ j, K j ≤ N) (π : Equiv.Perm (Fin n)) :
    IdentDistrib
      (fun ω a ↦ cellSums (M := M) K hK (fun b ↦ cellIncrement (M := M) X s δ
        ((Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr π (Equiv.refl _))) b) ω) a)
      (fun ω a ↦ cellSums (M := M) K hK (fun b ↦ cellIncrement (M := M) X s δ b ω) a) P P := by
  let e := (Fintype.equivFin (Fin N ⊕ (Fin n × Fin (M + 1)))).symm
  have hcells : IsDisjointEqualLength (fun k ↦ cellStart s δ (e k)) (fun k ↦ cellEnd s δ (e k)) (δ : ℝ) := {
    le := fun k ↦ cellStart_le_cellEnd s δ (e k)
    dist_eq := fun k ↦ cell_dist_eq s δ (e k)
    pairwise_disjoint := fun k l hkl ↦ cell_disjoint hδ hst.pairwise_disjoint ht hrs hNr
      (fun heq ↦ hkl (e.injective heq)) }
  have hExFin := hX _ (fun k ↦ cellStart s δ (e k)) (fun k ↦ cellEnd s δ (e k)) (δ : ℝ) hcells
  have hEx : IsExchangeable (fun a ω ↦ cellIncrement (N := N) (M := M) X s δ a ω) P := by
    have hcomp := isExchangeable_comp_of_injective hExFin (j := e.symm) e.symm.injective
    simpa only [Function.comp_def, Equiv.apply_symm_apply, cellIncrement] using hcomp
  have hperm := isExchangeable_iff_forall_perm.1 hEx
    (Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr π (Equiv.refl _)))
  have hcomp := hperm.comp (measurable_cellSums (E := E) K hK)
  simpa only [Function.comp_def, cellIncrement] using hcomp

private lemma cellSums_ae_eq {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] {κ : Type*} {n N M : ℕ}
    {X : ℝ≥0 → Ω → E} {s t : Fin n → ℝ≥0} {δ : ℝ≥0}
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0) (ht : ∀ i, t i = s i + (M + 1) • δ)
    (K : κ → ℕ) (hK : ∀ j, K j ≤ N) :
    (fun ω a ↦ cellSums (M := M) K hK (fun b ↦ cellIncrement (M := M) X s δ b ω) a) =ᵐ[P]
      (fun ω a ↦ Sum.elim (fun j : κ ↦ X (K j • δ) ω)
        (fun i : Fin n ↦ X (t i) ω - X (s i) ω) a) := by
  filter_upwards [hzero] with ω hω
  funext a
  cases a with
  | inl j =>
    rw [cellSums_cellIncrement_inl X s δ K hK j ω, hω, sub_zero]
    rfl
  | inr i => exact cellSums_cellIncrement_inr X s t δ ht K hK i ω

private lemma cellSums_permuted_ae_eq {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] {κ : Type*} {n N M : ℕ}
    {X : ℝ≥0 → Ω → E} {s t : Fin n → ℝ≥0} {δ : ℝ≥0}
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0) (ht : ∀ i, t i = s i + (M + 1) • δ)
    (K : κ → ℕ) (hK : ∀ j, K j ≤ N) (π : Equiv.Perm (Fin n)) :
    (fun ω a ↦ cellSums (M := M) K hK (fun b ↦ cellIncrement (M := M) X s δ
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr π (Equiv.refl _))) b) ω) a) =ᵐ[P]
      (fun ω a ↦ Sum.elim (fun j : κ ↦ X (K j • δ) ω)
        (fun i : Fin n ↦ X (t (π i)) ω - X (s (π i)) ω) a) := by
  filter_upwards [hzero] with ω hω
  funext a
  cases a with
  | inl j =>
    rw [cellSums_permutedCellIncrement_inl X s δ K hK π j ω, hω, sub_zero]
    rfl
  | inr i => exact cellSums_permutedCellIncrement_inr X s t δ ht K hK π i ω

private noncomputable def subdivision (h : ℝ) (hh : 0 < h) (M : ℕ) : ℝ≥0 :=
  ⟨h / (M + 1), by positivity⟩

private lemma subdivision_pos {h : ℝ} (hh : 0 < h) (M : ℕ) : 0 < subdivision h hh M := by
  exact div_pos hh (by positivity)

private lemma coe_subdivision (h : ℝ) (hh : 0 < h) (M : ℕ) :
    (subdivision h hh M : ℝ) = h / (M + 1) := rfl

private noncomputable def floorMultiple (h : ℝ) (M : ℕ) (u : ℝ≥0) : ℕ :=
  ⌊((u : ℝ) / h) * (M + 1)⌋₊

private noncomputable def roundedTime (h : ℝ) (hh : 0 < h) (M : ℕ) (u : ℝ≥0) : ℝ≥0 :=
  floorMultiple h M u • subdivision h hh M

private lemma floorMultiple_mono {h : ℝ} (hh : 0 < h) (M : ℕ) {u v : ℝ≥0} (huv : u ≤ v) :
    floorMultiple h M u ≤ floorMultiple h M v := by
  apply Nat.floor_mono
  gcongr

private lemma roundedTime_le (h : ℝ) (hh : 0 < h) (M : ℕ) (u : ℝ≥0) :
    roundedTime h hh M u ≤ u := by
  rw [← NNReal.coe_le_coe]
  have hfloor : (floorMultiple h M u : ℝ) ≤ ((u : ℝ) / h) * (M + 1) :=
    Nat.floor_le (by positivity)
  calc
    (roundedTime h hh M u : ℝ) = (floorMultiple h M u : ℝ) * (h / (M + 1)) := by
      rw [roundedTime, NNReal.coe_nsmul, coe_subdivision, nsmul_eq_mul]
    _ ≤ (((u : ℝ) / h) * (M + 1)) * (h / (M + 1)) := by
      exact mul_le_mul_of_nonneg_right hfloor (by positivity)
    _ = (u : ℝ) := by field_simp

private lemma roundedTime_add_subdivision_eq {h : ℝ} (hh : 0 < h) {s t : ℝ≥0}
    (hst : s ≤ t) (hdist : dist s t = h) (M : ℕ) :
    t = s + (M + 1) • subdivision h hh M := by
  apply NNReal.coe_injective
  have ht := nnreal_eq_add_of_dist_eq hst hdist
  simp only [NNReal.coe_add, coe_subdivision, nsmul_eq_mul,
    NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_add, Nat.cast_one]
  rw [ht]
  field_simp
  norm_num
  ring

private lemma tendsto_roundedTime (h : ℝ) (hh : 0 < h) (u : ℝ≥0) :
    Tendsto (fun M ↦ roundedTime h hh M u) atTop (𝓝 u) := by
  apply NNReal.tendsto_coe.1
  have ht := ((tendsto_nat_floor_mul_div_atTop (a := (u : ℝ) / h) (by positivity)).comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)).mul_const h
  have heq : ((u : ℝ) / h) * h = (u : ℝ) := div_mul_cancel₀ _ hh.ne'
  rw [heq] at ht
  refine Filter.Tendsto.congr
    (f₁ := fun M : ℕ ↦ ((⌊((u : ℝ) / h) * (M + 1)⌋₊ : ℝ) / (M + 1)) * h)
    (f₂ := fun M : ℕ ↦ (roundedTime h hh M u : ℝ)) (fun M ↦ ?_) ht
  rw [roundedTime, NNReal.coe_nsmul, coe_subdivision, nsmul_eq_mul]
  simp only [floorMultiple]
  ring

private lemma identDistrib_pastFuture {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    [BorelSpace E] [SecondCountableTopology E] {κ : Type*} [Fintype κ] {n : ℕ}
    {X : ℝ≥0 → Ω → E} {r : ℝ≥0} {s t : Fin n → ℝ≥0} {h : ℝ}
    (hX : IsExchangeableProcess X P) (hXm : ∀ u, Measurable (X u))
    (hst : IsDisjointEqualLength s t h) (hrs : ∀ i, r ≤ s i) (hh : 0 < h)
    (u : κ → ℝ≥0) (hu : ∀ j, u j ≤ r) (π : Equiv.Perm (Fin n)) :
    IdentDistrib
      (fun ω a ↦ Sum.elim (fun j : κ ↦ X (u j) ω)
        (fun i : Fin n ↦ X (t (π i)) ω - X (s (π i)) ω) a)
      (fun ω a ↦ Sum.elim (fun j : κ ↦ X (u j) ω)
        (fun i : Fin n ↦ X (t i) ω - X (s i) ω) a) P P := by
  classical
  have hident : ∀ M : ℕ, IdentDistrib
      (fun ω a ↦ Sum.elim (fun j : κ ↦ X (roundedTime h hh M (u j)) ω)
        (fun i : Fin n ↦ X (t (π i)) ω - X (s (π i)) ω) a)
      (fun ω a ↦ Sum.elim (fun j : κ ↦ X (roundedTime h hh M (u j)) ω)
        (fun i : Fin n ↦ X (t i) ω - X (s i) ω) a) P P := by
    intro M
    let N := floorMultiple h M r
    let K : κ → ℕ := fun j ↦ floorMultiple h M (u j)
    let δ := subdivision h hh M
    have hK : ∀ j, K j ≤ N := fun j ↦ floorMultiple_mono hh M (hu j)
    have hNr : N • δ ≤ r := roundedTime_le h hh M r
    have ht : ∀ i, t i = s i + (M + 1) • δ := fun i ↦
      roundedTime_add_subdivision_eq hh (hst.le i) (hst.dist_eq i) M
    have hlen : (M + 1) • (δ : ℝ) = h := by
      simp only [δ, coe_subdivision, nsmul_eq_mul]
      field_simp; norm_num
    have hstM : IsDisjointEqualLength s t ((M + 1) • (δ : ℝ)) := by
      simpa only [hlen] using hst
    have hc := identDistrib_cellSums (X := X) (s := s) (t := t) (δ := δ) (N := N) (M := M)
      (subdivision_pos hh M) hX.hasExchangeableIncrements hstM ht hrs hNr K hK π
    exact Internal.RandomWalk.identDistrib_congr_ae hc
      (cellSums_permuted_ae_eq hX.zero ht K hK π) (cellSums_ae_eq hX.zero ht K hK)
  have hπtend : TendstoInMeasure P
      (fun M ω a ↦ Sum.elim (fun j : κ ↦ X (roundedTime h hh M (u j)) ω)
        (fun i : Fin n ↦ X (t (π i)) ω - X (s (π i)) ω) a) atTop
      (fun ω a ↦ Sum.elim (fun j : κ ↦ X (u j) ω)
        (fun i : Fin n ↦ X (t (π i)) ω - X (s (π i)) ω) a) := by
    apply tendstoInMeasure_pi
    intro a
    cases a with
    | inl j => exact (hX.isContinuousInProbability (u j)).comp (tendsto_roundedTime h hh (u j))
    | inr i =>
      simp only [Sum.elim_inr]
      exact tendstoInMeasure_of_tendsto_ae
        (fun _ ↦ ((hXm _).sub (hXm _)).aestronglyMeasurable)
        (ae_of_all _ fun _ ↦ tendsto_const_nhds)
  have htend : TendstoInMeasure P
      (fun M ω a ↦ Sum.elim (fun j : κ ↦ X (roundedTime h hh M (u j)) ω)
        (fun i : Fin n ↦ X (t i) ω - X (s i) ω) a) atTop
      (fun ω a ↦ Sum.elim (fun j : κ ↦ X (u j) ω)
        (fun i : Fin n ↦ X (t i) ω - X (s i) ω) a) := by
    apply tendstoInMeasure_pi
    intro a
    cases a with
    | inl j => exact (hX.isContinuousInProbability (u j)).comp (tendsto_roundedTime h hh (u j))
    | inr i =>
      simp only [Sum.elim_inr]
      exact tendstoInMeasure_of_tendsto_ae
        (fun _ ↦ ((hXm _).sub (hXm _)).aestronglyMeasurable)
        (ae_of_all _ fun _ ↦ tendsto_const_nhds)
  exact identDistrib_of_tendstoInMeasure hident hπtend htend

private lemma iSup_comap_eq_comap_block {Ω S κ : Type*}
    [MeasurableSpace S] (X : κ → Ω → S) :
    (⨆ k, MeasurableSpace.comap (X k) inferInstance) =
      MeasurableSpace.comap (fun ω k ↦ X k ω) inferInstance := by
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

private lemma identDistrib_restrict_of_finite_past {Ω E κ T : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [MeasurableSpace E] {n : ℕ} {X : T → Ω → E} {u : κ → T}
    {Y Z : Fin n → Ω → E} (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    (h : IdentDistrib (fun ω a ↦ Sum.elim (fun j : κ ↦ X (u j) ω) (fun i ↦ Y i ω) a)
      (fun ω a ↦ Sum.elim (fun j : κ ↦ X (u j) ω) (fun i ↦ Z i ω) a) P P)
    {A : Set Ω} (hA : MeasurableSet[⨆ j, MeasurableSpace.comap (X (u j)) inferInstance] A) :
    IdentDistrib (fun ω i ↦ Y i ω) (fun ω i ↦ Z i ω) (P.restrict A) (P.restrict A) := by
  rw [iSup_comap_eq_comap_block (fun j ↦ X (u j))] at hA
  obtain ⟨C, hC, rfl⟩ := hA
  have hYm : Measurable (fun ω i ↦ Y i ω) := measurable_pi_iff.2 hY
  have hZm : Measurable (fun ω i ↦ Z i ω) := measurable_pi_iff.2 hZ
  refine ⟨hYm.aemeasurable, hZm.aemeasurable, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.map_apply hYm hB, Measure.map_apply hZm hB,
    Measure.restrict_apply (hYm hB), Measure.restrict_apply (hZm hB)]
  have hr : Measurable fun (x : κ ⊕ Fin n → E) (i : Fin n) ↦ x (Sum.inr i) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply _
  have hl : Measurable fun (x : κ ⊕ Fin n → E) (j : κ) ↦ x (Sum.inl j) :=
    measurable_pi_iff.2 fun j ↦ measurable_pi_apply _
  exact h.measure_mem_eq ((hr hB).inter (hl hC))

private lemma identDistrib_restrict_compl {Ω E : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace E] {Y Z : Ω → E}
    (hY : Measurable Y) (hZ : Measurable Z) (huniv : IdentDistrib Y Z P P)
    {A : Set Ω} (hA : MeasurableSet A) (h : IdentDistrib Y Z (P.restrict A) (P.restrict A)) :
    IdentDistrib Y Z (P.restrict Aᶜ) (P.restrict Aᶜ) := by
  refine ⟨hY.aemeasurable, hZ.aemeasurable, Measure.ext fun B hB ↦ ?_⟩
  have hYpre : MeasurableSet (Y ⁻¹' B) := hY hB
  have hZpre : MeasurableSet (Z ⁻¹' B) := hZ hB
  have hrestr : P.restrict A (Y ⁻¹' B) = P.restrict A (Z ⁻¹' B) := h.measure_mem_eq hB
  have htot : P (Y ⁻¹' B) = P (Z ⁻¹' B) := huniv.measure_mem_eq hB
  rw [Measure.map_apply hY hB, Measure.map_apply hZ hB]
  have haddY := congrArg (fun μ : Measure Ω ↦ μ (Y ⁻¹' B)) (Measure.restrict_add_restrict_compl (μ := P) hA)
  have haddZ := congrArg (fun μ : Measure Ω ↦ μ (Z ⁻¹' B)) (Measure.restrict_add_restrict_compl (μ := P) hA)
  simp only [Measure.add_apply] at haddY haddZ
  apply WithTop.add_left_cancel (x := P.restrict A (Y ⁻¹' B)) (measure_ne_top _ _)
  calc
    P.restrict A (Y ⁻¹' B) + P.restrict Aᶜ (Y ⁻¹' B) = P (Y ⁻¹' B) := haddY
    _ = P (Z ⁻¹' B) := htot
    _ = P.restrict A (Z ⁻¹' B) + P.restrict Aᶜ (Z ⁻¹' B) := haddZ.symm
    _ = P.restrict A (Y ⁻¹' B) + P.restrict Aᶜ (Z ⁻¹' B) := by rw [hrestr]

private lemma identDistrib_restrict_iUnion {Ω E : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [MeasurableSpace E] {Y Z : Ω → E} (hY : Measurable Y) (hZ : Measurable Z)
    {A : ℕ → Set Ω} (hd : Pairwise (Function.onFun Disjoint A)) (hA : ∀ i, MeasurableSet (A i))
    (h : ∀ i, IdentDistrib Y Z (P.restrict (A i)) (P.restrict (A i))) :
    IdentDistrib Y Z (P.restrict (⋃ i, A i)) (P.restrict (⋃ i, A i)) := by
  refine ⟨hY.aemeasurable, hZ.aemeasurable, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.map_apply hY hB, Measure.map_apply hZ hB,
    Measure.restrict_apply (hY hB), Measure.restrict_apply (hZ hB),
    Set.inter_iUnion, Set.inter_iUnion]
  rw [measure_iUnion (fun i j hij ↦ (hd hij).mono Set.inter_subset_right Set.inter_subset_right)
      (fun i ↦ (hY hB).inter (hA i)),
    measure_iUnion (fun i j hij ↦ (hd hij).mono Set.inter_subset_right Set.inter_subset_right)
      (fun i ↦ (hZ hB).inter (hA i))]
  apply tsum_congr
  intro i
  have heq := (h i).measure_mem_eq hB
  rwa [Measure.restrict_apply (hY hB), Measure.restrict_apply (hZ hB)] at heq

private lemma isExchangeable_fin_zero {Ω E : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [MeasurableSpace E] (Y : Fin 0 → Ω → E) : IsExchangeable Y P := by
  rw [isExchangeable_iff_forall_perm]
  intro π
  have hfun : (fun ω (i : Fin 0) ↦ Y (π i) ω) = (fun ω (i : Fin 0) ↦ Y i ω) := by
    funext ω i
    exact Fin.elim0 i
  rw [hfun]
  exact IdentDistrib.refl (measurable_pi_iff.2 fun i ↦ Fin.elim0 i).aemeasurable

private lemma isFiltrationExchangeableProcess_of_induced_nnreal {Ω E : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    [BorelSpace E] [SecondCountableTopology E]
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → E}
    (h𝓕 : ∀ t, 𝓕 t = ⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (X s) inferInstance)
    (hX : IsExchangeableProcess X P) : IsFiltrationExchangeableProcess 𝓕 X P := by
  classical
  have hXf (t : ℝ≥0) : Measurable[𝓕 t] (X t) := by
    rw [measurable_iff_comap_le, h𝓕 t]
    exact le_iSup₂_of_le t le_rfl le_rfl
  have hXm (t : ℝ≥0) : Measurable (X t) := (hXf t).mono (𝓕.le t) le_rfl
  refine ⟨hXf, hX.zero, hX.isContinuousInProbability, ?_⟩
  intro r n s t h hst hrs
  by_cases hn : n = 0
  · subst n
    intro A hA
    exact isExchangeable_fin_zero _
  by_cases hh : h = 0
  · subst h
    have hseq : ∀ i, s i = t i := by
      intro i
      exact dist_eq_zero.mp (hst.dist_eq i)
    have hzero : (fun i ω ↦ X (t i) ω - X (s i) ω) = fun _ _ ↦ (0 : E) := by
      funext i ω
      rw [← hseq i, sub_self]
    intro A hA
    rw [hzero, isExchangeable_iff_forall_perm]
    intro π
    exact IdentDistrib.refl (measurable_const : Measurable fun _ : Ω ↦ fun _ : Fin n ↦ (0 : E)).aemeasurable
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hnonneg : 0 ≤ h := by
    have hd := hst.dist_eq ⟨0, hnpos⟩
    rw [← hd]
    exact dist_nonneg
  have hpos : 0 < h := lt_of_le_of_ne hnonneg (Ne.symm hh)
  have hD (i : Fin n) : Measurable (fun ω ↦ X (t i) ω - X (s i) ω) := (hXm _).sub (hXm _)
  have hDm : Measurable (fun ω i ↦ X (t i) ω - X (s i) ω) := measurable_pi_iff.2 hD
  intro A hA
  rw [isExchangeable_iff_forall_perm]
  intro π
  have hDπ (i : Fin n) : Measurable (fun ω ↦ X (t (π i)) ω - X (s (π i)) ω) := (hXm _).sub (hXm _)
  have hDπm : Measurable (fun ω i ↦ X (t (π i)) ω - X (s (π i)) ω) := measurable_pi_iff.2 hDπ
  have huniv : IdentDistrib (fun ω i ↦ X (t (π i)) ω - X (s (π i)) ω)
      (fun ω i ↦ X (t i) ω - X (s i) ω) P P :=
    isExchangeable_iff_forall_perm.1 (hX.hasExchangeableIncrements n s t h hst) π
  let 𝒞 := piiUnionInter
    (fun u : ℝ≥0 ↦ {A | MeasurableSet[MeasurableSpace.comap (X u) inferInstance] A}) (Set.Iic r)
  have hgen : MeasurableSpace.generateFrom 𝒞 =
      ⨆ u ∈ Set.Iic r, MeasurableSpace.comap (X u) inferInstance := by
    simpa only [𝒞] using generateFrom_piiUnionInter_measurableSet
      (fun u : ℝ≥0 ↦ MeasurableSpace.comap (X u) inferInstance) (Set.Iic r)
  have hgenle : MeasurableSpace.generateFrom 𝒞 ≤ m := by
    rw [hgen]
    simp only [Set.mem_Iic]
    rw [← h𝓕 r]
    exact 𝓕.le r
  have hA' : MeasurableSet[MeasurableSpace.generateFrom 𝒞] A := by
    rw [hgen]
    rw [h𝓕 r] at hA
    exact hA
  clear hA
  have hpi : IsPiSystem 𝒞 := isPiSystem_piiUnionInter _
    (fun u ↦ (MeasurableSpace.comap (X u) inferInstance).isPiSystem_measurableSet) (Set.Iic r)
  induction A, hA' using MeasurableSpace.induction_on_inter rfl hpi with
  | empty =>
    exact ⟨hDπm.aemeasurable, hDm.aemeasurable, by simp⟩
  | basic A hA =>
    rcases hA with ⟨T, hT, f, hf, rfl⟩
    let κ := {x // x ∈ T}
    let u : κ → ℝ≥0 := fun j ↦ j.1
    have hu : ∀ j, u j ≤ r := fun j ↦ hT j.2
    have hAfin : MeasurableSet[⨆ j, MeasurableSpace.comap (X (u j)) inferInstance] (⋂ x ∈ T, f x) := by
      refine T.measurableSet_biInter fun x hx ↦ ?_
      exact (le_iSup (fun j : κ ↦ MeasurableSpace.comap (X (u j)) inferInstance) ⟨x, hx⟩) _ (hf x hx)
    have hj := identDistrib_pastFuture hX hXm hst hrs hpos u hu π
    exact identDistrib_restrict_of_finite_past hDπ hD hj hAfin
  | compl A hA ih =>
    exact identDistrib_restrict_compl hDπm hDm huniv (hgenle _ hA) ih
  | iUnion A hd hA ih =>
    exact identDistrib_restrict_iUnion hDπm hDm hd (fun i ↦ hgenle _ (hA i)) ih

private lemma identDistrib_pastFuture_unitInterval {Ω E : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    [BorelSpace E] [SecondCountableTopology E] {κ : Type*} [Fintype κ] {n : ℕ}
    {X : I → Ω → E} {r : I} {s t : Fin n → I} {h : ℝ}
    (hX : IsExchangeableProcess X P) (hXm : ∀ u, Measurable (X u))
    (hst : IsDisjointEqualLength s t h) (hrs : ∀ i, r ≤ s i) (hh : 0 < h)
    (u : κ → I) (hu : ∀ j, u j ≤ r) (π : Equiv.Perm (Fin n)) :
    IdentDistrib
      (fun ω a ↦ Sum.elim (fun j : κ ↦ X (u j) ω)
        (fun i : Fin n ↦ X (t (π i)) ω - X (s (π i)) ω) a)
      (fun ω a ↦ Sum.elim (fun j : κ ↦ X (u j) ω)
        (fun i : Fin n ↦ X (t i) ω - X (s i) ω) a) P P := by
  classical
  let Xe : ℝ≥0 → Ω → E := fun v ↦ X (unitInterval.capOne v)
  have hzero : ∀ᵐ ω ∂P, Xe 0 ω = 0 := by
    simpa only [Xe, capOne_zero] using hX.zero
  have hcont : IsContinuousInProbability Xe P := fun v ↦
    (hX.isContinuousInProbability (unitInterval.capOne v)).comp (continuous_capOne.tendsto v)
  have hstN : IsDisjointEqualLength (fun i ↦ unitInterval.toNNReal (s i))
      (fun i ↦ unitInterval.toNNReal (t i)) h := isDisjointEqualLength_toNNReal hst
  have hrsN : ∀ i, unitInterval.toNNReal r ≤ unitInterval.toNNReal (s i) := hrs
  have hident : ∀ M : ℕ, IdentDistrib
      (fun ω a ↦ Sum.elim (fun j : κ ↦ Xe (roundedTime h hh M (unitInterval.toNNReal (u j))) ω)
        (fun i : Fin n ↦ Xe (unitInterval.toNNReal (t (π i))) ω - Xe (unitInterval.toNNReal (s (π i))) ω) a)
      (fun ω a ↦ Sum.elim (fun j : κ ↦ Xe (roundedTime h hh M (unitInterval.toNNReal (u j))) ω)
        (fun i : Fin n ↦ Xe (unitInterval.toNNReal (t i)) ω - Xe (unitInterval.toNNReal (s i)) ω) a) P P := by
    intro M
    let N := floorMultiple h M (unitInterval.toNNReal r)
    let K : κ → ℕ := fun j ↦ floorMultiple h M (unitInterval.toNNReal (u j))
    let δ := subdivision h hh M
    let sN : Fin n → ℝ≥0 := fun i ↦ unitInterval.toNNReal (s i)
    have hK : ∀ j, K j ≤ N := fun j ↦ floorMultiple_mono hh M (hu j)
    have hNr : N • δ ≤ unitInterval.toNNReal r := roundedTime_le h hh M _
    have htN : ∀ i, unitInterval.toNNReal (t i) = sN i + (M + 1) • δ := fun i ↦
      roundedTime_add_subdivision_eq hh (hstN.le i) (hstN.dist_eq i) M
    have hlen : (M + 1) • (δ : ℝ) = h := by
      simp only [δ, coe_subdivision, nsmul_eq_mul]
      field_simp; norm_num
    have hstM : IsDisjointEqualLength sN (fun i ↦ unitInterval.toNNReal (t i)) ((M + 1) • (δ : ℝ)) := by
      simpa only [hlen] using hstN
    have hNr1 : N • δ ≤ 1 := hNr.trans (by rw [← NNReal.coe_le_coe]; simpa using r.2.2)
    have hend1 (a : Fin N ⊕ (Fin n × Fin (M + 1))) : cellEnd sN δ a ≤ 1 := by
      cases a with
      | inl k =>
        exact ((nsmul_le_nsmul_left (by positivity) (show (k : ℕ) + 1 ≤ N by omega)).trans hNr1)
      | inr q =>
        calc
          cellEnd sN δ (.inr q) = sN q.1 + ((q.2 : ℕ) + 1) • δ := rfl
          _ ≤ sN q.1 + (M + 1) • δ := by gcongr; omega
          _ = unitInterval.toNNReal (t q.1) := (htN q.1).symm
          _ ≤ 1 := by rw [← NNReal.coe_le_coe]; simpa using (t q.1).2.2
    let e := (Fintype.equivFin (Fin N ⊕ (Fin n × Fin (M + 1)))).symm
    have hcells : IsDisjointEqualLength (fun k ↦ cellStart sN δ (e k)) (fun k ↦ cellEnd sN δ (e k)) (δ : ℝ) := {
      le := fun k ↦ cellStart_le_cellEnd sN δ (e k)
      dist_eq := fun k ↦ cell_dist_eq sN δ (e k)
      pairwise_disjoint := fun k l hkl ↦ cell_disjoint (subdivision_pos hh M) hstM.pairwise_disjoint htN hrsN hNr
        (fun heq ↦ hkl (e.injective heq)) }
    have hcellsI : IsDisjointEqualLength (fun k ↦ unitInterval.capOne (cellStart sN δ (e k)))
        (fun k ↦ unitInterval.capOne (cellEnd sN δ (e k))) (δ : ℝ) :=
      isDisjointEqualLength_capOne hcells (fun k ↦ hend1 (e k))
    have hExFin := hX.hasExchangeableIncrements _ (fun k ↦ unitInterval.capOne (cellStart sN δ (e k)))
      (fun k ↦ unitInterval.capOne (cellEnd sN δ (e k))) (δ : ℝ) hcellsI
    have hEx : IsExchangeable (fun a ω ↦ cellIncrement (N := N) (M := M) Xe sN δ a ω) P := by
      have hc := isExchangeable_comp_of_injective hExFin (j := e.symm) e.symm.injective
      simpa only [Function.comp_def, Equiv.apply_symm_apply, Xe, cellIncrement] using hc
    have hperm := isExchangeable_iff_forall_perm.1 hEx
      (Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr π (Equiv.refl _)))
    have hcomp := hperm.comp (measurable_cellSums (E := E) K hK)
    have hc : IdentDistrib
        (fun ω a ↦ cellSums (M := M) K hK (fun b ↦ cellIncrement (M := M) Xe sN δ
          ((Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr π (Equiv.refl _))) b) ω) a)
        (fun ω a ↦ cellSums (M := M) K hK (fun b ↦ cellIncrement (M := M) Xe sN δ b ω) a) P P := by
      simpa only [Function.comp_def, cellIncrement] using hcomp
    exact Internal.RandomWalk.identDistrib_congr_ae hc
      (cellSums_permuted_ae_eq hzero htN K hK π) (cellSums_ae_eq hzero htN K hK)
  have hπtend : TendstoInMeasure P
      (fun M ω a ↦ Sum.elim (fun j : κ ↦ Xe (roundedTime h hh M (unitInterval.toNNReal (u j))) ω)
        (fun i : Fin n ↦ Xe (unitInterval.toNNReal (t (π i))) ω - Xe (unitInterval.toNNReal (s (π i))) ω) a) atTop
      (fun ω a ↦ Sum.elim (fun j : κ ↦ Xe (unitInterval.toNNReal (u j)) ω)
        (fun i : Fin n ↦ Xe (unitInterval.toNNReal (t (π i))) ω - Xe (unitInterval.toNNReal (s (π i))) ω) a) := by
    apply tendstoInMeasure_pi
    intro a
    cases a with
    | inl j => exact (hcont (unitInterval.toNNReal (u j))).comp (tendsto_roundedTime h hh _)
    | inr i =>
      simp only [Sum.elim_inr]
      exact tendstoInMeasure_of_tendsto_ae
        (fun _ ↦ ((hXm _).sub (hXm _)).aestronglyMeasurable)
        (ae_of_all _ fun _ ↦ tendsto_const_nhds)
  have htend : TendstoInMeasure P
      (fun M ω a ↦ Sum.elim (fun j : κ ↦ Xe (roundedTime h hh M (unitInterval.toNNReal (u j))) ω)
        (fun i : Fin n ↦ Xe (unitInterval.toNNReal (t i)) ω - Xe (unitInterval.toNNReal (s i)) ω) a) atTop
      (fun ω a ↦ Sum.elim (fun j : κ ↦ Xe (unitInterval.toNNReal (u j)) ω)
        (fun i : Fin n ↦ Xe (unitInterval.toNNReal (t i)) ω - Xe (unitInterval.toNNReal (s i)) ω) a) := by
    apply tendstoInMeasure_pi
    intro a
    cases a with
    | inl j => exact (hcont (unitInterval.toNNReal (u j))).comp (tendsto_roundedTime h hh _)
    | inr i =>
      simp only [Sum.elim_inr]
      exact tendstoInMeasure_of_tendsto_ae
        (fun _ ↦ ((hXm _).sub (hXm _)).aestronglyMeasurable)
        (ae_of_all _ fun _ ↦ tendsto_const_nhds)
  have hfinal := identDistrib_of_tendstoInMeasure hident hπtend htend
  simpa only [Xe, capOne_toNNReal_and_toNNReal_capOne.1] using hfinal

private lemma isFiltrationExchangeableProcess_of_induced_unitInterval {Ω E : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    [BorelSpace E] [SecondCountableTopology E]
    {𝓕 : Filtration I m} {X : I → Ω → E}
    (h𝓕 : ∀ t, 𝓕 t = ⨆ (s : I) (_ : s ≤ t), MeasurableSpace.comap (X s) inferInstance)
    (hX : IsExchangeableProcess X P) : IsFiltrationExchangeableProcess 𝓕 X P := by
  classical
  have hXf (t : I) : Measurable[𝓕 t] (X t) := by
    rw [measurable_iff_comap_le, h𝓕 t]
    exact le_iSup₂_of_le t le_rfl le_rfl
  have hXm (t : I) : Measurable (X t) := (hXf t).mono (𝓕.le t) le_rfl
  refine ⟨hXf, hX.zero, hX.isContinuousInProbability, ?_⟩
  intro r n s t h hst hrs
  by_cases hn : n = 0
  · subst n
    intro A hA
    exact isExchangeable_fin_zero _
  by_cases hh : h = 0
  · subst h
    have hseq : ∀ i, s i = t i := by
      intro i
      exact dist_eq_zero.mp (hst.dist_eq i)
    have hzero : (fun i ω ↦ X (t i) ω - X (s i) ω) = fun _ _ ↦ (0 : E) := by
      funext i ω
      rw [← hseq i, sub_self]
    intro A hA
    rw [hzero, isExchangeable_iff_forall_perm]
    intro π
    exact IdentDistrib.refl (measurable_const : Measurable fun _ : Ω ↦ fun _ : Fin n ↦ (0 : E)).aemeasurable
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hnonneg : 0 ≤ h := by
    have hd := hst.dist_eq ⟨0, hnpos⟩
    rw [← hd]
    exact dist_nonneg
  have hpos : 0 < h := lt_of_le_of_ne hnonneg (Ne.symm hh)
  have hD (i : Fin n) : Measurable (fun ω ↦ X (t i) ω - X (s i) ω) := (hXm _).sub (hXm _)
  have hDm : Measurable (fun ω i ↦ X (t i) ω - X (s i) ω) := measurable_pi_iff.2 hD
  intro A hA
  rw [isExchangeable_iff_forall_perm]
  intro π
  have hDπ (i : Fin n) : Measurable (fun ω ↦ X (t (π i)) ω - X (s (π i)) ω) := (hXm _).sub (hXm _)
  have hDπm : Measurable (fun ω i ↦ X (t (π i)) ω - X (s (π i)) ω) := measurable_pi_iff.2 hDπ
  have huniv : IdentDistrib (fun ω i ↦ X (t (π i)) ω - X (s (π i)) ω)
      (fun ω i ↦ X (t i) ω - X (s i) ω) P P :=
    isExchangeable_iff_forall_perm.1 (hX.hasExchangeableIncrements n s t h hst) π
  let 𝒞 := piiUnionInter
    (fun u : I ↦ {A | MeasurableSet[MeasurableSpace.comap (X u) inferInstance] A}) (Set.Iic r)
  have hgen : MeasurableSpace.generateFrom 𝒞 =
      ⨆ u ∈ Set.Iic r, MeasurableSpace.comap (X u) inferInstance := by
    simpa only [𝒞] using generateFrom_piiUnionInter_measurableSet
      (fun u : I ↦ MeasurableSpace.comap (X u) inferInstance) (Set.Iic r)
  have hgenle : MeasurableSpace.generateFrom 𝒞 ≤ m := by
    rw [hgen]
    simp only [Set.mem_Iic]
    rw [← h𝓕 r]
    exact 𝓕.le r
  have hA' : MeasurableSet[MeasurableSpace.generateFrom 𝒞] A := by
    rw [hgen]
    rw [h𝓕 r] at hA
    exact hA
  clear hA
  have hpi : IsPiSystem 𝒞 := isPiSystem_piiUnionInter _
    (fun u ↦ (MeasurableSpace.comap (X u) inferInstance).isPiSystem_measurableSet) (Set.Iic r)
  induction A, hA' using MeasurableSpace.induction_on_inter rfl hpi with
  | empty =>
    exact ⟨hDπm.aemeasurable, hDm.aemeasurable, by simp⟩
  | basic A hA =>
    rcases hA with ⟨T, hT, f, hf, rfl⟩
    let κ := {x // x ∈ T}
    let u : κ → I := fun j ↦ j.1
    have hu : ∀ j, u j ≤ r := fun j ↦ hT j.2
    have hAfin : MeasurableSet[⨆ j, MeasurableSpace.comap (X (u j)) inferInstance] (⋂ x ∈ T, f x) := by
      refine T.measurableSet_biInter fun x hx ↦ ?_
      exact (le_iSup (fun j : κ ↦ MeasurableSpace.comap (X (u j)) inferInstance) ⟨x, hx⟩) _ (hf x hx)
    have hj := identDistrib_pastFuture_unitInterval hX hXm hst hrs hpos u hu π
    exact identDistrib_restrict_of_finite_past hDπ hD hj hAfin
  | compl A hA ih =>
    exact identDistrib_restrict_compl hDπm hDm huniv (hgenle _ hA) ih
  | iUnion A hd hA ih =>
    exact identDistrib_restrict_iUnion hDπm hDm hd (fun i ↦ hgenle _ (hA i)) ih

/-- Check of `IsFiltrationExchangeableProcess`: for the filtration generated by `X`, an
`𝓕`-exchangeable process is an exchangeable process, on `ℝ≥0` and on `[0, 1]`. -/
theorem isFiltrationExchangeableProcess_iff_of_induced [IsProbabilityMeasure P] :
    (∀ (𝓕 : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      (∀ t, 𝓕 t = ⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (X s) inferInstance) →
        (IsFiltrationExchangeableProcess 𝓕 X P ↔ IsExchangeableProcess X P)) ∧
      ∀ (𝓕 : Filtration I m) (X : I → Ω → EuclideanSpace ℝ (Fin d)),
        (∀ t, 𝓕 t = ⨆ (s : I) (_ : s ≤ t), MeasurableSpace.comap (X s) inferInstance) →
          (IsFiltrationExchangeableProcess 𝓕 X P ↔ IsExchangeableProcess X P) := by
  constructor
  · intro 𝓕 X h𝓕
    exact ⟨isExchangeableProcess_of_isFiltrationExchangeableProcess,
      isFiltrationExchangeableProcess_of_induced_nnreal h𝓕⟩
  · intro 𝓕 X h𝓕
    exact ⟨isExchangeableProcess_of_isFiltrationExchangeableProcess,
      isFiltrationExchangeableProcess_of_induced_unitInterval h𝓕⟩

end Kallenberg.Internal.StochasticIntegrators
