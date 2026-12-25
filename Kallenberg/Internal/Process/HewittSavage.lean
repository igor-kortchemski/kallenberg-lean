/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Order.Filter.CountableSeparatingOn
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Auxiliary results: the Hewitt–Savage zero-one law (4.15) and random walks (4.17)

Lemmas for the proofs of the statements of [kallenberg2021], Chapter 4.

The zero-one law is first proved on the path space `ℕ → S` with the product measure
`Measure.infinitePi fun _ ↦ ν`: a permutation-invariant measurable set `B` is approximated by a
cylinder `C` depending on the coordinates `< n`; the permutation `blockSwap n` exchanging the blocks
`[0, n)` and `[n, 2n)` preserves the product measure and `B`, and moves `C` to a cylinder
independent of `C`, so that `μ B` is close to `(μ C) ^ 2` and to `μ C`. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal symmDiff

namespace Kallenberg.Internal.Process

/-! ### The block exchange permutation -/

/-- The map of `ℕ` exchanging `k` and `k + n` for `k < n`, and fixing every `k ≥ 2 n`. -/
def blockSwapFun (n k : ℕ) : ℕ :=
  if k < n then k + n else if k < 2 * n then k - n else k

theorem blockSwapFun_involutive (n : ℕ) : Function.Involutive (blockSwapFun n) := by
  intro k
  unfold blockSwapFun
  split_ifs <;> omega

/-- The involution of `ℕ` exchanging the blocks `[0, n)` and `[n, 2 n)`. -/
def blockSwap (n : ℕ) : Equiv.Perm ℕ :=
  (blockSwapFun_involutive n).toPerm _

theorem blockSwap_apply_of_lt {n k : ℕ} (hk : k < n) : blockSwap n k = k + n := by
  change blockSwapFun n k = k + n
  simp [blockSwapFun, hk]

/-- `blockSwap n` moves only finitely many points. -/
theorem finite_blockSwap_ne (n : ℕ) : {k | blockSwap n k ≠ k}.Finite := by
  refine (Set.finite_lt_nat (2 * n)).subset fun k hk ↦ ?_
  simp only [Set.mem_ofPred_eq] at hk ⊢
  by_contra h
  apply hk
  change blockSwapFun n k = k
  unfold blockSwapFun
  split_ifs <;> omega

/-! ### Permutations and the product measure on `ℕ → S` -/

variable {S : Type*} [MeasurableSpace S]

theorem measurable_comp_perm (π : Equiv.Perm ℕ) : Measurable fun s : ℕ → S ↦ s ∘ π :=
  measurable_pi_iff.2 fun n ↦ measurable_pi_apply (π n)

/-- Permuting the coordinates preserves an i.i.d. product measure. -/
theorem measurePreserving_comp_perm (ν : Measure S) [IsProbabilityMeasure ν]
    (π : Equiv.Perm ℕ) :
    MeasurePreserving (fun s : ℕ → S ↦ s ∘ π) (Measure.infinitePi fun _ ↦ ν)
      (Measure.infinitePi fun _ ↦ ν) := by
  refine ⟨measurable_comp_perm π, ?_⟩
  have h := Measure.infinitePi_map_piCongrLeft (X := fun _ : ℕ ↦ S) (fun _ : ℕ ↦ ν) π.symm
  have hf : ⇑(MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ S) π.symm) =
      fun s : ℕ → S ↦ s ∘ π := by
    funext s n
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  rw [← hf]
  exact h

/-- Under an i.i.d. product measure, a cylinder on the coordinates `I` is independent of its
image under a permutation `π` with `π '' I` disjoint from `I`. -/
theorem infinitePi_inter_preimage_comp_perm (ν : Measure S) [IsProbabilityMeasure ν]
    (π : Equiv.Perm ℕ) {I : Finset ℕ} (hI : Disjoint I (I.image π))
    {D : Set ((i : I) → S)} (hD : MeasurableSet D) :
    (Measure.infinitePi fun _ ↦ ν)
        (cylinder (α := fun _ : ℕ ↦ S) I D ∩
          (fun s : ℕ → S ↦ s ∘ π) ⁻¹' cylinder (α := fun _ : ℕ ↦ S) I D) =
      (Measure.infinitePi fun _ ↦ ν) (cylinder (α := fun _ : ℕ ↦ S) I D) *
        (Measure.infinitePi fun _ ↦ ν)
          ((fun s : ℕ → S ↦ s ∘ π) ⁻¹' cylinder (α := fun _ : ℕ ↦ S) I D) := by
  classical
  have hind : iIndepFun (fun i (s : ℕ → S) ↦ s i) (Measure.infinitePi fun _ ↦ ν) :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ : ℕ ↦ (id : S → S))
      (fun _ ↦ measurable_id)
  have h2 := hind.indepFun_finset I (I.image π) hI (fun i ↦ measurable_pi_apply i)
  let g : ((j : I.image π) → S) → ((i : I) → S) :=
    fun t i ↦ t ⟨π i, Finset.mem_image_of_mem _ i.2⟩
  have hg : Measurable g := measurable_pi_iff.2 fun i ↦ measurable_pi_apply _
  have h1 : cylinder I D = (fun (s : ℕ → S) (i : I) ↦ s i) ⁻¹' D := rfl
  have h3 : (fun s : ℕ → S ↦ s ∘ π) ⁻¹' cylinder I D =
      (fun (s : ℕ → S) (j : I.image π) ↦ s j) ⁻¹' (g ⁻¹' D) := rfl
  rw [h3, h1]
  exact h2.measure_inter_preimage_eq_mul _ _ hD (hg hD)

/-- Every measurable set of `ℕ → S` is approximated, for a finite measure, by measurable
cylinders. -/
theorem exists_cylinder_measure_symmDiff_lt (μ : Measure (ℕ → S)) [IsFiniteMeasure μ]
    {B : Set (ℕ → S)} (hB : MeasurableSet B) {ε : ℝ} (hε : 0 < ε) :
    ∃ I : Finset ℕ, ∃ D : Set ((i : I) → S), MeasurableSet D ∧
      μ (B ∆ cylinder (α := fun _ : ℕ ↦ S) I D) < ENNReal.ofReal ε := by
  have hd := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ
    (isSetAlgebra_measurableCylinders (α := fun _ : ℕ ↦ S))
    (generateFrom_measurableCylinders (α := fun _ : ℕ ↦ S)).symm
  obtain ⟨t, ht, hBt⟩ := hd.approx B hB (measure_ne_top μ B) ε hε
  obtain ⟨I, D, hD, rfl⟩ := (mem_measurableCylinders t).1 ht
  exact ⟨I, D, hD, hBt⟩

/-- For a finite measure, `|μ s - μ t| ≤ μ (s ∆ t)` in real numbers. -/
theorem abs_measureReal_sub_le_measureReal_symmDiff {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (s t : Set α) :
    |μ.real s - μ.real t| ≤ μ.real (s ∆ t) := by
  rw [abs_sub_le_iff]
  constructor
  · have h1 : s ⊆ t ∪ s ∆ t := by
      intro x hx
      simp only [Set.mem_union, Set.mem_symmDiff]
      tauto
    have := (measureReal_mono h1).trans (measureReal_union_le (μ := μ) t (s ∆ t))
    linarith
  · have h1 : t ⊆ s ∪ s ∆ t := by
      intro x hx
      simp only [Set.mem_union, Set.mem_symmDiff]
      tauto
    have := (measureReal_mono h1).trans (measureReal_union_le (μ := μ) s (s ∆ t))
    linarith

/-- [kallenberg2021], Theorem 4.15 on the path space: under an i.i.d. product measure, every
measurable set invariant under the finite permutations of `ℕ` has measure `0` or `1`. -/
theorem infinitePi_zero_or_one_of_perm_invariant (ν : Measure S) [IsProbabilityMeasure ν]
    {B : Set (ℕ → S)} (hB : MeasurableSet B)
    (hinv : ∀ π : Equiv.Perm ℕ, {n | π n ≠ n}.Finite → (fun s : ℕ → S ↦ s ∘ π) ⁻¹' B = B) :
    Measure.infinitePi (fun _ : ℕ ↦ ν) B = 0 ∨ Measure.infinitePi (fun _ : ℕ ↦ ν) B = 1 := by
  set μ := Measure.infinitePi fun _ : ℕ ↦ ν with hμ
  have key : ∀ ε > 0, |μ.real B - μ.real B * μ.real B| ≤ 4 * ε := by
    intro ε hε
    obtain ⟨I, D, hD, hBC⟩ := exists_cylinder_measure_symmDiff_lt μ hB hε
    set C := cylinder (α := fun _ : ℕ ↦ S) I D with hCdef
    have hC : MeasurableSet C := hD.cylinder
    obtain ⟨n, hn⟩ : ∃ n, ∀ i ∈ I, i < n :=
      ⟨I.sup id + 1, fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩
    have hdisj : Disjoint I (I.image (blockSwap n)) := by
      rw [Finset.disjoint_left]
      intro i hi hi'
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hi'
      rw [blockSwap_apply_of_lt (hn j hj)] at hji
      have := hn i hi
      omega
    have hT := measurePreserving_comp_perm ν (blockSwap n)
    set C' := (fun s : ℕ → S ↦ s ∘ blockSwap n) ⁻¹' C with hC'def
    have hμC' : μ C' = μ C := hT.measure_preimage hC.nullMeasurableSet
    have hBC' : μ (B ∆ C') = μ (B ∆ C) := by
      have : B ∆ C' = (fun s : ℕ → S ↦ s ∘ blockSwap n) ⁻¹' (B ∆ C) := by
        rw [Set.preimage_symmDiff, hinv _ (finite_blockSwap_ne n)]
      rw [this, hT.measure_preimage (hB.symmDiff hC).nullMeasurableSet]
    have hind : μ (C ∩ C') = μ C * μ C' :=
      infinitePi_inter_preimage_comp_perm ν (blockSwap n) hdisj hD
    -- pass to real numbers
    have hd : μ.real (B ∆ C) ≤ ε := ENNReal.toReal_le_of_le_ofReal hε.le hBC.le
    have hd' : μ.real (B ∆ C') = μ.real (B ∆ C) := by
      simp only [measureReal_def, hBC']
    have hc' : μ.real C' = μ.real C := by simp only [measureReal_def, hμC']
    have hcc : μ.real (C ∩ C') = μ.real C * μ.real C := by
      simp only [measureReal_def, hind, ENNReal.toReal_mul, hμC']
    have h1 := abs_measureReal_sub_le_measureReal_symmDiff μ B C
    have h2 := abs_measureReal_sub_le_measureReal_symmDiff μ B (C ∩ C')
    have h3 : B ∆ (C ∩ C') ⊆ B ∆ C ∪ B ∆ C' := by
      intro x hx
      simp only [Set.mem_union, Set.mem_symmDiff, Set.mem_inter_iff] at hx ⊢
      tauto
    have h4 := (measureReal_mono h3 (μ := μ)).trans (measureReal_union_le (μ := μ) _ _)
    rw [hcc] at h2
    rw [hd'] at h4
    have hb0 : 0 ≤ μ.real B := measureReal_nonneg
    have hb1 : μ.real B ≤ 1 := measureReal_le_one
    have hc0 : 0 ≤ μ.real C := measureReal_nonneg
    have hc1 : μ.real C ≤ 1 := measureReal_le_one
    set b := μ.real B
    set c := μ.real C
    set d := μ.real (B ∆ C)
    have hd0 : 0 ≤ d := measureReal_nonneg
    rw [abs_le] at h1 h2 ⊢
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨h2a, h2b⟩ := h2
    constructor
    · nlinarith [mul_nonneg (by linarith : 0 ≤ d - (b - c)) (by linarith : 0 ≤ b + c),
        mul_nonneg (by linarith : 0 ≤ d + (b - c)) (by linarith : 0 ≤ b + c),
        mul_nonneg hd0 (by linarith : 0 ≤ 2 - (b + c))]
    · nlinarith [mul_nonneg (by linarith : 0 ≤ d - (b - c)) (by linarith : 0 ≤ b + c),
        mul_nonneg (by linarith : 0 ≤ d + (b - c)) (by linarith : 0 ≤ b + c),
        mul_nonneg hd0 (by linarith : 0 ≤ 2 - (b + c))]
  have hbb : μ.real B * μ.real B = μ.real B := by
    by_contra hne
    have hpos : 0 < |μ.real B - μ.real B * μ.real B| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
    have := key (|μ.real B - μ.real B * μ.real B| / 8) (by positivity)
    linarith
  have hb : μ.real B = 0 ∨ μ.real B = 1 := by
    have : μ.real B * (μ.real B - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases hb with h | h
  · exact Or.inl ((measureReal_eq_zero_iff).1 h)
  · right
    rw [← ofReal_measureReal (μ := μ) (s := B), h, ENNReal.ofReal_one]

/-! ### Transfer to an i.i.d. sequence -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The law of an i.i.d. sequence with marginal `ν` is the product measure. -/
theorem map_seq_eq_infinitePi {ξ : ℕ → Ω → S} (hξ : ∀ n, Measurable (ξ n))
    (hind : iIndepFun ξ P) {ν : Measure S} [IsProbabilityMeasure ν]
    (hν : ∀ n, P.map (ξ n) = ν) :
    P.map (fun ω n ↦ ξ n ω) = Measure.infinitePi fun _ : ℕ ↦ ν :=
  (hind.hasLaw_infinitePi (μ := fun _ : ℕ ↦ ν) (fun n ↦ ⟨(hξ n).aemeasurable, hν n⟩)
    (measurable_pi_iff.2 hξ).aemeasurable).map_eq

/-- An a.e. property of `X` transfers to `Y` when `X` and `Y` have the same law. -/
theorem ae_of_map_eq {α : Type*} [MeasurableSpace α] {X Y : Ω → α} (hX : Measurable X)
    (hY : Measurable Y) (h : P.map X = P.map Y) {p : α → Prop} (hp : MeasurableSet {a | p a})
    (hae : ∀ᵐ ω ∂P, p (X ω)) : ∀ᵐ ω ∂P, p (Y ω) := by
  rw [← ae_map_iff hY.aemeasurable hp, ← h, ae_map_iff hX.aemeasurable hp]
  exact hae

/-- [kallenberg2021], Theorem 4.15 (Hewitt–Savage), with the permutation-invariant set unfolded:
for an i.i.d. sequence `ξ`, the preimage of a measurable set invariant under the finite
permutations of `ℕ` has probability `0` or `1`. -/
theorem measure_preimage_zero_or_one_of_perm_invariant [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → S} (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P)
    (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) {B : Set (ℕ → S)} (hB : MeasurableSet B)
    (hinv : ∀ π : Equiv.Perm ℕ, {n | π n ≠ n}.Finite → (fun s : ℕ → S ↦ s ∘ π) ⁻¹' B = B) :
    P ((fun ω n ↦ ξ n ω) ⁻¹' B) = 0 ∨ P ((fun ω n ↦ ξ n ω) ⁻¹' B) = 1 := by
  have hmap := map_seq_eq_infinitePi hξ hind (ν := P.map (ξ 0)) fun n ↦ (hid n).map_eq
  rw [← Measure.map_apply (measurable_pi_iff.2 hξ) hB, hmap]
  exact infinitePi_zero_or_one_of_perm_invariant _ hB hinv

/-- A measurable function of an i.i.d. sequence, invariant under the finite permutations, is
a.s. constant. -/
theorem exists_ae_eq_const_of_perm_invariant [IsProbabilityMeasure P] {Y : Type*}
    [MeasurableSpace Y] [Nonempty Y] [HasCountableSeparatingOn Y MeasurableSet Set.univ]
    {ξ : ℕ → Ω → S} (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P)
    (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) {Φ : (ℕ → S) → Y} (hΦ : Measurable Φ)
    (hinv : ∀ π : Equiv.Perm ℕ, {n | π n ≠ n}.Finite → ∀ s, Φ (s ∘ π) = Φ s) :
    ∃ c, ∀ᵐ ω ∂P, Φ (fun n ↦ ξ n ω) = c := by
  obtain ⟨c, hc⟩ := exists_eventuallyEq_const_of_forall_separating (l := ae P)
    (f := fun ω ↦ Φ (fun n ↦ ξ n ω)) MeasurableSet fun U hU ↦ by
      have h := measure_preimage_zero_or_one_of_perm_invariant hξ hind hid (hΦ hU)
        (fun π hπ ↦ by ext s; simp only [Set.mem_preimage, hinv π hπ s])
      rcases h with h | h
      · exact Or.inr (measure_eq_zero_iff_ae_notMem.1 h)
      · left
        rw [Filter.Eventually, mem_ae_iff]
        exact (prob_compl_eq_zero_iff ((measurable_pi_iff.2 hξ) (hΦ hU))).2 h
  exact ⟨c, hc⟩

/-! ### Partial sums -/

/-- A permutation moving finitely many points leaves the partial sums `∑ k < n + 1` unchanged for
all large `n`. -/
theorem eventually_sum_range_comp_perm_eq {M : Type*} [AddCommMonoid M] {π : Equiv.Perm ℕ}
    (hπ : {n | π n ≠ n}.Finite) :
    ∀ᶠ n in atTop, ∀ s : ℕ → M,
      ∑ k ∈ Finset.range (n + 1), s (π k) = ∑ k ∈ Finset.range (n + 1), s k := by
  obtain ⟨N, hN⟩ := hπ.bddAbove
  filter_upwards [eventually_ge_atTop N] with n hn s
  refine Equiv.Perm.sum_comp π _ s fun k hk ↦ ?_
  have := hN hk
  simp only [Finset.coe_range, Set.mem_Iio]
  omega

/-- [kallenberg2021], Corollary 4.17 (i): for an i.i.d. real sequence, the event that the partial
sums visit a Borel set `B` infinitely often has probability `0` or `1`. -/
theorem measure_limsup_sum_mem_zero_or_one [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P) (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) P P)
    {B : Set ℝ} (hB : MeasurableSet B) :
    P (limsup (fun n ↦ {ω | (∑ k ∈ Finset.range (n + 1), ξ k ω) ∈ B}) atTop) = 0 ∨
      P (limsup (fun n ↦ {ω | (∑ k ∈ Finset.range (n + 1), ξ k ω) ∈ B}) atTop) = 1 := by
  set L : Set (ℕ → ℝ) :=
    limsup (fun n ↦ {s : ℕ → ℝ | (∑ k ∈ Finset.range (n + 1), s k) ∈ B}) atTop with hLdef
  have hset : limsup (fun n ↦ {ω | (∑ k ∈ Finset.range (n + 1), ξ k ω) ∈ B}) atTop =
      (fun ω n ↦ ξ n ω) ⁻¹' L := by
    ext ω
    simp only [hLdef, Set.mem_preimage, mem_limsup_iff_frequently_mem, Set.mem_ofPred_eq]
  rw [hset]
  refine measure_preimage_zero_or_one_of_perm_invariant hξ hind hid ?_ ?_
  · exact MeasurableSet.measurableSet_limsup fun n ↦
      (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k) hB
  · intro π hπ
    ext s
    simp only [hLdef, Set.mem_preimage, mem_limsup_iff_frequently_mem, Set.mem_ofPred_eq,
      Function.comp_apply]
    exact frequently_congr ((eventually_sum_range_comp_perm_eq hπ).mono fun n hn ↦ by
      rw [hn s])

/-- In `EReal`, adding a real constant commutes with `limsup`. -/
theorem _root_.EReal.limsup_coe_add {ι : Type*} {f : Filter ι} [NeBot f] (a : ℝ)
    (v : ι → EReal) : limsup (fun i ↦ (a : EReal) + v i) f = a + limsup v f := by
  apply le_antisymm
  · have h := EReal.limsup_add_le (u := fun _ ↦ (a : EReal)) (v := v) (f := f)
      (Or.inl (by simp [limsup_const])) (Or.inl (by simp [limsup_const]))
    rw [limsup_const] at h
    exact h
  · have h := EReal.le_limsup_add (u := v) (v := fun _ ↦ (a : EReal)) (f := f)
    rw [liminf_const, add_comm] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    funext i
    simp [add_comm]

/-- The limsup of the partial sums of `s` is `s 0` plus the limsup of the partial sums of the
shifted sequence. -/
theorem limsup_sum_range_eq_add_shift (s : ℕ → ℝ) :
    limsup (fun n ↦ ((∑ k ∈ Finset.range (n + 1), s k : ℝ) : EReal)) atTop =
      (s 0 : EReal) +
        limsup (fun n ↦ ((∑ k ∈ Finset.range (n + 1), s (k + 1) : ℝ) : EReal)) atTop := by
  rw [← EReal.limsup_coe_add, ← Filter.limsup_nat_add _ 1]
  congr 1
  funext n
  rw [Finset.sum_range_succ', EReal.coe_add, add_comm]

/-- The limsup of the partial sums (in `EReal`), as a function of the path, is measurable. -/
theorem measurable_limsup_sum_range :
    Measurable fun s : ℕ → ℝ ↦
      limsup (fun n ↦ ((∑ k ∈ Finset.range (n + 1), s k : ℝ) : EReal)) atTop :=
  Measurable.limsup fun _ ↦ measurable_coe_real_ereal.comp
    (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k)

/-- The limsup of the partial sums (in `EReal`) is invariant under finite permutations. -/
theorem limsup_sum_range_comp_perm {π : Equiv.Perm ℕ} (hπ : {n | π n ≠ n}.Finite)
    (s : ℕ → ℝ) :
    limsup (fun n ↦ ((∑ k ∈ Finset.range (n + 1), (s ∘ π) k : ℝ) : EReal)) atTop =
      limsup (fun n ↦ ((∑ k ∈ Finset.range (n + 1), s k : ℝ) : EReal)) atTop := by
  apply limsup_congr
  filter_upwards [eventually_sum_range_comp_perm_eq (M := ℝ) hπ] with n hn
  simp only [Function.comp_apply, hn s]

/-- [kallenberg2021], Corollary 4.17 (ii): for an i.i.d. real sequence with a non-degenerate
`ξ 0`, the limsup of the partial sums is a.s. `⊤` or a.s. `⊥`. -/
theorem limsup_sum_range_eq_top_or_bot [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P) (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) P P)
    (hnd : ¬ ∃ c : ℝ, ξ 0 =ᵐ[P] fun _ ↦ c) :
    (∀ᵐ ω ∂P, limsup (fun n ↦ ((∑ k ∈ Finset.range (n + 1), ξ k ω : ℝ) : EReal)) atTop = ⊤) ∨
      ∀ᵐ ω ∂P, limsup (fun n ↦ ((∑ k ∈ Finset.range (n + 1), ξ k ω : ℝ) : EReal)) atTop = ⊥ := by
  set Φ : (ℕ → ℝ) → EReal :=
    fun s ↦ limsup (fun n ↦ ((∑ k ∈ Finset.range (n + 1), s k : ℝ) : EReal)) atTop with hΦdef
  have hΦ : Measurable Φ := measurable_limsup_sum_range
  obtain ⟨c, hc⟩ := exists_ae_eq_const_of_perm_invariant hξ hind hid hΦ
    fun π hπ s ↦ limsup_sum_range_comp_perm hπ s
  have hξ' : ∀ n, Measurable (ξ (n + 1)) := fun n ↦ hξ (n + 1)
  have hind' : iIndepFun (fun n ↦ ξ (n + 1)) P := hind.precomp (add_left_injective 1)
  have hlaw : P.map (fun ω n ↦ ξ n ω) = P.map (fun ω n ↦ ξ (n + 1) ω) := by
    rw [map_seq_eq_infinitePi hξ' hind' (ν := P.map (ξ 0)) fun n ↦ (hid (n + 1)).map_eq,
      map_seq_eq_infinitePi hξ hind (ν := P.map (ξ 0)) fun n ↦ (hid n).map_eq]
  have hc' : ∀ᵐ ω ∂P, Φ (fun n ↦ ξ (n + 1) ω) = c :=
    ae_of_map_eq (p := fun s ↦ Φ s = c) (measurable_pi_iff.2 hξ)
      (measurable_pi_iff.2 hξ') hlaw (hΦ (measurableSet_singleton c)) hc
  induction c using EReal.rec with
  | bot => exact Or.inr hc
  | top => exact Or.inl hc
  | coe r =>
    exfalso
    apply hnd
    refine ⟨0, ?_⟩
    filter_upwards [hc, hc'] with ω h1 h2
    have h3 := limsup_sum_range_eq_add_shift fun n ↦ ξ n ω
    change Φ (fun n ↦ ξ n ω) = (ξ 0 ω : EReal) + Φ (fun n ↦ ξ (n + 1) ω) at h3
    rw [h1, h2, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h3
    linarith

/-- [kallenberg2021], Corollary 4.17 (iii): for an i.i.d. real sequence of symmetric
non-degenerate variables, the limsups of `S_n` and `-S_n` are a.s. `⊤`. -/
theorem limsup_sum_range_eq_top_of_symmetric [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P) (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) P P)
    (hnd : ¬ ∃ c : ℝ, ξ 0 =ᵐ[P] fun _ ↦ c)
    (hsymm : ∀ n, IdentDistrib (ξ n) (fun ω ↦ -ξ n ω) P P) :
    (∀ᵐ ω ∂P, limsup (fun n ↦ ((∑ k ∈ Finset.range (n + 1), ξ k ω : ℝ) : EReal)) atTop = ⊤) ∧
      ∀ᵐ ω ∂P,
        limsup (fun n ↦ ((-∑ k ∈ Finset.range (n + 1), ξ k ω : ℝ) : EReal)) atTop = ⊤ := by
  set Φ : (ℕ → ℝ) → EReal :=
    fun s ↦ limsup (fun n ↦ ((∑ k ∈ Finset.range (n + 1), s k : ℝ) : EReal)) atTop with hΦdef
  have hΦ : Measurable Φ := measurable_limsup_sum_range
  have hη : ∀ n, Measurable (fun ω ↦ -ξ n ω) := fun n ↦ (hξ n).neg
  have hindη : iIndepFun (fun n ω ↦ -ξ n ω) P :=
    hind.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hlaw : P.map (fun ω n ↦ ξ n ω) = P.map (fun ω n ↦ -ξ n ω) := by
    rw [map_seq_eq_infinitePi hη hindη (ν := P.map (ξ 0))
        fun n ↦ ((hsymm n).symm.trans (hid n)).map_eq,
      map_seq_eq_infinitePi hξ hind (ν := P.map (ξ 0)) fun n ↦ (hid n).map_eq]
  have hneg : ∀ ω, Φ (fun n ↦ -ξ n ω) =
      limsup (fun n ↦ ((-∑ k ∈ Finset.range (n + 1), ξ k ω : ℝ) : EReal)) atTop := by
    intro ω
    simp only [hΦdef, Finset.sum_neg_distrib]
  have hneg' : ∀ ω, -Φ (fun n ↦ ξ n ω) ≤ Φ (fun n ↦ -ξ n ω) := by
    intro ω
    rw [hneg]
    have h := EReal.limsup_neg (f := (atTop : Filter ℕ))
      (v := fun n ↦ ((∑ k ∈ Finset.range (n + 1), ξ k ω : ℝ) : EReal))
    have h' : (-fun n ↦ ((∑ k ∈ Finset.range (n + 1), ξ k ω : ℝ) : EReal)) =
        fun n ↦ ((-∑ k ∈ Finset.range (n + 1), ξ k ω : ℝ) : EReal) := by
      funext n
      simp
    rw [h'] at h
    rw [h, EReal.neg_le_neg_iff]
    exact liminf_le_limsup
  have htransfer : ∀ c : EReal, (∀ᵐ ω ∂P, Φ (fun n ↦ ξ n ω) = c) →
      ∀ᵐ ω ∂P, Φ (fun n ↦ -ξ n ω) = c := fun c hc ↦
    ae_of_map_eq (p := fun s ↦ Φ s = c) (measurable_pi_iff.2 hξ)
      (measurable_pi_iff.2 hη) hlaw (hΦ (measurableSet_singleton c)) hc
  rcases limsup_sum_range_eq_top_or_bot hξ hind hid hnd with htop | hbot
  · refine ⟨htop, ?_⟩
    filter_upwards [htransfer ⊤ htop] with ω hω
    rw [← hneg]
    exact hω
  · exfalso
    obtain ⟨ω, h1, h2⟩ := (hbot.and (htransfer ⊥ hbot)).exists
    have h3 := hneg' ω
    change Φ (fun n ↦ ξ n ω) = ⊥ at h1
    rw [h1, h2, EReal.neg_bot] at h3
    exact absurd h3 (by simp)

end Kallenberg.Internal.Process
