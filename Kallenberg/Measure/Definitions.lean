/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.Relations
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import Kallenberg.Internal.Measure.Definitions

/-! # Classes of kernels, completed σ-fields, factorial measures and variations

[kallenberg2021], Chapters 1 to 3.

The book's finite kernels are finite at every point, while Mathlib's `IsFiniteKernel` asks for a
uniform bound. Its σ-finite kernels have one jointly measurable, everywhere positive density with a
finite integral at every point; in particular, each measure of the kernel is σ-finite. See
`docs/ENCODINGS.md`. -/

@[expose] public section

open scoped ENNReal NNReal Topology
open Set Filter Function

namespace ProbabilityTheory.Kernel

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- The pointwise finiteness notion for kernels in [kallenberg2021], before Lemma 3.2.
Unlike `IsFiniteKernel`, this does not require a uniform bound in the source variable. -/
def IsPointwiseFinite (κ : ProbabilityTheory.Kernel S T) : Prop :=
  ∀ s, κ s univ < ∞

/-- The joint positive-density notion of σ-finiteness in [kallenberg2021], before Lemma 3.2.
The density is jointly measurable on the product, not chosen separately for each source point. -/
def IsJointlySigmaFinite (κ : ProbabilityTheory.Kernel S T) : Prop :=
  ∃ f : S × T → ℝ≥0∞, Measurable f ∧ (∀ x, 0 < f x) ∧
    ∀ s, ∫⁻ t, f (s, t) ∂(κ s) < ∞

/-- Every uniformly finite kernel is finite in the pointwise sense of [kallenberg2021], before
Lemma 3.2. -/
theorem isPointwiseFinite_of_isFiniteKernel (κ : ProbabilityTheory.Kernel S T) [IsFiniteKernel κ] :
    IsPointwiseFinite κ := by
  intro s
  exact MeasureTheory.measure_lt_top (κ s) univ

/-- Joint σ-finiteness implies σ-finiteness of every fibre ([kallenberg2021], before Lemma 3.2). -/
theorem sigmaFinite_of_isJointlySigmaFinite {κ : ProbabilityTheory.Kernel S T}
    (hκ : IsJointlySigmaFinite κ) (s : S) : MeasureTheory.SigmaFinite (κ s) := by
  obtain ⟨f, hf, hfpos, hfin⟩ := hκ
  exact MeasureTheory.sigmaFinite_of_exists_pos_lintegral_lt_top
    (κ s) (fun t ↦ f (s, t)) (hf.comp measurable_prodMk_left) (fun t ↦ hfpos (s, t)) (hfin s)

example (f : S → T) (hf : Measurable f) : IsPointwiseFinite (Kernel.deterministic f hf) := by
  apply isPointwiseFinite_of_isFiniteKernel

end ProbabilityTheory.Kernel

namespace Kallenberg

open ProbabilityTheory

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- The book's s-finite kernels: countable sums of pointwise finite kernels, as in [kallenberg2021],
before Lemma 3.2. Book-facing: the reusable notion is Mathlib's `ProbabilityTheory.IsSFiniteKernel`,
to which `ProbabilityTheory.Kernel.isCountableSumOfPointwiseFinite_iff_isSFiniteKernel` relates it.
-/
def _root_.ProbabilityTheory.Kernel.IsCountableSumOfPointwiseFinite (κ : ProbabilityTheory.Kernel S T) : Prop :=
  ∃ κs : ℕ → ProbabilityTheory.Kernel S T, (∀ n, Kernel.IsPointwiseFinite (κs n)) ∧ κ = Kernel.sum κs

/-- Mathlib's s-finite kernels are countable sums of pointwise finite kernels. -/
theorem _root_.ProbabilityTheory.Kernel.isCountableSumOfPointwiseFinite_of_isSFiniteKernel (κ : ProbabilityTheory.Kernel S T) [IsSFiniteKernel κ] :
    ProbabilityTheory.Kernel.IsCountableSumOfPointwiseFinite κ := by
  refine ⟨Kernel.seq κ, ?_, (Kernel.kernel_sum_seq κ).symm⟩
  intro n
  let _ : IsFiniteKernel (Kernel.seq κ n) := inferInstance
  exact Kernel.isPointwiseFinite_of_isFiniteKernel _

/-- The book and Mathlib notions of s-finite kernel coincide ([kallenberg2021], before Lemma 3.2).
The forward implication splits each summand along level sets of its total mass. -/
theorem _root_.ProbabilityTheory.Kernel.isCountableSumOfPointwiseFinite_iff_isSFiniteKernel (κ : ProbabilityTheory.Kernel S T) :
    ProbabilityTheory.Kernel.IsCountableSumOfPointwiseFinite κ ↔ IsSFiniteKernel κ := by
  constructor
  · rintro ⟨κs, hκs, rfl⟩
    let _ (n : ℕ) : IsSFiniteKernel (κs n) :=
      Kernel.isSFiniteKernel_of_forall_measure_univ_lt_top (κs n) (hκs n)
    exact inferInstance
  · intro h
    let _ : IsSFiniteKernel κ := h
    exact ProbabilityTheory.Kernel.isCountableSumOfPointwiseFinite_of_isSFiniteKernel κ

end Kallenberg

namespace MeasureTheory.Measure

variable {Ω S : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace S]

/-- The completion of a sub-σ-field by ambient null sets in [kallenberg2021], before Lemma 1.27. It
is represented by sets equal almost everywhere, for the ambient measure `μ`, to an `F`-measurable
set. -/
@[instance_reducible]
noncomputable def completionWithin (F : MeasurableSpace Ω) (_hF : F ≤ m₀) (μ : @Measure Ω m₀) :
    MeasurableSpace Ω :=
  @eventuallyMeasurableSpace Ω F (ae μ) inferInstance

/-- The completed sub-σ-field contains the original sub-σ-field. -/
theorem le_completionWithin (F : MeasurableSpace Ω) (hF : F ≤ m₀) (μ : @Measure Ω m₀) :
    F ≤ μ.completionWithin F hF := by
  intro A hA
  exact hA.eventuallyMeasurableSet

/-- Lemma 1.27 of [kallenberg2021], with `EventuallyMeasurable` giving the equivalent
almost-everywhere representative on the sub-σ-field. -/
theorem measurable_completionWithin_iff (F : MeasurableSpace Ω) (hF : F ≤ m₀)
    (μ : @Measure Ω m₀) [StandardBorelSpace S] (f : Ω → S) :
    @Measurable Ω S (μ.completionWithin F hF) _ f ↔
      ∃ g : Ω → S, @Measurable Ω S F _ g ∧ f =ᵐ[μ] g := by
  constructor
  · intro hf
    exact Kallenberg.Internal.Measure.exists_measurable_ae_eq_of_measurable_eventuallyMeasurableSpace
      F μ hf
  · rintro ⟨g, hg, hfg⟩
    exact Measurable.eventuallyMeasurable_of_eventuallyEq (l := ae μ) hg hfg

example (F : MeasurableSpace Ω) (hF : F ≤ m₀) (μ : @Measure Ω m₀) {A : Set Ω}
    (hA : @MeasurableSet Ω F A) : @MeasurableSet Ω (μ.completionWithin F hF) A :=
  μ.le_completionWithin F hF A hA

end MeasureTheory.Measure

namespace MeasureTheory

variable {S : Type*} [MeasurableSpace S]

/-- Index-injective tuples used to enumerate factorial measures in [kallenberg2021],
Lemma 2.20. -/
def factorialSupport {ι : Type*} (n : ℕ) : Set (Fin n → ι) := {x | Function.Injective x}

/-- The ordered factorial measure associated with an enumeration of atoms, in
[kallenberg2021], Lemma 2.20. Distinct indices, rather than distinct points, are required;
consequently a doubled atom contributes twice in degree one and its ordered pairs contribute
in degree two. The alternative restriction to point-injective tuples is valid only for simple
measures and is deliberately not used here. -/
noncomputable def Measure.factorialOfAtoms {ι : Type*} [Countable ι] (σ : ι → S) (n : ℕ) :
    Measure (Fin n → S) :=
  Measure.sum fun i : {x : Fin n → ι // Function.Injective x} ↦
    Measure.dirac (fun k ↦ σ (i.1 k))

/-- Permutation invariance, needed when generating identities are used to characterize ordered
factorial measures. -/
def Measure.SymmetricOnTuples {n : ℕ} (ν : Measure (Fin n → S)) : Prop :=
  ∀ e : Fin n ≃ Fin n, ν.map (fun x ↦ x ∘ e) = ν

/-- Integer-valued measures used in [kallenberg2021], Lemma 2.20(iii). -/
def Measure.IsFiniteIntegerValued (μ : Measure S) : Prop :=
  ∀ A, MeasurableSet A → ∃ n : ℕ, μ A = n

end MeasureTheory

namespace Kallenberg

open MeasureTheory

variable {S : Type*} [MeasurableSpace S]

/-- The atomic-sum characterization in [kallenberg2021], Lemma 2.20(i), restated for
index-injective enumerations. -/
theorem factorial_sum_dirac {ι : Type*} [Countable ι] (σ : ι → S)
    [MeasurableSingletonClass S] (n : ℕ) :
    Measure.factorialOfAtoms σ n =
      Measure.sum fun i : {x : Fin n → ι // Function.Injective x} ↦
        Measure.dirac (fun k ↦ σ (i.1 k)) := by
  rfl

set_option linter.unusedVariables false in
/-- The recursion in [kallenberg2021], Lemma 2.20(ii), stated index-wise as in the book's
proof: the first `m` coordinates run over injective choices `i` of indices, and the residual
atom measure is the enumeration on the indices outside the range of `i` (so a repeated atom
loses one copy per chosen index, not all copies). -/
theorem factorial_recursion {ι : Type*} [Countable ι] (σ : ι → S)
    [MeasurableSingletonClass S] (m n : ℕ) (f : (Fin (m + n) → S) → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ x, f x ∂(Measure.factorialOfAtoms σ (m + n)) =
      ∑' i : {i : Fin m → ι // Function.Injective i},
        ∫⁻ t, f (Fin.append (fun k ↦ σ (i.1 k)) t)
          ∂(Measure.factorialOfAtoms (fun j : {j : ι // j ∉ Set.range i.1} ↦ σ j.1) n) := by
  simp only [Measure.factorialOfAtoms, lintegral_sum_measure, lintegral_dirac]
  refine (Kallenberg.Internal.Measure.tsum_injective_append m n
    (fun x ↦ f (fun k ↦ σ (x k)))).trans ?_
  refine tsum_congr fun i ↦ tsum_congr fun j ↦ ?_
  congr 1
  funext k
  induction k using Fin.addCases with
  | left a => simp
  | right b => simp

/-- [kallenberg2021], Lemma 2.20(iii), reading in which each submeasure is counted once, as a
proposition. The finite enumeration makes the atom measure bounded and integer-valued; the right
side ranges exactly over integer-valued submeasures. -/
def FactorialGeneratingIdentityWithoutMultiplicity {ι : Type*} [Finite ι] (σ : ι → S)
    [MeasurableSingletonClass S] (f : Measure S → ℝ≥0∞) (_hf : Measurable f) : Prop :=
  ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ x, f (∑ i, Measure.dirac (x i)) ∂(Measure.factorialOfAtoms σ n) =
    ∑' ν : {ν : Measure S // ν ≤ Measure.sum (fun i ↦ Measure.dirac (σ i)) ∧
      Measure.IsFiniteIntegerValued ν}, f ν

/-- [kallenberg2021], Lemma 2.20(iii), counterexample to the reading in which each submeasure is
counted once: for two copies of one atom, the left side counts its two labeled submeasures
separately while the right side counts their common underlying measure once. -/
theorem exists_not_factorialGeneratingIdentityWithoutMultiplicity :
    ∃ f : Measure Unit → ℝ≥0∞, ∃ hf : Measurable f,
      ¬ FactorialGeneratingIdentityWithoutMultiplicity (fun _ : Bool ↦ ()) f hf := by
  classical
  let f : Measure Unit → ℝ≥0∞ := fun ν ↦ if ν univ = 1 then 1 else 0
  have hf : Measurable f := by
    exact Measurable.ite
      (Measure.measurable_coe MeasurableSet.univ (measurableSet_singleton 1))
      measurable_const measurable_const
  refine ⟨f, hf, ?_⟩
  intro hprinted
  let μ : Measure Unit := Measure.sum fun _ : Bool ↦ Measure.dirac ()
  have hrepr (ν : Measure Unit) : ν = ν univ • Measure.dirac () := by
    ext A hA
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [Subsingleton.eq_univ_of_nonempty hne]
      simp
  have hμ : μ = (2 : ℝ≥0∞) • Measure.dirac () := by
    ext A hA
    simp only [μ, Measure.sum_apply _ hA, tsum_fintype, Fintype.sum_bool,
      Measure.coe_smul, Pi.smul_apply]
    ring
  have hL :
      (∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ x, f (∑ i, Measure.dirac (x i))
          ∂(Measure.factorialOfAtoms (fun _ : Bool ↦ ()) n)) = 2 := by
    rw [tsum_eq_single 1]
    · simp only [Measure.factorialOfAtoms, lintegral_sum_measure, lintegral_dirac,
        Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
      simp [f]
      let e : {x : Fin 1 → Bool // Function.Injective x} ≃ Bool :=
        { toFun := fun x ↦ x.1 0
          invFun := fun b ↦ ⟨fun _ ↦ b, fun i j _ ↦ Subsingleton.elim i j⟩
          left_inv := by
            intro x
            apply Subtype.ext
            funext i
            rw [Subsingleton.elim i 0]
          right_inv := by intro b; rfl }
      rw [Fintype.card_congr e, Fintype.card_bool]
      norm_num
    · intro n hn
      simp [Measure.factorialOfAtoms, f, hn]
  have hnat (ν : {ν : Measure Unit // ν ≤ μ ∧ Measure.IsFiniteIntegerValued ν}) :
      ∃ k : ℕ, ν.1 = (k : ℝ≥0∞) • Measure.dirac () ∧ k ≤ 2 := by
    obtain ⟨k, hk⟩ := ν.2.2 univ MeasurableSet.univ
    have hle : (k : ℝ≥0∞) ≤ 2 := by
      rw [← hk]
      exact (Measure.le_iff'.1 ν.2.1 univ).trans_eq (by simp [hμ])
    exact ⟨k, (hrepr ν.1).trans (by rw [hk]), by exact_mod_cast hle⟩
  let e : Fin 3 ≃ {ν : Measure Unit // ν ≤ μ ∧ Measure.IsFiniteIntegerValued ν} := by
    let toMeasure (k : ℕ) : Measure Unit := (k : ℝ≥0∞) • Measure.dirac ()
    have hint (k : ℕ) : Measure.IsFiniteIntegerValued (toMeasure k) := by
      intro A hA
      by_cases hA0 : () ∈ A
      · exact ⟨k, by simp [toMeasure, Measure.dirac_apply' _ hA, Set.indicator_of_mem hA0]⟩
      · exact ⟨0, by simp [toMeasure, Measure.dirac_apply' _ hA, Set.indicator_of_notMem hA0]⟩
    have hle (k : ℕ) (hk : k ≤ 2) : toMeasure k ≤ μ := by
      rw [hμ]
      intro A
      simp only [toMeasure, Measure.coe_smul, Pi.smul_apply, smul_eq_mul]
      gcongr
      exact_mod_cast hk
    exact
      { toFun := fun k ↦ ⟨toMeasure k, hle k (by omega), hint k⟩
        invFun := fun ν ↦ ⟨Classical.choose (hnat ν), by have hk := (Classical.choose_spec (hnat ν)).2; omega⟩
        left_inv := by
          intro k
          apply Fin.ext
          have hk := (Classical.choose_spec (hnat
            (⟨toMeasure k, hle k (by omega), hint k⟩ :
              {ν : Measure Unit // ν ≤ μ ∧ Measure.IsFiniteIntegerValued ν}))).1
          have hmass := congrArg (fun ν : Measure Unit ↦ ν univ) hk
          simp only [toMeasure, Measure.coe_smul, Pi.smul_apply, Measure.dirac_apply,
            Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one] at hmass
          change Classical.choose (hnat _) = k.1
          exact Nat.cast_injective (R := ℝ≥0∞) hmass.symm
        right_inv := by
          intro ν
          apply Subtype.ext
          exact (Classical.choose_spec (hnat ν)).1.symm }
  have hR :
      (∑' ν : {ν : Measure Unit // ν ≤ μ ∧ Measure.IsFiniteIntegerValued ν}, f ν) = 1 := by
    rw [← e.tsum_eq]
    simp [f, e, tsum_fintype]
    decide
  change (∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ x, f (∑ i, Measure.dirac (x i))
        ∂(Measure.factorialOfAtoms (fun _ : Bool ↦ ()) n)) =
    ∑' ν : {ν : Measure Unit // ν ≤ μ ∧ Measure.IsFiniteIntegerValued ν}, f ν at hprinted
  rw [hL, hR] at hprinted
  norm_num at hprinted

set_option linter.unusedVariables false in
/-- [kallenberg2021], Lemma 2.20(iii), with labeled submeasures: the sum runs over the finite sets
of labels, which keeps the multiplicities. -/
theorem _root_.MeasureTheory.Measure.factorialOfAtoms_generating_identity {ι : Type*} [Finite ι]
    (σ : ι → S) [MeasurableSingletonClass S] (f : Measure S → ℝ≥0∞) (hf : Measurable f) :
    ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ x, f (∑ i, Measure.dirac (x i)) ∂(Measure.factorialOfAtoms σ n) =
      ∑' J : Finset ι, f (J.sum fun i ↦ Measure.dirac (σ i)) := by
  classical
  let G : Finset ι → ℝ≥0∞ := fun J ↦ f (J.sum fun i ↦ Measure.dirac (σ i))
  have key : ∀ n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ x, f (∑ i, Measure.dirac (x i)) ∂(Measure.factorialOfAtoms σ n) =
      ∑' J : {J : Finset ι // J.card = n}, G J.1 := by
    intro n
    have h1 : ∫⁻ x, f (∑ i, Measure.dirac (x i)) ∂(Measure.factorialOfAtoms σ n) =
        ∑' x : {x : Fin n → ι // Function.Injective x}, G (Finset.univ.image x.1) := by
      simp only [Measure.factorialOfAtoms, lintegral_sum_measure, lintegral_dirac]
      refine tsum_congr fun x ↦ ?_
      simp only [G]
      rw [Finset.sum_image x.2.injOn]
    rw [h1, Kallenberg.Internal.Measure.tsum_injective_image_eq, ← mul_assoc,
      ENNReal.inv_mul_cancel (by exact_mod_cast n.factorial_ne_zero) (ENNReal.natCast_ne_top _),
      one_mul]
  simp_rw [key]
  exact Kallenberg.Internal.Measure.tsum_tsum_card_eq G

/-- [kallenberg2021], Lemma 2.20(iii), uniqueness among permutation-invariant measures for the
generating identity with labeled submeasures; without permutation invariance the identity only tests
symmetric functions of tuples. -/
theorem _root_.MeasureTheory.Measure.eq_factorialOfAtoms_of_generating_identity {ι : Type*} [Finite ι]
    (σ : ι → S) [MeasurableSingletonClass S] (ν : ∀ n : ℕ, Measure (Fin n → S))
    (hν : ∀ n, Measure.SymmetricOnTuples (ν n))
    (hgen : ∀ f : Measure S → ℝ≥0∞, Measurable f →
      ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
          ∫⁻ x, f (∑ i, Measure.dirac (x i)) ∂(ν n) =
        ∑' J : Finset ι, f (J.sum fun i ↦ Measure.dirac (σ i))) :
    ∀ n, ν n = Measure.factorialOfAtoms σ n := by
  intro n
  refine Kallenberg.Internal.Measure.eq_of_lintegral_sum_dirac_eq (ν n)
    (Measure.factorialOfAtoms σ n) (hν n)
    (fun e ↦ Kallenberg.Internal.Measure.map_comp_perm_sum_dirac_injective σ e)
    (Set.finite_range σ) ?_ ?_
  · have hmeas : MeasurableSet (Set.pi Set.univ fun _ : Fin n ↦ Set.range σ)ᶜ :=
      (MeasurableSet.univ_pi fun _ ↦ (Set.finite_range σ).measurableSet).compl
    rw [Measure.factorialOfAtoms, Measure.sum_apply _ hmeas]
    refine ENNReal.tsum_eq_zero.2 fun i ↦ ?_
    rw [Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem]
    simp
  · intro F hF
    have hs : MeasurableSet {m : Measure S | m Set.univ = (n : ℝ≥0∞)} :=
      (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton _)
    have h1 := hgen _ (hF.indicator hs)
    have h2 := MeasureTheory.Measure.factorialOfAtoms_generating_identity σ _ (hF.indicator hs)
    have h3 := (Kallenberg.Internal.Measure.tsum_indicator_mass_eq ν F n).symm.trans
      (h1.trans (h2.symm.trans
        (Kallenberg.Internal.Measure.tsum_indicator_mass_eq
          (Measure.factorialOfAtoms σ) F n)))
    exact (ENNReal.mul_right_inj (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
      (ENNReal.inv_ne_top.2 (by exact_mod_cast n.factorial_ne_zero))).1 h3

example :
    Measure.factorialOfAtoms (S := S) (fun i : Empty ↦ i.elim) 0 =
      Measure.dirac (fun i : Fin 0 ↦ i.elim0) := by
  classical
  ext A hA
  simp only [Measure.factorialOfAtoms, Measure.sum_apply _ hA, Measure.dirac_apply' _ hA]
  let x₀ : {x : Fin 0 → Empty // Function.Injective x} :=
    ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  rw [tsum_eq_single x₀]
  · congr 2
    funext i
    exact i.elim0
  · intro b hb
    exact (hb (Subtype.ext (funext fun i ↦ i.elim0))).elim

end Kallenberg

/-- Local absolute continuity on every compact interval, following [kallenberg2021], before
Theorem 2.24, using Mathlib's interval predicate directly. -/
def Kallenberg.LocallyAbsolutelyContinuousFunction (F : ℝ → ℝ) : Prop :=
  ∀ a b, AbsolutelyContinuousOnInterval F a b

/-- Singularity of a locally finite-variation real function in [kallenberg2021], before Theorem
2.24. The finite collections and their total lengths use Mathlib's interval encoding. -/
def Kallenberg.SingularFunction (F : ℝ → ℝ) : Prop :=
  LocallyBoundedVariationOn F univ ∧
    ∀ a b : ℝ, a < b → ∀ ε : ℝ, 0 < ε →
      ∃ E : ℕ × (ℕ → ℝ × ℝ), E ∈ AbsolutelyContinuousOnInterval.disjWithin a b ∧
        (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) < ε ∧
        variationOnFromTo F univ a b <
          (∑ i ∈ Finset.range E.1, dist (F (E.2 i).1) (F (E.2 i).2)) + ε

set_option linter.unusedVariables false in
/-- [kallenberg2021], Theorem 2.24(i), for finite vector measures. For signed measures that are only
locally finite, see
`Kallenberg.locallyAbsolutelyContinuousFunction_iff_posPart_negPart_absolutelyContinuous`. -/
theorem Kallenberg.locallyAbsolutelyContinuousFunction_iff_vectorMeasure
    (F : ℝ → ℝ) (hF : LocallyBoundedVariationOn F univ)
    (hrc : ∀ x, ContinuousWithinAt F (Ici x) x) (ν : MeasureTheory.VectorMeasure ℝ ℝ)
    (hν : ∀ s t : ℝ, s < t → ν (Ioc s t) = F t - F s) :
    LocallyAbsolutelyContinuousFunction F ↔ ν.AbsolutelyContinuous (MeasureTheory.volume : MeasureTheory.Measure ℝ).toENNRealVectorMeasure := by
  constructor
  · intro h
    exact Kallenberg.Internal.Measure.absolutelyContinuous_of_absolutelyContinuousOnInterval
      hν h
  · intro h a b
    exact Kallenberg.Internal.Measure.absolutelyContinuousOnInterval_of_absolutelyContinuous
      hν h a b

/-- Finite vector-measure specialization of [kallenberg2021], Theorem 2.24(ii). -/
theorem Kallenberg.singularFunction_iff_vectorMeasure
    (F : ℝ → ℝ) (hF : LocallyBoundedVariationOn F univ)
    (hrc : ∀ x, ContinuousWithinAt F (Ici x) x) (ν : MeasureTheory.VectorMeasure ℝ ℝ)
    (hν : ∀ s t : ℝ, s < t → ν (Ioc s t) = F t - F s) :
    SingularFunction F ↔ ν.MutuallySingular (MeasureTheory.volume : MeasureTheory.Measure ℝ).toENNRealVectorMeasure := by
  constructor
  · rintro ⟨-, hsing⟩
    exact Kallenberg.Internal.Measure.mutuallySingular_of_singular hν hrc hsing
  · intro h
    exact ⟨hF, Kallenberg.Internal.Measure.singular_of_mutuallySingular hν hrc h⟩

example : Kallenberg.SingularFunction (fun _ : ℝ ↦ (0 : ℝ)) := by
  constructor
  · intro a b _ _
    simp [BoundedVariationOn, eVariationOn]
  · intro a b hab ε hε
    refine ⟨(0, fun _ ↦ (0, 0)), ?_, ?_, ?_⟩
    · simp [AbsolutelyContinuousOnInterval.disjWithin]
    · simp [hε]
    · simpa [variationOnFromTo, eVariationOn] using hε

/-- The extended positive variation on a set, as a supremum over partitions. This is the
one-sided analogue of `eVariationOn` used in [kallenberg2021], before Theorem 2.21. -/
noncomputable def ePositiveVariationOn (F : ℝ → ℝ) (s : Set ℝ) : ℝ≥0∞ :=
  ⨆ p : ℕ × {u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ s},
    ∑ i ∈ Finset.range p.1, ENNReal.ofReal (max (F (p.2.1 (i + 1)) - F (p.2.1 i)) 0)

/-- The extended negative variation on a set, as a supremum over partitions. -/
noncomputable def eNegativeVariationOn (F : ℝ → ℝ) (s : Set ℝ) : ℝ≥0∞ :=
  ⨆ p : ℕ × {u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ s},
    ∑ i ∈ Finset.range p.1, ENNReal.ofReal (max (-(F (p.2.1 (i + 1)) - F (p.2.1 i))) 0)

/-- Positive variation between two points, using the orientation of `variationOnFromTo`.
As a real number it sends an infinite variation to `0` (`ENNReal.toReal`), so identification
theorems assume locally bounded variation. -/
noncomputable def positiveVariationOnFromTo (F : ℝ → ℝ) (a b : ℝ) : ℝ :=
  if a ≤ b then (ePositiveVariationOn F (univ ∩ Icc a b)).toReal
  else -(ePositiveVariationOn F (univ ∩ Icc b a)).toReal

/-- Negative variation between two points, using the orientation of `variationOnFromTo`.
As a real number it sends an infinite variation to `0` (`ENNReal.toReal`), so identification
theorems assume locally bounded variation. -/
noncomputable def negativeVariationOnFromTo (F : ℝ → ℝ) (a b : ℝ) : ℝ :=
  if a ≤ b then (eNegativeVariationOn F (univ ∩ Icc a b)).toReal
  else -(eNegativeVariationOn F (univ ∩ Icc b a)).toReal

/-- The positive variation formula in [kallenberg2021], Theorem 2.21(ii). -/
theorem Kallenberg.positiveVariationOnFromTo_eq (F : ℝ → ℝ)
    (hF : LocallyBoundedVariationOn F univ) (a b : ℝ) :
    positiveVariationOnFromTo F a b = (variationOnFromTo F univ a b + (F b - F a)) / 2 := by
  have key : ∀ x y : ℝ, x ≤ y → (ePositiveVariationOn F (univ ∩ Icc x y)).toReal =
      (variationOnFromTo F univ x y + (F y - F x)) / 2 := by
    intro x y hxy
    have hbv : BoundedVariationOn F (Icc x y) := by
      simpa only [univ_inter] using hF x y (mem_univ x) (mem_univ y)
    rw [variationOnFromTo.eq_of_le _ _ hxy, univ_inter, ePositiveVariationOn]
    exact Kallenberg.Internal.Measure.toReal_iSup_sum_ofReal_max_sub_eq hxy hbv
  unfold positiveVariationOnFromTo
  split_ifs with hab
  · exact key a b hab
  · rw [key b a (le_of_not_ge hab), variationOnFromTo.eq_neg_swap F univ a b]
    ring

/-- The negative variation formula in [kallenberg2021], Theorem 2.21(ii). -/
theorem Kallenberg.negativeVariationOnFromTo_eq (F : ℝ → ℝ)
    (hF : LocallyBoundedVariationOn F univ) (a b : ℝ) :
    negativeVariationOnFromTo F a b = (variationOnFromTo F univ a b - (F b - F a)) / 2 := by
  have hneg : ∀ s, eNegativeVariationOn F s = ePositiveVariationOn (-F) s := by
    intro s
    simp only [eNegativeVariationOn, ePositiveVariationOn, Pi.neg_apply, neg_sub_neg, neg_sub]
  have hev : ∀ s, eVariationOn (-F) s = eVariationOn F s :=
    Kallenberg.Internal.Measure.eVariationOn_neg F
  have hF' : LocallyBoundedVariationOn (-F) univ := by
    intro x y hx hy
    show eVariationOn (-F) _ ≠ ∞
    rw [hev]
    exact hF x y hx hy
  have hvar : variationOnFromTo (-F) univ a b = variationOnFromTo F univ a b := by
    simp only [variationOnFromTo, hev]
  have hnv : negativeVariationOnFromTo F a b = positiveVariationOnFromTo (-F) a b := by
    simp only [negativeVariationOnFromTo, positiveVariationOnFromTo, hneg]
  rw [hnv, Kallenberg.positiveVariationOnFromTo_eq (-F) hF' a b, hvar]
  simp only [Pi.neg_apply]
  ring

set_option linter.unusedVariables false in
/-- Minimality characterization in [kallenberg2021], Theorem 2.21(ii). -/
theorem Kallenberg.jordan_decomposition_minimality (F Fpos Fneg : ℝ → ℝ)
    (hF : LocallyBoundedVariationOn F univ) (hdecomp : F = Fpos - Fneg)
    (hpos : Monotone Fpos) (hneg : Monotone Fneg) :
    (∀ s t : ℝ, s < t → variationOnFromTo F univ s t =
        (Fpos t - Fpos s) + (Fneg t - Fneg s)) ↔
      (∀ s t : ℝ, s < t →
        Fpos t - Fpos s = positiveVariationOnFromTo F s t ∧
        Fneg t - Fneg s = negativeVariationOnFromTo F s t) := by
  have hP := Kallenberg.positiveVariationOnFromTo_eq F hF
  have hN := Kallenberg.negativeVariationOnFromTo_eq F hF
  have hd : ∀ x, F x = Fpos x - Fneg x := fun x ↦ by rw [hdecomp]; rfl
  constructor
  · intro h s t hst
    rw [hP, hN, h s t hst, hd s, hd t]
    constructor <;> ring
  · intro h s t hst
    obtain ⟨h1, h2⟩ := h s t hst
    rw [h1, h2, hP, hN]
    ring

example (a b : ℝ) (hab : a ≤ b) :
    positiveVariationOnFromTo id a b = b - a := by
  have hid : LocallyBoundedVariationOn (id : ℝ → ℝ) univ :=
    MonotoneOn.locallyBoundedVariationOn (s := univ) (monotone_id.monotoneOn univ)
  rw [Kallenberg.positiveVariationOnFromTo_eq id hid]
  simp [variationOnFromTo.eq_of_le _ _ hab,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

example (a b : ℝ) (hab : a ≤ b) :
    negativeVariationOnFromTo id a b = 0 := by
  have hid : LocallyBoundedVariationOn (id : ℝ → ℝ) univ :=
    MonotoneOn.locallyBoundedVariationOn (s := univ) (monotone_id.monotoneOn univ)
  rw [Kallenberg.negativeVariationOnFromTo_eq id hid]
  simp [variationOnFromTo.eq_of_le _ _ hab,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
