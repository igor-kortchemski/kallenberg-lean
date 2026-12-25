/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.MeasureTheory.SetSemiring
public import Mathlib.MeasureTheory.Measure.MeasuredSets

/-! # Auxiliary results: Definitions

Lemmas for the statements of `Kallenberg.Measure.Definitions` (general lemmas only: this module
cannot import that file). -/

@[expose] public section

open scoped ENNReal
open Set

namespace MeasureTheory

/-- A measurable, everywhere positive function with finite integral gives a finite spanning
sequence for the underlying measure. The density is first truncated to make its values finite. -/
theorem sigmaFinite_of_exists_pos_lintegral_lt_top {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ≥0∞) (hf : Measurable f) (hfpos : ∀ x, 0 < f x)
    (hint : ∫⁻ x, f x ∂μ < ∞) : SigmaFinite μ := by
  let g := fun x ↦ min (f x) 1
  have hg : Measurable g := hf.min measurable_const
  have hgpos : ∀ x, 0 < g x := fun x ↦ lt_min (hfpos x) zero_lt_one
  have hg_ne_top : ∀ x, g x ≠ ∞ := fun x ↦ (min_le_right _ _).trans_lt ENNReal.one_lt_top |>.ne
  have hgint : ∫⁻ x, g x ∂μ ≠ ∞ :=
    ((lintegral_mono fun x ↦ min_le_left _ _).trans_lt hint).ne
  let ν := μ.withDensity g
  let _ : IsFiniteMeasure ν := isFiniteMeasure_withDensity hgint
  have hμ : μ = ν.withDensity (fun x ↦ (g x)⁻¹) :=
    (withDensity_inv_same hg (ae_of_all _ fun x ↦ (hgpos x).ne')
      (ae_of_all _ hg_ne_top)).symm
  refine ⟨⟨⟨fun n ↦ {x | (n : ℝ≥0∞)⁻¹ ≤ g x}, fun _ ↦ trivial, ?_, ?_⟩⟩⟩
  · intro n
    have hA : MeasurableSet {x | (n : ℝ≥0∞)⁻¹ ≤ g x} := hg measurableSet_Ici
    rw [hμ, MeasureTheory.withDensity_apply _ hA]
    calc
      (∫⁻ x in {x | (n : ℝ≥0∞)⁻¹ ≤ g x}, (g x)⁻¹ ∂ν) ≤ ∫⁻ _ in {x | (n : ℝ≥0∞)⁻¹ ≤ g x}, (n : ℝ≥0∞) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hA] with x hx
        exact (ENNReal.inv_le_inv.mpr hx).trans_eq (inv_inv _)
      _ = (n : ℝ≥0∞) * ν {x | (n : ℝ≥0∞)⁻¹ ≤ g x} := setLIntegral_const _ _
      _ < ∞ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) (measure_lt_top _ _)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, -, hn⟩ := ENNReal.exists_nat_pos_inv_mul_lt ENNReal.one_ne_top (hgpos x).ne'
    exact ⟨n, by simpa using hn.le⟩

end MeasureTheory

namespace ProbabilityTheory.Kernel

open MeasureTheory Set

/-- A kernel whose fibres are finite is s-finite: excise successive source level sets to obtain
uniformly bounded summands, without imposing a global bound on the total masses. -/
theorem isSFiniteKernel_of_forall_measure_univ_lt_top {S T : Type*}
    [MeasurableSpace S] [MeasurableSpace T] (κ : Kernel S T)
    (hκ : ∀ s, κ s Set.univ < ∞) : IsSFiniteKernel κ := by
  classical
  let A : ℕ → Set S := fun n ↦ {s | κ s Set.univ ≤ n}
  have hA : ∀ n, MeasurableSet (A n) := fun n ↦ κ.measurable_coe .univ measurableSet_Iic
  let D : ℕ → Set S := disjointed A
  have hD : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed hA
  let parts : ℕ → Kernel S T := fun n ↦ piecewise (hD n) κ 0
  have finite_part : ∀ n, IsFiniteKernel (parts n) := by
    intro n
    refine ⟨⟨n, ENNReal.natCast_lt_top n, fun s ↦ ?_⟩⟩
    simp only [parts, D, piecewise_apply']
    split_ifs with hs
    · exact disjointed_subset A n hs
    · simp
  let _ (n : ℕ) : IsFiniteKernel (parts n) := finite_part n
  refine ⟨⟨parts, inferInstance, ?_⟩⟩
  ext s B hB
  rw [Kernel.sum_apply' _ _ hB]
  have hcov : (⋃ n, A n) = Set.univ := by
    ext s
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (hκ s).ne
    exact ⟨n, hn.le⟩
  have hmem : ∃ n, s ∈ D n := by
    have : s ∈ ⋃ n, D n := by
      change s ∈ ⋃ n, disjointed A n
      rw [iUnion_disjointed, hcov]
      trivial
    exact Set.mem_iUnion.1 this
  obtain ⟨n, hn⟩ := hmem
  rw [tsum_eq_single n]
  · simp [parts, piecewise_apply', hn]
  · intro m hmn
    have hnot : s ∉ D m := fun hm ↦ Set.disjoint_left.1 (disjoint_disjointed A hmn) hm hn
    simp [parts, piecewise_apply', hnot]

end ProbabilityTheory.Kernel

-- q1 helpers

namespace Kallenberg.Internal.Measure

open MeasureTheory Function Filter

/-- A Cantor-space-valued map is measurable once each coordinate set `{b n = true}` is. -/
theorem measurable_nat_bool_of_measurableSet {Ω : Type*} [MeasurableSpace Ω]
    (code : Ω → ℕ → Bool) (h : ∀ n, MeasurableSet {ω | code ω n = true}) :
    Measurable code :=
  Measurable.of_eval fun n ↦ measurable_to_bool (h n)

/-- A function measurable for `σ(F, l)`, where `l` is the almost-everywhere filter of an ambient
measure, agrees almost everywhere with an `F`-measurable function when its codomain is standard
Borel: code the function through the coordinate sets of a Borel injection into `ℕ → Bool`.
This is the representative of [kallenberg2021], Lemma 1.27. -/
theorem exists_measurable_ae_eq_of_measurable_eventuallyMeasurableSpace {Ω S : Type*}
    {m₀ : MeasurableSpace Ω} [MeasurableSpace S] [StandardBorelSpace S]
    (F : MeasurableSpace Ω) (μ : @Measure Ω m₀) {f : Ω → S}
    (hf : @Measurable Ω S (@eventuallyMeasurableSpace Ω F (ae μ) inferInstance) _ f) :
    ∃ g : Ω → S, Measurable[F] g ∧ f =ᵐ[μ] g := by
  classical
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨f, measurable_of_subsingleton_codomain f, EventuallyEq.rfl⟩
  obtain ⟨e, he, he_inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated S
  have hemb : MeasurableEmbedding e := he.measurableEmbedding he_inj
  obtain ⟨r, hr, hre⟩ := hemb.exists_measurable_extend (measurable_id (α := S)) (fun _ ↦ hS)
  have hA (n : ℕ) : ∃ t, MeasurableSet[F] t ∧
      f ⁻¹' (e ⁻¹' ((fun b : ℕ → Bool ↦ b n) ⁻¹' {true})) =ᶠ[ae μ] t :=
    hf (he ((measurable_pi_apply n) (measurableSet_singleton true)))
  choose T hT hAT using hA
  let code : Ω → ℕ → Bool := fun ω n ↦ decide (ω ∈ T n)
  have hcode : Measurable[F] code := by
    refine @measurable_nat_bool_of_measurableSet Ω F code fun n ↦ ?_
    convert hT n using 1
    ext ω
    simp [code]
  refine ⟨r ∘ code, hr.comp hcode, ?_⟩
  filter_upwards [ae_all_iff.2 hAT] with ω hω
  have hcodeω : code ω = e (f ω) := by
    funext n
    have h1 : (e (f ω) n = true) ↔ ω ∈ T n := Iff.of_eq (hω n)
    by_cases h : ω ∈ T n
    · simp [code, h, h1.2 h]
    · have h2 : e (f ω) n = false := by
        simpa using (mt h1.1 h)
      simp [code, h, h2]
  show f ω = r (code ω)
  rw [hcodeω]
  exact (congrFun hre (f ω)).symm

/-- An injective `(m + n)`-tuple splits as an injective `m`-tuple followed by an injective
`n`-tuple of indices outside its range, so sums over the former split as iterated sums. -/
theorem tsum_injective_append {ι : Type*} (m n : ℕ) (F : (Fin (m + n) → ι) → ℝ≥0∞) :
    ∑' x : {x : Fin (m + n) → ι // Injective x}, F x.1 =
      ∑' i : {i : Fin m → ι // Injective i},
        ∑' j : {j : Fin n → {j : ι // j ∉ Set.range i.1} // Injective j},
          F (Fin.append i.1 (fun k ↦ (j.1 k).1)) := by
  let φ : (Σ i : {i : Fin m → ι // Injective i},
      {j : Fin n → {j : ι // j ∉ Set.range i.1} // Injective j}) →
      {x : Fin (m + n) → ι // Injective x} := fun p ↦
    ⟨Fin.append p.1.1 (fun k ↦ (p.2.1 k).1), by
      intro a b hab
      induction a using Fin.addCases with
      | left a =>
        induction b using Fin.addCases with
        | left b =>
          simp only [Fin.append_left] at hab
          rw [p.1.2 hab]
        | right b =>
          simp only [Fin.append_left, Fin.append_right] at hab
          exact ((p.2.1 b).2 ⟨a, hab⟩).elim
      | right a =>
        induction b using Fin.addCases with
        | left b =>
          simp only [Fin.append_left, Fin.append_right] at hab
          exact ((p.2.1 a).2 ⟨b, hab.symm⟩).elim
        | right b =>
          simp only [Fin.append_right] at hab
          rw [p.2.2 (Subtype.ext hab)]⟩
  have hφ : Bijective φ := by
    constructor
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩ h
      have h' := congrArg Subtype.val h
      have hii : i = i' := by
        funext k
        simpa [φ] using congrFun h' (Fin.castAdd n k)
      subst hii
      have hjj : j = j' := by
        funext k
        apply Subtype.ext
        simpa [φ] using congrFun h' (Fin.natAdd m k)
      subst hjj
      rfl
    · rintro ⟨x, hx⟩
      refine ⟨⟨⟨fun k ↦ x (Fin.castAdd n k), hx.comp (Fin.castAdd_injective m n)⟩,
        ⟨fun k ↦ ⟨x (Fin.natAdd m k), ?_⟩, ?_⟩⟩, ?_⟩
      · rintro ⟨a, ha⟩
        have := hx ha
        rw [Fin.ext_iff] at this
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        omega
      · intro a b hab
        have := hx (congrArg Subtype.val hab)
        rw [Fin.ext_iff] at this ⊢
        simpa using this
      · apply Subtype.ext
        funext k
        induction k using Fin.addCases with
        | left a => simp [φ]
        | right b => simp [φ]
  calc ∑' x : {x : Fin (m + n) → ι // Injective x}, F x.1
      = ∑' p, F (φ p).1 :=
        ((Equiv.ofBijective φ hφ).tsum_eq (fun x ↦ F x.1)).symm
    _ = _ := ENNReal.tsum_sigma' _

/-- Summing a function of the image over injective `n`-tuples counts each `n`-element set `n!`
times. -/
theorem tsum_injective_image_eq {ι : Type*} [DecidableEq ι] (n : ℕ) (G : Finset ι → ℝ≥0∞) :
    ∑' x : {x : Fin n → ι // Injective x}, G (Finset.univ.image x.1) =
      n.factorial * ∑' J : {J : Finset ι // J.card = n}, G J.1 := by
  let ψ : (Σ J : {J : Finset ι // J.card = n}, (Fin n ≃ J.1)) →
      {x : Fin n → ι // Injective x} :=
    fun p ↦ ⟨fun k ↦ (p.2 k).1, fun a b h ↦ p.2.injective (Subtype.ext h)⟩
  have himage : ∀ p, Finset.univ.image (ψ p).1 = p.1.1 := by
    rintro ⟨⟨J, hJ⟩, e⟩
    ext a
    simp only [ψ, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      exact (e k).2
    · intro ha
      exact ⟨e.symm ⟨a, ha⟩, by simp⟩
  have hψ : Bijective ψ := by
    constructor
    · rintro ⟨⟨J, hJ⟩, e⟩ ⟨⟨J', hJ'⟩, e'⟩ h
      have hJJ : J = J' := by
        have h1 := himage ⟨⟨J, hJ⟩, e⟩
        have h2 := himage ⟨⟨J', hJ'⟩, e'⟩
        rw [h] at h1
        exact h1.symm.trans h2
      subst hJJ
      have hee : e = e' := Equiv.ext fun k ↦ Subtype.ext (congrFun (congrArg Subtype.val h) k)
      subst hee
      rfl
    · rintro ⟨x, hx⟩
      have hcard : (Finset.univ.image x).card = n := by
        rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
      refine ⟨⟨⟨Finset.univ.image x, hcard⟩, Equiv.ofBijective
        (fun k ↦ ⟨x k, Finset.mem_image_of_mem x (Finset.mem_univ k)⟩) ⟨?_, ?_⟩⟩, rfl⟩
      · intro a b h
        exact hx (congrArg Subtype.val h)
      · rintro ⟨a, ha⟩
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
        exact ⟨k, rfl⟩
  calc ∑' x : {x : Fin n → ι // Injective x}, G (Finset.univ.image x.1)
      = ∑' p, G (Finset.univ.image (ψ p).1) :=
        ((Equiv.ofBijective ψ hψ).tsum_eq (fun x ↦ G (Finset.univ.image x.1))).symm
    _ = ∑' p, G p.1.1 := tsum_congr fun p ↦ by rw [himage]
    _ = ∑' J : {J : Finset ι // J.card = n}, ∑' _ : Fin n ≃ J.1, G J.1 :=
        ENNReal.tsum_sigma' _
    _ = ∑' J : {J : Finset ι // J.card = n}, (n.factorial : ℝ≥0∞) * G J.1 := by
        refine tsum_congr fun J ↦ ?_
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ,
          Fintype.card_equiv (Finset.equivFinOfCardEq J.2).symm, Fintype.card_fin,
          nsmul_eq_mul]
    _ = _ := ENNReal.tsum_mul_left

/-- Sums over finite sets regroup by cardinality. -/
theorem tsum_tsum_card_eq {ι : Type*} (G : Finset ι → ℝ≥0∞) :
    ∑' n : ℕ, ∑' J : {J : Finset ι // J.card = n}, G J.1 = ∑' J : Finset ι, G J :=
  calc _ = ∑' p : Σ n : ℕ, {J : Finset ι // J.card = n}, G p.2.1 := (ENNReal.tsum_sigma' _).symm
    _ = _ := (Equiv.sigmaFiberEquiv Finset.card).tsum_eq G

/-- The empirical measure of a tuple, `x ↦ ∑ i, δ_{x i}`, is measurable. -/
theorem measurable_sum_dirac {S : Type*} [MeasurableSpace S] (n : ℕ) :
    Measurable fun x : Fin n → S ↦ ∑ i, Measure.dirac (x i) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  simp only [Measure.finsetSum_apply, Measure.dirac_apply' _ hA]
  exact Finset.measurable_sum _ fun i _ ↦ (measurable_one.indicator hA).comp (measurable_pi_apply i)

/-- The empirical measure of an `n`-tuple has total mass `n`. -/
theorem sum_dirac_univ {S : Type*} [MeasurableSpace S] {n : ℕ} (x : Fin n → S) :
    (∑ i, Measure.dirac (x i)) Set.univ = n := by
  simp [Measure.finsetSum_apply]

/-- The empirical measure of a tuple counts the coordinates equal to a point. -/
theorem sum_dirac_singleton {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] {n : ℕ}
    (x : Fin n → S) (s : S) :
    (∑ i, Measure.dirac (x i)) {s} = Nat.card {k // x k = s} := by
  classical
  rw [Measure.finsetSum_apply]
  simp only [Measure.dirac_apply' _ (measurableSet_singleton s), Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply, Finset.sum_boole]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Tuples with the same multiplicities differ by a permutation of the coordinates. -/
theorem exists_perm_eq_comp_of_card_fiber {α : Type*} {n : ℕ} (x y : Fin n → α)
    (h : ∀ s, Nat.card {k // x k = s} = Nat.card {k // y k = s}) :
    ∃ e : Equiv.Perm (Fin n), x = y ∘ e :=
  ⟨Equiv.ofFiberEquiv (fun s ↦ (Finite.card_eq.1 (h s)).some),
    funext fun k ↦ (Equiv.ofFiberEquiv_map _ k).symm⟩

/-- A permutation-invariant measure on tuples gives the same mass to permuted points. -/
theorem measure_singleton_comp_perm {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    {n : ℕ} (ρ : Measure (Fin n → S)) {e : Fin n ≃ Fin n}
    (hρ : ρ.map (fun x ↦ x ∘ e) = ρ) (y : Fin n → S) : ρ {y ∘ e} = ρ {y} := by
  have hmeas : Measurable fun x : Fin n → S ↦ x ∘ e :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (e k)
  conv_lhs => rw [← hρ]
  rw [Measure.map_apply hmeas (measurableSet_singleton _)]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro h
    funext k
    simpa using congrFun h (e.symm k)
  · rintro rfl
    rfl

/-- The ordered sum of point masses over injective index tuples is invariant under permutations
of the coordinates. -/
theorem map_comp_perm_sum_dirac_injective {S ι : Type*} [MeasurableSpace S] (σ : ι → S) {n : ℕ}
    (e : Fin n ≃ Fin n) :
    (Measure.sum fun i : {x : Fin n → ι // Injective x} ↦
        Measure.dirac (fun k ↦ σ (i.1 k))).map (fun x ↦ x ∘ e) =
      Measure.sum fun i : {x : Fin n → ι // Injective x} ↦ Measure.dirac (fun k ↦ σ (i.1 k)) := by
  have hmeas : Measurable fun x : Fin n → S ↦ x ∘ e :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (e k)
  ext A hA
  rw [Measure.map_apply hmeas hA, Measure.sum_apply _ (hmeas hA), Measure.sum_apply _ hA]
  let E : {x : Fin n → ι // Injective x} ≃ {x : Fin n → ι // Injective x} :=
    { toFun := fun x ↦ ⟨x.1 ∘ e, x.2.comp e.injective⟩
      invFun := fun x ↦ ⟨x.1 ∘ e.symm, x.2.comp e.symm.injective⟩
      left_inv := fun x ↦ by ext k; simp
      right_inv := fun x ↦ by ext k; simp }
  rw [← E.tsum_eq (fun i ↦ Measure.dirac (fun k ↦ σ (i.1 k)) A)]
  refine tsum_congr fun i ↦ ?_
  rw [Measure.dirac_apply' _ (hmeas hA), Measure.dirac_apply' _ hA]
  rfl

/-- The family of test functions concentrated on tuples of a given length: in a generating
series over all lengths, only the length `n` survives. -/
theorem tsum_indicator_mass_eq {S : Type*} [MeasurableSpace S]
    (ν : ∀ n : ℕ, Measure (Fin n → S)) (F : Measure S → ℝ≥0∞) (n : ℕ) :
    ∑' p : ℕ, (p.factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ x, ({m : Measure S | m Set.univ = n}.indicator F) (∑ i, Measure.dirac (x i)) ∂(ν p) =
      (n.factorial : ℝ≥0∞)⁻¹ * ∫⁻ x, F (∑ i, Measure.dirac (x i)) ∂(ν n) := by
  rw [tsum_eq_single n]
  · congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [Set.indicator_of_mem]
    exact sum_dirac_univ x
  · intro p hp
    have h0 : ∀ x : Fin p → S,
        ({m : Measure S | m Set.univ = n}.indicator F) (∑ i, Measure.dirac (x i)) = 0 := by
      intro x
      apply Set.indicator_of_notMem
      simp only [Set.mem_ofPred_eq, sum_dirac_univ, Nat.cast_inj]
      exact hp
    simp [h0]

/-- Symmetric measures on `n`-tuples with the same laws of empirical measures coincide, when one of
them is carried by tuples with values in a finite set. -/
theorem eq_of_lintegral_sum_dirac_eq {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {n : ℕ} (ν μ : Measure (Fin n → S))
    (hν : ∀ e : Fin n ≃ Fin n, ν.map (fun x ↦ x ∘ e) = ν)
    (hμ : ∀ e : Fin n ≃ Fin n, μ.map (fun x ↦ x ∘ e) = μ)
    {R : Set S} (hR : R.Finite) (hμR : μ (Set.pi Set.univ fun _ ↦ R)ᶜ = 0)
    (hF : ∀ F : Measure S → ℝ≥0∞, Measurable F →
      ∫⁻ x, F (∑ i, Measure.dirac (x i)) ∂ν = ∫⁻ x, F (∑ i, Measure.dirac (x i)) ∂μ) :
    ν = μ := by
  classical
  have hemp := measurable_sum_dirac (S := S) n
  have hset : ∀ M : Set (Measure S), MeasurableSet M →
      ν ((fun x : Fin n → S ↦ ∑ i, Measure.dirac (x i)) ⁻¹' M) =
        μ ((fun x : Fin n → S ↦ ∑ i, Measure.dirac (x i)) ⁻¹' M) := by
    intro M hM
    have hc : ∀ ρ : Measure (Fin n → S),
        ∫⁻ x, (M.indicator 1) (∑ i, Measure.dirac (x i)) ∂ρ =
          ρ ((fun x : Fin n → S ↦ ∑ i, Measure.dirac (x i)) ⁻¹' M) := by
      intro ρ
      rw [← lintegral_indicator_one (hemp hM)]
      congr 1
    rw [← hc ν, ← hc μ]
    exact hF _ (measurable_one.indicator hM)
  -- tuples with a coordinate outside `R` are `ν`-null
  have hRm : MeasurableSet R := hR.measurableSet
  have hQc : (fun x : Fin n → S ↦ ∑ i, Measure.dirac (x i)) ⁻¹' {m | m Rᶜ ≠ 0} =
      (Set.pi Set.univ fun _ ↦ R)ᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ,
      true_implies, Measure.finsetSum_apply, Measure.dirac_apply' _ hRm.compl]
    rw [Ne, Finset.sum_eq_zero_iff]
    simp [Set.indicator_apply]
  have hνQ : ν (Set.pi Set.univ fun _ ↦ R)ᶜ = 0 := by
    have hMm : MeasurableSet {m : Measure S | m Rᶜ ≠ 0} :=
      (Measure.measurable_coe hRm.compl) (measurableSet_singleton 0).compl
    rw [← hQc, hset _ hMm, hQc, hμR]
  -- point masses agree, by counting permutation orbits
  have hpt : ∀ y : Fin n → S, ν {y} = μ {y} := by
    intro y
    let Y : Finset S := Finset.univ.image y
    let O : Finset (Fin n → S) := Finset.univ.image fun e : Equiv.Perm (Fin n) ↦ y ∘ e
    let c : S → ℝ≥0∞ := fun s ↦ (∑ i, Measure.dirac (y i)) {s}
    let M : Set (Measure S) :=
      {m | m (↑Y)ᶜ = 0} ∩ ⋂ s ∈ (Y : Set S), {m | m {s} = c s}
    have hM : MeasurableSet M := by
      refine MeasurableSet.inter
        ((Measure.measurable_coe Y.finite_toSet.measurableSet.compl) (measurableSet_singleton 0))
        ?_
      exact MeasurableSet.biInter Y.countable_toSet fun s _ ↦
        (Measure.measurable_coe (measurableSet_singleton s)) (measurableSet_singleton _)
    have hYc : ∀ z : Fin n → S, (∀ k, z k ∈ (Y : Set S)) →
        (∑ i, Measure.dirac (z i)) (↑Y)ᶜ = 0 := by
      intro z hz
      rw [Measure.finsetSum_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Measure.dirac_apply' _ Y.finite_toSet.measurableSet.compl,
        Set.indicator_of_notMem (by simpa using hz k)]
    have hyY : ∀ k, y k ∈ (Y : Set S) := fun k ↦ by simp [Y]
    have hpre : (fun x : Fin n → S ↦ ∑ i, Measure.dirac (x i)) ⁻¹' M = ↑O := by
      ext x
      simp only [Set.mem_preimage, M, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter₂,
        Finset.mem_coe, O, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h0, hs⟩
        have hall : ∀ s, (∑ i, Measure.dirac (x i)) {s} = c s := by
          intro s
          by_cases hsY : s ∈ (Y : Set S)
          · exact hs s hsY
          · have h1 : (∑ i, Measure.dirac (x i)) {s} = 0 :=
              measure_mono_null (Set.singleton_subset_iff.2 hsY) h0
            have h2 : c s = 0 :=
              measure_mono_null (Set.singleton_subset_iff.2 hsY) (hYc y hyY)
            rw [h1, h2]
        obtain ⟨e, he⟩ := exists_perm_eq_comp_of_card_fiber x y fun s ↦ by
          have := hall s
          simp only [c, sum_dirac_singleton] at this
          exact_mod_cast this
        exact ⟨e, he.symm⟩
      · rintro ⟨e, rfl⟩
        have hperm : (∑ i, Measure.dirac ((y ∘ e) i)) = ∑ i, Measure.dirac (y i) :=
          Equiv.sum_comp e (fun i ↦ Measure.dirac (y i))
        refine ⟨?_, fun s _ ↦ ?_⟩
        · rw [hperm]
          exact hYc y hyY
        · rw [hperm]
    have hsym : ∀ ρ : Measure (Fin n → S), (∀ e : Fin n ≃ Fin n, ρ.map (fun x ↦ x ∘ e) = ρ) →
        ρ ↑O = O.card * ρ {y} := by
      intro ρ hρ
      calc ρ ↑O = ∑ z ∈ O, ρ {z} := (sum_measure_singleton (μ := ρ)).symm
        _ = ∑ z ∈ O, ρ {y} := Finset.sum_congr rfl fun z hz ↦ by
            obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hz
            exact measure_singleton_comp_perm ρ (hρ e) y
        _ = O.card * ρ {y} := by rw [Finset.sum_const, nsmul_eq_mul]
    have h1 := hset M hM
    rw [hpre, hsym ν hν, hsym μ hμ] at h1
    have hO : (O.card : ℝ≥0∞) ≠ 0 := by
      have hy : y ∈ O := Finset.mem_image.2 ⟨1, Finset.mem_univ _, by simp⟩
      exact_mod_cast (Finset.card_pos.2 ⟨y, hy⟩).ne'
    exact (ENNReal.mul_right_inj hO (ENNReal.natCast_ne_top _)).1 h1
  -- conclude on the finite carrier
  have hQfin : (Set.pi Set.univ fun _ : Fin n ↦ R).Finite := Set.Finite.pi fun _ ↦ hR
  ext A hA
  rw [← measure_inter_conull (s := A) hνQ, ← measure_inter_conull (s := A) hμR]
  have hfin : (A ∩ Set.pi Set.univ fun _ ↦ R).Finite := hQfin.subset Set.inter_subset_right
  rw [← hfin.coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun y _ ↦ hpt y

end Kallenberg.Internal.Measure

-- q2 helpers

namespace Kallenberg.Internal.Measure

open Set

/-- Padding a monotone sequence with values in `[a, b]` by the endpoints: the padded sequence
starts at `a`, runs through `u 0, …, u n`, and ends at `b`. Any sum of consecutive increments
splits as the two boundary increments plus the original sum. -/
theorem exists_pad_partition {a b : ℝ} (hab : a ≤ b) {u : ℕ → ℝ} (hu : Monotone u)
    (hus : ∀ i, u i ∈ Icc a b) (n : ℕ) :
    ∃ v : ℕ → ℝ, Monotone v ∧ (∀ i, v i ∈ Icc a b) ∧ v 0 = a ∧ v (n + 2) = b ∧
      ∀ φ : ℝ → ℝ → ℝ, ∑ i ∈ Finset.range (n + 2), φ (v i) (v (i + 1)) =
        φ a (u 0) + ∑ i ∈ Finset.range n, φ (u i) (u (i + 1)) + φ (u n) b := by
  let v : ℕ → ℝ := fun i ↦ if i = 0 then a else if i ≤ n + 1 then u (i - 1) else b
  have hv_mem : ∀ i, v i ∈ Icc a b := by
    intro i
    simp only [v]
    split_ifs
    · exact ⟨le_rfl, hab⟩
    · exact hus _
    · exact ⟨hab, le_rfl⟩
  have hv_mid : ∀ i, 0 < i → i ≤ n + 1 → v i = u (i - 1) := by
    intro i hi hin
    simp only [v, ite_eq_right hi.ne', ite_eq_left hin]
  have h0 : v 0 = a := by simp [v]
  have hlast : v (n + 1 + 1) = b := by
    simp only [v]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  refine ⟨v, ?_, hv_mem, h0, hlast, ?_⟩
  · intro i j hij
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [h0]
      exact (hv_mem j).1
    by_cases hj : j ≤ n + 1
    · rw [hv_mid i hi (hij.trans hj), hv_mid j (hi.trans_le hij) hj]
      exact hu (Nat.sub_le_sub_right hij 1)
    · have hvj : v j = b := by
        simp only [v]
        rw [ite_eq_right (by omega), ite_eq_right hj]
      rw [hvj]
      exact (hv_mem i).2
  · intro φ
    rw [show n + 2 = n + 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_succ']
    have h1 : v (0 + 1) = u 0 := hv_mid 1 one_pos (by omega)
    have hn1 : v (n + 1) = u n := by
      rw [hv_mid (n + 1) (by omega) le_rfl, Nat.add_sub_cancel]
    have hmid : ∑ i ∈ Finset.range n, φ (v (i + 1)) (v (i + 1 + 1)) =
        ∑ i ∈ Finset.range n, φ (u i) (u (i + 1)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.1 hi
      rw [hv_mid (i + 1) (by omega) (by omega), hv_mid (i + 1 + 1) (by omega) (by omega)]
      simp
    rw [h0, h1, hn1, hlast, hmid]
    ring

/-- The variation of the negation of a real function equals its variation. -/
theorem eVariationOn_neg {α : Type*} [LinearOrder α] (f : α → ℝ) (s : Set α) :
    eVariationOn (-f) s = eVariationOn f s := by
  unfold eVariationOn
  congr 1 with p
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.neg_apply, Pi.neg_apply, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
    neg_sub_neg, abs_sub_comm]

/-- For a real function, a partition sum of extended distances is the `ENNReal.ofReal` of the
corresponding sum of absolute increments. -/
theorem sum_edist_eq_ofReal_sum_abs (F : ℝ → ℝ) (u : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, edist (F (u (i + 1))) (F (u i)) =
      ENNReal.ofReal (∑ i ∈ Finset.range n, |F (u (i + 1)) - F (u i)|) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ abs_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [edist_dist, Real.dist_eq]

/-- The positive variation of a real function on `[a, b]`, written as the supremum over
partitions of the sums of positive parts of the increments, equals half the sum of its total
variation and of its increment `F b - F a` (the positive-variation half of the Jordan
decomposition, [kallenberg2021], Theorem 2.21). -/
theorem iSup_sum_ofReal_max_sub_eq {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : BoundedVariationOn F (Icc a b)) :
    (⨆ p : ℕ × {u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ Icc a b},
      ∑ i ∈ Finset.range p.1, ENNReal.ofReal (max (F (p.2.1 (i + 1)) - F (p.2.1 i)) 0)) =
    ENNReal.ofReal (((eVariationOn F (Icc a b)).toReal + (F b - F a)) / 2) := by
  have hterm : ∀ x : ℝ, 2 * max x 0 = |x| + x := by
    intro x
    rcases le_total 0 x with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  have hA_le : ∀ u : ℕ → ℝ, Monotone u → (∀ i, u i ∈ Icc a b) → ∀ n,
      ∑ i ∈ Finset.range n, |F (u (i + 1)) - F (u i)| ≤ (eVariationOn F (Icc a b)).toReal := by
    intro u hu hus n
    have h := eVariationOn.sum_le (f := F) (n := n) hu hus
    rw [sum_edist_eq_ofReal_sum_abs] at h
    exact (ENNReal.ofReal_le_iff_le_toReal hF).1 h
  have hpad : ∀ u : ℕ → ℝ, Monotone u → (∀ i, u i ∈ Icc a b) → ∀ n,
      ∃ v : ℕ → ℝ, Monotone v ∧ (∀ i, v i ∈ Icc a b) ∧
        ∑ i ∈ Finset.range n, |F (u (i + 1)) - F (u i)| ≤
          ∑ i ∈ Finset.range (n + 2), |F (v (i + 1)) - F (v i)| ∧
        ∑ i ∈ Finset.range n, max (F (u (i + 1)) - F (u i)) 0 ≤
          ∑ i ∈ Finset.range (n + 2), max (F (v (i + 1)) - F (v i)) 0 ∧
        2 * ∑ i ∈ Finset.range (n + 2), max (F (v (i + 1)) - F (v i)) 0 =
          ∑ i ∈ Finset.range (n + 2), |F (v (i + 1)) - F (v i)| + (F b - F a) := by
    intro u hu hus n
    obtain ⟨v, hv, hvs, hv0, hvn, hsum⟩ := exists_pad_partition hab hu hus n
    refine ⟨v, hv, hvs, ?_, ?_, ?_⟩
    · have h : ∑ i ∈ Finset.range (n + 2), |F (v (i + 1)) - F (v i)| =
          |F (u 0) - F a| + ∑ i ∈ Finset.range n, |F (u (i + 1)) - F (u i)| +
            |F b - F (u n)| := hsum (fun x y ↦ |F y - F x|)
      rw [h]
      have h1 := abs_nonneg (F (u 0) - F a)
      have h2 := abs_nonneg (F b - F (u n))
      linarith
    · have h : ∑ i ∈ Finset.range (n + 2), max (F (v (i + 1)) - F (v i)) 0 =
          max (F (u 0) - F a) 0 + ∑ i ∈ Finset.range n, max (F (u (i + 1)) - F (u i)) 0 +
            max (F b - F (u n)) 0 := hsum (fun x y ↦ max (F y - F x) 0)
      rw [h]
      have h1 := le_max_right (F (u 0) - F a) 0
      have h2 := le_max_right (F b - F (u n)) 0
      linarith
    · rw [Finset.mul_sum]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun i ↦ F (v i)), hvn, hv0]
  have hsumeq : ∀ (u : ℕ → ℝ) n,
      ∑ i ∈ Finset.range n, ENNReal.ofReal (max (F (u (i + 1)) - F (u i)) 0) =
        ENNReal.ofReal (∑ i ∈ Finset.range n, max (F (u (i + 1)) - F (u i)) 0) := fun u n ↦
    (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ le_max_right _ _).symm
  obtain ⟨E, hE⟩ : ∃ E, E = ⨆ p : ℕ × {u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ Icc a b},
      ∑ i ∈ Finset.range p.1, ENNReal.ofReal (max (F (p.2.1 (i + 1)) - F (p.2.1 i)) 0) :=
    ⟨_, rfl⟩
  rw [← hE]
  have hle : E ≤ ENNReal.ofReal (((eVariationOn F (Icc a b)).toReal + (F b - F a)) / 2) := by
    rw [hE]
    refine iSup_le fun p ↦ ?_
    rw [hsumeq]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨v, hv, hvs, -, hP, h2⟩ := hpad p.2.1 p.2.2.1 p.2.2.2 p.1
    have := hA_le v hv hvs (p.1 + 2)
    linarith
  refine le_antisymm hle ?_
  have hEtop : E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hPle : ∀ u : ℕ → ℝ, Monotone u → (∀ i, u i ∈ Icc a b) → ∀ n,
      ∑ i ∈ Finset.range n, max (F (u (i + 1)) - F (u i)) 0 ≤ E.toReal := by
    intro u hu hus n
    rw [← ENNReal.ofReal_le_iff_le_toReal hEtop, ← hsumeq, hE]
    exact le_iSup_of_le
      (⟨n, u, hu, hus⟩ : ℕ × {u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ Icc a b}) le_rfl
  have hVle : (eVariationOn F (Icc a b)).toReal ≤ 2 * E.toReal - (F b - F a) := by
    have hnn : 0 ≤ 2 * E.toReal - (F b - F a) := by
      obtain ⟨v, hv, hvs, -, -, h2⟩ :=
        hpad (fun _ ↦ a) monotone_const (fun _ ↦ ⟨le_rfl, hab⟩) 0
      have h3 := hPle v hv hvs (0 + 2)
      have h4 : 0 ≤ ∑ i ∈ Finset.range (0 + 2), |F (v (i + 1)) - F (v i)| :=
        Finset.sum_nonneg fun i _ ↦ abs_nonneg _
      linarith
    refine ENNReal.toReal_le_of_le_ofReal hnn ?_
    unfold eVariationOn
    refine iSup_le fun p ↦ ?_
    obtain ⟨v, hv, hvs, hA, -, h2⟩ := hpad p.2.1 p.2.2.1 p.2.2.2 p.1
    have hP := hPle v hv hvs (p.1 + 2)
    rw [sum_edist_eq_ofReal_sum_abs]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact (ENNReal.ofReal_le_iff_le_toReal hEtop).2 (by linarith)

/-- Real form of `iSup_sum_ofReal_max_sub_eq`: the positive variation on `[a, b]` of a function
of bounded variation there is `(V + (F b - F a)) / 2`, where `V` is its total variation. -/
theorem toReal_iSup_sum_ofReal_max_sub_eq {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : BoundedVariationOn F (Icc a b)) :
    (⨆ p : ℕ × {u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ Icc a b},
      ∑ i ∈ Finset.range p.1,
        ENNReal.ofReal (max (F (p.2.1 (i + 1)) - F (p.2.1 i)) 0)).toReal =
    ((eVariationOn F (Icc a b)).toReal + (F b - F a)) / 2 := by
  rw [iSup_sum_ofReal_max_sub_eq hab hF, ENNReal.toReal_ofReal]
  have h := eVariationOn.edist_le F (s := Icc a b) ⟨hab, le_rfl⟩ ⟨le_rfl, hab⟩
  rw [edist_dist, Real.dist_eq, ENNReal.ofReal_le_iff_le_toReal hF] at h
  have := neg_abs_le (F b - F a)
  linarith

open MeasureTheory

/-- Two finite signed measures on `ℝ` that agree on every bounded half-open interval are
equal: the Jordan parts of their difference agree on these intervals. -/
theorem signedMeasure_ext_of_Ioc {ν μ : SignedMeasure ℝ}
    (h : ∀ s t : ℝ, s < t → ν (Ioc s t) = μ (Ioc s t)) : ν = μ := by
  have hsub : ∀ (a b : SignedMeasure ℝ) (S : Set ℝ), (a - b) S = a S - b S :=
    fun _ _ _ ↦ rfl
  rw [← sub_eq_zero]
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ν - μ := ⟨_, rfl⟩
  rw [← hρ]
  have hI : ∀ s t : ℝ, s < t → ρ (Ioc s t) = 0 := by
    intro s t hst
    rw [hρ, hsub, h s t hst, sub_self]
  have hj : ρ = ρ.toJordanDecomposition.posPart.toSignedMeasure -
      ρ.toJordanDecomposition.negPart.toSignedMeasure :=
    (SignedMeasure.toSignedMeasure_toJordanDecomposition ρ).symm
  have hPN : ρ.toJordanDecomposition.posPart = ρ.toJordanDecomposition.negPart := by
    refine Measure.ext_of_Ioc' _ _ ?_ ?_
    · intro s t _
      exact measure_ne_top _ _
    · intro s t hst
      have h1 := hI s t hst
      rw [hj, hsub, Measure.toSignedMeasure_apply_measurable measurableSet_Ioc,
        Measure.toSignedMeasure_apply_measurable measurableSet_Ioc, sub_eq_zero,
        measureReal_def, measureReal_def] at h1
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h1
  ext S hS
  change ρ S = 0
  rw [hj, hsub, Measure.toSignedMeasure_apply_measurable hS,
    Measure.toSignedMeasure_apply_measurable hS, hPN, sub_self]

/-- Reverse half of [kallenberg2021], Theorem 2.24(i), for a finite signed measure: if the
signed measure of the increments of `F` is absolutely continuous with respect to Lebesgue
measure, then `F` is absolutely continuous on every compact interval (it is an indefinite
integral of the Radon–Nikodym derivative). -/
theorem absolutelyContinuousOnInterval_of_absolutelyContinuous {F : ℝ → ℝ}
    {ν : SignedMeasure ℝ} (hν : ∀ s t : ℝ, s < t → ν (Ioc s t) = F t - F s)
    (hac : ν ≪ᵥ (volume : Measure ℝ).toENNRealVectorMeasure) (a b : ℝ) :
    AbsolutelyContinuousOnInterval F a b := by
  have hf : Integrable (SignedMeasure.rnDeriv ν volume) volume :=
    SignedMeasure.integrable_rnDeriv ν volume
  have hνf : volume.withDensityᵥ (SignedMeasure.rnDeriv ν volume) = ν :=
    SignedMeasure.withDensityᵥ_rnDeriv_eq ν volume hac
  have hIoc : ∀ s t : ℝ, s < t →
      F t - F s = ∫ x in s..t, SignedMeasure.rnDeriv ν volume x := by
    intro s t hst
    have h2 : volume.withDensityᵥ (SignedMeasure.rnDeriv ν volume) (Ioc s t) = ν (Ioc s t) := by
      rw [hνf]
    rw [← hν s t hst, ← h2, withDensityᵥ_apply hf measurableSet_Ioc,
      intervalIntegral.integral_of_le hst.le]
  have hF : ∀ x, F x = F a + ∫ t in a..x, SignedMeasure.rnDeriv ν volume t := by
    intro x
    rcases lt_trichotomy a x with h | rfl | h
    · linarith [hIoc a x h]
    · simp
    · rw [intervalIntegral.integral_symm]
      linarith [hIoc x a h]
  have hG : AbsolutelyContinuousOnInterval
      (fun x ↦ ∫ t in a..x, SignedMeasure.rnDeriv ν volume t) a b :=
    hf.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ F a) a b :=
    (LipschitzWith.const (F a)).lipschitzOnWith.absolutelyContinuousOnInterval
  have := hc.add hG
  convert this using 1
  funext x
  simp only [Pi.add_apply]
  exact hF x

/-- Direct half of [kallenberg2021], Theorem 2.24(i), for a finite signed measure: if `F` is
absolutely continuous on every compact interval, the signed measure of its increments is
absolutely continuous with respect to Lebesgue measure. On each unit interval it has density
`deriv F`, by the fundamental theorem of calculus for absolutely continuous functions. -/
theorem absolutelyContinuous_of_absolutelyContinuousOnInterval {F : ℝ → ℝ}
    {ν : SignedMeasure ℝ} (hν : ∀ s t : ℝ, s < t → ν (Ioc s t) = F t - F s)
    (hF : ∀ a b, AbsolutelyContinuousOnInterval F a b) :
    ν ≪ᵥ (volume : Measure ℝ).toENNRealVectorMeasure := by
  have hνg : ∀ c d : ℝ, ν (Ioc c d) = ∫ x in Ioc c d, deriv F x := by
    intro c d
    rcases lt_or_ge c d with h | h
    · rw [hν c d h, ← intervalIntegral.integral_of_le h.le, (hF c d).integral_deriv_eq_sub]
    · rw [Ioc_eq_empty (not_lt.2 h), VectorMeasure.empty, setIntegral_empty]
  have hint : ∀ k : ℤ, Integrable ((Ioc (k : ℝ) (k + 1)).indicator (deriv F)) volume := by
    intro k
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1
      (hF k (k + 1)).intervalIntegrable_deriv
  have hrestrict : ∀ k : ℤ, ν.restrict (Ioc (k : ℝ) (k + 1)) =
      volume.withDensityᵥ ((Ioc (k : ℝ) (k + 1)).indicator (deriv F)) := by
    intro k
    refine signedMeasure_ext_of_Ioc fun s t _ ↦ ?_
    rw [VectorMeasure.restrict_apply ν measurableSet_Ioc measurableSet_Ioc,
      withDensityᵥ_apply (hint k) measurableSet_Ioc, setIntegral_indicator measurableSet_Ioc]
    have hinter : Ioc s t ∩ Ioc (k : ℝ) (k + 1) = Ioc (max s k) (min t (k + 1)) := by
      ext x
      simp only [mem_inter_iff, mem_Ioc, max_lt_iff, le_min_iff]
      tauto
    rw [hinter, hνg]
  intro A hA
  by_cases hAm : MeasurableSet A
  swap
  · exact ν.not_measurable hAm
  rw [Measure.toENNRealVectorMeasure_apply_measurable hAm] at hA
  have hzero : ∀ k : ℤ, ν (A ∩ Ioc (k : ℝ) (k + 1)) = 0 := by
    intro k
    rw [← VectorMeasure.restrict_apply ν measurableSet_Ioc hAm, hrestrict k,
      withDensityᵥ_apply (hint k) hAm]
    exact setIntegral_measure_zero _ hA
  have hcover : A = ⋃ k : ℤ, A ∩ Ioc (k : ℝ) (k + 1) := by
    rw [← inter_iUnion, iUnion_Ioc_intCast, inter_univ]
  rw [hcover, VectorMeasure.of_disjoint_iUnion (fun k ↦ hAm.inter measurableSet_Ioc)]
  · simp only [hzero, tsum_zero]
  · intro i j hij
    exact Disjoint.mono inter_subset_right inter_subset_right
      (Set.pairwise_disjoint_Ioc_intCast ℝ hij)

/-- The variation measure of a finite signed measure is finite. -/
theorem isFiniteMeasure_variation (ν : SignedMeasure ℝ) : IsFiniteMeasure ν.variation := by
  rw [← SignedMeasure.totalVariation_eq_variation]
  unfold SignedMeasure.totalVariation
  infer_instance

/-- If the increments of `F` are given by `ν` on half-open intervals, then the distance between
two values of `F` is the absolute value of the measure of the interval between the points. -/
theorem dist_eq_norm_uIoc {F : ℝ → ℝ} {ν : SignedMeasure ℝ}
    (hν : ∀ s t : ℝ, s < t → ν (Ioc s t) = F t - F s) (x y : ℝ) :
    dist (F x) (F y) = ‖ν (uIoc x y)‖ := by
  rcases lt_trichotomy x y with h | rfl | h
  · rw [uIoc_of_le h.le, hν x y h, Real.dist_eq, Real.norm_eq_abs, abs_sub_comm]
  · simp
  · rw [uIoc_of_ge h.le, hν y x h, Real.dist_eq, Real.norm_eq_abs]

/-- Partition sums of `F` are bounded by the variation measure of `ν` on any set containing the
partition intervals. -/
theorem sum_edist_le_variation {F : ℝ → ℝ} {ν : SignedMeasure ℝ}
    (hν : ∀ s t : ℝ, s < t → ν (Ioc s t) = F t - F s) {u : ℕ → ℝ} (hu : Monotone u) (n : ℕ)
    {S : Set ℝ} (hS : ∀ i < n, Ioc (u i) (u (i + 1)) ⊆ S) :
    ∑ i ∈ Finset.range n, edist (F (u (i + 1))) (F (u i)) ≤ ν.variation S := by
  have h1 : ∀ i, edist (F (u (i + 1))) (F (u i)) = ‖ν (Ioc (u i) (u (i + 1)))‖ₑ := by
    intro i
    rw [edist_comm, edist_dist, dist_eq_norm_uIoc hν, uIoc_of_le (hu (Nat.le_succ i)),
      ofReal_norm]
  have hdisj : PairwiseDisjoint (↑(Finset.range n)) (fun i ↦ Ioc (u i) (u (i + 1))) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Set.disjoint_left.2 fun x hx1 hx2 ↦ by
        have := hu (Nat.succ_le_of_lt h)
        linarith [hx1.2, hx2.1]
    · exact Set.disjoint_left.2 fun x hx1 hx2 ↦ by
        have := hu (Nat.succ_le_of_lt h)
        linarith [hx1.1, hx2.2]
  calc ∑ i ∈ Finset.range n, edist (F (u (i + 1))) (F (u i))
      = ∑ i ∈ Finset.range n, ‖ν (Ioc (u i) (u (i + 1)))‖ₑ :=
        Finset.sum_congr rfl fun i _ ↦ h1 i
    _ ≤ ∑ i ∈ Finset.range n, ν.variation (Ioc (u i) (u (i + 1))) :=
        Finset.sum_le_sum fun i _ ↦ VectorMeasure.enorm_measure_le_variation _ _
    _ = ν.variation (⋃ i ∈ Finset.range n, Ioc (u i) (u (i + 1))) :=
        (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioc).symm
    _ ≤ ν.variation S :=
        measure_mono (iUnion₂_subset fun i hi ↦ hS i (Finset.mem_range.1 hi))

/-- Variation identity for the measure of a right-continuous function, as used in
[kallenberg2021], Theorem 2.24: if `ν` gives the increments of a right-continuous `F` on
half-open intervals, the variation of `F` on `[a, b]` is the variation measure of `(a, b]`. The
lower bound comes from Mathlib's `BoundedVariationOn.variation_vectorMeasure_Ioc`. -/
theorem variation_Ioc_eq_eVariationOn {F : ℝ → ℝ} {ν : SignedMeasure ℝ}
    (hν : ∀ s t : ℝ, s < t → ν (Ioc s t) = F t - F s)
    (hrc : ∀ x, ContinuousWithinAt F (Ici x) x) (a b : ℝ) :
    ν.variation (Ioc a b) = eVariationOn F (Icc a b) := by
  have := isFiniteMeasure_variation ν
  apply le_antisymm
  · have hbv : BoundedVariationOn F univ := by
      refine ne_top_of_le_ne_top (measure_ne_top ν.variation univ) ?_
      unfold eVariationOn
      refine iSup_le fun p ↦ ?_
      exact sum_edist_le_variation hν p.2.2.1 p.1 fun _ _ ↦ subset_univ _
    have hrl : Function.rightLim F = F := funext fun x ↦ (hrc x).rightLim_eq
    have hνeq : ν = hbv.vectorMeasure := by
      refine signedMeasure_ext_of_Ioc fun s t hst ↦ ?_
      rw [hν s t hst, hbv.vectorMeasure_Ioc hst.le, hrl]
    rw [hνeq, hbv.variation_vectorMeasure_Ioc, hrl]
    exact eVariationOn.mono F Ioc_subset_Icc_self
  · unfold eVariationOn
    refine iSup_le fun p ↦ ?_
    refine sum_edist_le_variation hν p.2.2.1 p.1 fun i _ ↦ ?_
    exact Ioc_subset_Ioc (p.2.2.2 i).1 (p.2.2.2 (i + 1)).2

/-- Direct half of the finite-measure form of [kallenberg2021], Theorem 2.24(ii): if the
variation of `F` on each `[a, b]` is carried, up to `ε`, by finitely many disjoint intervals of
total length less than `ε`, then the signed measure of the increments of `F` is singular with
respect to Lebesgue measure. The absolutely continuous part of its variation measure is shown to
vanish on every interval, by absolute continuity of the integral. -/
theorem mutuallySingular_of_singular {F : ℝ → ℝ} {ν : SignedMeasure ℝ}
    (hν : ∀ s t : ℝ, s < t → ν (Ioc s t) = F t - F s)
    (hrc : ∀ x, ContinuousWithinAt F (Ici x) x)
    (hsing : ∀ a b : ℝ, a < b → ∀ ε : ℝ, 0 < ε →
      ∃ E : ℕ × (ℕ → ℝ × ℝ), E ∈ AbsolutelyContinuousOnInterval.disjWithin a b ∧
        (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) < ε ∧
        variationOnFromTo F univ a b <
          (∑ i ∈ Finset.range E.1, dist (F (E.2 i).1) (F (E.2 i).2)) + ε) :
    ν ⟂ᵥ (volume : Measure ℝ).toENNRealVectorMeasure := by
  have := isFiniteMeasure_variation ν
  have hdec : ν.variation = ν.variation.singularPart volume +
      volume.withDensity (ν.variation.rnDeriv volume) :=
    Measure.haveLebesgueDecomposition_add _ _
  have hW_le : ∀ S, volume.withDensity (ν.variation.rnDeriv volume) S ≤ ν.variation S := by
    intro S
    conv_rhs => rw [hdec]
    rw [Measure.add_apply]
    exact le_add_self
  have hint : ∫⁻ x, ν.variation.rnDeriv volume x ∂volume ≠ ∞ := by
    have h1 := hW_le univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    exact (h1.trans_lt (measure_lt_top _ _)).ne
  have hWI : ∀ a b : ℝ, a < b →
      volume.withDensity (ν.variation.rnDeriv volume) (Ioc a b) = 0 := by
    intro a b hab
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_) bot_le
    rw [zero_add]
    set ε : ℝ := (η : ℝ) / 2 with hε_def
    have hε : 0 < ε := by positivity
    obtain ⟨δ, hδ, hδint⟩ := exists_pos_setLIntegral_lt_of_measure_lt hint
      (ENNReal.ofReal_pos.2 hε).ne'
    obtain ⟨r, hr0, hr0', hrδ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ
    have hr : 0 < r := ENNReal.ofReal_pos.1 hr0'
    obtain ⟨E, hE, hlen, hvar⟩ := hsing a b hab (min ε r) (lt_min hε hr)
    set U := ⋃ i ∈ Finset.range E.1, uIoc (E.2 i).1 (E.2 i).2 with hU_def
    have hUmeas : MeasurableSet U :=
      Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_uIoc
    have hUsub : U ⊆ Ioc a b := by
      have := AbsolutelyContinuousOnInterval.biUnion_uIoc_subset_of_mem_disjWithin hE
      rwa [uIoc_of_le hab.le] at this
    -- the Lebesgue measure of `U` is small
    have hUvol : volume U < δ := by
      calc volume U ≤ ∑ i ∈ Finset.range E.1, volume (uIoc (E.2 i).1 (E.2 i).2) :=
            measure_biUnion_finset_le _ _
        _ = ENNReal.ofReal (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Real.volume_uIoc, Real.dist_eq, abs_sub_comm]
        _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (hlen.le.trans (min_le_right _ _))
        _ < δ := hrδ
    have hWU : volume.withDensity (ν.variation.rnDeriv volume) U < ENNReal.ofReal ε := by
      rw [withDensity_apply _ hUmeas]
      exact hδint U hUvol
    -- the variation measure of `U` almost exhausts that of `(a, b]`
    have hdisj := hE.2
    have hsumU : ∑ i ∈ Finset.range E.1, dist (F (E.2 i).1) (F (E.2 i).2) ≤
        ν.variation.real U := by
      rw [hU_def, measureReal_biUnion_finset hdisj fun _ _ ↦ measurableSet_uIoc]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [dist_eq_norm_uIoc hν]
      exact VectorMeasure.norm_measure_le_variation
    have hVab : variationOnFromTo F univ a b = ν.variation.real (Ioc a b) := by
      rw [variationOnFromTo.eq_of_le _ _ hab.le, univ_inter, measureReal_def,
        variation_Ioc_eq_eVariationOn hν hrc]
    have hdiff : ν.variation.real (Ioc a b \ U) < ε := by
      rw [measureReal_sdiff hUsub hUmeas]
      have := min_le_left ε r
      linarith
    have hdiff' : ν.variation (Ioc a b \ U) < ENNReal.ofReal ε := by
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      exact (ENNReal.ofReal_lt_ofReal_iff hε).2 hdiff
    calc volume.withDensity (ν.variation.rnDeriv volume) (Ioc a b)
        ≤ volume.withDensity (ν.variation.rnDeriv volume) (Ioc a b \ U) +
            volume.withDensity (ν.variation.rnDeriv volume) U := by
          refine (measure_mono ?_).trans (measure_union_le _ _)
          intro x hx
          by_cases hxU : x ∈ U
          · exact Or.inr hxU
          · exact Or.inl ⟨hx, hxU⟩
      _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ε :=
          add_le_add ((hW_le _).trans hdiff'.le) hWU.le
      _ = η := by
          rw [← ENNReal.ofReal_add hε.le hε.le, hε_def, add_halves, ENNReal.ofReal_coe_nnreal]
  have hW0 : volume.withDensity (ν.variation.rnDeriv volume) = 0 := by
    refine Measure.ext_of_Ioc' _ _ ?_ ?_
    · intro a b hab
      rw [hWI a b hab]
      exact ENNReal.zero_ne_top
    · intro a b hab
      rw [hWI a b hab, Measure.coe_zero, Pi.zero_apply]
  obtain ⟨S, hS, hVS, hvolS⟩ := Measure.mutuallySingular_singularPart ν.variation volume
  have hVS' : ν.variation S = 0 := by
    rw [hdec, hW0, add_zero]
    exact hVS
  refine ⟨S, hS, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h1 : ‖ν t‖ₑ ≤ 0 :=
      (VectorMeasure.enorm_measure_le_variation ν t).trans ((measure_mono ht).trans_eq hVS')
    exact enorm_eq_zero.1 (nonpos_iff_eq_zero.1 h1)
  · by_cases htm : MeasurableSet t
    · rw [Measure.toENNRealVectorMeasure_apply_measurable htm]
      exact measure_mono_null ht hvolS
    · exact VectorMeasure.not_measurable _ htm

open scoped symmDiff

/-- The signed measures of two measurable sets differ by at most the variation measure of their
symmetric difference. -/
theorem abs_sub_le_variation_symmDiff (ν : SignedMeasure ℝ) {A A' : Set ℝ}
    (hA : MeasurableSet A) (hA' : MeasurableSet A') :
    |ν A - ν A'| ≤ ν.variation.real (A ∆ A') := by
  have := isFiniteMeasure_variation ν
  have h1 : ν A = ν (A ∩ A') + ν (A \ A') := by
    rw [← VectorMeasure.of_union (Set.disjoint_left.2 fun x hx1 hx2 ↦ hx2.2 hx1.2)
      (hA.inter hA') (hA.diff hA'), inter_union_sdiff]
  have h2 : ν A' = ν (A ∩ A') + ν (A' \ A) := by
    rw [inter_comm, ← VectorMeasure.of_union (Set.disjoint_left.2 fun x hx1 hx2 ↦ hx2.2 hx1.2)
      (hA'.inter hA) (hA'.diff hA), inter_union_sdiff]
  have h3 : ν.variation.real (A \ A' ∪ A' \ A) =
      ν.variation.real (A \ A') + ν.variation.real (A' \ A) :=
    measureReal_union disjoint_sdiff_sdiff (hA'.diff hA)
  have h4 := abs_le.1 (Real.norm_eq_abs _ ▸
    (VectorMeasure.norm_measure_le_variation (μ := ν) (E := A \ A')))
  have h5 := abs_le.1 (Real.norm_eq_abs _ ▸
    (VectorMeasure.norm_measure_le_variation (μ := ν) (E := A' \ A)))
  rw [show A ∆ A' = A \ A' ∪ A' \ A from rfl, h3, h1, h2, abs_le]
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

/-- A finite family of pairwise disjoint nonempty half-open intervals inside `(a, b]` is encoded
as an element of Mathlib's `AbsolutelyContinuousOnInterval.disjWithin a b`, with the same sums of
any function of the intervals. -/
theorem exists_mem_disjWithin_of_finset {a b : ℝ} (hab : a ≤ b) (K : Finset (Set ℝ))
    (hKC : ∀ k ∈ K, ∃ u v, u ≤ v ∧ k = Ioc u v)
    (hdisj : (↑K : Set (Set ℝ)).PairwiseDisjoint id)
    (hne : ∅ ∉ K) (hsub : ∀ k ∈ K, k ⊆ Ioc a b) :
    ∃ E : ℕ × (ℕ → ℝ × ℝ), E ∈ AbsolutelyContinuousOnInterval.disjWithin a b ∧
      ∀ φ : Set ℝ → ℝ, ∑ i ∈ Finset.range E.1, φ (uIoc (E.2 i).1 (E.2 i).2) =
        ∑ k ∈ K, φ k := by
  classical
  choose! lo hi hlohi hk using hKC
  let e := K.equivFin
  let I : ℕ → ℝ × ℝ := fun i ↦
    if h : i < K.card then (lo (e.symm ⟨i, h⟩).1, hi (e.symm ⟨i, h⟩).1) else (a, a)
  have hI : ∀ i (h : i < K.card), uIoc (I i).1 (I i).2 = (e.symm ⟨i, h⟩).1 := by
    intro i h
    simp only [I, dite_eq_left h]
    rw [uIoc_of_le (hlohi _ (e.symm ⟨i, h⟩).2), ← hk _ (e.symm ⟨i, h⟩).2]
  have hend : ∀ i (h : i < K.card), (I i).1 ∈ uIcc a b ∧ (I i).2 ∈ uIcc a b := by
    intro i h
    simp only [I, dite_eq_left h]
    generalize e.symm ⟨i, h⟩ = k
    obtain ⟨k, hkK⟩ := k
    have hlt : lo k < hi k := by
      by_contra hle
      have h0 : k = ∅ := by rw [hk k hkK]; exact Ioc_eq_empty hle
      exact hne (h0 ▸ hkK)
    have hs := hsub k hkK
    rw [hk k hkK, Ioc_subset_Ioc_iff hlt] at hs
    rw [uIcc_of_le hab]
    exact ⟨⟨hs.2, by linarith [hs.1]⟩, ⟨by linarith [hs.2], hs.1⟩⟩
  refine ⟨(K.card, I), ?_, ?_⟩
  · rw [AbsolutelyContinuousOnInterval.disjWithin, Set.mem_ofPred_eq]
    refine ⟨fun i hi ↦ hend i (Finset.mem_range.1 hi), ?_⟩
    intro i hi j hj hij
    have hi' := Finset.mem_range.1 hi
    have hj' := Finset.mem_range.1 hj
    show Disjoint (uIoc (I i).1 (I i).2) (uIoc (I j).1 (I j).2)
    rw [hI i hi', hI j hj']
    refine hdisj (e.symm ⟨i, hi'⟩).2 (e.symm ⟨j, hj'⟩).2 fun heq ↦ hij ?_
    have := e.symm.injective (Subtype.ext heq)
    exact congrArg Fin.val this
  · intro φ
    calc ∑ i ∈ Finset.range K.card, φ (uIoc (I i).1 (I i).2)
        = ∑ i : Fin K.card, φ (uIoc (I i).1 (I i).2) := Finset.sum_range _
      _ = ∑ i : Fin K.card, φ (e.symm i).1 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hI i i.2]
      _ = ∑ k : K, φ k.1 := Equiv.sum_comp e.symm (fun k : K ↦ φ k.1)
      _ = ∑ k ∈ K, φ k := Finset.sum_coe_sort K φ

/-- Reverse half of the finite-measure form of [kallenberg2021], Theorem 2.24(ii): if the signed
measure of the increments of a right-continuous `F` is singular with respect to Lebesgue measure,
then on each `[a, b]` the variation of `F` is carried, up to `ε`, by finitely many disjoint
intervals of total length less than `ε`. A near-optimal measurable partition of the singular
support is split by sign, and each part is approximated by finite unions of intervals. -/
theorem singular_of_mutuallySingular {F : ℝ → ℝ} {ν : SignedMeasure ℝ}
    (hν : ∀ s t : ℝ, s < t → ν (Ioc s t) = F t - F s)
    (hrc : ∀ x, ContinuousWithinAt F (Ici x) x)
    (hsing : ν ⟂ᵥ (volume : Measure ℝ).toENNRealVectorMeasure) (a b : ℝ) (hab : a < b)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ E : ℕ × (ℕ → ℝ × ℝ), E ∈ AbsolutelyContinuousOnInterval.disjWithin a b ∧
      (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) < ε ∧
      variationOnFromTo F univ a b <
        (∑ i ∈ Finset.range E.1, dist (F (E.2 i).1) (F (E.2 i).2)) + ε := by
  classical
  have := isFiniteMeasure_variation ν
  obtain ⟨S, hS, hνS, hvolS⟩ := hsing
  have hvolSc : volume Sᶜ = 0 := by
    have h1 := hvolS Sᶜ subset_rfl
    rwa [Measure.toENNRealVectorMeasure_apply_measurable hS.compl] at h1
  have hVS : ν.variation S = 0 :=
    (VectorMeasure.variation_apply_eq_zero hS).2 fun t ht _ ↦ hνS t ht
  have hη : 0 < ε / 8 := by positivity
  have hBm : MeasurableSet (Ioc a b ∩ Sᶜ) := measurableSet_Ioc.inter hS.compl
  -- Step 1: a finite measurable partition of the singular part almost realizes the variation
  have hBZ : ν.variation (Ioc a b ∩ Sᶜ) = ν.variation (Ioc a b) := by
    apply le_antisymm (measure_mono inter_subset_left)
    calc ν.variation (Ioc a b) ≤ ν.variation (Ioc a b ∩ Sᶜ) + ν.variation (Ioc a b ∩ S) := by
          refine (measure_mono ?_).trans (measure_union_le _ _)
          intro x hx
          by_cases hxS : x ∈ S
          · exact Or.inr ⟨hx, hxS⟩
          · exact Or.inl ⟨hx, hxS⟩
      _ = ν.variation (Ioc a b ∩ Sᶜ) := by
          rw [measure_mono_null inter_subset_right hVS, add_zero]
  obtain ⟨P, hPsub, hPdisj, hPmeas, hPsum⟩ := VectorMeasure.exists_variation_le_add' ν hBm
    (ENNReal.ofReal_pos.2 hη) (measure_ne_top _ _)
  have hPreal : ν.variation.real (Ioc a b) ≤ ∑ p ∈ P, ‖ν p‖ + ε / 8 := by
    have h1 : ν.variation (Ioc a b ∩ Sᶜ) ≤ ENNReal.ofReal (∑ p ∈ P, ‖ν p‖ + ε / 8) := by
      rw [ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hη.le,
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
      simpa only [ofReal_norm] using hPsum
    rw [measureReal_def, ← hBZ]
    exact ENNReal.toReal_le_of_le_ofReal
      (add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hη.le) h1
  -- Step 2: group the parts by sign
  have hPdisj' : PairwiseDisjoint (↑P : Set (Set ℝ)) (fun p ↦ p) := hPdisj
  have hfdisj : ∀ (q : Set ℝ → Prop) [DecidablePred q],
      PairwiseDisjoint (↑(P.filter q) : Set (Set ℝ)) (fun p ↦ p) :=
    fun q _ ↦ hPdisj'.subset (Finset.coe_subset.2 (Finset.filter_subset _ _))
  have hfmeas : ∀ (q : Set ℝ → Prop) [DecidablePred q], ∀ p ∈ P.filter q, MeasurableSet p :=
    fun q _ p hp ↦ hPmeas p (Finset.mem_filter.1 hp).1
  obtain ⟨Ap, hAp⟩ : ∃ A : Set ℝ, A = ⋃ p ∈ P.filter (fun p ↦ 0 ≤ ν p), p := ⟨_, rfl⟩
  obtain ⟨An, hAn⟩ : ∃ A : Set ℝ, A = ⋃ p ∈ P.filter (fun p ↦ ¬ 0 ≤ ν p), p := ⟨_, rfl⟩
  have hApm : MeasurableSet Ap := by
    rw [hAp]; exact Finset.measurableSet_biUnion _ (hfmeas _)
  have hAnm : MeasurableSet An := by
    rw [hAn]; exact Finset.measurableSet_biUnion _ (hfmeas _)
  have hApsub : Ap ⊆ Ioc a b ∩ Sᶜ := by
    rw [hAp]; exact iUnion₂_subset fun p hp ↦ hPsub p (Finset.mem_filter.1 hp).1
  have hAnsub : An ⊆ Ioc a b ∩ Sᶜ := by
    rw [hAn]; exact iUnion₂_subset fun p hp ↦ hPsub p (Finset.mem_filter.1 hp).1
  have hApAn : Disjoint Ap An := by
    rw [hAp, hAn]
    refine Set.disjoint_left.2 fun x hx1 hx2 ↦ ?_
    simp only [mem_iUnion, Finset.mem_filter, exists_prop] at hx1 hx2
    obtain ⟨p, ⟨hpP, hp⟩, hxp⟩ := hx1
    obtain ⟨q, ⟨hqP, hq⟩, hxq⟩ := hx2
    have hpq : p ≠ q := fun h ↦ hq (h ▸ hp)
    exact Set.disjoint_left.1 (hPdisj hpP hqP hpq) hxp hxq
  have hνAp : ν Ap = ∑ p ∈ P.filter (fun p ↦ 0 ≤ ν p), ν p := by
    rw [hAp]; exact VectorMeasure.of_biUnion_finset (hfdisj _) (hfmeas _)
  have hνAn : ν An = ∑ p ∈ P.filter (fun p ↦ ¬ 0 ≤ ν p), ν p := by
    rw [hAn]; exact VectorMeasure.of_biUnion_finset (hfdisj _) (hfmeas _)
  have hsplit : ∑ p ∈ P, ‖ν p‖ = ν Ap - ν An := by
    rw [← Finset.sum_filter_add_sum_filter_not P (fun p ↦ 0 ≤ ν p), hνAp, hνAn, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      exact Real.norm_of_nonneg (Finset.mem_filter.1 hp).2
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      exact Real.norm_of_nonpos (le_of_lt (not_le.1 (Finset.mem_filter.1 hp).2))
  -- Step 3: approximate both groups by finite unions of intervals
  let m : Measure ℝ := ν.variation + volume.restrict (Ioc a b)
  have hm_V : ∀ s, ν.variation s ≤ m s := fun s ↦ by
    simp only [m, Measure.add_apply]; exact le_self_add
  have hm_vol : ∀ s, volume.restrict (Ioc a b) s ≤ m s := fun s ↦ by
    simp only [m, Measure.add_apply]; exact le_add_self
  have hC := MeasureTheory.IsSetSemiring.Ioc (α := ℝ)
  have h'C : ∃ D : Set (Set ℝ), D.Countable ∧ D ⊆ {s : Set ℝ | ∃ u v, u ≤ v ∧ s = Ioc u v} ∧
      m (⋃₀ D)ᶜ = 0 := by
    refine ⟨range (fun k : ℤ ↦ Ioc (k : ℝ) (k + 1)), countable_range _, ?_, ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact ⟨k, k + 1, by linarith, rfl⟩
    · rw [sUnion_range, iUnion_Ioc_intCast, compl_univ, measure_empty]
  have hgen : Real.measurableSpace =
      MeasurableSpace.generateFrom {s : Set ℝ | ∃ u v, u ≤ v ∧ s = Ioc u v} := by
    apply le_antisymm
    · rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Ioc]
      refine MeasurableSpace.generateFrom_mono ?_
      rintro _ ⟨l, u, hlu, rfl⟩
      exact ⟨l, u, hlu.le, rfl⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨u, v, -, rfl⟩
      exact measurableSet_Ioc
  obtain ⟨tp, htpC, htp⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring (μ := m)
    hC h'C hgen hApm (ENNReal.ofReal_pos.2 hη)
  obtain ⟨tn, htnC, htn⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring (μ := m)
    hC h'C hgen hAnm (ENNReal.ofReal_pos.2 hη)
  have hVtp : ν.variation.real (tp ∆ Ap) < ε / 8 :=
    ENNReal.toReal_lt_of_lt_ofReal ((hm_V _).trans_lt htp)
  have hVtn : ν.variation.real (tn ∆ An) < ε / 8 :=
    ENNReal.toReal_lt_of_lt_ofReal ((hm_V _).trans_lt htn)
  have hvol_small : ∀ (t A : Set ℝ), A ⊆ Ioc a b ∩ Sᶜ → m (t ∆ A) < ENNReal.ofReal (ε / 8) →
      volume (t ∩ Ioc a b) < ENNReal.ofReal (ε / 8) := by
    intro t A hA ht
    have hA0 : volume.restrict (Ioc a b) A = 0 :=
      le_antisymm ((Measure.restrict_le_self A).trans
        ((measure_mono (hA.trans inter_subset_right)).trans_eq hvolSc)) bot_le
    rw [← Measure.restrict_apply' measurableSet_Ioc]
    calc volume.restrict (Ioc a b) t ≤ volume.restrict (Ioc a b) (A ∪ t ∆ A) := by
          refine measure_mono fun x hx ↦ ?_
          by_cases hxA : x ∈ A
          · exact Or.inl hxA
          · exact Or.inr (Or.inl ⟨hx, hxA⟩)
      _ ≤ volume.restrict (Ioc a b) A + volume.restrict (Ioc a b) (t ∆ A) :=
          measure_union_le _ _
      _ < ENNReal.ofReal (ε / 8) := by
          rw [hA0, zero_add]
          exact (hm_vol _).trans_lt ht
  -- Step 4: disjoint pieces inside `(a, b]`
  have hR := hC.isSetRing_supClosure
  have hBR : Ioc a b ∈ supClosure {s : Set ℝ | ∃ u v, u ≤ v ∧ s = Ioc u v} :=
    subset_supClosure ⟨a, b, hab.le, rfl⟩
  obtain ⟨Qp, hQp⟩ : ∃ Q : Set ℝ, Q = tp ∩ Ioc a b := ⟨_, rfl⟩
  obtain ⟨Qn, hQn⟩ : ∃ Q : Set ℝ, Q = (tn ∩ Ioc a b) \ Qp := ⟨_, rfl⟩
  have hQpR : Qp ∈ supClosure {s : Set ℝ | ∃ u v, u ≤ v ∧ s = Ioc u v} := by
    rw [hQp]; exact hR.inter_mem htpC hBR
  have hQnR : Qn ∈ supClosure {s : Set ℝ | ∃ u v, u ≤ v ∧ s = Ioc u v} := by
    rw [hQn]; exact hR.sdiff_mem (hR.inter_mem htnC hBR) hQpR
  have hQpB : Qp ⊆ Ioc a b := by rw [hQp]; exact inter_subset_right
  have hQnB : Qn ⊆ Ioc a b := by rw [hQn]; exact sdiff_subset.trans inter_subset_right
  have hQpQn : Disjoint Qp Qn := by rw [hQn]; exact Set.disjoint_sdiff_right
  obtain ⟨Pp, hPpC⟩ := (hC.mem_supClosure_iff).1 hQpR
  obtain ⟨Pn, hPnC⟩ := (hC.mem_supClosure_iff).1 hQnR
  have hCmeas : ∀ k ∈ ({s : Set ℝ | ∃ u v, u ≤ v ∧ s = Ioc u v} : Set (Set ℝ)),
      MeasurableSet k := by
    rintro _ ⟨u, v, -, rfl⟩
    exact measurableSet_Ioc
  have hUp : Qp = ⋃ k ∈ Pp.parts, k := by
    conv_lhs => rw [← Pp.sup_parts]
    rw [Finset.sup_id_set_eq_sUnion]
    ext x
    simp
  have hUn : Qn = ⋃ k ∈ Pn.parts, k := by
    conv_lhs => rw [← Pn.sup_parts]
    rw [Finset.sup_id_set_eq_sUnion]
    ext x
    simp
  have hQpm : MeasurableSet Qp := by
    rw [hUp]; exact Finset.measurableSet_biUnion _ fun k hk ↦ hCmeas k (hPpC hk)
  have hQnm : MeasurableSet Qn := by
    rw [hUn]; exact Finset.measurableSet_biUnion _ fun k hk ↦ hCmeas k (hPnC hk)
  -- estimates on the signed measure of the pieces
  have hsd1 : Qp ∆ Ap ⊆ tp ∆ Ap := by
    rw [hQp]
    intro x hx
    rcases hx with ⟨⟨hxt, -⟩, hxA⟩ | ⟨hxA, hxQ⟩
    · exact Or.inl ⟨hxt, hxA⟩
    · exact Or.inr ⟨hxA, fun hxt ↦ hxQ ⟨hxt, (hApsub hxA).1⟩⟩
  have hsd2 : Qn ∆ An ⊆ (tn ∆ An) ∪ (tp ∆ Ap) := by
    intro x hx
    rcases hx with ⟨hxQ, hxA⟩ | ⟨hxA, hxQ⟩
    · rw [hQn] at hxQ
      exact Or.inl (Or.inl ⟨hxQ.1.1, hxA⟩)
    · by_cases hxt : x ∈ tn
      · have hxQp : x ∈ Qp := by
          by_contra hxQp
          apply hxQ
          rw [hQn]
          exact ⟨⟨hxt, (hAnsub hxA).1⟩, hxQp⟩
        rw [hQp] at hxQp
        exact Or.inr (Or.inl ⟨hxQp.1, fun hxAp ↦ Set.disjoint_left.1 hApAn hxAp hxA⟩)
      · exact Or.inl (Or.inr ⟨hxA, hxt⟩)
  have hest1 := abs_le.1 (abs_sub_le_variation_symmDiff ν hQpm hApm)
  have hest2 := abs_le.1 (abs_sub_le_variation_symmDiff ν hQnm hAnm)
  have hV1 : ν.variation.real (Qp ∆ Ap) < ε / 8 := (measureReal_mono hsd1).trans_lt hVtp
  have hV2 : ν.variation.real (Qn ∆ An) < ε / 8 + ε / 8 :=
    ((measureReal_mono hsd2).trans (measureReal_union_le _ _)).trans_lt (add_lt_add hVtn hVtp)
  -- the combined family of pieces
  have hdisjK : Disjoint Pp.parts Pn.parts := by
    refine Finset.disjoint_left.2 fun k hk1 hk2 ↦ ?_
    have h0 : k = ∅ := Set.eq_empty_of_subset_empty fun x hx ↦
      Set.disjoint_left.1 hQpQn (Pp.le hk1 hx) (Pn.le hk2 hx)
    exact Pp.bot_notMem (by rw [Set.bot_eq_empty, ← h0]; exact hk1)
  have hνQp : ν Qp = ∑ k ∈ Pp.parts, ν k :=
    (congrArg (fun s ↦ ν s) hUp).trans
      (VectorMeasure.of_biUnion_finset Pp.disjoint fun k hk ↦ hCmeas k (hPpC hk))
  have hνQn : ν Qn = ∑ k ∈ Pn.parts, ν k :=
    (congrArg (fun s ↦ ν s) hUn).trans
      (VectorMeasure.of_biUnion_finset Pn.disjoint fun k hk ↦ hCmeas k (hPnC hk))
  have hvolQp : volume.real Qp = ∑ k ∈ Pp.parts, volume.real k :=
    (congrArg (fun s ↦ volume.real s) hUp).trans
      (measureReal_biUnion_finset Pp.disjoint (fun k hk ↦ hCmeas k (hPpC hk))
        fun k hk ↦ ((measure_mono ((Pp.le hk).trans hQpB)).trans_lt measure_Ioc_lt_top).ne)
  have hvolQn : volume.real Qn = ∑ k ∈ Pn.parts, volume.real k :=
    (congrArg (fun s ↦ volume.real s) hUn).trans
      (measureReal_biUnion_finset Pn.disjoint (fun k hk ↦ hCmeas k (hPnC hk))
        fun k hk ↦ ((measure_mono ((Pn.le hk).trans hQnB)).trans_lt measure_Ioc_lt_top).ne)
  have hlenQp : volume.real Qp < ε / 8 := by
    refine ENNReal.toReal_lt_of_lt_ofReal ?_
    rw [hQp]
    exact hvol_small tp Ap hApsub htp
  have hlenQn : volume.real Qn < ε / 8 := by
    refine ENNReal.toReal_lt_of_lt_ofReal ((measure_mono ?_).trans_lt
      (hvol_small tn An hAnsub htn))
    rw [hQn]; exact sdiff_subset
  obtain ⟨E, hE, hEsum⟩ := exists_mem_disjWithin_of_finset hab.le (Pp.parts ∪ Pn.parts)
    (by
      intro k hk
      rcases Finset.mem_union.1 hk with hk | hk
      · exact hPpC hk
      · exact hPnC hk)
    (by
      rw [Finset.coe_union, Set.pairwiseDisjoint_union]
      refine ⟨Pp.disjoint, Pn.disjoint, fun i hi j hj _ ↦ ?_⟩
      exact Disjoint.mono (Pp.le hi) (Pn.le hj) hQpQn)
    (by
      intro h0
      rcases Finset.mem_union.1 h0 with h0 | h0
      · exact Pp.bot_notMem h0
      · exact Pn.bot_notMem h0)
    (by
      intro k hk
      rcases Finset.mem_union.1 hk with hk | hk
      · exact (Pp.le hk).trans hQpB
      · exact (Pn.le hk).trans hQnB)
  have hFsum : ∑ i ∈ Finset.range E.1, dist (F (E.2 i).1) (F (E.2 i).2) =
      ∑ k ∈ Pp.parts, ‖ν k‖ + ∑ k ∈ Pn.parts, ‖ν k‖ := by
    rw [← Finset.sum_union hdisjK, ← hEsum (fun k ↦ ‖ν k‖)]
    exact Finset.sum_congr rfl fun i _ ↦ dist_eq_norm_uIoc hν _ _
  have hlen : ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 =
      volume.real Qp + volume.real Qn := by
    rw [hvolQp, hvolQn, ← Finset.sum_union hdisjK, ← hEsum (fun k ↦ volume.real k)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [measureReal_def, Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _), Real.dist_eq,
      abs_sub_comm]
  have hpos : ∑ k ∈ Pp.parts, ν k ≤ ∑ k ∈ Pp.parts, ‖ν k‖ :=
    Finset.sum_le_sum fun k _ ↦ by rw [Real.norm_eq_abs]; exact le_abs_self _
  have hneg : -∑ k ∈ Pn.parts, ν k ≤ ∑ k ∈ Pn.parts, ‖ν k‖ := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun k _ ↦ by
      rw [Real.norm_eq_abs]; have := neg_abs_le (ν k); linarith
  have hVab : variationOnFromTo F univ a b = ν.variation.real (Ioc a b) := by
    rw [variationOnFromTo.eq_of_le _ _ hab.le, univ_inter, measureReal_def,
      variation_Ioc_eq_eVariationOn hν hrc]
  refine ⟨E, hE, ?_, ?_⟩
  · rw [hlen]; linarith
  · rw [hFsum, hVab]
    linarith [hest1.1, hest1.2, hest2.1, hest2.2]

end Kallenberg.Internal.Measure
