/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.RotatableArrayMoments
public import Kallenberg.Internal.Exchangeability.ShellFieldChecks
public import Kallenberg.Internal.Exchangeability.RotatableNoiseArrays
public import Kallenberg.Internal.Exchangeability.RotatableGaussianMoments
public import Mathlib.Logic.Equiv.Nat

/-! # Auxiliary results: Conditional moments of rotatable arrays

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.RotatableArrays`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v w

namespace Kallenberg.Internal.Exchangeability

private lemma measurable_negativeQuadrant_apply {Ω : Type u}
    {S : Type v} [MeasurableSpace S] {Z : ℤ → ℤ → Ω → S} {i j : ℤ} (hi : i < 0) (hj : j < 0) :
    Measurable[negativeQuadrantField Z] (Z i j) := by
  apply Measurable.of_comap_le
  exact le_iSup₂ (f := fun (t : ℤ × ℤ) (_ : t.1 < 0 ∧ t.2 < 0) ↦
    MeasurableSpace.comap (Z t.1 t.2) inferInstance) (i, j) ⟨hi, hj⟩

/-- The empirical second moment along the negative diagonal. -/
private noncomputable def diagonalEmpiricalVariance {Ω : Type u} (Z : ℤ → ℤ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  limsup (fun n : ℕ ↦ (∑ l ∈ Finset.range n,
    ENNReal.ofReal (Z (-(l + 1 : ℤ)) (-(l + 1 : ℤ)) ω ^ 2)) / n) atTop

private lemma measurable_diagonalEmpiricalVariance {Ω : Type u}
    (Z : ℤ → ℤ → Ω → ℝ) : Measurable[negativeQuadrantField Z] (diagonalEmpiricalVariance Z) := by
  apply Measurable.limsup
  intro n
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro l _
  exact ENNReal.measurable_ofReal.comp ((measurable_negativeQuadrant_apply
    (Z := Z) (by omega : (-(l + 1 : ℤ)) < 0) (by omega : (-(l + 1 : ℤ)) < 0)).pow_const 2)

private lemma ae_condLExp_lt_top_of_forall_setLIntegral_lt_top {Ω : Type u}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {N : MeasurableSpace Ω}
    (hN : N ≤ m) (f v : Ω → ℝ≥0∞) (hv : Measurable[N] v) (hvfin : ∀ᵐ ω ∂P, v ω < ∞)
    (hbound : ∀ n : ℕ, ∫⁻ ω in {ω | v ω ≤ (n : ℝ≥0∞)}, f ω ∂P < ∞) :
    ∀ᵐ ω ∂P, P⁻[f | N] ω < ∞ := by
  have hsets : ∀ n : ℕ, MeasurableSet[N] {ω | v ω ≤ (n : ℝ≥0∞)} :=
    fun n ↦ measurableSet_le hv measurable_const
  have h_each : ∀ n : ℕ, ∀ᵐ ω ∂P, v ω ≤ (n : ℝ≥0∞) → P⁻[f | N] ω < ∞ := by
    intro n
    have hcond : ∫⁻ ω in {ω | v ω ≤ (n : ℝ≥0∞)}, P⁻[f | N] ω ∂P < ∞ := by
      rw [setLIntegral_condLExp hN P f (hsets n)]
      exact hbound n
    have hre : ∀ᵐ ω ∂P.restrict {ω | v ω ≤ (n : ℝ≥0∞)}, P⁻[f | N] ω < ∞ :=
      ae_lt_top (measurable_condLExp' N P f) hcond.ne
    exact (ae_restrict_iff' (hN _ (hsets n))).1 hre
  filter_upwards [ae_all_iff.2 h_each, hvfin] with ω hω hvω
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hvω.ne
  exact hω n hn.le

private abbrev EntryNoiseIndex : Type := ℕ ⊕ (ℕ ⊕ Unit)

private noncomputable abbrev entryNoiseMeasure : Measure (EntryNoiseIndex → ℝ) :=
  Measure.infinitePi fun _ ↦ gaussianReal 0 1

private def entryNoiseIndex (i j : ℕ) (t : EntryNoiseIndex) : GaussianNoiseIndex :=
  match t with
  | Sum.inl k => Sum.inl (k, i)
  | Sum.inr (Sum.inl k) => Sum.inr (Sum.inl (k, j))
  | Sum.inr (Sum.inr _) => Sum.inr (Sum.inr (i, j))

private lemma entryNoiseIndex_injective (i j : ℕ) : Function.Injective (entryNoiseIndex i j) := by
  intro a b hab
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      simp only [entryNoiseIndex, Sum.inl.injEq, Prod.mk.injEq] at hab
      exact congrArg Sum.inl hab.1
    | inr b => cases b <;> simp [entryNoiseIndex] at hab
  | inr a =>
    cases a with
    | inl a =>
      cases b with
      | inl b => simp [entryNoiseIndex] at hab
      | inr b =>
        cases b with
        | inl b =>
          simp only [entryNoiseIndex, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hab
          exact congrArg (fun k ↦ Sum.inr (Sum.inl k)) hab.1
        | inr b => simp [entryNoiseIndex] at hab
    | inr a =>
      cases b with
      | inl b => simp [entryNoiseIndex] at hab
      | inr b =>
        cases b with
        | inl b => simp [entryNoiseIndex] at hab
        | inr b => rfl

private lemma hasLaw_entryNoise {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ η ζ : ℕ → ℕ → Ω → ℝ}
    (hG : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P)
    (i j : ℕ) :
    HasLaw (fun ω (t : EntryNoiseIndex) ↦
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2))
        (entryNoiseIndex i j t) ω) entryNoiseMeasure P := by
  let gauss : GaussianNoiseIndex → Ω → ℝ :=
    Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
      (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)
  let N : EntryNoiseIndex → Ω → ℝ := fun t ω ↦ gauss (entryNoiseIndex i j t) ω
  have hNind : iIndepFun N P := by
    simpa [N] using hG.iIndepFun.precomp (entryNoiseIndex_injective i j)
  have hNmeas : ∀ t, Measurable (N t) := fun t ↦ hG.measurable (entryNoiseIndex i j t)
  refine ⟨measurable_pi_iff.2 hNmeas |>.aemeasurable, ?_⟩
  change P.map (fun ω t ↦ N t ω) = entryNoiseMeasure
  rw [hNind.map_fun_eq_infinitePi_map hNmeas]
  unfold entryNoiseMeasure
  congr 1
  funext t
  exact (hG.hasLaw (entryNoiseIndex i j t)).map_eq

private lemma indepFun_entryNoise_of_ne {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ η ζ : ℕ → ℕ → Ω → ℝ}
    (hG : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P)
    {i i' j j' : ℕ} (hi : i ≠ i') (hj : j ≠ j') :
    IndepFun
      (fun ω (t : EntryNoiseIndex) ↦
        (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
          (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2))
          (entryNoiseIndex i j t) ω)
      (fun ω (t : EntryNoiseIndex) ↦
        (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
          (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2))
          (entryNoiseIndex i' j' t) ω) P := by
  let gauss : GaussianNoiseIndex → Ω → ℝ :=
    Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
      (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)
  let M : GaussianNoiseIndex → MeasurableSpace Ω := fun t ↦ MeasurableSpace.comap (gauss t) inferInstance
  have hMle : ∀ t, M t ≤ m := fun t ↦ (hG.measurable t).comap_le
  have hdisj : Disjoint (Set.range (entryNoiseIndex i j))
      (Set.range (entryNoiseIndex i' j')) := by
    rw [Set.disjoint_left]
    intro t ht₀ ht₁
    rcases ht₀ with ⟨a, rfl⟩
    rcases ht₁ with ⟨b, hab⟩
    rcases a with a | (a | a) <;> rcases b with b | (b | b) <;>
      simp [entryNoiseIndex] at hab <;> omega
  have hInd : Indep (⨆ t ∈ Set.range (entryNoiseIndex i j), M t)
      (⨆ t ∈ Set.range (entryNoiseIndex i' j'), M t) P := by
    exact indep_iSup_of_disjoint hMle hG.iIndepFun hdisj
  have hcomap (a b : ℕ) :
      MeasurableSpace.comap (fun ω (t : EntryNoiseIndex) ↦ gauss (entryNoiseIndex a b t) ω)
        inferInstance = ⨆ t ∈ Set.range (entryNoiseIndex a b), M t := by
    rw [MeasurableSpace.comap_process_pi]
    rw [iSup_range]
  rw [IndepFun_iff_Indep]
  change Indep
    (MeasurableSpace.comap (fun ω (t : EntryNoiseIndex) ↦ gauss (entryNoiseIndex i j t) ω) inferInstance)
    (MeasurableSpace.comap (fun ω (t : EntryNoiseIndex) ↦
      gauss (entryNoiseIndex i' j' t) ω) inferInstance) P
  rw [hcomap, hcomap]
  exact hInd

private noncomputable def entryLimit (a : ℝ × (ℕ → ℝ)) (n : EntryNoiseIndex → ℝ) : ℝ :=
  limUnder atTop fun N ↦ a.1 * n (Sum.inr (Sum.inr ())) +
    ∑ k ∈ Finset.range N, a.2 k * n (Sum.inl k) * n (Sum.inr (Sum.inl k))

private lemma measurable_entryLimit_uncurry :
    Measurable (fun z : (ℝ × (ℕ → ℝ)) × (EntryNoiseIndex → ℝ) ↦ entryLimit z.1 z.2) := by
  exact (StronglyMeasurable.limUnder fun N ↦ by fun_prop).measurable

private lemma fullLimitArray_eq_entryLimit (a : ℝ × (ℕ → ℝ)) (n : GaussianNoiseIndex → ℝ) (i j : ℕ) :
    fullLimitArray a n i j = entryLimit a (fun t ↦ n (entryNoiseIndex i j t)) := by
  rfl

private lemma integrable_sq_limit_const {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ η ζ : ℕ → ℕ → Ω → ℝ}
    (hG : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P)
    (s : ℝ) (c : ℕ → ℝ) (hc : Summable fun k ↦ c k ^ 2) (i j : ℕ) :
    Integrable (fun ω ↦ (limUnder atTop fun n ↦
      separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω) ^ 2) P := by
  let L : Ω → ℝ := fun ω ↦ limUnder atTop fun n ↦
    separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω
  have hSmeas : ∀ n : ℕ, Measurable (fun ω : Ω ↦
      separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω) := by
    intro n
    dsimp only [separateGaussianSum]
    refine ((hG.measurable (Sum.inr (Sum.inr (i, j)))).const_mul s).add ?_
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    exact (((hG.measurable (Sum.inl ((k : ℕ), i))).const_mul (c k)).mul
      (hG.measurable (Sum.inr (Sum.inl ((k : ℕ), j)))))
  have hLmeas : Measurable L :=
    (StronglyMeasurable.limUnder fun n ↦ (hSmeas n).stronglyMeasurable).measurable
  obtain ⟨C, hC, hbound⟩ := exists_forall_lintegral_abs_limit_const_pow_le 1 le_rfl
  have hfin := (hbound hG s c hc i j).trans_lt ENNReal.ofReal_lt_top
  refine ⟨(hLmeas.pow_const 2).aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (.of_forall fun ω ↦ sq_nonneg (L ω))).2
  simpa [L, pow_two, sq_abs] using hfin

set_option maxHeartbeats 400000 in
-- Independence transport through the canonical noise restrictions is elaboration-heavy.
private lemma iid_sq_fullLimitArray_diagonal (s : ℝ) (c : ℕ → ℝ)
    (hc : Summable fun k ↦ c k ^ 2) (a : ℕ → ℕ) (ha : Function.Injective a) :
    let Y : ℕ → (GaussianNoiseIndex → ℝ) → ℝ := fun l n ↦ fullLimitArray (s, c) n (a l) (a l) ^ 2
    Integrable (Y 0) fullGaussianNoiseMeasure ∧
      Pairwise (fun l l' ↦ Y l ⟂ᵢ[fullGaussianNoiseMeasure] Y l') ∧
      ∀ l, IdentDistrib (Y l) (Y 0) fullGaussianNoiseMeasure fullGaussianNoiseMeasure := by
  intro Y
  let G := isStandardGaussianFamily_fullGaussian
  let φ : (EntryNoiseIndex → ℝ) → ℝ := fun n ↦ entryLimit (s, c) n ^ 2
  have hφ : Measurable φ :=
    (measurable_entryLimit_uncurry.comp (measurable_const.prodMk measurable_id)).pow_const 2
  have hY (l : ℕ) : Y l = fun n ↦ φ (fun t ↦ n (entryNoiseIndex (a l) (a l) t)) := by
    funext n
    simp only [Y, φ, fullLimitArray_eq_entryLimit]
  have hprocLaw (i j : ℕ) :
      HasLaw (fun n (t : EntryNoiseIndex) ↦ n (entryNoiseIndex i j t))
        entryNoiseMeasure fullGaussianNoiseMeasure := by
    have h := hasLaw_entryNoise (P := fullGaussianNoiseMeasure)
      (ξ := fun k i n ↦ n (Sum.inl ((k : ℕ), i))) (η := fun k j n ↦ n (Sum.inr (Sum.inl ((k : ℕ), j))))
      (ζ := fun i j n ↦ n (Sum.inr (Sum.inr (i, j)))) G i j
    convert h using 1
    funext n t
    rcases t with t | (t | t) <;> rfl
  have hint : Integrable (Y 0) fullGaussianNoiseMeasure := by
    rw [hY]
    have h := integrable_sq_limit_const (P := fullGaussianNoiseMeasure)
      (ξ := fun k i n ↦ n (Sum.inl ((k : ℕ), i))) (η := fun k j n ↦ n (Sum.inr (Sum.inl ((k : ℕ), j))))
      (ζ := fun i j n ↦ n (Sum.inr (Sum.inr (i, j)))) G s c hc (a 0) (a 0)
    have heq : (fun n ↦ φ (fun t ↦ n (entryNoiseIndex (a 0) (a 0) t))) =
        (fun n ↦ (limUnder atTop fun N ↦
          separateGaussianSum (fun _ : GaussianNoiseIndex → ℝ ↦ s) (fun k _ ↦ c k)
            (fun k i n ↦ n (Sum.inl ((k : ℕ), i))) (fun k j n ↦ n (Sum.inr (Sum.inl ((k : ℕ), j))))
            (fun i j n ↦ n (Sum.inr (Sum.inr (i, j)))) N (a 0) (a 0) n) ^ 2) := by
      funext n
      rw [show (fun t ↦ n (entryNoiseIndex (a 0) (a 0) t)) = (fun t ↦
        (Sum.elim (fun t : ℕ × ℕ ↦ n (Sum.inl t))
          (Sum.elim (fun t : ℕ × ℕ ↦ n (Sum.inr (Sum.inl t)))
            fun t : ℕ × ℕ ↦ n (Sum.inr (Sum.inr t))) (entryNoiseIndex (a 0) (a 0) t))) by
        funext t
        rcases t with t | (t | t) <;> rfl]
      simp only [φ, ← fullLimitArray_eq_entryLimit]
      congr 1
    rw [heq]
    exact h
  refine ⟨hint, ?_, ?_⟩
  · intro l l' hll'
    rw [hY, hY]
    exact (indepFun_entryNoise_of_ne (P := fullGaussianNoiseMeasure)
      (ξ := fun k i n ↦ n (Sum.inl ((k : ℕ), i))) (η := fun k j n ↦ n (Sum.inr (Sum.inl ((k : ℕ), j))))
      (ζ := fun i j n ↦ n (Sum.inr (Sum.inr (i, j)))) G (ha.ne hll') (ha.ne hll')).comp hφ hφ
  · intro l
    rw [hY, hY]
    exact (hprocLaw (a l) (a l)).identDistrib (hprocLaw (a 0) (a 0)) |>.comp hφ

private noncomputable def separatePrefixTerm {Ω : Type u} (s : ℝ) (c : ℕ → ℝ)
    (ξ η ζ : ℕ → ℕ → Ω → ℝ) (n i j : ℕ) (o : Option (Fin n)) (ω : Ω) : ℝ :=
  match o with
  | none => s * ζ i j ω
  | some k => c k * ξ k i ω * η k j ω

private def separatePrefixBlock (n i j : ℕ) (o : Option (Fin n)) : Set GaussianNoiseIndex :=
  match o with
  | none => {Sum.inr (Sum.inr (i, j))}
  | some k => {Sum.inl ((k : ℕ), i), Sum.inr (Sum.inl ((k : ℕ), j))}

private lemma iIndepFun_separatePrefixTerm {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ η ζ : ℕ → ℕ → Ω → ℝ}
    (hG : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P)
    (s : ℝ) (c : ℕ → ℝ) (n i j : ℕ) :
    iIndepFun (separatePrefixTerm s c ξ η ζ n i j) P := by
  let _ : IsProbabilityMeasure P := (hG.hasLaw (Sum.inl (0, 0))).isProbabilityMeasure
  let gauss : GaussianNoiseIndex → Ω → ℝ :=
    Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
      (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)
  let M : GaussianNoiseIndex → MeasurableSpace Ω := fun t ↦ MeasurableSpace.comap (gauss t) inferInstance
  have hM : iIndep M P :=
    (iIndepFun_iff_iIndep (fun _ : GaussianNoiseIndex ↦ (inferInstance : MeasurableSpace ℝ)) gauss P).mp
      hG.iIndepFun
  have hle : ∀ t, M t ≤ m := fun t ↦ (hG.measurable t).comap_le
  have hB : ∀ o o' : Option (Fin n), o ≠ o' →
      Disjoint (separatePrefixBlock n i j o) (separatePrefixBlock n i j o') := by
    intro o o' hoo
    rcases o with _ | k <;> rcases o' with _ | k' <;>
      simp_all [separatePrefixBlock, Set.disjoint_left] ; exact fun h ↦ hoo (Fin.ext h)
  have hblock := hM.biSup_of_pairwiseDisjoint hle (separatePrefixBlock n i j) hB
  have hcoord (o : Option (Fin n)) (t : GaussianNoiseIndex) (ht : t ∈ separatePrefixBlock n i j o) :
      Measurable[⨆ t ∈ separatePrefixBlock n i j o, M t] (gauss t) := by
    have hm : Measurable[M t] (gauss t) := Measurable.of_comap_le le_rfl
    exact hm.mono (le_iSup₂ (f := fun t (_ : t ∈ separatePrefixBlock n i j o) ↦ M t) t ht) le_rfl
  have htermle : ∀ o, MeasurableSpace.comap (separatePrefixTerm s c ξ η ζ n i j o)
      inferInstance ≤ ⨆ t ∈ separatePrefixBlock n i j o, M t := by
    intro o
    cases o with
    | none =>
      exact (hcoord none (Sum.inr (Sum.inr (i, j))) (by simp [separatePrefixBlock]) |>.const_mul s).comap_le
    | some k =>
      exact (((hcoord (some k) (Sum.inl ((k : ℕ), i)) (by simp [separatePrefixBlock]) |>.const_mul (c k)).mul
        (hcoord (some k) (Sum.inr (Sum.inl ((k : ℕ), j))) (by simp [separatePrefixBlock]))).comap_le)
  exact (iIndepFun_iff_iIndep (fun _ : Option (Fin n) ↦ (inferInstance : MeasurableSpace ℝ))
    (separatePrefixTerm s c ξ η ζ n i j) P).mpr (iIndep_of_iIndep_of_le hblock htermle)

private lemma memLp_separatePrefixTerm {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ η ζ : ℕ → ℕ → Ω → ℝ}
    (hG : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P)
    (s : ℝ) (c : ℕ → ℝ) (n i j : ℕ) (o : Option (Fin n)) :
    MemLp (separatePrefixTerm s c ξ η ζ n i j o) 2 P := by
  cases o with
  | none =>
    change MemLp (fun ω ↦ s * ζ i j ω) 2 P
    exact (memLp_two_of_isStandardGaussianFamily hG (Sum.inr (Sum.inr (i, j)))).const_mul s
  | some k =>
    change MemLp (fun ω ↦ c k * ξ k i ω * η k j ω) 2 P
    simpa only [Sum.elim_inl, Sum.elim_inr, mul_assoc] using
      (memLp_mul_of_isStandardGaussianFamily hG
        (s := Sum.inl ((k : ℕ), i)) (t := Sum.inr (Sum.inl ((k : ℕ), j))) (by simp)).const_mul (c k)

private lemma integral_separatePrefixTerm_eq_zero {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ η ζ : ℕ → ℕ → Ω → ℝ}
    (hG : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P)
    (s : ℝ) (c : ℕ → ℝ) (n i j : ℕ) (o : Option (Fin n)) :
    ∫ ω, separatePrefixTerm s c ξ η ζ n i j o ω ∂P = 0 := by
  cases o with
  | none =>
    change ∫ ω, s * ζ i j ω ∂P = 0
    have hz : ∫ ω, ζ i j ω ∂P = 0 :=
      integral_eq_zero_of_isStandardGaussianFamily hG (Sum.inr (Sum.inr (i, j)))
    rw [integral_const_mul, hz, mul_zero]
  | some k =>
    change ∫ ω, c k * ξ k i ω * η k j ω ∂P = 0
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    have hz : ∫ ω, ξ k i ω * η k j ω ∂P = 0 := by
      exact integral_mul_eq_zero_of_indepFun_of_integral_eq_zero
        (hG.iIndepFun.indepFun (i := Sum.inl ((k : ℕ), i)) (j := Sum.inr (Sum.inl ((k : ℕ), j))) (by simp))
        (hG.measurable (Sum.inl ((k : ℕ), i))).aestronglyMeasurable
        (hG.measurable (Sum.inr (Sum.inl ((k : ℕ), j)))).aestronglyMeasurable
        (integral_eq_zero_of_isStandardGaussianFamily hG (Sum.inl ((k : ℕ), i)))
    rw [hz, mul_zero]

private lemma variance_separatePrefixTerm {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ η ζ : ℕ → ℕ → Ω → ℝ}
    (hG : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P)
    (s : ℝ) (c : ℕ → ℝ) (n i j : ℕ) (o : Option (Fin n)) :
    variance (separatePrefixTerm s c ξ η ζ n i j o) P =
      o.elim (s ^ 2) (fun k ↦ c k ^ 2) := by
  cases o with
  | none =>
    change variance (fun ω ↦ s * ζ i j ω) P = s ^ 2
    have hlaw : HasLaw (ζ i j) (gaussianReal 0 1) P := hG.hasLaw (Sum.inr (Sum.inr (i, j)))
    have hv : variance (ζ i j) P = 1 := by
      rw [hlaw.variance_eq, variance_id_gaussianReal]
      norm_num
    rw [variance_const_mul, hv, mul_one]
  | some k =>
    change variance (fun ω ↦ c k * ξ k i ω * η k j ω) P = c k ^ 2
    simp_rw [mul_assoc]
    have hv : variance (fun ω ↦ ξ k i ω * η k j ω) P = 1 :=
      variance_mul_of_isStandardGaussianFamily hG
        (s := Sum.inl ((k : ℕ), i)) (t := Sum.inr (Sum.inl ((k : ℕ), j))) (by simp)
    rw [variance_const_mul, hv, mul_one]

private lemma separateGaussianSum_eq_sum_prefixTerm {Ω : Type u} (s : ℝ) (c : ℕ → ℝ)
    (ξ η ζ : ℕ → ℕ → Ω → ℝ) (n i j : ℕ) (ω : Ω) :
    separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω =
      ∑ o : Option (Fin n), separatePrefixTerm s c ξ η ζ n i j o ω := by
  rw [Fintype.sum_option]
  simp only [separatePrefixTerm, separateGaussianSum]
  exact congrArg (s * ζ i j ω + ·) (Fin.sum_univ_eq_sum_range (fun k ↦ c k * ξ k i ω * η k j ω) n).symm

private lemma memLp_two_separateGaussianSum_const {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ η ζ : ℕ → ℕ → Ω → ℝ}
    (hG : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P)
    (s : ℝ) (c : ℕ → ℝ) (n i j : ℕ) :
    MemLp (fun ω ↦ separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω) 2 P := by
  have hfun : (fun ω ↦ separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω) =
      ∑ o : Option (Fin n), separatePrefixTerm s c ξ η ζ n i j o := by
    funext ω
    simp only [Finset.sum_apply]
    exact separateGaussianSum_eq_sum_prefixTerm s c ξ η ζ n i j ω
  rw [hfun]
  convert (memLp_finsetSum Finset.univ fun o _ ↦ memLp_separatePrefixTerm hG s c n i j o) using 1
  ext ω
  simp

private lemma integral_sq_separateGaussianSum_const {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ η ζ : ℕ → ℕ → Ω → ℝ}
    (hG : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P)
    (s : ℝ) (c : ℕ → ℝ) (n i j : ℕ) :
    ∫ ω, (separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω) ^ 2 ∂P =
      s ^ 2 + ∑ k ∈ Finset.range n, c k ^ 2 := by
  let S : Ω → ℝ := fun ω ↦ separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω
  let T : Option (Fin n) → Ω → ℝ := separatePrefixTerm s c ξ η ζ n i j
  have hST : S = ∑ o : Option (Fin n), T o := by
    funext ω
    simp only [Finset.sum_apply, S, T]
    exact separateGaussianSum_eq_sum_prefixTerm s c ξ η ζ n i j ω
  have hmean : ∫ ω, S ω ∂P = 0 := by
    rw [hST]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum Finset.univ
      (fun o _ ↦ (memLp_separatePrefixTerm hG s c n i j o).integrable one_le_two)]
    exact Finset.sum_eq_zero fun o _ ↦ integral_separatePrefixTerm_eq_zero hG s c n i j o
  have hvar_each : ∀ o, variance (T o) P = o.elim (s ^ 2) (fun k ↦ c k ^ 2) :=
    variance_separatePrefixTerm hG s c n i j
  have hvar : variance S P = s ^ 2 + ∑ k ∈ Finset.range n, c k ^ 2 := by
    rw [hST]
    rw [IndepFun.variance_sum (s := Finset.univ)
      (fun o _ ↦ memLp_separatePrefixTerm hG s c n i j o)
      (fun o _ o' _ hne ↦ (iIndepFun_separatePrefixTerm hG s c n i j).indepFun hne)]
    refine (Finset.sum_congr rfl fun o _ ↦ hvar_each o).trans ?_
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some]
    exact congrArg (s ^ 2 + ·) (Fin.sum_univ_eq_sum_range (fun k ↦ c k ^ 2) n)
  rw [← variance_of_integral_eq_zero (memLp_two_separateGaussianSum_const hG s c n i j).aemeasurable hmean]
  exact hvar

private lemma measurable_limit_const {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ η ζ : ℕ → ℕ → Ω → ℝ}
    (hG : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P)
    (s : ℝ) (c : ℕ → ℝ) (i j : ℕ) :
    Measurable (fun ω ↦ limUnder atTop fun n ↦
      separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω) := by
  have hSmeas : ∀ n : ℕ, Measurable (fun ω : Ω ↦
      separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω) := by
    intro n
    dsimp only [separateGaussianSum]
    refine ((hG.measurable (Sum.inr (Sum.inr (i, j)))).const_mul s).add ?_
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    exact (((hG.measurable (Sum.inl (k, i))).const_mul (c k)).mul
      (hG.measurable (Sum.inr (Sum.inl (k, j)))))
  exact (StronglyMeasurable.limUnder fun n ↦ (hSmeas n).stronglyMeasurable).measurable

private lemma memLp_two_limit_const {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ η ζ : ℕ → ℕ → Ω → ℝ}
    (hG : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P)
    (s : ℝ) (c : ℕ → ℝ) (hc : Summable fun k ↦ c k ^ 2) (i j : ℕ) :
    MemLp (fun ω ↦ limUnder atTop fun n ↦
      separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω) 2 P := by
  exact (memLp_two_iff_integrable_sq (measurable_limit_const hG s c i j).aestronglyMeasurable).2
    (integrable_sq_limit_const hG s c hc i j)

private lemma isSeparatelyRotatable_limit_const {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ η ζ : ℕ → ℕ → Ω → ℝ}
    (hG : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P)
    (s : ℝ) (c : ℕ → ℝ) (hc : Summable fun k ↦ c k ^ 2) :
    IsSeparatelyRotatable (fun i j ω ↦ limUnder atTop fun n ↦
      separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω) P := by
  let L : ℕ → ℕ → Ω → ℝ := fun i j ω ↦ limUnder atTop fun n ↦
    separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω
  have hsys := isSeparateGaussianSystem_const hG s c hc
  have hrep : ∀ i j, ∀ᵐ ω ∂P, Tendsto (fun n ↦
      separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω) atTop (𝓝 (L i j ω)) := by
    intro i j
    filter_upwards [exists_ae_tendsto_separateGaussianSum hsys i j] with ω hω
    exact tendsto_nhds_limUnder hω
  exact isSeparatelyRotatable_of_isSeparateGaussianSystem
    (fun i j ↦ measurable_limit_const hG s c i j) (π := id) (MeasurePreserving.id P) hsys hrep

private lemma identDistrib_neg_limit_const {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ η ζ : ℕ → ℕ → Ω → ℝ}
    (hG : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P)
    (s : ℝ) (c : ℕ → ℝ) (hc : Summable fun k ↦ c k ^ 2) (i j : ℕ) :
    IdentDistrib
      (fun ω ↦ -(limUnder atTop fun n ↦
        separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω))
      (fun ω ↦ limUnder atTop fun n ↦
        separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω) P P := by
  have hU : (-1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ Matrix.orthogonalGroup (Fin 1) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simp
  obtain ⟨k, hk⟩ : ∃ k : Fin 1 ↪ ℕ, k 0 = i :=
    ⟨⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : Fin 1 ↪ ℕ, l 0 = j :=
    ⟨⟨fun _ ↦ j, fun _ _ _ ↦ Subsingleton.elim _ _⟩, rfl⟩
  have h := (isSeparatelyRotatable_limit_const hG s c hc) 1 1 k l ⟨-1, hU⟩ 1
  have he := h.comp (measurable_pi_apply ((0, 0) : Fin 1 × Fin 1))
  simpa [Function.comp_def, hk, hl] using he

private lemma integral_limit_const_eq_zero {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ η ζ : ℕ → ℕ → Ω → ℝ}
    (hG : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P)
    (s : ℝ) (c : ℕ → ℝ) (hc : Summable fun k ↦ c k ^ 2) (i j : ℕ) :
    ∫ ω, (limUnder atTop fun n ↦
      separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω) ∂P = 0 := by
  have h := (identDistrib_neg_limit_const hG s c hc i j).integral_eq
  rw [integral_neg] at h
  linarith

private def partialNoiseIndex (n i j : ℕ) : Fin n ⊕ Option (Fin n) → GaussianNoiseIndex
  | Sum.inl k => Sum.inl ((k : ℕ), i)
  | Sum.inr none => Sum.inr (Sum.inr (i, j))
  | Sum.inr (some k) => Sum.inr (Sum.inl ((k : ℕ), j))

private def tailNoiseIndex (n i j : ℕ) : ℕ ⊕ ℕ → GaussianNoiseIndex
  | Sum.inl k => Sum.inl (n + k, i)
  | Sum.inr k => Sum.inr (Sum.inl (n + k, j))

private noncomputable def partialEntryValue (s : ℝ) (c : ℕ → ℝ) (n : ℕ)
    (x : Fin n ⊕ Option (Fin n) → ℝ) : ℝ :=
  s * x (Sum.inr none) + ∑ k : Fin n, c k * x (Sum.inl k) * x (Sum.inr (some k))

private noncomputable def separateGaussianTailSum {Ω : Type u} (c : ℕ → ℝ)
    (ξ η : ℕ → ℕ → Ω → ℝ) (n M i j : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range M, c (n + k) * ξ (n + k) i ω * η (n + k) j ω

private noncomputable def separateGaussianTailLimit {Ω : Type u} (c : ℕ → ℝ)
    (ξ η : ℕ → ℕ → Ω → ℝ) (n i j : ℕ) (ω : Ω) : ℝ :=
  limUnder atTop fun M ↦ separateGaussianTailSum c ξ η n M i j ω

private noncomputable def tailEntryLimit (c : ℕ → ℝ) (n : ℕ) (x : ℕ ⊕ ℕ → ℝ) : ℝ :=
  limUnder atTop fun M ↦ ∑ k ∈ Finset.range M, c (n + k) * x (Sum.inl k) * x (Sum.inr k)

private lemma separateGaussianSum_eq_partialEntryValue {Ω : Type u} (s : ℝ) (c : ℕ → ℝ)
    (ξ η ζ : ℕ → ℕ → Ω → ℝ) (n i j : ℕ) (ω : Ω) :
    separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω =
      partialEntryValue s c n (fun r ↦
        (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
          (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2))
          (partialNoiseIndex n i j r) ω) := by
  simp only [partialEntryValue, partialNoiseIndex, separateGaussianSum, Sum.elim_inl, Sum.elim_inr]
  exact congrArg (s * ζ i j ω + ·) (Fin.sum_univ_eq_sum_range (fun k ↦ c k * ξ k i ω * η k j ω) n).symm

private lemma separateGaussianTailLimit_eq_tailEntryLimit {Ω : Type u} (c : ℕ → ℝ)
    (ξ η ζ : ℕ → ℕ → Ω → ℝ) (n i j : ℕ) (ω : Ω) :
    separateGaussianTailLimit c ξ η n i j ω = tailEntryLimit c n (fun r ↦
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2))
        (tailNoiseIndex n i j r) ω) := by
  rfl

private lemma indepFun_noiseRestriction_of_disjoint {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ξ η ζ : ℕ → ℕ → Ω → ℝ} {κ τ : Type*}
    (hG : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P)
    (r : κ → GaussianNoiseIndex) (q : τ → GaussianNoiseIndex)
    (hdisj : Disjoint (Set.range r) (Set.range q)) :
    IndepFun
      (fun ω (t : κ) ↦
        (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
          (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) (r t) ω)
      (fun ω (t : τ) ↦
        (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
          (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) (q t) ω) P := by
  let gauss : GaussianNoiseIndex → Ω → ℝ :=
    Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
      (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)
  let M : GaussianNoiseIndex → MeasurableSpace Ω := fun t ↦ MeasurableSpace.comap (gauss t) inferInstance
  have hMle : ∀ t, M t ≤ m := fun t ↦ (hG.measurable t).comap_le
  have hInd : Indep (⨆ t ∈ Set.range r, M t) (⨆ t ∈ Set.range q, M t) P :=
    indep_iSup_of_disjoint hMle hG.iIndepFun hdisj
  have hcomap :
      MeasurableSpace.comap (fun ω (t : κ) ↦ gauss (r t) ω) inferInstance = ⨆ t ∈ Set.range r, M t := by
    rw [MeasurableSpace.comap_process_pi, iSup_range]
  have hcomap' :
      MeasurableSpace.comap (fun ω (t : τ) ↦ gauss (q t) ω) inferInstance = ⨆ t ∈ Set.range q, M t := by
    rw [MeasurableSpace.comap_process_pi, iSup_range]
  rw [IndepFun_iff_Indep]
  change Indep (MeasurableSpace.comap (fun ω (t : κ) ↦ gauss (r t) ω) inferInstance)
    (MeasurableSpace.comap (fun ω (t : τ) ↦ gauss (q t) ω) inferInstance) P
  rw [hcomap, hcomap']
  exact hInd

private lemma indepFun_separateGaussianSum_tailLimit {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ξ η ζ : ℕ → ℕ → Ω → ℝ}
    (hG : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P)
    (s : ℝ) (c : ℕ → ℝ) (n i j : ℕ) :
    IndepFun (fun ω ↦ separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω)
      (separateGaussianTailLimit c ξ η n i j) P := by
  let gauss : GaussianNoiseIndex → Ω → ℝ :=
    Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
      (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)
  have hdisj : Disjoint (Set.range (partialNoiseIndex n i j)) (Set.range (tailNoiseIndex n i j)) := by
    rw [Set.disjoint_left]
    intro t ht ht'
    rcases ht with ⟨a, rfl⟩
    rcases ht' with ⟨b, hab⟩
    rcases a with a | (a | a) <;> rcases b with b | b <;>
      simp [partialNoiseIndex, tailNoiseIndex] at hab <;> omega
  have hproc := indepFun_noiseRestriction_of_disjoint hG (partialNoiseIndex n i j)
    (tailNoiseIndex n i j) hdisj
  have hpartial : Measurable (partialEntryValue s c n) := by
    unfold partialEntryValue
    fun_prop
  have htail : Measurable (tailEntryLimit c n) :=
    (StronglyMeasurable.limUnder fun M ↦ by fun_prop).measurable
  refine (hproc.comp hpartial htail).congr (.of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ ?_)
  · exact (separateGaussianSum_eq_partialEntryValue s c ξ η ζ n i j ω).symm
  · exact separateGaussianTailLimit_eq_tailEntryLimit c ξ η ζ n i j ω

private lemma separateGaussianSum_add_prefix {Ω : Type u} (s : ℝ) (c : ℕ → ℝ)
    (ξ η ζ : ℕ → ℕ → Ω → ℝ) (n M i j : ℕ) (ω : Ω) :
    separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ (n + M) i j ω =
      separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω +
        separateGaussianTailSum c ξ η n M i j ω := by
  simp only [separateGaussianSum, separateGaussianTailSum]
  rw [Finset.sum_range_add, add_assoc]

private lemma ae_tendsto_tailLimit_and_eq_add {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ η ζ : ℕ → ℕ → Ω → ℝ}
    (hG : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P)
    (s : ℝ) (c : ℕ → ℝ) (hc : Summable fun k ↦ c k ^ 2) (n i j : ℕ) :
    ∀ᵐ ω ∂P,
      Tendsto (fun M ↦ separateGaussianTailSum c ξ η n M i j ω) atTop
        (𝓝 (separateGaussianTailLimit c ξ η n i j ω)) ∧
      (limUnder atTop fun M ↦ separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ M i j ω) =
        separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω +
          separateGaussianTailLimit c ξ η n i j ω := by
  have hsys := isSeparateGaussianSystem_const hG s c hc
  filter_upwards [exists_ae_tendsto_separateGaussianSum hsys i j] with ω hω
  obtain ⟨x, hx⟩ := hω
  have hshift : Tendsto (fun M ↦ separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ (n + M) i j ω)
      atTop (𝓝 x) := by
    simpa [Function.comp_def, Nat.add_comm] using hx.comp (tendsto_add_atTop_nat n)
  have ht : Tendsto (fun M ↦ separateGaussianTailSum c ξ η n M i j ω) atTop
      (𝓝 (x - separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω)) := by
    convert hshift.sub_const (separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω) using 1
    ext M
    rw [separateGaussianSum_add_prefix]
    ring
  have hT : separateGaussianTailLimit c ξ η n i j ω =
      x - separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω := ht.limUnder_eq
  have hL : (limUnder atTop fun M ↦ separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ M i j ω) = x :=
    hx.limUnder_eq
  constructor
  · rw [hT]
    exact ht
  · rw [hL, hT]
    ring

private lemma integral_separateGaussianSum_const_eq_zero {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ η ζ : ℕ → ℕ → Ω → ℝ}
    (hG : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P)
    (s : ℝ) (c : ℕ → ℝ) (n i j : ℕ) :
    ∫ ω, separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω ∂P = 0 := by
  let S : Ω → ℝ := fun ω ↦ separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω
  let T : Option (Fin n) → Ω → ℝ := separatePrefixTerm s c ξ η ζ n i j
  have hST : S = ∑ o : Option (Fin n), T o := by
    funext ω
    simp only [Finset.sum_apply, S, T]
    exact separateGaussianSum_eq_sum_prefixTerm s c ξ η ζ n i j ω
  change ∫ ω, S ω ∂P = 0
  rw [hST]
  simp only [Finset.sum_apply]
  rw [integral_finsetSum Finset.univ
    (fun o _ ↦ (memLp_separatePrefixTerm hG s c n i j o).integrable one_le_two)]
  exact Finset.sum_eq_zero fun o _ ↦ integral_separatePrefixTerm_eq_zero hG s c n i j o

private lemma variance_separateGaussianSum_const {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ η ζ : ℕ → ℕ → Ω → ℝ}
    (hG : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P)
    (s : ℝ) (c : ℕ → ℝ) (n i j : ℕ) :
    variance (fun ω ↦ separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω) P =
      s ^ 2 + ∑ k ∈ Finset.range n, c k ^ 2 := by
  rw [variance_of_integral_eq_zero (memLp_two_separateGaussianSum_const hG s c n i j).aemeasurable
    (integral_separateGaussianSum_const_eq_zero hG s c n i j)]
  exact integral_sq_separateGaussianSum_const hG s c n i j

private lemma variance_prefix_le_integral_sq_limit_const {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ η ζ : ℕ → ℕ → Ω → ℝ}
    (hG : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P)
    (s : ℝ) (c : ℕ → ℝ) (hc : Summable fun k ↦ c k ^ 2) (n i j : ℕ) :
    s ^ 2 + ∑ k ∈ Finset.range n, c k ^ 2 ≤
      ∫ ω, (limUnder atTop fun M ↦
        separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ M i j ω) ^ 2 ∂P := by
  let L : Ω → ℝ := fun ω ↦ limUnder atTop fun M ↦
    separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ M i j ω
  let S : Ω → ℝ := fun ω ↦ separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω
  let T : Ω → ℝ := separateGaussianTailLimit c ξ η n i j
  have hdecomp : L =ᵐ[P] fun ω ↦ S ω + T ω := by
    filter_upwards [ae_tendsto_tailLimit_and_eq_add hG s c hc n i j] with ω hω
    exact hω.2
  have hTmem : MemLp T 2 P := by
    refine ((memLp_two_limit_const hG s c hc i j).sub
      (memLp_two_separateGaussianSum_const hG s c n i j)).ae_eq ?_
    filter_upwards [hdecomp] with ω hω
    change L ω - S ω = T ω
    rw [hω]
    ring
  have hadd : variance (fun ω ↦ S ω + T ω) P = variance S P + variance T P :=
    (indepFun_separateGaussianSum_tailLimit hG s c n i j).variance_fun_add
      (memLp_two_separateGaussianSum_const hG s c n i j) hTmem
  have hLV : variance L P = ∫ ω, L ω ^ 2 ∂P :=
    variance_of_integral_eq_zero (memLp_two_limit_const hG s c hc i j).aemeasurable
      (integral_limit_const_eq_zero hG s c hc i j)
  calc
    s ^ 2 + ∑ k ∈ Finset.range n, c k ^ 2 = variance S P := (variance_separateGaussianSum_const hG s c n i j).symm
    _ ≤ variance S P + variance T P := le_add_of_nonneg_right (variance_nonneg T P)
    _ = variance (fun ω ↦ S ω + T ω) P := hadd.symm
    _ = variance L P := (variance_congr hdecomp).symm
    _ = ∫ ω, L ω ^ 2 ∂P := hLV

private lemma variance_le_integral_sq_limit_const {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ η ζ : ℕ → ℕ → Ω → ℝ}
    (hG : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P)
    (s : ℝ) (c : ℕ → ℝ) (hc : Summable fun k ↦ c k ^ 2) (i j : ℕ) :
    s ^ 2 + ∑' k, c k ^ 2 ≤
      ∫ ω, (limUnder atTop fun n ↦
        separateGaussianSum (fun _ : Ω ↦ s) (fun k _ ↦ c k) ξ η ζ n i j ω) ^ 2 ∂P := by
  have ht : Tendsto (fun n ↦ s ^ 2 + ∑ k ∈ Finset.range n, c k ^ 2) atTop
      (𝓝 (s ^ 2 + ∑' k, c k ^ 2)) := tendsto_const_nhds.add hc.hasSum.tendsto_sum_nat
  exact le_of_tendsto ht (Eventually.of_forall fun n ↦ variance_prefix_le_integral_sq_limit_const hG s c hc n i j)

private lemma ennreal_average_eq_ofReal (f : ℕ → ℝ) (hf : ∀ l, 0 ≤ f l) (N : ℕ) :
    (∑ l ∈ Finset.range N, ENNReal.ofReal (f l)) / N =
      ENNReal.ofReal ((∑ l ∈ Finset.range N, f l) / N) := by
  cases N with
  | zero => simp
  | succ N =>
    rw [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (Nat.succ N : ℕ)),
      ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ hf l), ENNReal.ofReal_natCast]

private noncomputable def canonicalDiagonalVariance (a : ℕ → ℕ) (c : ℝ × (ℕ → ℝ))
    (n : GaussianNoiseIndex → ℝ) : ℝ≥0∞ :=
  limsup (fun N : ℕ ↦ (∑ l ∈ Finset.range N,
    ENNReal.ofReal (fullLimitArray c n (a l) (a l) ^ 2)) / N) atTop

private noncomputable def canonicalDiagonalMean (a : ℕ → ℕ) (c : ℝ × (ℕ → ℝ)) : ℝ :=
  ∫ n, fullLimitArray c n (a 0) (a 0) ^ 2 ∂fullGaussianNoiseMeasure

private lemma measurable_canonicalDiagonalVariance (a : ℕ → ℕ) :
    Measurable (fun z : (ℝ × (ℕ → ℝ)) × (GaussianNoiseIndex → ℝ) ↦
      canonicalDiagonalVariance a z.1 z.2) := by
  apply Measurable.limsup
  intro N
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro l _
  exact ENNReal.measurable_ofReal.comp
    (((measurable_pi_apply (a l, a l)).comp measurable_fullLimitArray_uncurry).pow_const 2)

private lemma measurable_canonicalDiagonalMean (a : ℕ → ℕ) :
    Measurable (canonicalDiagonalMean a) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact (((measurable_pi_apply (a 0, a 0)).comp measurable_fullLimitArray_uncurry).pow_const 2).stronglyMeasurable

set_option maxHeartbeats 400000 in
-- Unfolding the canonical array and the Gaussian-series limit is elaboration-heavy.
private lemma variance_le_canonicalDiagonalMean (s : ℝ) (c : ℕ → ℝ)
    (hc : Summable fun k ↦ c k ^ 2) (a : ℕ → ℕ) :
    s ^ 2 + ∑' k, c k ^ 2 ≤ canonicalDiagonalMean a (s, c) := by
  have heq : canonicalDiagonalMean a (s, c) =
      ∫ n, (limUnder atTop fun N ↦
        separateGaussianSum (fun _ : GaussianNoiseIndex → ℝ ↦ s) (fun k _ ↦ c k)
          (fun k i n ↦ n (Sum.inl (k, i))) (fun k j n ↦ n (Sum.inr (Sum.inl (k, j))))
          (fun i j n ↦ n (Sum.inr (Sum.inr (i, j)))) N (a 0) (a 0) n) ^ 2
        ∂fullGaussianNoiseMeasure := by
    apply integral_congr_ae
    exact Eventually.of_forall fun n ↦ by congr 1
  rw [heq]
  exact variance_le_integral_sq_limit_const isStandardGaussianFamily_fullGaussian s c hc (a 0) (a 0)

private lemma ae_canonicalDiagonalVariance_eq_ofReal_mean (s : ℝ) (c : ℕ → ℝ)
    (hc : Summable fun k ↦ c k ^ 2) (a : ℕ → ℕ) (ha : Function.Injective a) :
    ∀ᵐ n ∂fullGaussianNoiseMeasure,
      canonicalDiagonalVariance a (s, c) n = ENNReal.ofReal (canonicalDiagonalMean a (s, c)) := by
  let Y : ℕ → (GaussianNoiseIndex → ℝ) → ℝ := fun l n ↦ fullLimitArray (s, c) n (a l) (a l) ^ 2
  obtain ⟨hint, hind, hid⟩ := iid_sq_fullLimitArray_diagonal s c hc a ha
  have hlaw := strong_law_ae_real Y hint hind hid
  filter_upwards [hlaw] with n hn
  have hof := ENNReal.tendsto_ofReal hn
  have hof' : Tendsto (fun N : ℕ ↦ (∑ l ∈ Finset.range N,
      ENNReal.ofReal (fullLimitArray (s, c) n (a l) (a l) ^ 2)) / N) atTop
      (𝓝 (ENNReal.ofReal (∫ n, Y 0 n ∂fullGaussianNoiseMeasure))) := by
    refine hof.congr fun N ↦ ?_
    exact (ennreal_average_eq_ofReal (fun l ↦ Y l n) (fun l ↦ sq_nonneg _) N).symm
  exact hof'.limsup_eq

private lemma ae_canonicalDiagonalVariance_eq_ofReal_mean_prod
    {μ : Measure (ℝ × (ℕ → ℝ))} [IsProbabilityMeasure μ]
    (hsum : ∀ᵐ c ∂μ, Summable fun k ↦ c.2 k ^ 2) (a : ℕ → ℕ) (ha : Function.Injective a) :
    ∀ᵐ z ∂μ.prod fullGaussianNoiseMeasure,
      canonicalDiagonalVariance a z.1 z.2 = ENNReal.ofReal (canonicalDiagonalMean a z.1) := by
  have hm : MeasurableSet {z : (ℝ × (ℕ → ℝ)) × (GaussianNoiseIndex → ℝ) |
      canonicalDiagonalVariance a z.1 z.2 = ENNReal.ofReal (canonicalDiagonalMean a z.1)} :=
    measurableSet_eq_fun (measurable_canonicalDiagonalVariance a)
      (ENNReal.measurable_ofReal.comp ((measurable_canonicalDiagonalMean a).comp measurable_fst))
  rw [Measure.ae_prod_iff_ae_ae hm]
  filter_upwards [hsum] with c hc
  exact ae_canonicalDiagonalVariance_eq_ofReal_mean c.1 c.2 hc a ha

private lemma ae_diagonalEmpiricalVariance_comp_eq_ofReal_mean {Ω Ω' : Type u}
    {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : ℤ → ℤ → Ω → ℝ} {π : Ω' → Ω}
    {σ : Ω' → ℝ} {α : ℕ → Ω' → ℝ} {ξ η ζ : ℕ → ℕ → Ω' → ℝ}
    (hsys : IsSeparateGaussianSystem σ α ξ η ζ P') (e : ℤ ≃ ℕ)
    (hrep : ∀ a b : ℕ, ∀ᵐ ω ∂P', Tendsto (fun n ↦
      separateGaussianSum σ α ξ η ζ n a b ω) atTop (𝓝 (Z (e.symm a) (e.symm b) (π ω)))) :
    ∀ᵐ ω ∂P', diagonalEmpiricalVariance Z (π ω) =
      ENNReal.ofReal (canonicalDiagonalMean (fun l ↦ e (-(l + 1 : ℤ))) (σ ω, fun k ↦ α k ω)) := by
  let a : ℕ → ℕ := fun l ↦ e (-(l + 1 : ℤ))
  have ha : Function.Injective a := by
    intro l l' hll'
    have h := e.injective hll'
    omega
  let A : Ω' → ℝ × (ℕ → ℝ) := fun ω ↦ (σ ω, fun k ↦ α k ω)
  let N : Ω' → GaussianNoiseIndex → ℝ := fun ω t ↦
    (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
      (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2) t ω)
  have hA : Measurable A := hsys.measurable_noise.prodMk (measurable_pi_iff.2 hsys.measurable_coefficient)
  have hN : Measurable N := measurable_pi_iff.2 hsys.isStandardGaussianFamily.measurable
  let _ : IsProbabilityMeasure (P'.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  have hsum : ∀ᵐ c ∂P'.map A, Summable fun k ↦ c.2 k ^ 2 := by
    filter_upwards [ae_tsum_ofReal_sq_coefficients hsys] with c hc
    have h := ENNReal.summable_toReal hc.ne
    simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using h
  have hprod := ae_canonicalDiagonalVariance_eq_ofReal_mean_prod hsum a ha
  have hpair : P'.map (fun ω ↦ (A ω, N ω)) = (P'.map A).prod fullGaussianNoiseMeasure :=
    map_coefficients_fullNoise hsys
  have hm : MeasurableSet {z : (ℝ × (ℕ → ℝ)) × (GaussianNoiseIndex → ℝ) |
      canonicalDiagonalVariance a z.1 z.2 = ENNReal.ofReal (canonicalDiagonalMean a z.1)} :=
    measurableSet_eq_fun (measurable_canonicalDiagonalVariance a)
      (ENNReal.measurable_ofReal.comp ((measurable_canonicalDiagonalMean a).comp measurable_fst))
  have hmapped : ∀ᵐ z ∂P'.map (fun ω ↦ (A ω, N ω)),
      canonicalDiagonalVariance a z.1 z.2 = ENNReal.ofReal (canonicalDiagonalMean a z.1) := by
    rwa [hpair]
  have hback : ∀ᵐ ω ∂P', canonicalDiagonalVariance a (A ω) (N ω) =
      ENNReal.ofReal (canonicalDiagonalMean a (A ω)) :=
    (ae_map_iff (hA.prodMk hN).aemeasurable hm).1 hmapped
  have hdiag : ∀ᵐ ω ∂P', diagonalEmpiricalVariance Z (π ω) = canonicalDiagonalVariance a (A ω) (N ω) := by
    filter_upwards [ae_all_iff.2 (fun l : ℕ ↦ hrep (a l) (a l))] with ω hω
    unfold diagonalEmpiricalVariance canonicalDiagonalVariance
    congr 1
    funext M
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    have hL := (hω l).limUnder_eq
    have hval : fullLimitArray (A ω) (N ω) (a l) (a l) =
        Z (-(l + 1 : ℤ)) (-(l + 1 : ℤ)) (π ω) := by
      rw [fullLimitArray_eq_limit]
      simpa [A, N, a, separateGaussianSum] using hL
    rw [← hval]
  filter_upwards [hback, hdiag] with ω h₁ h₂
  exact h₂.trans h₁

private lemma setLIntegral_fullLimitArray_abs_rpow_lt_top
    {μ : Measure (ℝ × (ℕ → ℝ))} [IsProbabilityMeasure μ]
    (hsum : ∀ᵐ c ∂μ, Summable fun k ↦ c.2 k ^ 2) (a : ℕ → ℕ) (i j : ℕ)
    {p : ℝ} (hp : 0 < p) (N : ℕ) :
    ∫⁻ z in {z | canonicalDiagonalMean a z.1 ≤ (N : ℝ)},
      ENNReal.ofReal (|fullLimitArray z.1 z.2 i j| ^ p) ∂(μ.prod fullGaussianNoiseMeasure) < ∞ := by
  let q : ℕ := ⌈p / 2⌉₊
  have hq : 1 ≤ q := Nat.ceil_pos.2 (by positivity)
  have hpq : p ≤ 2 * (q : ℝ) := by
    have h := Nat.le_ceil (p / 2)
    dsimp only [q]
    linarith
  obtain ⟨C, hC, hbound⟩ := exists_forall_lintegral_abs_limit_const_pow_le q hq
  let B : Set ((ℝ × (ℕ → ℝ)) × (GaussianNoiseIndex → ℝ)) :=
    {z | canonicalDiagonalMean a z.1 ≤ (N : ℝ)}
  let F : ((ℝ × (ℕ → ℝ)) × (GaussianNoiseIndex → ℝ)) → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (|fullLimitArray z.1 z.2 i j| ^ (2 * q))
  have hB : MeasurableSet B := measurableSet_le
    ((measurable_canonicalDiagonalMean a).comp measurable_fst) measurable_const
  have hF : Measurable F := by
    exact ENNReal.measurable_ofReal.comp
      ((continuous_abs.measurable.comp
        ((measurable_pi_apply (i, j)).comp measurable_fullLimitArray_uncurry)).pow_const (2 * q))
  have hEven : ∫⁻ z in B, F z ∂(μ.prod fullGaussianNoiseMeasure) ≤
      ENNReal.ofReal (C * (N : ℝ) ^ q) := by
    rw [← lintegral_indicator hB]
    rw [lintegral_prod _ (hF.indicator hB).aemeasurable]
    refine (lintegral_mono_ae ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    filter_upwards [hsum] with c hc
    by_cases hcB : canonicalDiagonalMean a c ≤ (N : ℝ)
    · have hmem (n : GaussianNoiseIndex → ℝ) : (c, n) ∈ B := hcB
      simp_rw [Set.indicator_of_mem (hmem _)]
      have hb := hbound (P := fullGaussianNoiseMeasure)
        (ξ := fun k i n ↦ n (Sum.inl (k, i))) (η := fun k j n ↦ n (Sum.inr (Sum.inl (k, j))))
        (ζ := fun i j n ↦ n (Sum.inr (Sum.inr (i, j))))
        isStandardGaussianFamily_fullGaussian c.1 c.2 hc i j
      have hv : 0 ≤ c.1 ^ 2 + ∑' k, c.2 k ^ 2 :=
        add_nonneg (sq_nonneg _) (tsum_nonneg fun k ↦ sq_nonneg _)
      have hvN : c.1 ^ 2 + ∑' k, c.2 k ^ 2 ≤ (N : ℝ) :=
        (variance_le_canonicalDiagonalMean c.1 c.2 hc a).trans hcB
      calc
        ∫⁻ n, F (c, n) ∂fullGaussianNoiseMeasure
            ≤ ENNReal.ofReal (C * (c.1 ^ 2 + ∑' k, c.2 k ^ 2) ^ q) := by
              simpa only [F, fullLimitArray, separateGaussianSum] using hb
        _ ≤ ENNReal.ofReal (C * (N : ℝ) ^ q) := by
              exact ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hvN q) hC)
    · have hnotmem (n : GaussianNoiseIndex → ℝ) : (c, n) ∉ B := hcB
      simp_rw [Set.indicator_of_notMem (hnotmem _)]
      simp
  have hmain : ∫⁻ z in B, ENNReal.ofReal (|fullLimitArray z.1 z.2 i j| ^ p)
      ∂(μ.prod fullGaussianNoiseMeasure) ≤ 1 + ENNReal.ofReal (C * (N : ℝ) ^ q) := by
    calc
      ∫⁻ z in B, ENNReal.ofReal (|fullLimitArray z.1 z.2 i j| ^ p)
          ∂(μ.prod fullGaussianNoiseMeasure)
          ≤ ∫⁻ z in B, (1 + F z) ∂(μ.prod fullGaussianNoiseMeasure) := by
            apply lintegral_mono
            intro z
            change ENNReal.ofReal (|fullLimitArray z.1 z.2 i j| ^ p) ≤
              1 + ENNReal.ofReal (|fullLimitArray z.1 z.2 i j| ^ (2 * q))
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ 1) (pow_nonneg (abs_nonneg _) _)]
            exact ENNReal.ofReal_le_ofReal (abs_rpow_le_one_add_abs_pow _ hp hpq)
      _ = (∫⁻ _ in B, (1 : ℝ≥0∞) ∂(μ.prod fullGaussianNoiseMeasure)) +
          ∫⁻ z in B, F z ∂(μ.prod fullGaussianNoiseMeasure) := by
            rw [lintegral_add_left measurable_const]
      _ ≤ 1 + ENNReal.ofReal (C * (N : ℝ) ^ q) := by
            apply add_le_add ?_ hEven
            simpa using (prob_le_one (μ := μ.prod fullGaussianNoiseMeasure) (s := B))
  exact hmain.trans_lt (by finiteness)

private lemma ae_diagonalEmpiricalVariance_lt_top {Ω Ω' : Type u}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : ℤ → ℤ → Ω → ℝ} {π : Ω' → Ω}
    {σ : Ω' → ℝ} {α : ℕ → Ω' → ℝ} {ξ η ζ : ℕ → ℕ → Ω' → ℝ}
    (hZ : ∀ i j, Measurable (Z i j)) (hπ : MeasurePreserving π P' P)
    (hsys : IsSeparateGaussianSystem σ α ξ η ζ P') (e : ℤ ≃ ℕ)
    (hrep : ∀ a b : ℕ, ∀ᵐ ω ∂P', Tendsto (fun n ↦
      separateGaussianSum σ α ξ η ζ n a b ω) atTop (𝓝 (Z (e.symm a) (e.symm b) (π ω)))) :
    ∀ᵐ ω ∂P, diagonalEmpiricalVariance Z ω < ∞ := by
  have hident := ae_diagonalEmpiricalVariance_comp_eq_ofReal_mean hsys e hrep
  have hcomp : ∀ᵐ ω ∂P', diagonalEmpiricalVariance Z (π ω) < ∞ := by
    filter_upwards [hident] with ω hω
    rw [hω]
    exact ENNReal.ofReal_lt_top
  have hv : Measurable (diagonalEmpiricalVariance Z) :=
    (measurable_diagonalEmpiricalVariance Z).mono (negativeQuadrantField_le hZ) le_rfl
  have hm : MeasurableSet {ω | diagonalEmpiricalVariance Z ω < ∞} :=
    measurableSet_lt hv measurable_const
  have hmap : ∀ᵐ ω ∂P'.map π, diagonalEmpiricalVariance Z ω < ∞ :=
    (ae_map_iff hπ.measurable.aemeasurable hm).2 hcomp
  rwa [hπ.map_eq] at hmap

private lemma setLIntegral_abs_rpow_lt_top_of_representation {Ω Ω' : Type u}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X : ℕ → ℕ → Ω → ℝ}
    {Z : ℤ → ℤ → Ω → ℝ} {π : Ω' → Ω} {σ : Ω' → ℝ} {α : ℕ → Ω' → ℝ}
    {ξ η ζ : ℕ → ℕ → Ω' → ℝ}
    (hZ : ∀ i j, Measurable (Z i j)) (hπ : MeasurePreserving π P' P)
    (hsys : IsSeparateGaussianSystem σ α ξ η ζ P') (e : ℤ ≃ ℕ)
    (hrep : ∀ a b : ℕ, ∀ᵐ ω ∂P', Tendsto (fun n ↦
      separateGaussianSum σ α ξ η ζ n a b ω) atTop (𝓝 (Z (e.symm a) (e.symm b) (π ω))))
    (hext : ∀ (i j : ℕ) (ω : Ω), Z i j ω = X i j ω) {p : ℝ} (hp : 0 < p) (i j : ℕ) (N : ℕ) :
    ∫⁻ ω in {ω | diagonalEmpiricalVariance Z ω ≤ (N : ℝ≥0∞)},
      ENNReal.ofReal (|X i j ω| ^ p) ∂P < ∞ := by
  let a : ℕ → ℕ := fun l ↦ e (-(l + 1 : ℤ))
  let A : Set Ω := {ω | diagonalEmpiricalVariance Z ω ≤ (N : ℝ≥0∞)}
  let B : Set ((ℝ × (ℕ → ℝ)) × (GaussianNoiseIndex → ℝ)) :=
    {z | canonicalDiagonalMean a z.1 ≤ (N : ℝ)}
  let C : Ω' → ℝ × (ℕ → ℝ) := fun ω ↦ (σ ω, fun k ↦ α k ω)
  let D : Ω' → GaussianNoiseIndex → ℝ := fun ω t ↦
    (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
      (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2) t ω)
  let F : ((ℝ × (ℕ → ℝ)) × (GaussianNoiseIndex → ℝ)) → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (|fullLimitArray z.1 z.2 (e i) (e j)| ^ p)
  have hv : Measurable (diagonalEmpiricalVariance Z) :=
    (measurable_diagonalEmpiricalVariance Z).mono (negativeQuadrantField_le hZ) le_rfl
  have hA : MeasurableSet A := measurableSet_le hv measurable_const
  have hB : MeasurableSet B := measurableSet_le
    ((measurable_canonicalDiagonalMean a).comp measurable_fst) measurable_const
  have hC : Measurable C := hsys.measurable_noise.prodMk (measurable_pi_iff.2 hsys.measurable_coefficient)
  have hD : Measurable D := measurable_pi_iff.2 hsys.isStandardGaussianFamily.measurable
  have hCD : Measurable (fun ω ↦ (C ω, D ω)) := hC.prodMk hD
  have hF : Measurable F := by
    exact ENNReal.measurable_ofReal.comp
      ((Real.continuous_rpow_const hp.le).measurable.comp
        (continuous_abs.measurable.comp ((measurable_pi_apply (e i, e j)).comp measurable_fullLimitArray_uncurry)))
  have hsum : ∀ᵐ c ∂P'.map C, Summable fun k ↦ c.2 k ^ 2 := by
    filter_upwards [ae_tsum_ofReal_sq_coefficients hsys] with c hc
    have h := ENNReal.summable_toReal hc.ne
    simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using h
  let _ : IsProbabilityMeasure (P'.map C) :=
    (Measure.isProbabilityMeasure_map_iff hC.aemeasurable).2 inferInstance
  have hprod : ∫⁻ z in B, F z ∂((P'.map C).prod fullGaussianNoiseMeasure) < ∞ := by
    exact setLIntegral_fullLimitArray_abs_rpow_lt_top hsum a (e i) (e j) hp N
  have hpair : P'.map (fun ω ↦ (C ω, D ω)) = (P'.map C).prod fullGaussianNoiseMeasure :=
    map_coefficients_fullNoise hsys
  have hprod' : ∫⁻ z in B, F z ∂P'.map (fun ω ↦ (C ω, D ω)) < ∞ := by
    rwa [hpair]
  have hBfin : ∫⁻ ω in (fun ω ↦ (C ω, D ω)) ⁻¹' B, F (C ω, D ω) ∂P' < ∞ := by
    rw [← setLIntegral_map hB hF hCD]
    exact hprod'
  have hident := ae_diagonalEmpiricalVariance_comp_eq_ofReal_mean hsys e hrep
  have hsubset : ∀ᵐ ω ∂P', ω ∈ π ⁻¹' A → (C ω, D ω) ∈ B := by
    filter_upwards [hident] with ω hω hmem
    have hle : ENNReal.ofReal (canonicalDiagonalMean a (C ω)) ≤ (N : ℝ≥0∞) := by
      rw [← hω]
      exact hmem
    exact ENNReal.ofReal_le_natCast.1 hle
  have hFG : ∀ᵐ ω ∂P', ENNReal.ofReal (|X i j (π ω)| ^ p) = F (C ω, D ω) := by
    filter_upwards [hrep (e i) (e j)] with ω hω
    have hL := hω.limUnder_eq
    change ENNReal.ofReal (|X i j (π ω)| ^ p) =
      ENNReal.ofReal (|fullLimitArray (C ω) (D ω) (e i) (e j)| ^ p)
    congr 1
    rw [fullLimitArray_eq_limit]
    simp only [C, separateGaussianSum] at hL ⊢
    rw [hL]
    simp only [Equiv.symm_apply_apply, hext]
  have hcomp : ∫⁻ ω in π ⁻¹' A, ENNReal.ofReal (|X i j (π ω)| ^ p) ∂P' ≤
      ∫⁻ ω in (fun ω ↦ (C ω, D ω)) ⁻¹' B, F (C ω, D ω) ∂P' := by
    rw [← lintegral_indicator (hA.preimage hπ.measurable),
      ← lintegral_indicator (hB.preimage hCD)]
    apply lintegral_mono_ae
    filter_upwards [hFG, hsubset] with ω hfg hs
    by_cases hmem : ω ∈ π ⁻¹' A
    · rw [Set.indicator_of_mem hmem]
      change ENNReal.ofReal (|X i j (π ω)| ^ p) ≤ B.indicator F (C ω, D ω)
      rw [Set.indicator_of_mem (hs hmem)]
      exact hfg.le
    · rw [Set.indicator_of_notMem hmem]
      exact bot_le
  have hX : ∀ i j, Measurable (X i j) := by
    intro i j
    have hfun : X i j = Z (i : ℤ) (j : ℤ) := funext fun ω ↦ (hext i j ω).symm
    rw [hfun]
    exact hZ (i : ℤ) (j : ℤ)
  have horig : ∫⁻ ω in A, ENNReal.ofReal (|X i j ω| ^ p) ∂P =
      ∫⁻ ω in π ⁻¹' A, ENNReal.ofReal (|X i j (π ω)| ^ p) ∂P' := by
    symm
    exact hπ.setLIntegral_comp_preimage hA
      (ENNReal.measurable_ofReal.comp
        ((Real.continuous_rpow_const hp.le).measurable.comp (continuous_abs.measurable.comp (hX i j))))
  rw [horig]
  exact hcomp.trans_lt hBfin

/-- [kallenberg2021], Lemma 28.20: a separately rotatable extension has finite conditional moments
of every positive order given the negative quadrant. -/
theorem ae_condLExp_abs_rpow_lt_top_of_isSeparatelyRotatable {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℕ → ℕ → Ω → ℝ} [IsProbabilityMeasure P] {Z : ℤ → ℤ → Ω → ℝ}
    (hZ : ∀ i j, Measurable (Z i j)) (hrot : IsSeparatelyRotatable Z P)
    (hext : ∀ (i j : ℕ) (ω : Ω), Z i j ω = X i j ω) {p : ℝ} (hp : 0 < p) (i j : ℕ) :
    ∀ᵐ ω ∂P, P⁻[fun ω' ↦ ENNReal.ofReal (|X i j ω'| ^ p) | negativeQuadrantField Z] ω < ∞ := by
  let e : ℤ ≃ ℕ := Equiv.intEquivNat
  let W : ℕ → ℕ → Ω → ℝ := fun a b ω ↦ Z (e.symm a) (e.symm b) ω
  have hWm : ∀ a b, Measurable (W a b) := fun a b ↦ hZ _ _
  have hWrot : IsSeparatelyRotatable W P := by
    intro n n' k l U V
    let k' : Fin n ↪ ℤ := k.trans e.symm.toEmbedding
    let l' : Fin n' ↪ ℤ := l.trans e.symm.toEmbedding
    simpa [W, k', l', Function.comp_def] using hrot n n' k' l' U V
  obtain ⟨Ω', m', P', π, σ, α, ξ, η, ζ, hP', hπ, -, hsys, hrepW⟩ :=
    (isSeparatelyRotatable_iff_exists_isSeparateGaussianSystem hWm).1 hWrot
  let _ : IsProbabilityMeasure P' := hP'
  have hrep : ∀ a b : ℕ, ∀ᵐ ω ∂P', Tendsto (fun n ↦
      separateGaussianSum σ α ξ η ζ n a b ω) atTop (𝓝 (Z (e.symm a) (e.symm b) (π ω))) := by
    simpa [W] using hrepW
  have hvfin : ∀ᵐ ω ∂P, diagonalEmpiricalVariance Z ω < ∞ :=
    ae_diagonalEmpiricalVariance_lt_top hZ hπ hsys e hrep
  refine ae_condLExp_lt_top_of_forall_setLIntegral_lt_top (negativeQuadrantField_le hZ)
    (fun ω ↦ ENNReal.ofReal (|X i j ω| ^ p)) (diagonalEmpiricalVariance Z)
    (measurable_diagonalEmpiricalVariance Z) hvfin ?_
  intro N
  exact setLIntegral_abs_rpow_lt_top_of_representation hZ hπ hsys e hrep hext hp i j N

end Kallenberg.Internal.Exchangeability
