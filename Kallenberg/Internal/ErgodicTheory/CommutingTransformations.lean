/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.ZygmundLpConvergence
public import Kallenberg.Internal.ErgodicTheory.InvariantSigmaFields

/-! # Auxiliary results ([kallenberg2021], 25.13: commuting maps, two forms of the σ-field)

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.SeveralTransformations`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

/-- The Birkhoff average of an integrable function along a measure-preserving map is integrable. -/
private theorem integrable_birkhoffAverage {T : S → S} (hT : MeasurePreserving T μ μ)
    {f : S → ℝ} (hf : Integrable f μ) (n : ℕ) :
    Integrable (birkhoffAverage ℝ T f n) μ := by
  change Integrable (((n : ℝ)⁻¹) • birkhoffSum T f n) μ
  by_cases hn : n = 0
  · simp [hn]
  have hsum : Integrable (fun x ↦ ∑ k ∈ Finset.range n, f (T^[k] x)) μ :=
    integrable_finsetSum _ fun k _ ↦
      (hT.iterate k).integrable_comp_of_integrable hf
  exact hsum.smul (n : ℝ)⁻¹

omit [MeasurableSpace S] in
/-- The Birkhoff averages of two functions along commuting maps are equal in both orders. -/
private theorem birkhoffAverage_commute {T₁ T₂ : S → S} (hcomm : Function.Commute T₁ T₂)
    (f : S → ℝ) (n m : ℕ) :
    birkhoffAverage ℝ T₁ (birkhoffAverage ℝ T₂ f m) n =
      birkhoffAverage ℝ T₂ (birkhoffAverage ℝ T₁ f n) m := by
  funext x
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [(hcomm.symm.iterate_iterate k l).eq]
  ring

/-- The Birkhoff averaging operator is an `L¹`-contraction on a probability space. -/
private theorem eLpNorm_birkhoffAverage_le {T : S → S}
    (hT : MeasurePreserving T μ μ) {f : S → ℝ} (hf : AEStronglyMeasurable f μ) (n : ℕ) :
    eLpNorm (birkhoffAverage ℝ T f n) 1 μ ≤ eLpNorm f 1 μ := by
  change eLpNorm (((n : ℝ)⁻¹) • birkhoffSum T f n) 1 μ ≤ eLpNorm f 1 μ
  by_cases hn : n = 0
  · simp [hn]
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by simpa using hn
  have hc : ‖((n : ℝ)⁻¹)‖ₑ = (n : ℝ≥0∞)⁻¹ := by
    rw [Real.enorm_eq_ofReal (inv_nonneg.mpr (Nat.cast_nonneg n)),
      ENNReal.ofReal_inv_of_pos hnpos, ENNReal.ofReal_natCast]
  calc
    eLpNorm (((n : ℝ)⁻¹) • birkhoffSum T f n) 1 μ
        ≤ ‖((n : ℝ)⁻¹)‖ₑ * eLpNorm (birkhoffSum T f n) 1 μ := eLpNorm_const_smul_le
    _ = (n : ℝ≥0∞)⁻¹ * eLpNorm (birkhoffSum T f n) 1 μ := by rw [hc]
    _ ≤ (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, eLpNorm (fun x ↦ f (T^[k] x)) 1 μ := by
      gcongr
      have hsumle : eLpNorm (birkhoffSum T f n) 1 μ ≤
          ∑ k ∈ Finset.range n, eLpNorm (fun x ↦ f (T^[k] x)) 1 μ := by
        have h := eLpNorm_sum_le (μ := μ) (p := 1) (s := Finset.range n)
          (f := fun k x ↦ f (T^[k] x)) (by norm_num : (1 : ℝ≥0∞) ≤ 1)
        have hfun : (∑ k ∈ Finset.range n, fun x ↦ f (T^[k] x)) =
            fun x ↦ ∑ k ∈ Finset.range n, f (T^[k] x) := by
          funext x
          simp only [Finset.sum_apply]
        rw [hfun] at h
        exact h
      exact hsumle
    _ = (n : ℝ≥0∞)⁻¹ * ∑ _k ∈ Finset.range n, eLpNorm f 1 μ := by
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact eLpNorm_comp_measurePreserving hf (hT.iterate k)
    _ = (n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) * eLpNorm f 1 μ) := by
      congr 1
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = eLpNorm f 1 μ := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top n), one_mul]

/-- Conditional expectation is an `L¹`-contraction, in difference form. -/
private theorem eLpNorm_condExp_sub_le {F : MeasurableSpace S}
    {f g : S → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    eLpNorm (μ[f | F] - μ[g | F]) 1 μ ≤ eLpNorm (f - g) 1 μ := by
  calc
    eLpNorm (μ[f | F] - μ[g | F]) 1 μ = eLpNorm (μ[f - g | F]) 1 μ :=
      eLpNorm_congr_ae (condExp_sub hf hg F).symm
    _ ≤ eLpNorm (f - g) 1 μ :=
      eLpNorm_condExp_le_eLpNorm (μ := μ) (m := F) (f - g) (by norm_num : (1 : ℝ≥0∞) ≤ 1)

/-- If two sequences converge in `L¹`, then they have the same almost-everywhere limit. -/
private theorem ae_eq_of_tendsto_eLpNorm_sub_eq_zero {u : ℕ → S → ℝ} {A B : S → ℝ}
    (hA : Tendsto (fun n ↦ eLpNorm (u n - A) 1 μ) atTop (𝓝 0))
    (hB : Tendsto (fun n ↦ eLpNorm (u n - B) 1 μ) atTop (𝓝 0)) :
    A =ᵐ[μ] B := by
  have hbound : ∀ n, eLpNorm (A - B) 1 μ ≤
      eLpNorm (u n - A) 1 μ + eLpNorm (u n - B) 1 μ := by
    intro n
    calc
      eLpNorm (A - B) 1 μ = eLpNorm ((A - u n) + (u n - B)) 1 μ := by
        congr 1
        funext x
        simp only [Pi.sub_apply, Pi.add_apply]
        ring
      _ ≤ eLpNorm (A - u n) 1 μ + eLpNorm (u n - B) 1 μ :=
        (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 1))
      _ = eLpNorm (u n - A) 1 μ + eLpNorm (u n - B) 1 μ := by
        rw [eLpNorm_sub_comm]
  have hsum : Tendsto (fun n ↦ eLpNorm (u n - A) 1 μ + eLpNorm (u n - B) 1 μ) atTop (𝓝 0) := by
    simpa using hA.add hB
  have hzero_le : eLpNorm (A - B) 1 μ ≤ 0 :=
    ge_of_tendsto hsum (Eventually.of_forall hbound)
  have hzero : eLpNorm (A - B) 1 μ = 0 := le_antisymm hzero_le bot_le
  have hsub : A - B =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff (by norm_num : (1 : ℝ≥0∞) ≠ 0)).mp hzero
  filter_upwards [hsub] with x hx
  exact sub_eq_zero.mp hx

/-- Conditional expectations along commuting measure-preserving maps commute almost surely. -/
theorem condExp_condExp_invariants_commute_ae [IsProbabilityMeasure μ] {T₁ T₂ : S → S}
    (hT₁ : MeasurePreserving T₁ μ μ) (hT₂ : MeasurePreserving T₂ μ μ)
    (hcomm : Function.Commute T₁ T₂) {f : S → ℝ} (hf : Integrable f μ) :
    μ[μ[f | MeasurableSpace.invariants T₂] | MeasurableSpace.invariants T₁] =ᵐ[μ]
      μ[μ[f | MeasurableSpace.invariants T₁] | MeasurableSpace.invariants T₂] := by
  have hbirk₁ : ∀ {g : S → ℝ}, Integrable g μ →
      Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ T₁ g n -
        μ[g | MeasurableSpace.invariants T₁]) 1 μ) atTop (𝓝 0) := by
    intro g hg
    exact Kallenberg.Internal.ErgodicTheory.MeasurePreserving.tendsto_eLpNorm_birkhoffAverage_sub_condExp
      hT₁ (by norm_num : (1 : ℝ≥0∞) ≤ 1) (by norm_num) (memLp_one_iff_integrable.mpr hg)
  have hbirk₂ : ∀ {g : S → ℝ}, Integrable g μ →
      Tendsto (fun m ↦ eLpNorm (birkhoffAverage ℝ T₂ g m -
        μ[g | MeasurableSpace.invariants T₂]) 1 μ) atTop (𝓝 0) := by
    intro g hg
    exact Kallenberg.Internal.ErgodicTheory.MeasurePreserving.tendsto_eLpNorm_birkhoffAverage_sub_condExp
      hT₂ (by norm_num : (1 : ℝ≥0∞) ≤ 1) (by norm_num) (memLp_one_iff_integrable.mpr hg)
  have hfixed : ∀ m, μ[birkhoffAverage ℝ T₂ f m | MeasurableSpace.invariants T₁] =ᵐ[μ]
      birkhoffAverage ℝ T₂ (μ[f | MeasurableSpace.invariants T₁]) m := by
    intro m
    let g : S → ℝ := birkhoffAverage ℝ T₂ f m
    have hg_int : Integrable g μ := integrable_birkhoffAverage hT₂ hf m
    have h1 : Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ T₁ g n -
        μ[g | MeasurableSpace.invariants T₁]) 1 μ) atTop (𝓝 0) := hbirk₁ hg_int
    have h2 : Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ T₁ g n -
          birkhoffAverage ℝ T₂ (μ[f | MeasurableSpace.invariants T₁]) m) 1 μ) atTop (𝓝 0) := by
      have hvbirk : Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ T₁ f n -
          μ[f | MeasurableSpace.invariants T₁]) 1 μ) atTop (𝓝 0) := hbirk₁ hf
      have hcontr : ∀ n, eLpNorm (birkhoffAverage ℝ T₁ g n -
            birkhoffAverage ℝ T₂ (μ[f | MeasurableSpace.invariants T₁]) m) 1 μ ≤
          eLpNorm (birkhoffAverage ℝ T₁ f n - μ[f | MeasurableSpace.invariants T₁]) 1 μ := by
        intro n
        have hcommute := birkhoffAverage_commute hcomm f n m
        have hcomp := eLpNorm_birkhoffAverage_le hT₂
          (f := birkhoffAverage ℝ T₁ f n - μ[f | MeasurableSpace.invariants T₁])
          (((integrable_birkhoffAverage hT₁ hf n).sub integrable_condExp).1) m
        calc
          eLpNorm (birkhoffAverage ℝ T₁ g n -
              birkhoffAverage ℝ T₂ (μ[f | MeasurableSpace.invariants T₁]) m) 1 μ
              = eLpNorm (birkhoffAverage ℝ T₂ (birkhoffAverage ℝ T₁ f n) m -
                  birkhoffAverage ℝ T₂ (μ[f | MeasurableSpace.invariants T₁]) m) 1 μ := by
                    rw [← hcommute]
          _ = eLpNorm (birkhoffAverage ℝ T₂
                (birkhoffAverage ℝ T₁ f n - μ[f | MeasurableSpace.invariants T₁]) m) 1 μ := by
            simp only [birkhoffAverage_sub, Pi.sub_apply]
          _ ≤ eLpNorm (birkhoffAverage ℝ T₁ f n -
                μ[f | MeasurableSpace.invariants T₁]) 1 μ := hcomp
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvbirk
        (fun _ ↦ bot_le) hcontr
    have huniq := ae_eq_of_tendsto_eLpNorm_sub_eq_zero (μ := μ)
      (u := fun n ↦ birkhoffAverage ℝ T₁ g n) h1 h2
    simpa only [g] using huniq
  have hlimA : Tendsto (fun m ↦ eLpNorm (μ[birkhoffAverage ℝ T₂ f m |
        MeasurableSpace.invariants T₁] -
        μ[μ[f | MeasurableSpace.invariants T₂] | MeasurableSpace.invariants T₁]) 1 μ)
      atTop (𝓝 0) := by
    have hbj := hbirk₂ hf
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbj
      (fun _ ↦ bot_le) (fun m ↦ ?_)
    exact eLpNorm_condExp_sub_le (F := MeasurableSpace.invariants T₁)
      (integrable_birkhoffAverage hT₂ hf m) integrable_condExp
  have hlimB : Tendsto (fun m ↦ eLpNorm (μ[birkhoffAverage ℝ T₂ f m |
        MeasurableSpace.invariants T₁] -
        μ[μ[f | MeasurableSpace.invariants T₁] | MeasurableSpace.invariants T₂]) 1 μ)
      atTop (𝓝 0) := by
    have hbe := hbirk₂ (integrable_condExp (μ := μ)
      (m := MeasurableSpace.invariants T₁) (f := f))
    refine hbe.congr' (Eventually.of_forall fun m ↦ ?_)
    have hdiff : μ[birkhoffAverage ℝ T₂ f m | MeasurableSpace.invariants T₁] -
        μ[μ[f | MeasurableSpace.invariants T₁] | MeasurableSpace.invariants T₂] =ᵐ[μ]
        birkhoffAverage ℝ T₂ (μ[f | MeasurableSpace.invariants T₁]) m -
        μ[μ[f | MeasurableSpace.invariants T₁] | MeasurableSpace.invariants T₂] :=
      (hfixed m).sub (EventuallyEq.refl _ _)
    exact (eLpNorm_congr_ae hdiff).symm
  exact ae_eq_of_tendsto_eLpNorm_sub_eq_zero (μ := μ)
    (u := fun m ↦ μ[birkhoffAverage ℝ T₂ f m | MeasurableSpace.invariants T₁]) hlimA hlimB

/-- A conditional expectation along a map is fixed by the iterated conditional expectation along a
list of commuting maps containing its index. -/
private theorem condExp_iteratedCondExp_invariants_of_mem [IsProbabilityMeasure μ]
    {d : ℕ} {T : Fin d → S → S} (hT : ∀ i, MeasurePreserving (T i) μ μ)
    (hcomm : ∀ i j, Function.Commute (T i) (T j))
    (L : List (Fin d)) {f : S → ℝ} (hf : Integrable f μ) (i : Fin d) (hi : i ∈ L) :
    μ[iteratedCondExp μ (L.map fun j ↦ MeasurableSpace.invariants (T j)) f |
        MeasurableSpace.invariants (T i)] =ᵐ[μ]
      iteratedCondExp μ (L.map fun j ↦ MeasurableSpace.invariants (T j)) f := by
  induction L with
  | nil => simp at hi
  | cons j L' ih =>
      simp only [List.map_cons, iteratedCondExp, List.foldr_cons]
      rw [List.mem_cons] at hi
      rcases hi with hi_eq | hi_mem
      · rw [hi_eq]
        exact condExp_condExp_of_le (le_rfl : MeasurableSpace.invariants (T j) ≤
          MeasurableSpace.invariants (T j)) (MeasurableSpace.invariants_le (T j))
      · have hih := ih hi_mem
        have hcommute := condExp_condExp_invariants_commute_ae (hT i) (hT j) (hcomm i j)
          (integrable_iteratedCondExp (L'.map fun k ↦ MeasurableSpace.invariants (T k)) hf)
        exact hcommute.trans (condExp_congr_ae hih)

/-- A complete lattice homomorphism commutes with `limsup` of a sequence. -/
private theorem map_limsup_of_completeLatticeHom {α : Type*} [CompleteLattice α]
    (φ : CompleteLatticeHom α α) (u : ℕ → α) :
    φ (limsup u atTop) = limsup (fun n ↦ φ (u n)) atTop := by
  rw [limsup_eq_iInf_iSup_of_nat', limsup_eq_iInf_iSup_of_nat']
  simp_rw [map_iInf, _root_.map_iSup]

/-- Inductive step towards a common exactly invariant representative for a commuting finite family:
if a null measurable set is almost invariant under a finite set of maps, it has an almost-equal
measurable representative invariant under all those maps. -/
private theorem exists_measurableSet_preimage_eq_of_finset {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {T : ι → S → S} {μ : Measure S}
    (hT : ∀ i, QuasiMeasurePreserving (T i) μ μ)
    (hcomm : ∀ i j, Function.Commute (T i) (T j))
    {J : Set S} (hJ : NullMeasurableSet J μ)
    (hJpre : ∀ i ∈ s, (T i) ⁻¹' J =ᵐ[μ] J) :
    ∃ I : Set S, MeasurableSet I ∧ I =ᵐ[μ] J ∧ ∀ i ∈ s, (T i) ⁻¹' I = I := by
  induction s using Finset.induction_on with
  | empty =>
      obtain ⟨I, -, hImeas, hIJ⟩ := hJ.exists_measurable_superset_ae_eq
      exact ⟨I, hImeas, hIJ, by simp⟩
  | insert a s ha ih =>
      have hJpre_s : ∀ i ∈ s, (T i) ⁻¹' J =ᵐ[μ] J :=
        fun i hi ↦ hJpre i (Finset.mem_insert_of_mem hi)
      obtain ⟨I, hImeas, hIJ, hIinv⟩ := ih hJpre_s
      have hpreJ : (T a) ⁻¹' J =ᵐ[μ] J := hJpre a (Finset.mem_insert_self a s)
      have hpreI : (T a) ⁻¹' I =ᵐ[μ] I :=
        ((hT a).preimage_ae_eq hIJ).trans (hpreJ.trans hIJ.symm)
      let I' : Set S := limsup (fun n : ℕ ↦ (T a)^[n] ⁻¹' I) atTop
      have hI'meas : MeasurableSet I' :=
        MeasurableSet.measurableSet_limsup fun n ↦ (hT a).measurable.iterate n hImeas
      have hI'_I : I' =ᵐ[μ] I := by
        simpa only [I', Set.preimage_iterate_eq] using
          (hT a).limsup_preimage_iterate_ae_eq hpreI
      have hI'_J : I' =ᵐ[μ] J := hI'_I.trans hIJ
      have hI'inv_a : (T a) ⁻¹' I' = I' := by
        have h := CompleteLatticeHom.apply_limsup_iterate
          (CompleteLatticeHom.setPreimage (T a)) I
        simpa only [I', CompleteLatticeHom.coe_setPreimage, Set.preimage_iterate_eq] using h
      have hI'inv_j : ∀ j ∈ s, (T j) ⁻¹' I' = I' := by
        intro j hj
        have hseq : ∀ n : ℕ, (T j) ⁻¹' ((T a)^[n] ⁻¹' I) = (T a)^[n] ⁻¹' I := by
          intro n
          have hcomm_n : Function.Commute (T j) ((T a)^[n]) :=
            (hcomm j a).iterate_right n
          have hcomp_eq : ((T a)^[n] ∘ T j) = (T j ∘ (T a)^[n]) := by
            funext x
            exact (hcomm_n.eq x).symm
          calc
            (T j) ⁻¹' ((T a)^[n] ⁻¹' I) = ((T a)^[n] ∘ T j) ⁻¹' I := by
              rw [Set.preimage_comp]
            _ = (T j ∘ (T a)^[n]) ⁻¹' I := by rw [hcomp_eq]
            _ = (T a)^[n] ⁻¹' ((T j) ⁻¹' I) := by rw [Set.preimage_comp]
            _ = (T a)^[n] ⁻¹' I := by rw [hIinv j hj]
        have hmap := map_limsup_of_completeLatticeHom (CompleteLatticeHom.setPreimage (T j))
          (fun n : ℕ ↦ (T a)^[n] ⁻¹' I)
        simp only [CompleteLatticeHom.coe_setPreimage] at hmap
        calc
          (T j) ⁻¹' I' = limsup (fun n : ℕ ↦ (T j) ⁻¹' ((T a)^[n] ⁻¹' I)) atTop := hmap
          _ = limsup (fun n : ℕ ↦ (T a)^[n] ⁻¹' I) atTop := by simp only [hseq]
          _ = I' := rfl
      refine ⟨I', hI'meas, hI'_J, ?_⟩
      intro j hj
      rw [Finset.mem_insert] at hj
      rcases hj with rfl | hj
      · exact hI'inv_a
      · exact hI'inv_j j hj

/-- If a null measurable set is almost invariant under every map of a finite commuting family of
maps that preserve the `μ`-null sets, then it is almost everywhere equal to a set of the joint
invariant σ-field. -/
theorem exists_measurableSet_jointInvariants_eq_ae {ι : Type*} [Fintype ι]
    {T : ι → S → S} {μ : Measure S}
    (hT : ∀ i, QuasiMeasurePreserving (T i) μ μ)
    (hcomm : ∀ i j, Function.Commute (T i) (T j))
    {J : Set S} (hJ : NullMeasurableSet J μ)
    (hJpre : ∀ i, (T i) ⁻¹' J =ᵐ[μ] J) :
    ∃ I : Set S, MeasurableSet[MeasurableSpace.jointInvariants T] I ∧ I =ᵐ[μ] J := by
  classical
  obtain ⟨I, hImeas, hIJ, hIinv⟩ :=
    exists_measurableSet_preimage_eq_of_finset Finset.univ hT hcomm hJ
      (fun i _ ↦ hJpre i)
  refine ⟨I, ?_, hIJ⟩
  rw [measurableSet_jointInvariants_iff]
  exact ⟨hImeas, fun i ↦ hIinv i (Finset.mem_univ i)⟩

/-- A set measurable for every σ-field in a list has the same integral against an iterated
conditional expectation as against the original integrable function. -/
private theorem setIntegral_iteratedCondExp_map [IsProbabilityMeasure μ]
    {α : Type*} (F : α → MeasurableSpace S) (L : List α)
    (hF : ∀ a, F a ≤ ‹MeasurableSpace S›)
    {f : S → ℝ} (hf : Integrable f μ)
    {A : Set S} (hA : ∀ a ∈ L, MeasurableSet[F a] A) :
    ∫ x in A, iteratedCondExp μ (L.map F) f x ∂μ = ∫ x in A, f x ∂μ := by
  induction L with
  | nil => simp [iteratedCondExp]
  | cons a L' ih =>
      simp only [List.map_cons, iteratedCondExp, List.foldr_cons]
      have hinner_int : Integrable (iteratedCondExp μ (L'.map F) f) μ :=
        integrable_iteratedCondExp _ hf
      have hstep := setIntegral_condExp (μ := μ) (hF a) hinner_int
        (hA a (by simp))
      exact hstep.trans (ih fun b hb ↦ hA b (List.mem_cons_of_mem a hb))

/-- Step for [kallenberg2021], Corollary 25.13, on the state space: for a finite commuting family of
measure-preserving maps and an integrable function, the iterated conditional expectation along
the individual invariant σ-fields equals the conditional expectation along their intersection. -/
theorem iteratedCondExp_invariants_ae_eq_condExp_jointInvariants [IsProbabilityMeasure μ]
    {d : ℕ} {T : Fin d → S → S} (hT : ∀ i, MeasurePreserving (T i) μ μ)
    (hcomm : ∀ i j, Function.Commute (T i) (T j)) {f : S → ℝ} (hf : Integrable f μ) :
    iteratedCondExp μ (List.ofFn fun i ↦ MeasurableSpace.invariants (T i)) f =ᵐ[μ]
      μ[f | MeasurableSpace.jointInvariants T] := by
  let F : Fin d → MeasurableSpace S := fun i ↦ MeasurableSpace.invariants (T i)
  let L : List (Fin d) := List.ofFn id
  have hLmap : L.map F = List.ofFn F := by
    simp only [L, List.map_ofFn, Function.comp_id]
  let h : S → ℝ := iteratedCondExp μ (List.ofFn F) f
  have h_int : Integrable h μ := integrable_iteratedCondExp (List.ofFn F) hf
  have hfixed : ∀ i, μ[h | F i] =ᵐ[μ] h := by
    intro i
    have hi : i ∈ L := by
      change i ∈ List.ofFn (id : Fin d → Fin d)
      rw [List.mem_ofFn']
      exact ⟨i, rfl⟩
    have hres := condExp_iteratedCondExp_invariants_of_mem (μ := μ) hT hcomm L hf i hi
    simpa only [F, h, hLmap] using hres
  have hcomp_ae : ∀ i, h ∘ T i =ᵐ[μ] h := by
    intro i
    have hcond_meas : Measurable[MeasurableSpace.invariants (T i)] (μ[h | F i]) := by
      simpa only [F] using (stronglyMeasurable_condExp (μ := μ)
        (m := MeasurableSpace.invariants (T i)) (f := h)).measurable
    have hcomp_eq : (μ[h | F i]) ∘ T i = μ[h | F i] :=
      MeasurableSpace.comp_eq_of_measurable_invariants hcond_meas
    have hpre : (μ[h | F i]) ∘ T i =ᵐ[μ] h ∘ T i :=
      (hT i).quasiMeasurePreserving.ae_eq_comp (hfixed i)
    calc
      h ∘ T i =ᵐ[μ] (μ[h | F i]) ∘ T i := hpre.symm
      _ = μ[h | F i] := hcomp_eq
      _ =ᵐ[μ] h := hfixed i
  have hJle : MeasurableSpace.jointInvariants T ≤ ‹MeasurableSpace S› := jointInvariants_le T
  have hJle_inv : ∀ i, MeasurableSpace.jointInvariants T ≤ F i := by
    intro i
    rw [MeasurableSpace.jointInvariants]
    exact inf_le_right.trans (iInf_le _ i)
  have hh_meas_completion :
      Measurable[μ.completionWithin (MeasurableSpace.jointInvariants T) hJle] h := by
    intro B hB
    have hBpre_null : NullMeasurableSet (h ⁻¹' B) μ :=
      h_int.1.aemeasurable.nullMeasurableSet_preimage hB
    have hBpre_ae : ∀ i, (T i) ⁻¹' (h ⁻¹' B) =ᵐ[μ] h ⁻¹' B := by
      intro i
      have hpre := (hcomp_ae i).preimage B
      simpa only [Set.preimage_comp] using hpre
    obtain ⟨I, hIjoint, hIJ⟩ := exists_measurableSet_jointInvariants_eq_ae
      (T := T) (μ := μ) (fun i ↦ (hT i).quasiMeasurePreserving) hcomm hBpre_null hBpre_ae
    exact EventuallyMeasurableSet.congr hIjoint.eventuallyMeasurableSet hIJ.symm
  obtain ⟨h', hh'meas, hh'eq⟩ :=
    (μ.measurable_completionWithin_iff (MeasurableSpace.jointInvariants T) hJle h).1
      hh_meas_completion
  have hh'_int : Integrable h' μ := h_int.congr hh'eq
  have hint_eq : ∀ A : Set S, MeasurableSet[MeasurableSpace.jointInvariants T] A →
      ∫ x in A, h x ∂μ = ∫ x in A, f x ∂μ := by
    intro A hA
    have hA_F : ∀ a ∈ L, MeasurableSet[F a] A := fun a _ ↦ hJle_inv a A hA
    have hres := setIntegral_iteratedCondExp_map (μ := μ) F L
      (fun a ↦ MeasurableSpace.invariants_le (T a)) hf hA_F
    simpa only [h, hLmap] using hres
  have hcond := ae_eq_condExp_of_forall_setIntegral_eq
    (μ := μ) (m := MeasurableSpace.jointInvariants T) hJle hf
    (fun A _ _ ↦ hh'_int.integrableOn)
    (fun A hA _ ↦ ?_)
    hh'meas.aestronglyMeasurable
  · exact hh'eq.trans hcond
  · have hh'_integral : ∫ x in A, h' x ∂μ = ∫ x in A, h x ∂μ :=
      setIntegral_congr_ae (hJle A hA) (hh'eq.symm.mono fun x hx _ ↦ hx)
    exact hh'_integral.trans (hint_eq A hA)

omit [MeasurableSpace S] in
/-- The invariant σ-fields of a finite family of maps are contained in the σ-field of the space. -/
private theorem invariants_ofFn_le (mS : MeasurableSpace S) {d : ℕ} (T : Fin d → S → S) :
    ∀ 𝓖 ∈ List.ofFn (fun i : Fin d ↦ @MeasurableSpace.invariants S mS (T i)), 𝓖 ≤ mS := by
  intro 𝓖 h𝓖
  rw [List.mem_ofFn'] at h𝓖
  obtain ⟨i, rfl⟩ := h𝓖
  exact @MeasurableSpace.invariants_le S mS (T i)

section Comap

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : Ω → S} {d : ℕ} {T : Fin d → S → S}

/-- [kallenberg2021], Corollary 25.13, with the σ-field obtained by pulling back the joint
invariant σ-field of the maps. -/
theorem iteratedCondExp_ae_eq_condExp_comap_jointInvariants (hξ : Measurable ξ)
    (hT : ∀ i, MeasurePreserving (T i) (P.map ξ) (P.map ξ))
    (hcomm : ∀ i j, Function.Commute (T i) (T j)) {g : Ω → ℝ}
    (hg : Measurable[MeasurableSpace.comap ξ inferInstance] g) (hgi : Integrable g P) :
    iteratedCondExp P (List.ofFn fun i ↦ (MeasurableSpace.invariants (T i)).comap ξ) g =ᵐ[P]
      P[g | (MeasurableSpace.jointInvariants T).comap ξ] := by
  obtain ⟨f, hf_meas, hg_eq⟩ := Measurable.exists_eq_measurable_comp (f := ξ) (g := g) hg
  have hgi' : Integrable (f ∘ ξ) P := hg_eq ▸ hgi
  have hf_int : Integrable f (P.map ξ) :=
    ((hξ.measurePreserving P).integrable_comp hf_meas.aestronglyMeasurable).mp hgi'
  have hstate := iteratedCondExp_invariants_ae_eq_condExp_jointInvariants
    (μ := P.map ξ) (T := T) hT hcomm hf_int
  have hL := invariants_ofFn_le (S := S) (mS := ‹MeasurableSpace S›) (T := T)
  have hiter := iteratedCondExp_comp_measurePreserving (P' := P) (P := P.map ξ)
    (π := ξ) (hξ.measurePreserving P)
    (List.ofFn fun i ↦ MeasurableSpace.invariants (T i)) hL hf_int
  have hiter_g : iteratedCondExp P
      (List.ofFn fun i ↦ (MeasurableSpace.invariants (T i)).comap ξ) g =ᵐ[P]
      (iteratedCondExp (P.map ξ) (List.ofFn fun i ↦ MeasurableSpace.invariants (T i)) f) ∘ ξ := by
    simpa only [List.map_ofFn, Function.comp_def, hg_eq] using hiter
  have hJle : MeasurableSpace.jointInvariants T ≤ ‹MeasurableSpace S› := jointInvariants_le T
  have hcond_comp := condExp_comp_measurePreserving
    (m₁ := MeasurableSpace.jointInvariants T) (m := ‹MeasurableSpace S›)
    hJle (hξ.measurePreserving P) hf_int
  have hcond_g : P[g | (MeasurableSpace.jointInvariants T).comap ξ] =ᵐ[P]
      ((P.map ξ)[f | MeasurableSpace.jointInvariants T]) ∘ ξ := by
    simpa only [hg_eq] using hcond_comp
  have hstate_comp := ae_eq_comp hξ.aemeasurable hstate
  exact hiter_g.trans (hstate_comp.trans hcond_g.symm)

/-- [kallenberg2021], Corollary 25.13, with the intersection of the pulled-back invariant
σ-fields. -/
theorem iteratedCondExp_ae_eq_condExp_iInf (hξ : Measurable ξ)
    (hT : ∀ i, MeasurePreserving (T i) (P.map ξ) (P.map ξ))
    (hcomm : ∀ i j, Function.Commute (T i) (T j)) (hd : 0 < d) {g : Ω → ℝ}
    (hg : Measurable[MeasurableSpace.comap ξ inferInstance] g) (hgi : Integrable g P) :
    iteratedCondExp P (List.ofFn fun i ↦ (MeasurableSpace.invariants (T i)).comap ξ) g =ᵐ[P]
      P[g | ⨅ i, (MeasurableSpace.invariants (T i)).comap ξ] := by
  let H : Ω → ℝ :=
    iteratedCondExp P (List.ofFn fun i ↦ (MeasurableSpace.invariants (T i)).comap ξ) g
  have hH_int : Integrable H P := by
    simpa only [H] using integrable_iteratedCondExp (P := P)
      (L := List.ofFn fun i ↦ (MeasurableSpace.invariants (T i)).comap ξ) hgi
  have hcomap_le : ∀ i, (MeasurableSpace.invariants (T i)).comap ξ ≤ ‹MeasurableSpace Ω› := by
    intro i
    exact (MeasurableSpace.comap_mono (MeasurableSpace.invariants_le (T i))).trans hξ.comap_le
  have hint_eq : ∀ A : Set Ω, MeasurableSet[⨅ i, (MeasurableSpace.invariants (T i)).comap ξ] A →
      ∫ x in A, H x ∂P = ∫ x in A, g x ∂P := by
    intro A hA
    have hA_each : ∀ i, MeasurableSet[(MeasurableSpace.invariants (T i)).comap ξ] A :=
      (MeasurableSpace.measurableSet_iInf).mp hA
    let F : Fin d → MeasurableSpace Ω :=
      fun i ↦ (MeasurableSpace.invariants (T i)).comap ξ
    let L : List (Fin d) := List.ofFn id
    have hLmap : L.map F = List.ofFn F := by
      simp only [L, List.map_ofFn, Function.comp_id]
    have hA_F : ∀ a ∈ L, MeasurableSet[F a] A := fun a _ ↦ hA_each a
    have hres := setIntegral_iteratedCondExp_map (μ := P) F L hcomap_le hgi hA_F
    simpa only [H, F, hLmap] using hres
  have h2 := iteratedCondExp_ae_eq_condExp_comap_jointInvariants
    (T := T) hξ hT hcomm hg hgi
  have hH_aes_base : AEStronglyMeasurable[(MeasurableSpace.jointInvariants T).comap ξ] H P := by
    have hcond_aes : AEStronglyMeasurable[(MeasurableSpace.jointInvariants T).comap ξ]
        (P[g | (MeasurableSpace.jointInvariants T).comap ξ]) P :=
      (stronglyMeasurable_condExp (μ := P) (m := (MeasurableSpace.jointInvariants T).comap ξ)
        (f := g)).aestronglyMeasurable
    exact hcond_aes.congr h2.symm
  have hle_comap : (MeasurableSpace.jointInvariants T).comap ξ ≤
      ⨅ i, (MeasurableSpace.invariants (T i)).comap ξ := by
    intro A hA
    rw [MeasurableSpace.measurableSet_iInf]
    intro i
    have hjoint_le_i : MeasurableSpace.jointInvariants T ≤ MeasurableSpace.invariants (T i) := by
      rw [MeasurableSpace.jointInvariants]
      exact inf_le_right.trans (iInf_le _ i)
    exact MeasurableSpace.comap_mono hjoint_le_i A hA
  have hH_aes : AEStronglyMeasurable[⨅ i, (MeasurableSpace.invariants (T i)).comap ξ] H P :=
    hH_aes_base.mono hle_comap
  have hm : (⨅ i, (MeasurableSpace.invariants (T i)).comap ξ) ≤ ‹MeasurableSpace Ω› :=
    (iInf_le _ (⟨0, hd⟩ : Fin d)).trans (hcomap_le ⟨0, hd⟩)
  have hres := ae_eq_condExp_of_forall_setIntegral_eq
    (μ := P) (m := ⨅ i, (MeasurableSpace.invariants (T i)).comap ξ) hm hgi
    (fun A _ _ ↦ hH_int.integrableOn)
    (fun A hA _ ↦ hint_eq A hA) hH_aes
  simpa only [H] using hres

end Comap
