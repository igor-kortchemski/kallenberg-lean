/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Conditioning.Definitions

/-! # Auxiliary results ([kallenberg2021], 8.21–8.24)

Lemmas for the proofs of the statements of `Kallenberg.Conditioning.ProjectiveLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology ENNReal NNReal unitInterval

universe u v w

namespace Kallenberg.Internal.Conditioning

/-- [kallenberg2021], Theorem 8.24 (Ionescu Tulcea), with spaces indexed from `0`: the first
coordinate has law `μ₀`, and the law of the first `n + 2` coordinates is the composition of that of
the first `n + 1` with the kernel `κ n`. -/
theorem exists_measure_map_prod_eq_compProd {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel ((i : Iic n) → X i) (X (n + 1))) [∀ n, IsMarkovKernel (κ n)] :
    ∃ ρ : Measure ((n : ℕ) → X n), IsProbabilityMeasure ρ ∧ ρ.map (fun x ↦ x 0) = μ₀ ∧
      ∀ n, ρ.map (fun x ↦ (Preorder.frestrictLe n x, x (n + 1))) =
        ρ.map (Preorder.frestrictLe n) ⊗ₘ κ n := by
  refine ⟨Kernel.trajMeasure μ₀ κ, inferInstance, ?_, fun n ↦
    (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (a := n)).symm⟩
  let e := MeasurableEquiv.piUnique (fun i : Iic 0 ↦ X i)
  have heval : (fun x : (n : ℕ) → X n ↦ x 0) = e ∘ Preorder.frestrictLe 0 := by
    funext x
    rfl
  rw [heval, ← Measure.map_map e.measurable (Preorder.measurable_frestrictLe 0),
    Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
    Measure.map_map e.measurable e.symm.measurable]
  simp only [Function.comp_def, MeasurableEquiv.apply_symm_apply]
  exact Measure.map_id

set_option linter.style.haveILetI false in
/-- [kallenberg2021], Theorem 8.21 (Daniell): existence of random sequences, with spaces indexed
from `0`; the first space is arbitrary. The random elements are the coordinates. -/
theorem exists_measure_map_frestrictLe_eq {X : ℕ → Type u} [∀ n, MeasurableSpace (X n)]
    [∀ n, StandardBorelSpace (X (n + 1))] (μ : (n : ℕ) → Measure ((i : Iic n) → X i))
    [∀ n, IsProbabilityMeasure (μ n)]
    (hμ : ∀ n, (μ (n + 1)).map (Preorder.frestrictLe₂ n.le_succ) = μ n) :
    ∃ ρ : Measure ((n : ℕ) → X n), IsProbabilityMeasure ρ ∧
      ∀ n, ρ.map (Preorder.frestrictLe n) = μ n := by
  letI nonemptyXSucc : ∀ n, Nonempty (X (n + 1)) := fun n ↦
    nonempty_of_isProbabilityMeasure
      ((μ (n + 1)).map (fun x ↦ x ⟨n + 1, by simp⟩))
  let e (n : ℕ) : ((i : Iic n) → X i) × X (n + 1) ≃ᵐ ((i : Iic (n + 1)) → X i) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (MeasurableEquiv.piSingleton n)).trans
      (MeasurableEquiv.IicProdIoc n.le_succ)
  let ν (n : ℕ) : Measure (((i : Iic n) → X i) × X (n + 1)) := (μ (n + 1)).map (e n).symm
  let κ (n : ℕ) : Kernel ((i : Iic n) → X i) (X (n + 1)) := (ν n).condKernel
  have hνfst (n : ℕ) : (ν n).fst = μ n := by
    have hfst : Prod.fst ∘ (e n).symm = Preorder.frestrictLe₂ n.le_succ := by
      rfl
    simp only [ν]
    rw [Measure.fst, Measure.map_map measurable_fst (e n).symm.measurable, hfst, hμ n]
  have hcomp (n : ℕ) : μ n ⊗ₘ κ n = ν n := by
    rw [← hνfst n]
    exact Measure.IsCondKernel.disintegrate
  obtain ⟨ρ, hρprob, hρzero, hρκ⟩ :=
    exists_measure_map_prod_eq_compProd ((μ 0).map (MeasurableEquiv.piUnique _)) κ
  refine ⟨ρ, hρprob, ?_⟩
  intro n
  induction n with
  | zero =>
      let e₀ := MeasurableEquiv.piUnique (fun i : Iic 0 ↦ X i)
      have hrestrict : Preorder.frestrictLe (π := X) 0 = e₀.symm ∘ (fun x : (n : ℕ) → X n ↦ x 0) := by
        funext x i
        rcases i with ⟨i, hi⟩
        have hi0 : i = 0 := by simpa using hi
        subst i
        rfl
      rw [hrestrict, ← Measure.map_map e₀.symm.measurable (measurable_pi_apply 0), hρzero,
        Measure.map_map e₀.symm.measurable e₀.measurable]
      simp only [Function.comp_def, MeasurableEquiv.symm_apply_apply]
      exact Measure.map_id
  | succ n ih =>
      have hpair : ρ.map (fun x ↦ (Preorder.frestrictLe n x, x (n + 1))) = ν n := by
        rw [hρκ n, ih, hcomp n]
      have he : Preorder.frestrictLe (π := X) (n + 1) =
          e n ∘ (fun x ↦ (Preorder.frestrictLe n x, x (n + 1))) := by
        funext x
        exact ((e n).apply_symm_apply (Preorder.frestrictLe (n + 1) x)).symm
      rw [he, ← Measure.map_map (e n).measurable
        ((Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))), hpair]
      simp only [ν]
      rw [Measure.map_map (e n).measurable (e n).symm.measurable]
      simp only [Function.comp_def, MeasurableEquiv.apply_symm_apply]
      exact Measure.map_id

set_option linter.style.haveILetI false in
/-- [kallenberg2021], Corollary 8.22: projective limits on a given space `S`. -/
theorem exists_measure_map_eq_of_section {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] [∀ n, StandardBorelSpace (X n)]
    {π : (n : ℕ) → S → X n} (hπ : ∀ n, Measurable (π n)) {ρ : ∀ {k n : ℕ}, k ≤ n → X n → X k}
    (hρ : ∀ {k n : ℕ} (hkn : k ≤ n), Measurable (ρ hkn))
    (hcomp : ∀ {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n),
      ρ (hkm.trans hmn) = ρ hkm ∘ ρ hmn)
    {h : {s : (n : ℕ) → X n // ∀ {k n : ℕ} (hkn : k ≤ n), ρ hkn (s n) = s k} → S}
    (hh : Measurable h) (hsection : ∀ s n, π n (h s) = s.1 n) (μ : (n : ℕ) → Measure (X n))
    [∀ n, IsProbabilityMeasure (μ n)] (hμ : ∀ {k n : ℕ} (hkn : k ≤ n), (μ n).map (ρ hkn) = μ k) :
    ∃ ν : Measure S, IsProbabilityMeasure ν ∧ ∀ n, ν.map (π n) = μ n := by
  let f (n : ℕ) : X n → ((i : Iic n) → X i) := fun x i ↦ ρ (Finset.mem_Iic.1 i.2) x
  have hf (n : ℕ) : Measurable (f n) := measurable_pi_iff.2 fun i ↦ hρ (Finset.mem_Iic.1 i.2)
  let laws (n : ℕ) : Measure ((i : Iic n) → X i) := (μ n).map (f n)
  have hproj (n : ℕ) : (laws (n + 1)).map (Preorder.frestrictLe₂ n.le_succ) = laws n := by
    simp only [laws]
    rw [Measure.map_map (Preorder.measurable_frestrictLe₂ n.le_succ) (hf (n + 1)),
      ← hμ n.le_succ, Measure.map_map (hf n) (hρ n.le_succ)]
    congr 1
    funext x i
    exact congrFun (hcomp (Finset.mem_Iic.1 i.2) n.le_succ) x
  obtain ⟨seqMeasure, hseqMeasureprob, hseqMeasuremarg⟩ := exists_measure_map_frestrictLe_eq laws hproj
  letI instSeqMeasure : IsProbabilityMeasure seqMeasure := hseqMeasureprob
  have hcoord (n : ℕ) : seqMeasure.map (fun s ↦ s n) = μ n := by
    have heval : (fun z : (i : Iic n) → X i ↦ z (⟨n, by simp⟩ : Iic n)) ∘ Preorder.frestrictLe n =
        (fun s : (n : ℕ) → X n ↦ s n) := by
      rfl
    rw [← heval, ← Measure.map_map (measurable_pi_apply ⟨n, by simp⟩)
      (Preorder.measurable_frestrictLe n), hseqMeasuremarg n]
    simp only [laws]
    rw [Measure.map_map (measurable_pi_apply ⟨n, by simp⟩) (hf n)]
    exact hμ (le_rfl : n ≤ n)
  let C : Set ((n : ℕ) → X n) :=
    {s | ∀ {k n : ℕ} (hkn : k ≤ n), ρ hkn (s n) = s k}
  have hC : MeasurableSet C := by
    rw [show C = ⋂ k, ⋂ n, ⋂ hkn : k ≤ n, {s | ρ hkn (s n) = s k} by
      ext s
      simp only [C, Set.mem_ofPred_eq, Set.mem_iInter]]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun hkn ↦ measurableSet_eq_fun
        ((hρ hkn).comp (measurable_pi_apply n)) (measurable_pi_apply k)
  have heq (k n : ℕ) (hkn : k ≤ n) : ∀ᵐ s ∂seqMeasure, ρ hkn (s n) = s k := by
    let F : ((n : ℕ) → X n) → X k × X k := fun s ↦ (ρ hkn (s n), s k)
    let G : ((i : Iic n) → X i) → X k × X k := fun z ↦
      (ρ hkn (z (⟨n, by simp⟩ : Iic n)), z (⟨k, Finset.mem_Iic.2 hkn⟩ : Iic n))
    have hG : Measurable G := ((hρ hkn).comp (measurable_pi_apply (⟨n, by simp⟩ : Iic n))).prodMk
      (measurable_pi_apply (⟨k, Finset.mem_Iic.2 hkn⟩ : Iic n))
    have hF : Measurable F := hG.comp (Preorder.measurable_frestrictLe n)
    have hFmap : seqMeasure.map F = (μ n).map (fun x ↦ (ρ hkn x, ρ hkn x)) := by
      rw [show F = G ∘ Preorder.frestrictLe n from rfl,
        ← Measure.map_map hG (Preorder.measurable_frestrictLe n), hseqMeasuremarg n]
      simp only [laws]
      rw [Measure.map_map hG (hf n)]
      congr 1
      funext x
      have hc := congrFun (hcomp hkn (le_rfl : n ≤ n)) x
      simp only [Function.comp_apply] at hc ⊢
      change (ρ hkn (ρ (le_rfl : n ≤ n) x), ρ hkn x) = (ρ hkn x, ρ hkn x)
      rw [← hc]
    have hdiag : MeasurableSet {p : X k × X k | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    apply (ae_map_iff hF.aemeasurable hdiag).1
    rw [hFmap]
    exact (ae_map_iff ((hρ hkn).prodMk (hρ hkn)).aemeasurable hdiag).2
      (ae_of_all _ fun x ↦ rfl)
  have hCae : ∀ᵐ s ∂seqMeasure, s ∈ C := by
    change ∀ᵐ s ∂seqMeasure, ∀ {k n : ℕ} (hkn : k ≤ n), ρ hkn (s n) = s k
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    exact heq k n
  let τ : Measure C := seqMeasure.comap Subtype.val
  have hrange : ∀ᵐ s ∂seqMeasure, s ∈ Set.range (Subtype.val : C → (n : ℕ) → X n) := by
    simpa only [Subtype.range_val] using hCae
  letI instTau : IsProbabilityMeasure τ :=
    (MeasurableEmbedding.subtype_coe hC).isProbabilityMeasure_comap hrange
  have hτmap : τ.map Subtype.val = seqMeasure := by
    simp only [τ]
    rw [map_comap_subtype_coe hC, Measure.restrict_eq_self_of_ae_mem hCae]
  refine ⟨τ.map h, inferInstance, fun n ↦ ?_⟩
  rw [Measure.map_map (hπ n) hh]
  have hfun : π n ∘ h = (fun s : (n : ℕ) → X n ↦ s n) ∘ Subtype.val := by
    funext s
    exact hsection s n
  rw [hfun, ← Measure.map_map (measurable_pi_apply n) measurable_subtype_coe]
  exact (congrArg (Measure.map (fun s : (n : ℕ) → X n ↦ s n)) hτmap).trans (hcoord n)

set_option linter.style.haveILetI false in
/-- A projective family of probability measures indexed by a countable type has a projective
limit. -/
private theorem exists_isProjectiveLimit_of_countable {ι : Type v} {X : ι → Type w}
    [∀ t, MeasurableSpace (X t)] [∀ t, StandardBorelSpace (X t)] [Countable ι]
    (μ : (J : Finset ι) → Measure ((t : J) → X t)) [∀ J, IsProbabilityMeasure (μ J)]
    (hμ : IsProjectiveMeasureFamily μ) :
    ∃ ρ : Measure ((t : ι) → X t), IsProbabilityMeasure ρ ∧ IsProjectiveLimit ρ μ := by
  classical
  cases finite_or_infinite ι with
  | inl hfin =>
      letI instFintype := Fintype.ofFinite ι
      let e : (@Finset.univ ι _ : Finset ι) ≃ ι :=
        { toFun := fun i ↦ i.1
          invFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let E := MeasurableEquiv.piCongrLeft X e
      refine ⟨(μ Finset.univ).map E, inferInstance, ?_⟩
      show IsProjectiveLimit ((μ Finset.univ).map E) μ
      intro K
      rw [hμ Finset.univ K (Finset.subset_univ K)]
      simp only [E]
      rw [Measure.map_map (measurable_restrict K) E.measurable]
      congr 1
  | inr hinf =>
      obtain ⟨e⟩ := (nonempty_equiv_of_countable : Nonempty (ℕ ≃ ι))
      let J (n : ℕ) : Finset ι := (Iic n).map e.toEmbedding
      let E (n : ℕ) : ((i : Iic n) → X (e i)) ≃ᵐ ((j : J n) → X j) :=
        MeasurableEquiv.piCongrLeft (fun j : J n ↦ X j) (Finset.equivMap e.toEmbedding (Iic n))
      let μseq (n : ℕ) : Measure ((i : Iic n) → X (e i)) := (μ (J n)).map (E n).symm
      have hJ (n : ℕ) : J n ⊆ J (n + 1) := by
        exact Finset.map_subset_map.2 (Iic_subset_Iic.2 n.le_succ)
      have hproj (n : ℕ) :
          (μseq (n + 1)).map (Preorder.frestrictLe₂ (π := fun n : ℕ ↦ X (e n)) n.le_succ) = μseq n := by
        simp only [μseq]
        rw [Measure.map_map (μ := μ (J (n + 1))) (f := (E (n + 1)).symm)
          (g := Preorder.frestrictLe₂ (π := fun n : ℕ ↦ X (e n)) n.le_succ)
          (Preorder.measurable_frestrictLe₂ n.le_succ) (E (n + 1)).symm.measurable,
          hμ (J (n + 1)) (J n) (hJ n),
          Measure.map_map (E n).symm.measurable (Finset.measurable_restrict₂ (hJ n))]
        congr 1
      obtain ⟨ρseq, hρseqprob, hρseq⟩ := exists_measure_map_frestrictLe_eq (X := fun n : ℕ ↦ X (e n)) μseq hproj
      let Etot := MeasurableEquiv.piCongrLeft X e
      let ρ : Measure ((t : ι) → X t) := ρseq.map Etot
      have hinterval (n : ℕ) : ρ.map (J n).restrict = μ (J n) := by
        have hfun : (J n).restrict ∘ Etot = E n ∘ Preorder.frestrictLe n := by
          funext x j
          rcases j with ⟨j, hj⟩
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
          change (J n).restrict (Etot x) ⟨e i, hj⟩ = E n ((Iic n).restrict x) ⟨e i, hj⟩
          calc
            (J n).restrict (Etot x) ⟨e i, hj⟩ = x i := MeasurableEquiv.piCongrLeft_apply_apply e x i
            _ = E n ((Iic n).restrict x) ⟨e i, hj⟩ :=
              (MeasurableEquiv.piCongrLeft_apply_apply (β := fun j : J n ↦ X j)
                (Finset.equivMap e.toEmbedding (Iic n))
                ((Iic n).restrict x) ⟨i, hi⟩).symm
        simp only [ρ]
        rw [Measure.map_map (measurable_restrict (J n)) Etot.measurable, hfun,
          ← Measure.map_map (E n).measurable (Preorder.measurable_frestrictLe n), hρseq n]
        simp only [μseq]
        rw [Measure.map_map (E n).measurable (E n).symm.measurable]
        simp only [Function.comp_def, MeasurableEquiv.apply_symm_apply]
        exact Measure.map_id
      refine ⟨ρ, ?_, fun K ↦ ?_⟩
      · exact (show IsProjectiveLimit ρ μ from fun K ↦ by
          let N := K.sup e.symm
          have hIN : K ⊆ J N := by
            intro i hi
            apply Finset.mem_map.2
            refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
            exact Finset.mem_Iic.2 (Finset.le_sup (f := e.symm) hi)
          rw [hμ (J N) K hIN, ← hinterval N,
            Measure.map_map (Finset.measurable_restrict₂ hIN) (measurable_restrict (J N))]
          congr 1) |>.isProbabilityMeasure
      · let N := K.sup e.symm
        have hIN : K ⊆ J N := by
          intro i hi
          apply Finset.mem_map.2
          refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
          exact Finset.mem_Iic.2 (Finset.le_sup (f := e.symm) hi)
        rw [hμ (J N) K hIN, ← hinterval N,
          Measure.map_map (Finset.measurable_restrict₂ hIN) (measurable_restrict (J N))]
        congr 1

set_option linter.style.haveILetI false in
/-- The additive content of a projective family of probability measures tends to zero along a
decreasing sequence of measurable cylinders with empty intersection. -/
private theorem projectiveFamilyContent_tendsto_zero {ι : Type v} {X : ι → Type w}
    [∀ t, MeasurableSpace (X t)] [∀ t, StandardBorelSpace (X t)]
    (μ : (J : Finset ι) → Measure ((t : J) → X t)) [∀ J, IsProbabilityMeasure (μ J)]
    (hμ : IsProjectiveMeasureFamily μ) {A : ℕ → Set ((t : ι) → X t)}
    (A_mem : ∀ n, A n ∈ measurableCylinders X) (A_anti : Antitone A) (A_inter : ⋂ n, A n = ∅) :
    Tendsto (fun n ↦ projectiveFamilyContent hμ (A n)) atTop (𝓝 0) := by
  classical
  have hnonempty (t : ι) : Nonempty (X t) :=
    nonempty_of_isProbabilityMeasure ((μ {t}).map (fun x ↦ x ⟨t, by simp⟩))
  have A_cyl n : ∃ s S, MeasurableSet S ∧ A n = cylinder s S :=
    (mem_measurableCylinders _).1 (A_mem n)
  choose s S mS A_eq using A_cyl
  let u := ⋃ n, (s n : Set ι)
  let t n : Finset u := (s n).preimage Subtype.val Subtype.val_injective.injOn
  let emb : u ↪ ι := Function.Embedding.subtype _
  let Y : u → Type w := fun j ↦ X j
  let F (K : Finset u) : Finset ι := K.map emb
  let E (K : Finset u) : ((j : K) → Y j) ≃ᵐ ((i : F K) → X i) :=
    MeasurableEquiv.piCongrLeft (fun i : F K ↦ X i) (Finset.equivMap emb K)
  let μu (K : Finset u) : Measure ((j : K) → Y j) := (μ (F K)).map (E K).symm
  have hF {K L : Finset u} (hKL : K ⊆ L) : F K ⊆ F L := Finset.map_subset_map.2 hKL
  have hμu : IsProjectiveMeasureFamily (α := Y) μu := by
    intro K L hKL
    simp only [μu]
    rw [hμ (F K) (F L) (hF hKL),
      Measure.map_map (E L).symm.measurable (Finset.measurable_restrict₂ (hF hKL))]
    have hmap : Measure.map (Finset.restrict₂ hKL) (Measure.map (E K).symm (μ (F K))) =
        Measure.map ((Finset.restrict₂ hKL : ((j : K) → Y j) → ((j : L) → Y j)) ∘
        ((E K).symm : ((i : F K) → X i) → ((j : K) → Y j))) (μ (F K)) := by
      apply Measure.map_map
      · exact Finset.measurable_restrict₂ hKL
      · exact (E K).symm.measurable
    rw [hmap]
    congr 1
  have count_u : Countable u := Set.countable_iUnion (fun n ↦ (s n).countable_toSet)
  letI instCountableU : Countable u := count_u
  obtain ⟨ρu, hρuprob, hρu⟩ := exists_isProjectiveLimit_of_countable (X := Y) μu hμu
  letI instRhoU : IsProbabilityMeasure ρu := hρuprob
  have hmap (n : ℕ) : F (t n) = s n := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
      exact Finset.mem_preimage.1 hj
    · intro hi
      apply Finset.mem_map.2
      refine ⟨⟨i, Set.mem_iUnion.2 ⟨n, hi⟩⟩, Finset.mem_preimage.2 hi, rfl⟩
  let r (n : ℕ) : Finset ι := F (t n)
  let R (n : ℕ) : Set ((i : r n) → X i) :=
    @Eq.rec (Finset ι) (s n) (fun K _ ↦ Set ((i : K) → X i)) (S n) (F (t n)) (hmap n).symm
  have A_eq' (n : ℕ) : A n = cylinder (r n) (R n) :=
    @Eq.rec (Finset ι) (s n)
      (fun K hK ↦ A n = cylinder K
        (@Eq.rec (Finset ι) (s n) (fun L _ ↦ Set ((i : L) → X i)) (S n) K hK))
      (A_eq n) (F (t n)) (hmap n).symm
  have mR (n : ℕ) : MeasurableSet (R n) :=
    @Eq.rec (Finset ι) (s n)
      (fun K hK ↦ MeasurableSet
        (@Eq.rec (Finset ι) (s n) (fun L _ ↦ Set ((i : L) → X i)) (S n) K hK))
      (mS n) (F (t n)) (hmap n).symm
  let f : ((j : u) → X j) → ((i : ι) → X i) :=
    fun x i ↦ if hi : i ∈ u then x ⟨i, hi⟩ else @Classical.ofNonempty (X i) (hnonempty i)
  let aux n : t n ≃ r n := Finset.equivMap emb (t n)
  let g n := MeasurableEquiv.piCongrLeft (fun i : r n ↦ X i) (aux n)
  have r_comp_f n : (r n).restrict ∘ f = (g n) ∘ (t n).restrict := by
    funext x i
    rcases i with ⟨i, hi⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    change (r n).restrict (f x) ((aux n) ⟨j, hj⟩) = g n ((t n).restrict x) ((aux n) ⟨j, hj⟩)
    rw [MeasurableEquiv.piCongrLeft_apply_apply (β := fun i : r n ↦ X i) (aux n)
      ((t n).restrict x) ⟨j, hj⟩]
    change f x j.1 = x j
    simp only [f]
    rw [dite_eq_left j.2]
  let B n := f ⁻¹' (A n)
  let T n := (g n) ⁻¹' (R n)
  have B_eq n : B n = cylinder (t n) (T n) := by
    simp_rw [B, A_eq', cylinder, ← Set.preimage_comp, r_comp_f]
    rfl
  have mT n : MeasurableSet (T n) := (mR n).preimage (g n).measurable
  have mB n : MeasurableSet (B n) := by
    rw [B_eq n]
    exact (mT n).cylinder
  have B_anti : Antitone B := fun m n hmn ↦ Set.preimage_mono (A_anti hmn)
  have B_inter : ⋂ n, B n = ∅ := by
    simp_rw [B, ← Set.preimage_iInter, A_inter, Set.preimage_empty]
  have hval_u (n : ℕ) : μu (t n) (T n) = μ (r n) (R n) := by
    simp only [μu, r]
    rw [Measure.map_apply (E (t n)).symm.measurable (mT n)]
    apply congrArg (μ (r n))
    ext x
    let E0 := MeasurableEquiv.piCongrLeft (fun i : F (t n) ↦ X i) (Finset.equivMap emb (t n))
    change E0 (E0.symm x) ∈ R n ↔ x ∈ R n
    rw [E0.apply_symm_apply]
  have hval (n : ℕ) : projectiveFamilyContent hμ (A n) = ρu (B n) := by
    rw [A_eq' n, projectiveFamilyContent_cylinder hμ (mR n), B_eq n,
      hρu.measure_cylinder (t n) (mT n), hval_u n]
  simp_rw [hval]
  convert! tendsto_measure_iInter_atTop (fun n ↦ (mB n).nullMeasurableSet) B_anti
    ⟨0, measure_ne_top _ _⟩
  · rw [B_inter, measure_empty]
  · infer_instance

/-- [kallenberg2021], Theorem 8.23 (Kolmogorov): existence of processes with given
finite-dimensional laws in Borel spaces, for any index set. The process is the coordinate process.
-/
theorem exists_isProjectiveLimit {T : Type*} {X : T → Type*} [∀ t, MeasurableSpace (X t)]
    [∀ t, StandardBorelSpace (X t)] (μ : (J : Finset T) → Measure ((t : J) → X t))
    [∀ J, IsProbabilityMeasure (μ J)] (hμ : IsProjectiveMeasureFamily μ) :
    ∃ ρ : Measure ((t : T) → X t), IsProbabilityMeasure ρ ∧ IsProjectiveLimit ρ μ := by
  have hsig : (projectiveFamilyContent hμ).IsSigmaSubadditive := by
    refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum isSetRing_measurableCylinders
      (fun f hf hf_union hf_disj ↦ ?_)
    exact addContent_iUnion_eq_sum_of_tendsto_zero isSetRing_measurableCylinders
      (projectiveFamilyContent hμ) (fun _ _ ↦ projectiveFamilyContent_ne_top hμ)
      (fun _ ↦ projectiveFamilyContent_tendsto_zero μ hμ) hf hf_union hf_disj
  let ρ : Measure ((t : T) → X t) := (projectiveFamilyContent hμ).measure
    isSetSemiring_measurableCylinders generateFrom_measurableCylinders.ge hsig
  have hlim : IsProjectiveLimit ρ μ := by
    intro K
    ext V hV
    rw [Measure.map_apply (measurable_restrict K) hV]
    simp only [ρ]
    rw [← cylinder]
    rw [AddContent.measure_eq (projectiveFamilyContent hμ) isSetSemiring_measurableCylinders
      generateFrom_measurableCylinders.symm hsig (cylinder_mem_measurableCylinders K V hV)]
    exact projectiveFamilyContent_cylinder hμ hV
  exact ⟨ρ, hlim.isProbabilityMeasure, hlim⟩

end Kallenberg.Internal.Conditioning
