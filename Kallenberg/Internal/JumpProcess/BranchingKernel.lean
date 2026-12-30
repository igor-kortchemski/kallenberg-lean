/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.Internal.Markov.Coupling

/-! # Auxiliary results: the definition of Bienaymé processes

Lemmas for the proofs of the statements of `Kallenberg.JumpProcess.Bienayme`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.Markov
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.JumpProcess

/-! ### Convolution powers on `ℕ` -/

section ConvPower

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
/-- The value of `bienaymeKernel` is a convolution power. -/
theorem bienaymeKernel_apply (j : ℕ) : bienaymeKernel ν j = ν.convPower j := rfl

/-- The convolution powers of a probability measure on `ℕ` are probability measures. -/
private theorem isProbabilityMeasure_convPower_nat (ν : Measure ℕ) [IsProbabilityMeasure ν] (j : ℕ) :
    IsProbabilityMeasure (ν.convPower j) :=
  (isMarkovKernel_bienaymeKernel ν).isProbabilityMeasure j

/-- Convolution powers turn sums of exponents into convolutions. -/
theorem convPower_add_nat (a b : ℕ) :
    ν.convPower (a + b) = (ν.convPower a).conv (ν.convPower b) := by
  have h := isProbabilityMeasure_convPower_nat ν
  induction b with
  | zero => exact (Measure.conv_dirac_zero (ν.convPower a)).symm
  | succ b ih =>
    change (ν.convPower (a + b)).conv ν = (ν.convPower a).conv ((ν.convPower b).conv ν)
    rw [ih, Measure.conv_assoc]

omit [IsProbabilityMeasure ν] in
/-- The first convolution power is the measure itself. -/
theorem convPower_one_nat : ν.convPower 1 = ν :=
  Measure.dirac_zero_conv ν

omit [IsProbabilityMeasure ν] in
/-- The law of a finite sum of independent variables of law `ν` is a convolution power of `ν`. -/
theorem map_finsetSum_eq_convPower {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ι → Ω → ℕ} (hξ : ∀ i, AEMeasurable (ξ i) P)
    (hlaw : ∀ i, P.map (ξ i) = ν) (hind : iIndepFun ξ P) (s : Finset ι) :
    P.map (fun ω ↦ ∑ i ∈ s, ξ i ω) = ν.convPower s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Measure.map_const, measure_univ, one_smul]
    rfl
  | insert i s hi ih =>
    have h1 : (fun ω ↦ ∑ k ∈ insert i s, ξ k ω) = (∑ k ∈ s, ξ k) + ξ i := by
      ext ω
      rw [Finset.sum_insert hi, add_comm, Pi.add_apply, Finset.sum_apply]
    have h2 : (∑ k ∈ s, ξ k) = fun ω ↦ ∑ k ∈ s, ξ k ω := by
      ext ω
      rw [Finset.sum_apply]
    have h3 : AEMeasurable (∑ k ∈ s, ξ k) P := Finset.aemeasurable_sum s fun k _ ↦ hξ k
    rw [h1, (hind.indepFun_finsetSum_of_notMem₀ hξ hi).map_add_eq_map_conv_map₀ h3 (hξ i), hlaw, h2, ih,
      Finset.card_insert_of_notMem hi]
    rfl

end ConvPower

/-! ### Sums of independent chains -/

section Branching

variable {κ : Kernel ℕ ℕ} [IsMarkovKernel κ]

/-- If `κ (a + b) = κ a * κ b`, the sum of two independent chains started from `a` and `b` is a
chain started from `a + b`. -/
theorem pathKernel_add (h : ∀ a b, κ (a + b) = (κ a).conv (κ b)) (a b : ℕ) :
    κ.pathKernel (a + b) =
      ((κ.pathKernel a).prod (κ.pathKernel b)).map fun p n ↦ p.1 n + p.2 n := by
  let P := (κ.pathKernel a).prod (κ.pathKernel b)
  let X : ℕ → (ℕ → ℕ) × (ℕ → ℕ) → ℕ := fun n p ↦ p.1 n
  let Y : ℕ → (ℕ → ℕ) × (ℕ → ℕ) → ℕ := fun n p ↦ p.2 n
  have hX (n : ℕ) : Measurable (X n) := (measurable_pi_apply n).comp measurable_fst
  have hY (n : ℕ) : Measurable (Y n) := (measurable_pi_apply n).comp measurable_snd
  have hPX : P.map (fun p n ↦ X n p) = κ.pathKernel a := by
    change P.map Prod.fst = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hPY : P.map (fun p n ↦ Y n p) = κ.pathKernel b := by
    change P.map Prod.snd = _
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hXκ := hasTransitionKernels_induced_of_map (P := P) hX
    (hPX.symm ▸ (isPathLaw_pathKernel κ a).hasTransitionKernels)
  have hYκ := hasTransitionKernels_induced_of_map (P := P) hY
    (hPY.symm ▸ (isPathLaw_pathKernel κ b).hasTransitionKernels)
  have hXY : IndepFun (fun p n ↦ X n p) (fun p n ↦ Y n p) P :=
    indepFun_prod measurable_id measurable_id
  obtain ⟨had, hstep⟩ := (hasTransitionKernels_pow_iff (κ ∥ₖ κ)).1
    (hasTransitionKernels_prodMk_parallelComp hX hY hXκ hYκ hXY)
  have hadd : Measurable fun q : ℕ × ℕ ↦ q.1 + q.2 := measurable_add
  -- the sum is a chain with kernel `κ`, for the filtration of the pair
  have hZ : HasTransitionKernels (fun n p ↦ X n p + Y n p)
      (Filtration.induced (fun n ω ↦ (X n ω, Y n ω)) fun n ↦ (hX n).prodMk (hY n))
      (fun s t ↦ κ ^ (t - s)) P := by
    refine (hasTransitionKernels_pow_iff κ).2 ⟨fun n ↦ hadd.comp (had n), fun n B hB ↦ ?_⟩
    refine (hstep n _ (hadd hB)).trans (ae_of_all _ fun p ↦ ?_)
    change ((κ ∥ₖ κ) (X n p, Y n p)).real _ = (κ (X n p + Y n p)).real B
    rw [h, Kernel.parallelComp_apply, measureReal_def, measureReal_def, Measure.conv,
      Measure.map_apply hadd hB]
  have h0 : P.map (fun p ↦ X 0 p + Y 0 p) = Measure.dirac (a + b) := by
    have hX0 : ∀ᵐ p ∂P, X 0 p = a :=
      Measure.quasiMeasurePreserving_fst.ae (ae_pathKernel_zero (measurableSet_singleton a))
    have hY0 : ∀ᵐ p ∂P, Y 0 p = b :=
      Measure.quasiMeasurePreserving_snd.ae (ae_pathKernel_zero (measurableSet_singleton b))
    have hc : (fun p ↦ X 0 p + Y 0 p) =ᵐ[P] fun _ ↦ a + b := by
      filter_upwards [hX0, hY0] with p h1 h2
      rw [h1, h2]
    rw [Measure.map_congr hc, Measure.map_const, measure_univ, one_smul]
  have hpath := map_path_eq_bind_pathKernel hZ
  rw [h0, Measure.dirac_bind (Kernel.measurable _)] at hpath
  exact hpath.symm

/-- If `κ 0` is the Dirac mass at `0`, the chain started from `0` stays at `0`. -/
theorem pathKernel_zero_eq_dirac (h : κ 0 = Measure.dirac 0) :
    κ.pathKernel 0 = Measure.dirac fun _ ↦ 0 := by
  let P : Measure Unit := Measure.dirac ()
  have hX : HasTransitionKernels (fun (_ : ℕ) (_ : Unit) ↦ (0 : ℕ)) (⊥ : Filtration ℕ inferInstance)
      (fun s t ↦ κ ^ (t - s)) P := by
    refine (hasTransitionKernels_pow_iff κ).2 ⟨fun n ↦ measurable_const, fun n B hB ↦ ?_⟩
    have hc : (((fun _ : Unit ↦ (0 : ℕ)) ⁻¹' B).indicator fun _ ↦ (1 : ℝ)) =
        fun _ ↦ (κ 0).real B := by
      ext x
      rw [h, measureReal_def, Measure.dirac_apply' _ hB]
      by_cases h0 : 0 ∈ B <;> simp [h0]
    rw [hc, condExp_const ((⊥ : Filtration ℕ _).le n)]
  have hpath := map_path_eq_bind_pathKernel hX
  rw [Measure.map_const, Measure.map_const, measure_univ, one_smul, one_smul,
    Measure.dirac_bind (Kernel.measurable _)] at hpath
  exact hpath.symm

/-- [kallenberg2021], before Theorem 13.14, as a check of `bienaymeKernel`: the branching property
characterizes these kernels. A probability kernel `κ` on `ℕ` is `bienaymeKernel` of its offspring
law `κ 1` iff, for every `j`, the chain started at `j` has the law, on the space of sequences, of
the sum of `j` independent copies of the chain started at `1`. -/
theorem eq_bienaymeKernel_iff_branching (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] :
    κ = bienaymeKernel (κ 1) ↔
      ∀ j : ℕ, κ.pathKernel j =
        (Measure.pi fun _ : Fin j ↦ κ.pathKernel 1).map fun (x : Fin j → ℕ → ℕ) (n : ℕ) ↦ ∑ i, x i n := by
  constructor
  · intro h j
    have hκ (j : ℕ) : κ j = (κ 1).convPower j := congrArg (fun η : Kernel ℕ ℕ ↦ η j) h
    have hadd (a b : ℕ) : κ (a + b) = (κ a).conv (κ b) := by
      rw [hκ (a + b), hκ a, hκ b, convPower_add_nat]
    induction j with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Measure.map_const, measure_univ, one_smul]
      exact pathKernel_zero_eq_dirac (hκ 0)
    | succ j ih =>
      have hsum (k : ℕ) : Measurable fun (x : Fin k → ℕ → ℕ) (n : ℕ) ↦ ∑ i, x i n := by fun_prop
      have hp : Measurable fun (p : (ℕ → ℕ) × (ℕ → ℕ)) (n : ℕ) ↦ p.1 n + p.2 n := by fun_prop
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (j + 1) ↦ κ.pathKernel 1) 0
      rw [add_comm j 1, pathKernel_add hadd, ih, add_comm 1 j]
      have h1 : (κ.pathKernel 1).prod ((Measure.pi fun _ : Fin j ↦ κ.pathKernel 1).map
          fun (x : Fin j → ℕ → ℕ) (n : ℕ) ↦ ∑ i, x i n) =
          ((κ.pathKernel 1).prod (Measure.pi fun _ : Fin j ↦ κ.pathKernel 1)).map
            (Prod.map id fun (x : Fin j → ℕ → ℕ) (n : ℕ) ↦ ∑ i, x i n) := by
        rw [← Measure.map_prod_map _ _ measurable_id (hsum j), Measure.map_id]
      rw [h1, Measure.map_map hp (measurable_id.prodMap (hsum j)), ← hmp.map_eq,
        Measure.map_map (hp.comp (measurable_id.prodMap (hsum j))) hmp.measurable]
      congr 1
      ext x n
      exact (Fin.sum_univ_succ fun i ↦ x i n).symm
  · intro h
    ext j : 1
    have h1 (j : ℕ) : (κ.pathKernel j).map (fun w ↦ w 1) = κ j := by
      rw [map_eval_pathKernel, pow_one]
    have hsum : Measurable fun (x : Fin j → ℕ → ℕ) (n : ℕ) ↦ ∑ i, x i n := by fun_prop
    have hind : iIndepFun (fun (i : Fin j) (x : Fin j → ℕ → ℕ) ↦ x i 1)
        (Measure.pi fun _ : Fin j ↦ κ.pathKernel 1) :=
      iIndepFun_pi (X := fun (_ : Fin j) (w : ℕ → ℕ) ↦ w 1) fun _ ↦ (measurable_pi_apply 1).aemeasurable
    have hlaw (i : Fin j) : (Measure.pi fun _ : Fin j ↦ κ.pathKernel 1).map (fun x ↦ x i 1) = κ 1 := by
      have h2 := congrArg (Measure.map fun w : ℕ → ℕ ↦ w 1)
        (measurePreserving_eval (fun _ : Fin j ↦ κ.pathKernel 1) i).map_eq
      rw [Measure.map_map (measurable_pi_apply 1) (measurable_pi_apply i), h1] at h2
      exact h2
    have hS := map_finsetSum_eq_convPower
      (fun i ↦ ((measurable_pi_apply 1).comp (measurable_pi_apply i)).aemeasurable) hlaw hind Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at hS
    rw [bienaymeKernel_apply, ← hS, ← h1 j, h j, Measure.map_map (measurable_pi_apply 1) hsum]
    rfl

end Branching

/-! ### Checks of the definitions -/

section Checks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℕ}
  [IsProbabilityMeasure ν]

set_option linter.unusedSectionVars false in -- the main statement assumes `[IsProbabilityMeasure ν]`
/-- Check of `bienaymeKernel`: `bienaymeKernel ν j` is the law of the sum of `j` independent
variables of law `ν`. For `j = 0` it is the Dirac mass at `0`, and for `j = 1` it is `ν`. -/
theorem bienaymeKernel_eq_map_sum {ξ : ℕ → Ω → ℕ} (hξ : ∀ k, HasLaw (ξ k) ν P) (hind : iIndepFun ξ P) (j : ℕ) :
    bienaymeKernel ν j = P.map (fun ω ↦ ∑ k ∈ Finset.range j, ξ k ω) ∧
      bienaymeKernel ν 0 = Measure.dirac 0 ∧ bienaymeKernel ν 1 = ν := by
  refine ⟨?_, rfl, convPower_one_nat⟩
  rw [map_finsetSum_eq_convPower (fun k ↦ (hξ k).aemeasurable) (fun k ↦ (hξ k).map_eq) hind,
    Finset.card_range, bienaymeKernel_apply]

/-- Check of `IsBienaymeProcess`: for every offspring law there is such a process, the coordinate
process under the path law `P_1` of the chain. -/
theorem isBienaymeProcess_pathKernel (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    IsBienaymeProcess (fun (n : ℕ) (x : ℕ → ℕ) ↦ x n) ν Filtration.piLE ((bienaymeKernel ν).pathKernel 1) :=
  ⟨(isPathLaw_pathKernel (bienaymeKernel ν) 1).hasTransitionKernels,
    ae_pathKernel_zero (measurableSet_singleton 1)⟩

/-- Check of `IsBienaymeProcess`: the law of the whole process is the path law `P_1`, whatever the
probability space and the filtration, and `X 1` has the offspring law. -/
theorem map_path_eq_and_hasLaw_one {X : ℕ → Ω → ℕ} {𝓕 : Filtration ℕ m} (hX : IsBienaymeProcess X ν 𝓕 P) :
    P.map (fun ω n ↦ X n ω) = (bienaymeKernel ν).pathKernel 1 ∧ HasLaw (X 1) ν P := by
  have hm (n : ℕ) : Measurable (X n) := (hX.hasTransitionKernels.adapted n).mono (𝓕.le n) le_rfl
  have hpath : P.map (fun ω n ↦ X n ω) = (bienaymeKernel ν).pathKernel 1 := by
    rw [map_path_eq_bind_pathKernel hX.hasTransitionKernels, Measure.map_congr hX.zero_ae, Measure.map_const,
      measure_univ, one_smul, Measure.dirac_bind (Kernel.measurable _)]
  refine ⟨hpath, (hm 1).aemeasurable, ?_⟩
  have h1 := map_eval_pathKernel (bienaymeKernel ν) 1 1
  rw [← hpath, Measure.map_map (measurable_pi_apply 1) (Measurable.of_eval hm), pow_one] at h1
  exact h1.trans convPower_one_nat

/-- Check of `IsBienaymeProcess`, the concrete construction: if the numbers of children `ξ n k` are
independent with law `ν`, then `X 0 = 1`, `X (n + 1) = ∑_{k < X n} ξ n k` defines a Bienaymé process
with offspring law `ν`, for its induced filtration. -/
theorem isBienaymeProcess_bienaymeOfArray {ξ : ℕ → ℕ → Ω → ℕ} (hξm : ∀ n k, Measurable (ξ n k))
    (hξ : ∀ n k, P.map (ξ n k) = ν) (hind : iIndepFun (fun p : ℕ × ℕ ↦ ξ p.1 p.2) P) :
    ∃ hXm : ∀ n, Measurable (bienaymeOfArray ξ n),
      IsBienaymeProcess (bienaymeOfArray ξ) ν (Filtration.induced (bienaymeOfArray ξ) hXm) P := by
  let 𝓐 : ℕ × ℕ → MeasurableSpace Ω := fun p ↦ MeasurableSpace.comap (ξ p.1 p.2) inferInstance
  have h𝓐 (p : ℕ × ℕ) : 𝓐 p ≤ m := (hξm p.1 p.2).comap_le
  -- the σ-field of the rows before `n`
  let 𝓖 : ℕ → MeasurableSpace Ω := fun n ↦ ⨆ p ∈ {p : ℕ × ℕ | p.1 < n}, 𝓐 p
  have h𝓖 (n : ℕ) : 𝓖 n ≤ m := iSup₂_le fun p _ ↦ h𝓐 p
  have h𝓖mono {a b : ℕ} (hab : a ≤ b) : 𝓖 a ≤ 𝓖 b :=
    biSup_mono fun p (hp : p.1 < a) ↦ hp.trans_le hab
  have hrow {I : Set (ℕ × ℕ)} {n k : ℕ} (h : (n, k) ∈ I) : Measurable[⨆ p ∈ I, 𝓐 p] (ξ n k) :=
    measurable_iff_comap_le.2 (le_iSup₂ (f := fun p (_ : p ∈ I) ↦ 𝓐 p) (n, k) h)
  have hX𝓖 (n : ℕ) : Measurable[𝓖 n] (bienaymeOfArray ξ n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      have h1 (j : ℕ) : Measurable[𝓖 (n + 1)] fun ω ↦ ∑ k ∈ Finset.range j, ξ n k ω :=
        Finset.measurable_sum _ fun k _ ↦ hrow (I := {p : ℕ × ℕ | p.1 < n + 1}) (Nat.lt_succ_self n)
      have h2 : Measurable[𝓖 (n + 1)] (bienaymeOfArray ξ n) := ih.mono (h𝓖mono n.le_succ) le_rfl
      refine @measurable_to_countable' _ _ _ _ (𝓖 (n + 1)) _ fun y ↦ ?_
      have h3 : bienaymeOfArray ξ (n + 1) ⁻¹' {y} = ⋃ j, (bienaymeOfArray ξ n ⁻¹' {j} ∩
          (fun ω ↦ ∑ k ∈ Finset.range j, ξ n k ω) ⁻¹' {y}) := by
        ext ω
        simp [bienaymeOfArray]
      rw [h3]
      exact MeasurableSet.iUnion fun j ↦ (h2 (measurableSet_singleton j)).inter
        (h1 j (measurableSet_singleton y))
  have hXm (n : ℕ) : Measurable (bienaymeOfArray ξ n) := (hX𝓖 n).mono (h𝓖 n) le_rfl
  refine ⟨hXm, ?_, ae_of_all _ fun _ ↦ rfl⟩
  have had := (Filtration_induced_le_iff hXm).1 le_rfl
  refine (hasTransitionKernels_pow_iff (bienaymeKernel ν)).2 ⟨had, fun n B hB ↦ ?_⟩
  refine (condProb_ae_eq_iff_map_restrict ((Filtration.induced _ hXm).le n) (had n) (hXm (n + 1))
    (bienaymeKernel ν)).2 (fun A hA ↦ ?_) hB
  have hA𝓖 : MeasurableSet[𝓖 n] A :=
    (iSup₂_le fun s hs ↦ ((hX𝓖 s).mono (h𝓖mono hs) le_rfl).comap_le :
      Filtration.induced _ hXm n ≤ 𝓖 n) A hA
  have hAm : MeasurableSet A := h𝓖 n A hA𝓖
  have hindep : Indep (𝓖 n) (⨆ p ∈ {p : ℕ × ℕ | p.1 = n}, 𝓐 p) P :=
    indep_iSup_of_disjoint h𝓐 hind.iIndep
      (Set.disjoint_left.2 fun p (h1 : p.1 < n) (h2 : p.1 = n) ↦ h1.ne h2)
  have hSm (j : ℕ) : Measurable[⨆ p ∈ {p : ℕ × ℕ | p.1 = n}, 𝓐 p]
      fun ω ↦ ∑ k ∈ Finset.range j, ξ n k ω :=
    Finset.measurable_sum _ fun k _ ↦ hrow (I := {p : ℕ × ℕ | p.1 = n}) rfl
  have hSlaw (j : ℕ) : P.map (fun ω ↦ ∑ k ∈ Finset.range j, ξ n k ω) = bienaymeKernel ν j := by
    have hinj : Function.Injective fun k : ℕ ↦ (n, k) := fun a b h ↦ (Prod.mk.inj h).2
    have hrowind : iIndepFun (ξ n) P := iIndepFun.precomp (g := fun k : ℕ ↦ (n, k)) hinj hind
    rw [map_finsetSum_eq_convPower (fun k ↦ (hξm n k).aemeasurable) (hξ n) hrowind,
      Finset.card_range, bienaymeKernel_apply]
  -- decompose according to the value of `X n`
  ext C hC
  have hE : MeasurableSet (bienaymeOfArray ξ (n + 1) ⁻¹' C) := hXm (n + 1) hC
  rw [Measure.map_apply (hXm (n + 1)) hC, Measure.bind_apply hC (Kernel.aemeasurable _), lintegral_countable',
    ← Set.inter_univ (bienaymeOfArray ξ (n + 1) ⁻¹' C), ← Set.preimage_univ (f := bienaymeOfArray ξ n),
    ← Set.iUnion_of_singleton ℕ, Set.preimage_iUnion, Set.inter_iUnion, measure_iUnion]
  · refine tsum_congr fun j ↦ ?_
    have h1 : bienaymeOfArray ξ (n + 1) ⁻¹' C ∩ bienaymeOfArray ξ n ⁻¹' {j} ∩ A =
        (bienaymeOfArray ξ n ⁻¹' {j} ∩ A) ∩ (fun ω ↦ ∑ k ∈ Finset.range j, ξ n k ω) ⁻¹' C := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, bienaymeOfArray]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h2, h3⟩, h2 ▸ h1⟩
      · rintro ⟨⟨h2, h3⟩, h1⟩
        exact ⟨⟨h2.symm ▸ h1, h2⟩, h3⟩
    rw [Measure.restrict_apply (hE.inter (hXm n (measurableSet_singleton j))), h1,
      (Indep_iff _ _ P).1 hindep _ _ ((hX𝓖 n (measurableSet_singleton j)).inter hA𝓖) (hSm j hC),
      Measure.map_apply (hXm n) (measurableSet_singleton j),
      Measure.restrict_apply (hXm n (measurableSet_singleton j)), ← hSlaw j,
      Measure.map_apply (Finset.measurable_sum _ fun k _ ↦ hξm n k) hC, mul_comm]
  · intro i j hij
    refine Set.disjoint_left.2 fun ω h1 h2 ↦ hij ?_
    exact (Set.mem_singleton_iff.1 h1.2).symm.trans h2.2
  · exact fun j ↦ hE.inter (hXm n (measurableSet_singleton j))

/-- [kallenberg2021], before Theorem 13.14: the book's standing assumption, that no child and more
than one child both have positive probability, implies the two conditions used below. -/
theorem offspring_ne_one_of_standing (h0 : 0 < ν {0}) (h1 : 0 < ν {k | 1 < k}) :
    ν {0} ≠ 1 ∧ ν {1} ≠ 1 := by
  have key {A B : Set ℕ} (hAB : Disjoint A B) (hB : 0 < ν B) : ν A ≠ 1 := by
    intro hA
    have h : ν A + ν B ≤ 1 := by
      rw [← measure_union hAB (Set.to_countable B).measurableSet]
      exact prob_le_one
    rw [hA] at h
    exact hB.ne' (by simpa using ENNReal.le_sub_of_add_le_left ENNReal.one_ne_top h)
  exact ⟨key (by simp) h1, key (by simp) h0⟩

end Checks

end Kallenberg.Internal.JumpProcess
