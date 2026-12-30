/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.Internal.JumpProcess.Paths
public import Kallenberg.Internal.JumpProcess.EmbeddedChain
public import Kallenberg.Internal.JumpProcess.Explosion
public import Kallenberg.Internal.Markov.StrongMarkov
public import Kallenberg.Internal.Markov.MarkovProperty
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # Auxiliary results ([kallenberg2021], 13.4)

Lemmas for the proofs of the statements of `Kallenberg.JumpProcess.EmbeddedChain`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.style.longFile 0

namespace Kallenberg.Internal.JumpProcess

/-! ### Measurability of the clock path and the clock kernel -/

section ClockKernel

variable {S : Type*} [MeasurableSpace S]

/-- The partial sums `holdingSum` are monotone in the number of terms. -/
private lemma holdingSum_mono_synth (α : Kernel S S) (y : ℕ → S) (g : ℕ → ℝ) {k m : ℕ}
    (hkm : k ≤ m) : holdingSum α y g k ≤ holdingSum α y g m := by
  unfold holdingSum
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkm) ?_
  intro i hi hik
  exact zero_le

/-- The partial sums are measurable on the sequence pair. -/
private lemma measurable_holdingSum_synth (α : Kernel S S) (n : ℕ) :
    Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦ holdingSum α p.1 p.2 n := by
  unfold holdingSum
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  have hg : Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦ ENNReal.ofReal (p.2 k) :=
    ((measurable_pi_apply k).comp measurable_snd).ennreal_ofReal
  have hr : Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦ α (p.1 k) Set.univ :=
    (α.measurable_coe MeasurableSet.univ).comp ((measurable_pi_apply k).comp measurable_fst)
  exact hg.div hr

/-- The clock path is measurable on the space of sequence pairs. -/
private lemma measurable_clockPath_coord_synth (α : Kernel S S) (t : ℝ≥0) :
    Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦ clockPath α p.1 p.2 t := by
  let P : ((ℕ → S) × (ℕ → ℝ)) → ℕ → Prop :=
    fun p n ↦ holdingSum α p.1 p.2 n ≤ (t : ℝ≥0∞)
  have hP (n : ℕ) : MeasurableSet {p : (ℕ → S) × (ℕ → ℝ) | P p n} := by
    change MeasurableSet {p : (ℕ → S) × (ℕ → ℝ) | holdingSum α p.1 p.2 n ≤ (t : ℝ≥0∞)}
    exact (measurable_holdingSum_synth α n) measurableSet_Iic
  have hBdd_meas : MeasurableSet {p : (ℕ → S) × (ℕ → ℝ) | BddAbove {n | P p n}} := by
    have hset : {p : (ℕ → S) × (ℕ → ℝ) | BddAbove {n | P p n}} =
        ⋃ M : ℕ, ⋂ n : ℕ, {p | P p n → n ≤ M} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, bddAbove_def]
    rw [hset]
    refine MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun n ↦ ?_
    by_cases hM : n ≤ M
    · have hsetT : {p : (ℕ → S) × (ℕ → ℝ) | P p n → n ≤ M} = Set.univ := by
        ext p
        simp [hM]
      rw [hsetT]
      exact MeasurableSet.univ
    · have hsetF : {p : (ℕ → S) × (ℕ → ℝ) | P p n → n ≤ M} = {p | ¬ P p n} := by
        ext p
        simp [hM]
      rw [hsetF]
      exact (hP n).compl
  have hfiber (n : ℕ) : MeasurableSet
      {p : (ℕ → S) × (ℕ → ℝ) | sSup {m | P p m} = n} := by
    have hset : {p : (ℕ → S) × (ℕ → ℝ) | sSup {m | P p m} = n} =
        ({p | BddAbove {m | P p m}} ∩ ({p | P p n} \ {p | P p (n + 1)})) ∪
          (if n = 0 then {p | ¬ BddAbove {m | P p m}} else ∅) := by
      ext p
      by_cases hb : BddAbove {m | P p m}
      · have hne : ({m | P p m}).Nonempty := ⟨0, by simp [P, holdingSum]⟩
        have hmem := Nat.sSup_mem hne hb
        have hub : ∀ m ∈ {m | P p m}, m ≤ sSup {m | P p m} := fun m hm ↦ le_csSup hb hm
        have hnot : p ∉ (if n = 0 then {p | ¬ BddAbove {m | P p m}} else ∅) := by
          by_cases hn : n = 0
          · simp [hn, hb]
          · simp [hn]
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, hb,
          true_and, hnot, or_false]
        constructor
        · intro hs
          refine ⟨?_, ?_⟩
          · rw [hs] at hmem
            exact hmem
          · intro hnext
            have hle : n + 1 ≤ sSup {m | P p m} :=
              le_csSup hb (by simpa using hnext)
            rw [hs] at hle
            omega
        · rintro ⟨hn, hnnext⟩
          apply le_antisymm
          · refine csSup_le hne ?_
            intro m hm
            by_contra hmn
            have hnm : n + 1 ≤ m := by omega
            exact hnnext (le_trans (holdingSum_mono_synth α p.1 p.2 hnm) hm)
          · exact hub n hn
      · have hzero : sSup {m | P p m} = 0 := Nat.sSup_of_not_bddAbove hb
        by_cases hn : n = 0
        · simp [hb, hn]
        · have hn0 : ¬ (0 : ℕ) = n := fun h ↦ hn h.symm
          simp [hb, hn0]
          exact hn
    rw [hset]
    have hcond : MeasurableSet
        (if n = 0 then {p : (ℕ → S) × (ℕ → ℝ) | ¬ BddAbove {m | P p m}} else ∅) := by
      split_ifs with hn
      · exact hBdd_meas.compl
      · exact MeasurableSet.empty
    exact (hBdd_meas.inter ((hP n).diff (hP (n + 1)))).union hcond
  intro B hB
  have hpre : (fun p : (ℕ → S) × (ℕ → ℝ) ↦ clockPath α p.1 p.2 t) ⁻¹' B =
      ⋃ n : ℕ, {p | sSup {m | P p m} = n} ∩ {p | p.1 n ∈ B} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      clockPath]
    constructor
    · intro hp
      exact ⟨sSup {m | holdingSum α p.1 p.2 m ≤ (t : ℝ≥0∞)}, rfl, hp⟩
    · rintro ⟨n, hn, hp⟩
      rw [show sSup {m | holdingSum α p.1 p.2 m ≤ (t : ℝ≥0∞)} = n from hn]
      exact hp
  rw [hpre]
  exact MeasurableSet.iUnion fun n =>
    (hfiber n).inter ((measurable_pi_apply n).comp measurable_fst hB)

/-- The product law of the clock sequence. -/
private noncomputable def clockExpLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ (expMeasure (1 : ℝ) : Measure ℝ)

private instance clockExpLaw_isProbabilityMeasure : IsProbabilityMeasure clockExpLaw := by
  unfold clockExpLaw
  infer_instance

/-- The law of the sequence of clocks and of the chain as a kernel in the initial state
`chainClockLaw α (dirac x)`. -/
private noncomputable def clockChainLawKernel (α : Kernel S S) :
    Kernel S ((ℕ → S) × (ℕ → ℝ)) :=
  Kernel.prod (α.jumpKernel.pathKernel) (Kernel.const S clockExpLaw)

private lemma clockChainLawKernel_apply (α : Kernel S S) (x : S) :
    clockChainLawKernel α x = (α.jumpKernel.pathKernel x).prod clockExpLaw := by
  rw [clockChainLawKernel, Kernel.prod_apply, Kernel.const_apply]

private lemma chainClockLaw_eq_apply (α : Kernel S S) (x : S) :
    chainClockLaw α (Measure.dirac x) = clockChainLawKernel α x := by
  rw [chainClockLaw, clockChainLawKernel_apply, Measure.dirac_bind (Kernel.measurable _)]
  simp [clockExpLaw]

/-- The transition kernel at time `t`: the law of `clockPath` at time `t`, started from the
current state. -/
private noncomputable def clockSemigroup (α : Kernel S S) (t : ℝ≥0) : Kernel S S :=
  (clockChainLawKernel α).map (fun p ↦ clockPath α p.1 p.2 t)

private lemma clockSemigroup_apply (α : Kernel S S) (t : ℝ≥0) (x : S) :
    clockSemigroup α t x = (chainClockLaw α (Measure.dirac x)).map
      (fun p ↦ clockPath α p.1 p.2 t) := by
  rw [clockSemigroup, Kernel.map_apply _ (measurable_clockPath_coord_synth α t), chainClockLaw_eq_apply]

private instance clockChainLawKernel_isMarkovKernel (α : Kernel S S) :
    IsMarkovKernel (clockChainLawKernel α) := by
  unfold clockChainLawKernel
  infer_instance

private instance clockSemigroup_isMarkovKernel (α : Kernel S S) (t : ℝ≥0) :
    IsMarkovKernel (clockSemigroup α t) :=
  Kernel.IsMarkovKernel.map (clockChainLawKernel α) (measurable_clockPath_coord_synth α t)

/-- The clock path is measurable in the chain realization for any measurable chain and clocks. -/
private lemma measurable_clockPath_of_chain (α : Kernel S S) {Ω : Type*} {m : MeasurableSpace Ω}
    {Y : ℕ → Ω → S} {γ : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n))
    (hγ : ∀ n, Measurable (γ n)) (t : ℝ≥0) :
    Measurable fun ω ↦ clockPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω) t := by
  have hseq : Measurable fun ω ↦ ((fun n ↦ Y n ω), (fun n ↦ γ n ω)) :=
    (measurable_pi_iff.2 hY).prodMk (measurable_pi_iff.2 hγ)
  exact (measurable_clockPath_coord_synth α t).comp hseq

/-! ### Memorylessness of the unit exponential law -/

/-- The unit exponential law of a half-line `(-∞, x]`, for `x ≥ 0`. -/
private lemma expMeasure_one_Iic {x : ℝ} (hx : 0 ≤ x) :
    (expMeasure (1 : ℝ)) (Set.Iic x) = ENNReal.ofReal (1 - Real.exp (-x)) := by
  rw [← ofReal_cdf (expMeasure (1 : ℝ)) x, cdf_expMeasure_eq one_pos x]
  simp [hx]

/-- The unit exponential law of a negative half-line is zero. -/
private lemma expMeasure_one_Iic_of_neg {x : ℝ} (hx : x < 0) :
    (expMeasure (1 : ℝ)) (Set.Iic x) = 0 := by
  rw [← ofReal_cdf (expMeasure (1 : ℝ)) x, cdf_expMeasure_eq one_pos x]
  simp [not_le.2 hx]

/-- Restricting the unit exponential law to `(a, ∞)` and shifting by `a` multiplies it by
`e^{-a}`. -/
private lemma restrict_map_sub_expMeasure_one {a : ℝ} (ha : 0 ≤ a) :
    ((expMeasure (1 : ℝ)).restrict (Set.Ioi a)).map (fun z ↦ z - a) =
      ENNReal.ofReal (Real.exp (-a)) • (expMeasure (1 : ℝ)) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  have hmeas : Measurable fun z : ℝ ↦ z - a := measurable_id.sub measurable_const
  have hpre : (fun z : ℝ ↦ z - a) ⁻¹' Set.Iic x = Set.Iic (x + a) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Iic]
    constructor <;> intro h <;> linarith
  rw [Measure.map_apply hmeas measurableSet_Iic, hpre,
    Measure.restrict_apply (measurableSet_Iic (a := x + a)),
    Measure.smul_apply, smul_eq_mul]
  by_cases hx : 0 ≤ x
  · have hxa : 0 ≤ x + a := by linarith
    have hsub : Set.Iic (x + a) ∩ Set.Ioi a = Set.Iic (x + a) \ Set.Iic a := by
      ext z
      constructor
      · intro hz
        rw [Set.mem_inter_iff] at hz
        rw [Set.mem_Iic] at hz
        rw [Set.mem_Ioi] at hz
        exact ⟨hz.1, fun h => by rw [Set.mem_Iic] at h; linarith [hz.2, h]⟩
      · intro hz
        rw [Set.mem_sdiff] at hz
        refine ⟨Set.mem_Iic.2 hz.1, Set.mem_Ioi.2 ?_⟩
        exact lt_of_not_ge hz.2
    have hle : Set.Iic a ⊆ Set.Iic (x + a) := Set.Iic_subset_Iic.2 (by linarith)
    rw [hsub, measure_sdiff hle measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _),
      expMeasure_one_Iic hxa, expMeasure_one_Iic ha]
    have hexpa : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hexpx : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hq : 0 ≤ 1 - Real.exp (-a) := by linarith [Real.exp_pos (-a)]
    have hqx : 0 ≤ 1 - Real.exp (-x) := by linarith [Real.exp_pos (-x)]
    have hreal : 1 - Real.exp (-(x + a)) - (1 - Real.exp (-a)) =
        Real.exp (-a) * (1 - Real.exp (-x)) := by
      rw [show -(x + a) = -a + -x by ring, Real.exp_add]
      ring
    rw [← ENNReal.ofReal_sub _ hq, hreal, ENNReal.ofReal_mul (Real.exp_pos (-a)).le,
      expMeasure_one_Iic hx]
  · have hxneg : x < 0 := not_le.1 hx
    have hempty : Set.Iic (x + a) ∩ Set.Ioi a = ∅ := by
      ext z
      constructor
      · intro hz
        rw [Set.mem_inter_iff] at hz
        rw [Set.mem_Iic] at hz
        rw [Set.mem_Ioi] at hz
        exfalso
        linarith [hz.1, hz.2]
      · intro hz
        simp at hz
    rw [hempty, measure_empty, expMeasure_one_Iic_of_neg hxneg, mul_zero]

/-! ### The prefix and tail of a path law -/

section PathSplit

variable {S : Type*} [MeasurableSpace S]

/-- The last state of a finite prefix. -/
private noncomputable def lastY (n : ℕ) (pre : Set.Iic n → S) : S :=
  pre ⟨n, Set.mem_Iic.2 le_rfl⟩

private lemma measurable_lastY (n : ℕ) : Measurable (lastY (S := S) n) :=
  measurable_pi_apply _

/-- The kernel from a finite prefix to the shifted path, given by the path law from the last
state of the prefix. -/
private noncomputable def tailPreKernel (κ : Kernel S S) [IsMarkovKernel κ] (n : ℕ) :
    Kernel (Set.Iic n → S) (ℕ → S) :=
  Kernel.comap κ.pathKernel (lastY n) (measurable_lastY n)

private instance tailPreKernel_isMarkovKernel (κ : Kernel S S) [IsMarkovKernel κ] (n : ℕ) :
    IsMarkovKernel (tailPreKernel κ n) := by
  unfold tailPreKernel
  infer_instance

private lemma tailPreKernel_apply (κ : Kernel S S) [IsMarkovKernel κ] (n : ℕ)
    (pre : Set.Iic n → S) :
    tailPreKernel κ n pre = κ.pathKernel (lastY n pre) := rfl

/-- The strong Markov property of the discrete chain at the fixed time `n`, in terms of the
conditional probability of the shifted path given the filtration up to `n`. -/
private lemma condProb_shiftPath_pathKernel (κ : Kernel S S) [IsMarkovKernel κ]
    {ν : Measure S} [IsProbabilityMeasure ν] (n : ℕ) {A : Set (ℕ → S)} (hA : MeasurableSet A) :
    (ν.bind κ.pathKernel)⟦(shiftPath n) ⁻¹' A | Filtration.piLE (X := fun _ : ℕ ↦ S) n⟧
      =ᵐ[ν.bind κ.pathKernel] fun w ↦
        (tailPreKernel κ n (Preorder.restrictLe (π := fun _ : ℕ ↦ S) n w)).real A := by
  let P : Measure (ℕ → S) := ν.bind κ.pathKernel
  have hP : IsProbabilityMeasure P := inferInstance
  have hlaw : IsPathLaw (fun s t : ℕ ↦ κ ^ (t - s)) ν P :=
    (Kallenberg.Internal.Markov.isPathLaw_iff_eq_bind_pathKernel κ ν P).2 rfl
  have hκ : ∀ x, IsPathLaw (fun s t : ℕ ↦ κ ^ (t - s)) (Measure.dirac x) (κ.pathKernel x) :=
    fun x ↦ Kallenberg.Internal.Markov.isPathLaw_pathKernel κ x
  have hX : HasTransitionKernels (fun (t : ℕ) (w : ℕ → S) ↦ w t) Filtration.piLE
      (fun s t : ℕ ↦ κ ^ (t - s)) P := hlaw.hasTransitionKernels
  let τ : (ℕ → S) → WithTop ℕ := fun _ ↦ n
  have hτ : IsStoppingTime Filtration.piLE τ := isStoppingTime_const _ n
  have hcount : (Set.range τ).Countable := by
    have hSne : Nonempty S := nonempty_of_isProbabilityMeasure ν
    have hrange : Set.range τ = {(n : WithTop ℕ)} := by
      ext m
      constructor
      · rintro ⟨w, rfl⟩
        exact rfl
      · intro hm
        rw [Set.mem_singleton_iff] at hm
        refine ⟨fun _ ↦ hSne.some, ?_⟩
        exact hm.symm
    rw [hrange]
    exact (Set.finite_singleton _).countable
  have hSM := Kallenberg.Internal.Markov.hasStrongMarkovAt_of_countable_range hX hκ hτ hcount
  have hamb : hτ.ambientSpace = Filtration.piLE (X := fun _ : ℕ ↦ S) n := by
    obtain ⟨h, hh⟩ := Kallenberg.Internal.Martingale.ambientSpace_const (Filtration.piLE (X := fun _ : ℕ ↦ S)) n
    have : hτ = h := Subsingleton.elim _ _
    rw [this, hh]
  have hSM' : HasStrongMarkovAt (fun (t : ℕ) (w : ℕ → S) ↦ w t) κ.pathKernel τ
      (Filtration.piLE (X := fun _ : ℕ ↦ S) n) P := by
    rwa [← hamb]
  have hsmc : ∀ A, MeasurableSet A →
      P⟦(shiftPath n) ⁻¹' A | Filtration.piLE (X := fun _ : ℕ ↦ S) n⟧ =ᵐ[P]
        fun w ↦ (tailPreKernel κ n (Preorder.restrictLe (π := fun _ : ℕ ↦ S) n w)).real A :=
    (Kallenberg.Internal.Markov.hasStrongMarkovAt_const_iff (X := fun (t : ℕ) (w : ℕ → S) ↦ w t)
      (Q := κ.pathKernel) (P := P) (𝓖 := Filtration.piLE (X := fun _ : ℕ ↦ S) n) n).1 hSM'
  exact hsmc A hA

/-- The prefix-shift decomposition of a path law: the path and its shifted tail are obtained
by first taking the prefix and then, conditionally on the last state of the prefix, starting
a new path from that state. -/
private lemma pathKernel_prefix_shift_eq (κ : Kernel S S) [IsMarkovKernel κ]
    {ν : Measure S} [IsProbabilityMeasure ν] (n : ℕ) :
    let P : Measure (ℕ → S) := ν.bind κ.pathKernel
    P.map (fun w ↦ (Preorder.restrictLe (π := fun _ : ℕ ↦ S) n w, shiftPath n w)) =
      (P.map (Preorder.restrictLe (π := fun _ : ℕ ↦ S) n)) ⊗ₘ tailPreKernel κ n := by
  intro P
  have hP : IsProbabilityMeasure P := inferInstance
  have hκpre : IsMarkovKernel (tailPreKernel κ n) := inferInstance
  have hm1 : Measurable (Preorder.restrictLe (π := fun _ : ℕ ↦ S) n) :=
    Preorder.measurable_restrictLe n
  have hm2 : Measurable (shiftPath n : (ℕ → S) → ℕ → S) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (k + n)
  have hmap : Measurable fun w : ℕ → S ↦
      (Preorder.restrictLe (π := fun _ : ℕ ↦ S) n w, shiftPath n w) := hm1.prodMk hm2
  have hprob : IsProbabilityMeasure (P.map fun w : ℕ → S ↦
      (Preorder.restrictLe (π := fun _ : ℕ ↦ S) n w, shiftPath n w)) :=
    ⟨by rw [Measure.map_apply hmap MeasurableSet.univ]; simp⟩
  have hle : Filtration.piLE (X := fun _ : ℕ ↦ S) n ≤ (inferInstance : MeasurableSpace (ℕ → S)) :=
    (Filtration.piLE (X := fun _ : ℕ ↦ S)).le n
  have hξ : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ S) n]
      (Preorder.restrictLe (π := fun _ : ℕ ↦ S) n) :=
    comap_measurable _
  have hcond := (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict hle hξ hm2
    (tailPreKernel κ n)).1 (fun {B} hB ↦ condProb_shiftPath_pathKernel κ (ν := ν) n hB)
  refine Measure.ext_prod fun {C A} hC hA ↦ ?_
  have hCpre : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) n]
      ((Preorder.restrictLe (π := fun _ : ℕ ↦ S) n) ⁻¹' C) := ⟨C, hC, rfl⟩
  have h1 := congrArg (fun μ : Measure (ℕ → S) ↦ μ A)
    (hcond ((Preorder.restrictLe (π := fun _ : ℕ ↦ S) n) ⁻¹' C) hCpre)
  rw [Measure.bind_apply hA (tailPreKernel κ n).aemeasurable] at h1
  have hL : (P.restrict ((Preorder.restrictLe (π := fun _ : ℕ ↦ S) n) ⁻¹' C)).map
      (shiftPath n) A =
      P ((Preorder.restrictLe (π := fun _ : ℕ ↦ S) n) ⁻¹' C ∩ (shiftPath n) ⁻¹' A) := by
    rw [Measure.map_apply hm2 hA, Measure.restrict_apply (hm2 hA), Set.inter_comm]
  have hR : (P.restrict ((Preorder.restrictLe (π := fun _ : ℕ ↦ S) n) ⁻¹' C)).map
      (Preorder.restrictLe (π := fun _ : ℕ ↦ S) n) =
      (P.map (Preorder.restrictLe (π := fun _ : ℕ ↦ S) n)).restrict C := by
    rw [Measure.restrict_map hm1 hC]
  have hpre : (fun w : ℕ → S ↦
      (Preorder.restrictLe (π := fun _ : ℕ ↦ S) n w, shiftPath n w)) ⁻¹' (C ×ˢ A) =
      (Preorder.restrictLe (π := fun _ : ℕ ↦ S) n) ⁻¹' C ∩ (shiftPath n) ⁻¹' A := by
    ext w
    simp [Set.mem_prod]
  calc
    (P.map (fun w : ℕ → S ↦
        (Preorder.restrictLe (π := fun _ : ℕ ↦ S) n w, shiftPath n w))) (C ×ˢ A)
        = P ((Preorder.restrictLe (π := fun _ : ℕ ↦ S) n) ⁻¹' C ∩ (shiftPath n) ⁻¹' A) := by
          rw [Measure.map_apply hmap (hC.prod hA), hpre]
    _ = (P.restrict ((Preorder.restrictLe (π := fun _ : ℕ ↦ S) n) ⁻¹' C)).map
          (shiftPath n) A := hL.symm
    _ = ∫⁻ pre, tailPreKernel κ n pre A ∂
          ((P.restrict ((Preorder.restrictLe (π := fun _ : ℕ ↦ S) n) ⁻¹' C)).map
            (Preorder.restrictLe (π := fun _ : ℕ ↦ S) n)) := h1
    _ = ∫⁻ pre in C, tailPreKernel κ n pre A ∂
          (P.map (Preorder.restrictLe (π := fun _ : ℕ ↦ S) n)) := by
          rw [hR]
    _ = ((P.map (Preorder.restrictLe (π := fun _ : ℕ ↦ S) n)) ⊗ₘ tailPreKernel κ n) (C ×ˢ A) :=
          (Measure.compProd_apply_prod hC hA).symm

end PathSplit

/-! ### Splitting the clock sequence and the memoryless residual clock -/

section ClockSplit

/-- The prefix of the clock sequence up to `n - 1`. -/
private abbrev preG (n : ℕ) (g : ℕ → ℝ) : Fin n → ℝ := fun k ↦ g k.1

/-- The clock sequence after `n` (that is, `g (n + 1), g (n + 2), ...`). -/
private abbrev tailG (n : ℕ) (g : ℕ → ℝ) : ℕ → ℝ := fun k ↦ g (n + 1 + k)

/-- The clock sequence after shifting the `n`-th clock by `a` to the front: this is the future
clock sequence seen from time `s`, with residual `g n - a`. -/
private abbrev shiftResidual (n : ℕ) (a : ℝ) (g : ℕ → ℝ) : ℕ → ℝ :=
  fun k ↦ if k = 0 then g n - a else g (n + k)

/-- The clock sequence whose first entry is a given real and whose tail is a given sequence. -/
private abbrev toSeq (p : ℝ × (ℕ → ℝ)) : ℕ → ℝ := fun k ↦ if k = 0 then p.1 else p.2 (k - 1)

/-- The inverse of `toSeq`: the first entry and the tail of a sequence. -/
private abbrev splitSeq (g : ℕ → ℝ) : ℝ × (ℕ → ℝ) := (g 0, fun k ↦ g (k + 1))

private lemma measurable_preG (n : ℕ) : Measurable (preG n) :=
  measurable_pi_iff.2 fun k ↦ measurable_pi_apply k.1

private lemma measurable_tailG (n : ℕ) : Measurable (tailG n) :=
  measurable_pi_iff.2 fun k ↦ measurable_pi_apply (n + 1 + k)

private lemma measurable_shiftResidual (n : ℕ) (a : ℝ) : Measurable (shiftResidual n a) := by
  refine measurable_pi_iff.2 fun k ↦ ?_
  by_cases hk : k = 0
  · simp only [shiftResidual, hk, ↓reduceIte]
    exact (measurable_pi_apply n).sub measurable_const
  · simp only [shiftResidual, hk, ↓reduceIte]
    exact measurable_pi_apply (n + k)

private lemma measurable_toSeq : Measurable (toSeq : ℝ × (ℕ → ℝ) → ℕ → ℝ) := by
  refine measurable_pi_iff.2 fun k ↦ ?_
  by_cases hk : k = 0
  · simp only [toSeq, hk, ↓reduceIte]
    exact measurable_fst
  · simp only [toSeq, hk, ↓reduceIte]
    exact (measurable_pi_apply (k - 1)).comp measurable_snd

private lemma measurable_splitSeq : Measurable (splitSeq : (ℕ → ℝ) → ℝ × (ℕ → ℝ)) :=
  (measurable_pi_apply 0).prodMk (measurable_pi_iff.2 fun k ↦ measurable_pi_apply (k + 1))

private lemma toSeq_splitSeq (g : ℕ → ℝ) : toSeq (splitSeq g) = g := by
  funext k
  by_cases hk : k = 0
  · simp [toSeq, hk]
  · simp [toSeq, hk, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hk)]

private lemma splitSeq_toSeq (p : ℝ × (ℕ → ℝ)) : splitSeq (toSeq p) = p := by
  apply Prod.ext
  · simp [toSeq]
  · funext k
    simp [toSeq]

/-- The law of the first coordinate and the tail of the i.i.d. unit exponential sequence. -/
private lemma map_splitSeq_clockExpLaw :
    clockExpLaw.map splitSeq = (expMeasure (1 : ℝ)).prod clockExpLaw := by
  let S : Set ℕ := {0}
  let T : Set ℕ := {k : ℕ | 0 < k}
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_left]
    intro a haS haT
    simp only [S, T, Set.mem_singleton_iff, Set.mem_ofPred_eq] at haS haT
    omega
  have hbase : iIndepFun (fun (k : ℕ) (g : ℕ → ℝ) ↦ g k) clockExpLaw :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x)
      (P := fun _ : ℕ ↦ (expMeasure (1 : ℝ) : Measure ℝ)) (fun _ ↦ measurable_id)
  have h := hbase.indepFun_set S T hdisj (fun k ↦ measurable_pi_apply k)
  have hleft : Measurable fun t : S → ℝ ↦ t ⟨0, by simp [S]⟩ := measurable_pi_apply _
  have hright : Measurable fun t : T → ℝ ↦ fun k : ℕ ↦ t ⟨k + 1, by simp [T]⟩ :=
    measurable_pi_iff.2 fun k ↦ measurable_pi_apply _
  have h0 : clockExpLaw.map (fun g : ℕ → ℝ ↦ g 0) = expMeasure (1 : ℝ) := by
    simpa [clockExpLaw] using Measure.infinitePi_map_eval
      (μ := fun _ : ℕ ↦ (expMeasure (1 : ℝ) : Measure ℝ)) 0
  have htail : clockExpLaw.map (fun g : ℕ → ℝ ↦ fun k ↦ g (k + 1)) = clockExpLaw := by
    have hm := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ expMeasure (1 : ℝ))
      (f := fun k : ℕ ↦ k + 1) Nat.succ_injective
    simpa [clockExpLaw] using hm
  have hsplit : splitSeq = fun g : ℕ → ℝ ↦ (g 0, fun k ↦ g (k + 1)) := rfl
  rw [hsplit]
  have hind' : IndepFun (fun g : ℕ → ℝ ↦ g 0) (fun g : ℕ → ℝ ↦ fun k ↦ g (k + 1)) clockExpLaw := by
    simpa [Function.comp_def] using h.comp hleft hright
  have hmap' := hind'.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    (measurable_pi_iff.2 fun k ↦ measurable_pi_apply (k + 1)).aemeasurable
  rw [hmap', h0, htail]

/-- The law of the sequence obtained by prepending a unit exponential variable to an i.i.d. unit
exponential sequence. -/
private lemma map_toSeq_expLaw :
    ((expMeasure (1 : ℝ)).prod clockExpLaw).map toSeq = clockExpLaw := by
  rw [← map_splitSeq_clockExpLaw, Measure.map_map measurable_toSeq measurable_splitSeq]
  have hcomp : toSeq ∘ splitSeq = id := funext toSeq_splitSeq
  rw [hcomp, Measure.map_id]

end ClockSplit

/-- Splitting the i.i.d. unit exponential sequence into its prefix up to `n - 1`, its `n`-th
term, and its tail after `n`. -/
private lemma map_split_clockExpLaw (n : ℕ) :
    clockExpLaw.map (fun g : ℕ → ℝ ↦ (preG n g, g n, tailG n g)) =
      (Measure.pi fun _ : Fin n ↦ (expMeasure (1 : ℝ) : Measure ℝ)).prod
        ((expMeasure (1 : ℝ)).prod clockExpLaw) := by
  have hbase : iIndepFun (fun (k : ℕ) (g : ℕ → ℝ) ↦ g k) clockExpLaw :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x)
      (P := fun _ : ℕ ↦ (expMeasure (1 : ℝ) : Measure ℝ)) (fun _ ↦ measurable_id)
  -- independence of the prefix and of the current-plus-tail part
  let S : Set ℕ := {k : ℕ | k < n}
  let T : Set ℕ := {k : ℕ | n ≤ k}
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_left]
    intro a haS haT
    simp only [S, T, Set.mem_ofPred_eq] at haS haT
    omega
  have hST := hbase.indepFun_set S T hdisj (fun k ↦ measurable_pi_apply k)
  have hleft : Measurable fun t : S → ℝ ↦ fun k : Fin n ↦ t ⟨k.1, by simp [S, k.2]⟩ :=
    measurable_pi_iff.2 fun k ↦ measurable_pi_apply _
  have hright : Measurable fun t : T → ℝ ↦
      (t ⟨n, by simp only [T, Set.mem_ofPred_eq]; omega⟩,
        fun k : ℕ ↦ t ⟨n + 1 + k, by simp only [T, Set.mem_ofPred_eq]; omega⟩) :=
    (measurable_pi_apply _).prodMk (measurable_pi_iff.2 fun k ↦ measurable_pi_apply _)
  have hind : IndepFun (preG n) (fun g : ℕ → ℝ ↦ (g n, tailG n g)) clockExpLaw := by
    have h' := hST.comp hleft hright
    change IndepFun (fun g (k : Fin n) ↦ g k.1)
      (fun g : ℕ → ℝ ↦ (g n, fun k ↦ g (n + 1 + k))) clockExpLaw at h'
    simpa [preG, tailG] using h' 
  have hpre_meas : Measurable (preG n) := measurable_preG n
  have hct_meas : Measurable fun g : ℕ → ℝ ↦ (g n, tailG n g) :=
    (measurable_pi_apply n).prodMk (measurable_tailG n)
  have hmap := hind.map_prod_eq_prod_map_map hpre_meas.aemeasurable hct_meas.aemeasurable
  -- law of the prefix
  have hpreInj : Function.Injective (fun k : Fin n ↦ k.1) := fun a b h ↦ Fin.ext h
  have hpre_ind := hbase.precomp hpreInj
  have hpre_meas_fam : ∀ k : Fin n, Measurable fun g : ℕ → ℝ ↦ g k.1 :=
    fun k ↦ measurable_pi_apply _
  have hpre_map : clockExpLaw.map (preG n) =
      Measure.pi fun _ : Fin n ↦ (expMeasure (1 : ℝ) : Measure ℝ) := by
    have hm := (iIndepFun_iff_map_fun_eq_infinitePi_map hpre_meas_fam).1 hpre_ind
    change clockExpLaw.map (fun g (k : Fin n) ↦ g k.1) = _
    rw [hm, Measure.infinitePi_eq_pi]
    congr 1
    funext k
    simpa [clockExpLaw] using Measure.infinitePi_map_eval
      (μ := fun _ : ℕ ↦ (expMeasure (1 : ℝ) : Measure ℝ)) k.1
  -- law of the current term and tail
  let S1 : Set ℕ := {n}
  let T1 : Set ℕ := {k : ℕ | n < k}
  have hdisj1 : Disjoint S1 T1 := by
    rw [Set.disjoint_left]
    intro a haS haT
    simp only [S1, T1, Set.mem_singleton_iff, Set.mem_ofPred_eq] at haS haT
    omega
  have h1 := hbase.indepFun_set S1 T1 hdisj1 (fun k ↦ measurable_pi_apply k)
  have hl1 : Measurable fun t : S1 → ℝ ↦ t ⟨n, by simp [S1]⟩ := measurable_pi_apply _
  have hr1 : Measurable fun t : T1 → ℝ ↦ fun k : ℕ ↦ t ⟨n + 1 + k, by simp only [T1, Set.mem_ofPred_eq]; omega⟩ :=
    measurable_pi_iff.2 fun k ↦ measurable_pi_apply _
  have hind1 : IndepFun (fun g : ℕ → ℝ ↦ g n) (tailG n) clockExpLaw := by
    have h' := h1.comp hl1 hr1
    change IndepFun (fun g : ℕ → ℝ ↦ g n) (fun g : ℕ → ℝ ↦ fun k ↦ g (n + 1 + k)) clockExpLaw at h'
    simpa [tailG] using h' 
  have hcur_meas : Measurable fun g : ℕ → ℝ ↦ g n := measurable_pi_apply n
  have hmap1 := hind1.map_prod_eq_prod_map_map hcur_meas.aemeasurable
    (measurable_tailG n).aemeasurable
  have hcur_law : clockExpLaw.map (fun g : ℕ → ℝ ↦ g n) = expMeasure (1 : ℝ) := by
    simpa [clockExpLaw] using Measure.infinitePi_map_eval
      (μ := fun _ : ℕ ↦ (expMeasure (1 : ℝ) : Measure ℝ)) n
  have htail_law : clockExpLaw.map (tailG n) = clockExpLaw := by
    have hinj : Function.Injective (fun k : ℕ ↦ n + 1 + k) := by
      intro a b h
      exact Nat.add_left_cancel h
    have hm := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ expMeasure (1 : ℝ))
      (f := fun k : ℕ ↦ n + 1 + k) hinj
    simpa [clockExpLaw, tailG] using hm
  have hct_map : clockExpLaw.map (fun g : ℕ → ℝ ↦ (g n, tailG n g)) =
      (expMeasure (1 : ℝ)).prod clockExpLaw := by
    rw [hmap1, hcur_law, htail_law]
  rw [hmap, hpre_map, hct_map]

/-- The unit exponential law of the first coordinate restricted to `(a, ∞)` and shifted by `a`,
followed by prepending to an i.i.d. unit exponential sequence, gives `e^{-a}` times the original
sequence law. -/
private lemma pair_restrict_shift_toSeq {a : ℝ} (ha : 0 ≤ a) {A : Set (ℕ → ℝ)}
    (hA : MeasurableSet A) :
    ((expMeasure (1 : ℝ)).prod clockExpLaw)
        {q : ℝ × (ℕ → ℝ) | q.1 > a ∧ toSeq (q.1 - a, q.2) ∈ A} =
      ENNReal.ofReal (Real.exp (-a)) * clockExpLaw A := by
  let G : ℝ × (ℕ → ℝ) → (ℕ → ℝ) :=
    fun q ↦ toSeq (q.1 - a, q.2)
  have hsub_meas : Measurable fun z : ℝ ↦ z - a := measurable_id.sub measurable_const
  have hG_meas : Measurable G :=
    measurable_toSeq.comp (hsub_meas.prodMap measurable_id)
  have hset : {q : ℝ × (ℕ → ℝ) | q.1 > a ∧ G q ∈ A} =
      {q : ℝ × (ℕ → ℝ) | q.1 > a} ∩ G ⁻¹' A := by
    ext q
    simp [G]
  have hres : {q : ℝ × (ℕ → ℝ) | q.1 > a} = Set.Ioi a ×ˢ Set.univ := by
    ext q
    simp [Set.mem_prod]
  rw [hset, Set.inter_comm, ← Measure.restrict_apply (hG_meas hA), hres]
  rw [← Measure.restrict_prod_eq_prod_univ (μ := expMeasure (1 : ℝ)) (ν := clockExpLaw)
    (s := Set.Ioi a)]
  rw [← Measure.map_apply hG_meas hA]
  have hmap : ((expMeasure (1 : ℝ)).restrict (Set.Ioi a) |>.prod clockExpLaw).map G =
      (((expMeasure (1 : ℝ)).restrict (Set.Ioi a)).prod clockExpLaw).map
        (toSeq ∘ Prod.map (fun z : ℝ ↦ z - a) (id : (ℕ → ℝ) → (ℕ → ℝ))) := by
    congr 1
  rw [hmap]
  rw [← Measure.map_map measurable_toSeq (hsub_meas.prodMap measurable_id)]
  have hprod_map := Measure.map_prod_map (μa := (expMeasure (1 : ℝ)).restrict (Set.Ioi a))
    (μc := clockExpLaw) (f := fun z : ℝ ↦ z - a)
    (g := (id : (ℕ → ℝ) → (ℕ → ℝ))) hsub_meas measurable_id
  rw [← hprod_map, Measure.map_id, restrict_map_sub_expMeasure_one ha,
    Measure.prod_smul_left, Measure.map_smul _ measurable_toSeq.aemeasurable,
    map_toSeq_expLaw, Measure.smul_apply, smul_eq_mul]

/-- After conditioning on `{g n > a}`, the shifted clock sequence has law `e^{-a}` times the
original i.i.d. unit exponential sequence. -/
private lemma map_restrict_shiftResidual (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (clockExpLaw.restrict {g : ℕ → ℝ | g n > a}).map (shiftResidual n a) =
      ENNReal.ofReal (Real.exp (-a)) • clockExpLaw := by
  let preLaw : Measure (Fin n → ℝ) :=
    Measure.pi fun _ : Fin n ↦ (expMeasure (1 : ℝ) : Measure ℝ)
  let gSplit : (ℕ → ℝ) → (Fin n → ℝ) × (ℝ × (ℕ → ℝ)) :=
    fun g ↦ (preG n g, g n, tailG n g)
  let F : (Fin n → ℝ) × (ℝ × (ℕ → ℝ)) → (ℕ → ℝ) :=
    fun p ↦ toSeq (p.2.1 - a, p.2.2)
  let G : (ℝ × (ℕ → ℝ)) → (ℕ → ℝ) := fun q ↦ toSeq (q.1 - a, q.2)
  have hgSplit_meas : Measurable gSplit := by
    exact (measurable_preG n).prodMk ((measurable_pi_apply n).prodMk (measurable_tailG n))
  have hF_meas : Measurable F := by
    have h1 : Measurable fun p : (Fin n → ℝ) × (ℝ × (ℕ → ℝ)) ↦ p.2.1 :=
      measurable_fst.comp measurable_snd
    have h2 : Measurable fun p : (Fin n → ℝ) × (ℝ × (ℕ → ℝ)) ↦ p.2.2 :=
      measurable_snd.comp measurable_snd
    have hq : Measurable fun p : (Fin n → ℝ) × (ℝ × (ℕ → ℝ)) ↦ (p.2.1 - a, p.2.2) :=
      (h1.sub measurable_const).prodMk h2
    exact measurable_toSeq.comp hq
  have hG_meas : Measurable G := by
    have hq : Measurable fun q : ℝ × (ℕ → ℝ) ↦ (q.1 - a, q.2) :=
      (measurable_fst.sub measurable_const).prodMk measurable_snd
    exact measurable_toSeq.comp hq
  have hpre_eq : gSplit ⁻¹' (Set.univ ×ˢ (Set.Ioi a ×ˢ Set.univ)) =
      {g : ℕ → ℝ | g n > a} := by
    ext g
    simp [gSplit, Set.mem_prod]
  have hshift_eq : shiftResidual n a = F ∘ gSplit := by
    funext g k
    by_cases hk : k = 0
    · simp [shiftResidual, F, gSplit, toSeq, hk]
    · simp only [Function.comp_apply, shiftResidual, F, gSplit, toSeq, hk, ↓reduceIte]
      congr 1
      omega
  have hmap : (clockExpLaw.restrict {g : ℕ → ℝ | g n > a}).map (shiftResidual n a) =
      (((clockExpLaw.map gSplit).restrict
        (Set.univ ×ˢ (Set.Ioi a ×ˢ Set.univ))).map F) := by
    rw [hshift_eq]
    have hcomp : F ∘ gSplit = F ∘ gSplit := rfl
    rw [← Measure.map_map hF_meas hgSplit_meas]
    congr 1
    rw [Measure.restrict_map hgSplit_meas (MeasurableSet.univ.prod (measurableSet_Ioi.prod MeasurableSet.univ)),
      hpre_eq]
  rw [hmap, map_split_clockExpLaw n,
    ← Measure.prod_restrict Set.univ (Set.Ioi a ×ˢ Set.univ), Measure.restrict_univ,
    ← Measure.prod_restrict (Set.Ioi a) Set.univ, Measure.restrict_univ]
  change (preLaw.prod (((expMeasure (1 : ℝ)).restrict (Set.Ioi a)).prod clockExpLaw)).map
      (G ∘ Prod.snd) = ENNReal.ofReal (Real.exp (-a)) • clockExpLaw
  have hdrop : (preLaw.prod (((expMeasure (1 : ℝ)).restrict (Set.Ioi a)).prod clockExpLaw)).map
      (G ∘ Prod.snd) =
      (((expMeasure (1 : ℝ)).restrict (Set.Ioi a)).prod clockExpLaw).map G := by
    rw [← Measure.map_map hG_meas measurable_snd, Measure.map_snd_prod]
    simp only [measure_univ, one_smul]
  rw [hdrop]
  have hG_eq : G = toSeq ∘ Prod.map (fun z : ℝ ↦ z - a)
      (id : (ℕ → ℝ) → (ℕ → ℝ)) := rfl
  have hsub_meas : Measurable fun z : ℝ ↦ z - a := measurable_id.sub measurable_const
  have hid_meas : Measurable (id : (ℕ → ℝ) → (ℕ → ℝ)) := measurable_id
  have hpm_meas : Measurable (Prod.map (fun z : ℝ ↦ z - a)
      (id : (ℕ → ℝ) → (ℕ → ℝ))) := hsub_meas.prodMap hid_meas
  rw [hG_eq, ← Measure.map_map measurable_toSeq hpm_meas]
  have hprod_map := Measure.map_prod_map (μa := (expMeasure (1 : ℝ)).restrict (Set.Ioi a))
    (μc := clockExpLaw) (f := fun z : ℝ ↦ z - a)
    (g := (id : (ℕ → ℝ) → (ℕ → ℝ))) hsub_meas hid_meas
  rw [← hprod_map, Measure.map_id, restrict_map_sub_expMeasure_one ha,
    Measure.prod_smul_left, Measure.map_smul _ measurable_toSeq.aemeasurable,
    map_toSeq_expLaw]

/-! ### Products of kernels and measures -/

section KernelProductTools

/-- Two finite measures on a triple product are equal if they agree on all triple products. -/
private lemma ext_prod_of_rect {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {μ ν : Measure (X × (Y × Z))} [IsFiniteMeasure μ]
    (h : ∀ {A B C}, MeasurableSet A → MeasurableSet B → MeasurableSet C →
      μ (A ×ˢ (B ×ˢ C)) = ν (A ×ˢ (B ×ˢ C))) : μ = ν := by
  have hν : IsFiniteMeasure ν := by
    have h0 := h MeasurableSet.univ MeasurableSet.univ MeasurableSet.univ
    have h0' : μ Set.univ = ν Set.univ := by simpa using h0
    exact ⟨by rw [← h0']; exact measure_lt_top μ Set.univ⟩
  refine Measure.ext_prod fun {A W} hA hW ↦ ?_
  let ρ₁ : Measure (Y × Z) := ((μ.restrict (A ×ˢ Set.univ)).map Prod.snd)
  let ρ₂ : Measure (Y × Z) := ((ν.restrict (A ×ˢ Set.univ)).map Prod.snd)
  have hρ : ρ₁ = ρ₂ := by
    refine Measure.ext_prod fun {B C} hB hC ↦ ?_
    have h1 : ρ₁ (B ×ˢ C) = μ (A ×ˢ (B ×ˢ C)) := by
      rw [Measure.map_apply measurable_snd (hB.prod hC),
        Measure.restrict_apply (measurable_snd (hB.prod hC))]
      congr 1
      ext x
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
        Set.mem_preimage]
      tauto
    have h2 : ρ₂ (B ×ˢ C) = ν (A ×ˢ (B ×ˢ C)) := by
      rw [Measure.map_apply measurable_snd (hB.prod hC),
        Measure.restrict_apply (measurable_snd (hB.prod hC))]
      congr 1
      ext x
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
        Set.mem_preimage]
      tauto
    rw [h1, h2]
    exact h hA hB hC
  have hval (W : Set (Y × Z)) (hW : MeasurableSet W) :
      μ (A ×ˢ W) = ρ₁ W := by
    rw [Measure.map_apply measurable_snd hW,
      Measure.restrict_apply (measurable_snd hW)]
    congr 1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
      Set.mem_preimage]
    tauto
  have hval' (W : Set (Y × Z)) (hW : MeasurableSet W) :
      ν (A ×ˢ W) = ρ₂ W := by
    rw [Measure.map_apply measurable_snd hW,
      Measure.restrict_apply (measurable_snd hW)]
    congr 1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
      Set.mem_preimage]
    tauto
  rw [hval W hW, hval' W hW, hρ]

/-- Swapping the middle coordinates of `(α × β) × (γ × δ)`. -/
private def swap4 {α β γ δ : Type*} (p : (α × β) × (γ × δ)) : (α × γ) × (β × δ) :=
  ((p.1.1, p.2.1), (p.1.2, p.2.2))

private lemma measurable_swap4 {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] :
    Measurable (swap4 (α := α) (β := β) (γ := γ) (δ := δ)) :=
  (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd) |>.prodMk
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

/-- Reordering a product of a composition-product with a product measure: the conditional
kernel only depends on the first coordinate. -/
private lemma swap4_compProd_prod {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    {μ : Measure α} [IsProbabilityMeasure μ] {κ : Kernel α β} [IsMarkovKernel κ]
    {ν : Measure γ} [IsProbabilityMeasure ν] {ρ : Measure δ} [IsProbabilityMeasure ρ] :
    ((μ ⊗ₘ κ).prod (ν.prod ρ)).map swap4 =
      (μ.prod ν) ⊗ₘ
        (Kernel.prod (Kernel.comap κ Prod.fst measurable_fst) (Kernel.const (α × γ) ρ)) := by
  classical
  let K : Kernel (α × γ) (β × δ) :=
    Kernel.prod (Kernel.comap κ Prod.fst measurable_fst) (Kernel.const (α × γ) ρ)
  have hprob : IsProbabilityMeasure (((μ ⊗ₘ κ).prod (ν.prod ρ)).map swap4) :=
    ⟨by rw [Measure.map_apply measurable_swap4 MeasurableSet.univ]; simp⟩
  refine ext_prod_of_rect fun {C B1 B2} hC hB1 hB2 ↦ ?_
  rw [Measure.map_apply measurable_swap4 (hC.prod (hB1.prod hB2))]
  have hpre : swap4 (α := α) (β := β) (γ := γ) (δ := δ) ⁻¹'
      (C ×ˢ (B1 ×ˢ B2)) =
      {p : (α × β) × (γ × δ) | (p.1.1, p.2.1) ∈ C ∧ p.1.2 ∈ B1 ∧ p.2.2 ∈ B2} := by
    ext p
    simp [swap4, Set.mem_prod]
  rw [hpre]
  have hpre_meas : MeasurableSet {p : (α × β) × (γ × δ) |
      (p.1.1, p.2.1) ∈ C ∧ p.1.2 ∈ B1 ∧ p.2.2 ∈ B2} := by
    have h1 : Measurable fun p : (α × β) × (γ × δ) ↦ (p.1.1, p.2.1) :=
      (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
    have h2 : Measurable fun p : (α × β) × (γ × δ) ↦ p.1.2 :=
      measurable_snd.comp measurable_fst
    have h3 : Measurable fun p : (α × β) × (γ × δ) ↦ p.2.2 :=
      measurable_snd.comp measurable_snd
    exact (hC.preimage h1).inter ((hB1.preimage h2).inter (hB2.preimage h3))
  have hmeasC : Measurable fun a : α ↦ ν (Prod.mk a ⁻¹' C) :=
    measurable_measure_prodMk_left hC
  -- inner integral over the second factor
  have hinner : ∀ p1 : α × β,
      (ν.prod ρ) {p2 : γ × δ | (p1.1, p2.1) ∈ C ∧ p1.2 ∈ B1 ∧ p2.2 ∈ B2} =
        (if p1.2 ∈ B1 then (ν (Prod.mk p1.1 ⁻¹' C)) * (ρ B2) else 0) := by
    intro p1
    by_cases hb : p1.2 ∈ B1
    · have hset : {p2 : γ × δ | (p1.1, p2.1) ∈ C ∧ p1.2 ∈ B1 ∧ p2.2 ∈ B2} =
          (Prod.mk p1.1 ⁻¹' C) ×ˢ B2 := by
        ext p2
        simp [Set.mem_prod, hb]
      rw [hset, Measure.prod_prod]
      simp [hb]
    · have hset : {p2 : γ × δ | (p1.1, p2.1) ∈ C ∧ p1.2 ∈ B1 ∧ p2.2 ∈ B2} = ∅ := by
        ext p2
        simp [hb]
      rw [hset, measure_empty]
      simp [hb]
  have hg : Measurable fun p1 : α × β ↦
      (if p1.2 ∈ B1 then (ν (Prod.mk p1.1 ⁻¹' C)) * (ρ B2) else 0) := by
    have h1 : Measurable fun p1 : α × β ↦ (ν (Prod.mk p1.1 ⁻¹' C)) * (ρ B2) :=
      (hmeasC.comp measurable_fst).mul measurable_const
    exact Measurable.ite (hB1.preimage measurable_snd) h1 measurable_const
  have hL : ((μ ⊗ₘ κ).prod (ν.prod ρ)) {p : (α × β) × (γ × δ) |
      (p.1.1, p.2.1) ∈ C ∧ p.1.2 ∈ B1 ∧ p.2.2 ∈ B2} =
      ∫⁻ a, (ν (Prod.mk a ⁻¹' C)) * ((κ a B1) * (ρ B2)) ∂μ := by
    rw [Measure.prod_apply hpre_meas]
    simp only [Set.preimage_ofPred_eq]
    simp_rw [hinner]
    rw [Measure.lintegral_compProd hg]
    refine lintegral_congr fun a ↦ ?_
    have hb_int : ∫⁻ b, (if b ∈ B1 then
        (ν (Prod.mk a ⁻¹' C)) * (ρ B2) else 0) ∂κ a =
        ((ν (Prod.mk a ⁻¹' C)) * (ρ B2)) * (κ a B1) := by
      have hrewrite : (fun b => if b ∈ B1 then
          (ν (Prod.mk a ⁻¹' C)) * (ρ B2) else 0) =
          B1.indicator (fun _ => (ν (Prod.mk a ⁻¹' C)) * (ρ B2)) := by
        funext b
        by_cases hb : b ∈ B1 <;> simp [hb]
      rw [hrewrite, lintegral_indicator_const hB1]
    rw [hb_int]
    ac_rfl
  -- right-hand side
  have hR : ((μ.prod ν) ⊗ₘ K) (C ×ˢ (B1 ×ˢ B2)) =
      ∫⁻ a, (ν (Prod.mk a ⁻¹' C)) * ((κ a B1) * (ρ B2)) ∂μ := by
    rw [Measure.compProd_apply_prod hC (hB1.prod hB2)]
    have hKval : ∀ ac : α × γ, K ac (B1 ×ˢ B2) = (κ ac.1 B1) * (ρ B2) := by
      intro ac
      simp [K, Kernel.prod_apply_prod]
    simp_rw [hKval]
    have hf_meas : Measurable fun ac : α × γ ↦ (κ ac.1 B1) * (ρ B2) :=
      ((κ.measurable_coe hB1).comp measurable_fst).mul_const (ρ B2)
    have hind_meas : Measurable fun ac : α × γ ↦
        C.indicator (fun ac ↦ (κ ac.1 B1) * (ρ B2)) ac :=
      hf_meas.indicator hC
    change (∫⁻ ac in C, (κ ac.1 B1) * (ρ B2) ∂(μ.prod ν)) = _
    rw [← lintegral_indicator hC, lintegral_prod _ hind_meas.aemeasurable]
    refine lintegral_congr fun a ↦ ?_
    have hinner2 : ∫⁻ c, C.indicator (fun ac : α × γ ↦ (κ ac.1 B1) * (ρ B2)) (a, c) ∂ν =
        (ν (Prod.mk a ⁻¹' C)) * ((κ a B1) * (ρ B2)) := by
      have hset : (fun c : γ ↦ C.indicator (fun ac : α × γ ↦ (κ ac.1 B1) * (ρ B2)) (a, c)) =
          (Prod.mk a ⁻¹' C).indicator (fun _ ↦ (κ a B1) * (ρ B2)) := by
        funext c
        by_cases hc : (a, c) ∈ C <;> simp [hc]
      rw [hset, lintegral_indicator_const (hC.preimage (measurable_prodMk_left))]
      ac_rfl
    rw [hinner2]
  rw [hL, hR]

end KernelProductTools

/-! ### The future conditional law of the clock chain -/

section FutureLaw

variable {S : Type*} [MeasurableSpace S]

/-- The past state and past clocks at the `n`-th step. -/
private abbrev Past (S : Type*) [MeasurableSpace S] (n : ℕ) :=
  (Set.Iic n → S) × (Fin n → ℝ)

private abbrev pastOf (n : ℕ) (p : (ℕ → S) × (ℕ → ℝ)) : Past S n :=
  (Preorder.restrictLe (π := fun _ : ℕ ↦ S) n p.1, preG n p.2)

private lemma measurable_pastOf (n : ℕ) : Measurable (pastOf (S := S) n) :=
  ((Preorder.measurable_restrictLe n).comp measurable_fst).prodMk
    ((measurable_preG n).comp measurable_snd)

/-- The law of the clock sequence prefix `g 0, ..., g (n - 1)`. -/
private lemma map_preG_clockExpLaw (n : ℕ) :
    clockExpLaw.map (preG n) =
      Measure.pi fun _ : Fin n ↦ (expMeasure (1 : ℝ) : Measure ℝ) := by
  let gSplit : (ℕ → ℝ) → (Fin n → ℝ) × (ℝ × (ℕ → ℝ)) :=
    fun g ↦ (preG n g, g n, tailG n g)
  have hgSplit_meas : Measurable gSplit :=
    (measurable_preG n).prodMk ((measurable_pi_apply n).prodMk (measurable_tailG n))
  have h := congrArg (fun μ : Measure ((Fin n → ℝ) × (ℝ × (ℕ → ℝ))) ↦ μ.map Prod.fst)
    (map_split_clockExpLaw n)
  have h1 : (clockExpLaw.map gSplit).map Prod.fst = clockExpLaw.map (preG n) := by
    rw [Measure.map_map measurable_fst hgSplit_meas]
    rfl
  have h2 : ((Measure.pi fun _ : Fin n ↦ (expMeasure (1 : ℝ) : Measure ℝ)).prod
      ((expMeasure (1 : ℝ)).prod clockExpLaw)).map Prod.fst =
      Measure.pi fun _ : Fin n ↦ (expMeasure (1 : ℝ) : Measure ℝ) := by
    rw [Measure.map_fst_prod]
    have _ : IsProbabilityMeasure ((expMeasure (1 : ℝ)).prod clockExpLaw) := inferInstance
    simp
  rw [h1, h2] at h
  exact h

/-- The partial sum of holding times at the `n`-th step, as a function of the past only. -/
private noncomputable def pastHoldingSum (α : Kernel S S) (n : ℕ) (pre : Past S n) : ℝ≥0∞ :=
  ∑ k : Fin n,
    ENNReal.ofReal (pre.2 k) /
      α (pre.1 ⟨k.1, Set.mem_Iic.2 (Nat.le_of_lt k.2)⟩) Set.univ

private lemma pastHoldingSum_pastOf (α : Kernel S S) (n : ℕ)
    (p : (ℕ → S) × (ℕ → ℝ)) :
    pastHoldingSum α n (pastOf n p) = holdingSum α p.1 p.2 n := by
  unfold pastHoldingSum holdingSum
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rfl

private lemma measurable_pastHoldingSum (α : Kernel S S) (n : ℕ) :
    Measurable (pastHoldingSum α n) := by
  unfold pastHoldingSum
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  have hg : Measurable fun pre : Past S n ↦ ENNReal.ofReal (pre.2 k) :=
    ((measurable_pi_apply k).comp measurable_snd).ennreal_ofReal
  have hr : Measurable fun pre : Past S n ↦
      α (pre.1 ⟨k.1, Set.mem_Iic.2 (Nat.le_of_lt k.2)⟩) Set.univ :=
    (α.measurable_coe MeasurableSet.univ).comp
      ((measurable_pi_apply _).comp measurable_fst)
  exact hg.div hr

/-- The time already spent since the beginning, shifted by `s`, measured in the units of the
clock at the last state of the past. -/
private noncomputable def pastShiftA (α : Kernel S S) (n : ℕ) (s : ℝ≥0) (pre : Past S n) : ℝ :=
  ((s : ℝ) - (pastHoldingSum α n pre).toReal) *
    (α (lastY n pre.1) Set.univ).toReal

private lemma measurable_pastShiftA (α : Kernel S S) (n : ℕ) (s : ℝ≥0) :
    Measurable (pastShiftA α n s) := by
  unfold pastShiftA
  have hτ : Measurable fun pre : Past S n ↦ (pastHoldingSum α n pre).toReal :=
    (measurable_pastHoldingSum α n).ennreal_toReal
  have hrate : Measurable fun pre : Past S n ↦ (α (lastY n pre.1) Set.univ).toReal :=
    ((α.measurable_coe MeasurableSet.univ).comp
      ((measurable_lastY n).comp measurable_fst)).ennreal_toReal
  exact (measurable_const.sub hτ).mul hrate

/-- The weight of the survival of the current clock until time `s`. -/
private noncomputable def futureWeight (α : Kernel S S) (n : ℕ) (s : ℝ≥0)
    (pre : Past S n) : ℝ≥0∞ :=
  if pastHoldingSum α n pre ≤ (s : ℝ≥0∞) then
    ENNReal.ofReal (Real.exp (-(pastShiftA α n s pre)))
  else 0

private lemma measurable_futureWeight (α : Kernel S S) (n : ℕ) (s : ℝ≥0) :
    Measurable (futureWeight α n s) := by
  unfold futureWeight
  have hmeas : MeasurableSet {pre : Past S n | pastHoldingSum α n pre ≤ (s : ℝ≥0∞)} :=
    (measurable_pastHoldingSum α n) measurableSet_Iic
  exact Measurable.ite hmeas
    ((measurable_pastShiftA α n s).neg.exp.ennreal_ofReal) measurable_const

/-- The conditional law of the future `(shiftPath n y, (g n, tailG n g))` given the past. -/
private noncomputable def future3Kernel (κ : Kernel S S) [IsMarkovKernel κ] (n : ℕ) :
    Kernel (Past S n) ((ℕ → S) × (ℝ × (ℕ → ℝ))) :=
  Kernel.prod (Kernel.comap (tailPreKernel κ n) Prod.fst measurable_fst)
    (Kernel.const (Past S n) ((expMeasure (1 : ℝ)).prod clockExpLaw))

private lemma future3Kernel_apply (κ : Kernel S S) [IsMarkovKernel κ] (n : ℕ)
    (pre : Past S n) :
    future3Kernel κ n pre =
      (tailPreKernel κ n pre.1).prod ((expMeasure (1 : ℝ)).prod clockExpLaw) := by
  rw [future3Kernel, Kernel.prod_apply, Kernel.const_apply, Kernel.comap_apply]

/-- The conditional law of the shifted future path `(shiftPath n y, shiftResidual ...)` given the
past, where the remaining holding time is shifted by `pastShiftA` and weighted by its survival
probability. -/
private noncomputable def futureKernel (α : Kernel S S) (n : ℕ) (s : ℝ≥0) :
    Kernel (Past S n) ((ℕ → S) × (ℕ → ℝ)) where
  toFun pre := futureWeight α n s pre • clockChainLawKernel α (lastY n pre.1)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun T hT ↦ ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    have hw : Measurable (futureWeight α n s) := measurable_futureWeight α n s
    have hk : Measurable fun pre : Past S n ↦
        (clockChainLawKernel α (lastY n pre.1)) T :=
      (Kernel.measurable_coe (clockChainLawKernel α) hT).comp
        ((measurable_lastY n).comp measurable_fst)
    exact hw.mul hk

private lemma futureKernel_apply (α : Kernel S S) (n : ℕ) (s : ℝ≥0) (pre : Past S n) :
    futureKernel α n s pre =
      futureWeight α n s pre • clockChainLawKernel α (lastY n pre.1) := rfl

/-- The pushforward of the clock-chain law along the past and the unshifted future. -/
private lemma map_future3 (κ : Kernel S S) [IsMarkovKernel κ] {ν : Measure S}
    [IsProbabilityMeasure ν] (n : ℕ) :
    let Ppath : Measure (ℕ → S) := ν.bind κ.pathKernel
    let Q : Measure ((ℕ → S) × (ℕ → ℝ)) := Ppath.prod clockExpLaw
    Q.map (fun p ↦ (pastOf n p, (shiftPath n p.1, (p.2 n, tailG n p.2)))) =
      (Q.map (pastOf n)) ⊗ₘ future3Kernel κ n := by
  intro Ppath Q
  have hPpath : IsProbabilityMeasure Ppath := inferInstance
  have hQ : IsProbabilityMeasure Q := inferInstance
  let yMap : (ℕ → S) → (Set.Iic n → S) × (ℕ → S) :=
    fun y ↦ (Preorder.restrictLe (π := fun _ : ℕ ↦ S) n y, shiftPath n y)
  let gMap : (ℕ → ℝ) → (Fin n → ℝ) × (ℝ × (ℕ → ℝ)) :=
    fun g ↦ (preG n g, g n, tailG n g)
  have hyMap_meas : Measurable yMap :=
    (Preorder.measurable_restrictLe n).prodMk (Measurable.of_eval fun k ↦ measurable_pi_apply (k + n))
  have hgMap_meas : Measurable gMap :=
    (measurable_preG n).prodMk ((measurable_pi_apply n).prodMk (measurable_tailG n))
  have hprod : Q.map (Prod.map yMap gMap) =
      (Ppath.map yMap).prod (clockExpLaw.map gMap) := by
    have h := Measure.map_prod_map Ppath clockExpLaw hyMap_meas hgMap_meas
    exact h.symm
  have hy_law : Ppath.map yMap =
      (Ppath.map (Preorder.restrictLe (π := fun _ : ℕ ↦ S) n)) ⊗ₘ tailPreKernel κ n :=
    pathKernel_prefix_shift_eq κ n
  have hg_law : clockExpLaw.map gMap =
      (Measure.pi fun _ : Fin n ↦ (expMeasure (1 : ℝ) : Measure ℝ)).prod
        ((expMeasure (1 : ℝ)).prod clockExpLaw) :=
    map_split_clockExpLaw n
  have hswap : (((Ppath.map (Preorder.restrictLe (π := fun _ : ℕ ↦ S) n)) ⊗ₘ
        tailPreKernel κ n).prod
        ((Measure.pi fun _ : Fin n ↦ (expMeasure (1 : ℝ) : Measure ℝ)).prod
          ((expMeasure (1 : ℝ)).prod clockExpLaw))).map swap4 =
      ((Ppath.map (Preorder.restrictLe (π := fun _ : ℕ ↦ S) n)).prod
          (Measure.pi fun _ : Fin n ↦ (expMeasure (1 : ℝ) : Measure ℝ))) ⊗ₘ
        (Kernel.prod (Kernel.comap (tailPreKernel κ n) Prod.fst measurable_fst)
          (Kernel.const (Past S n) ((expMeasure (1 : ℝ)).prod clockExpLaw))) := by
    exact swap4_compProd_prod
  have hΦ_eq : (fun p : (ℕ → S) × (ℕ → ℝ) ↦
      (pastOf n p, (shiftPath n p.1, (p.2 n, tailG n p.2)))) =
      swap4 ∘ Prod.map yMap gMap := by
    funext p
    rfl
  have hpast_eq : Q.map (pastOf n) =
      (Ppath.map (Preorder.restrictLe (π := fun _ : ℕ ↦ S) n)).prod
        (Measure.pi fun _ : Fin n ↦ (expMeasure (1 : ℝ) : Measure ℝ)) := by
    have hpast_meas : Measurable (pastOf (S := S) n) := measurable_pastOf n
    have hfun : pastOf n = Prod.map (Preorder.restrictLe (π := fun _ : ℕ ↦ S) n) (preG n) := rfl
    rw [hfun]
    have h := Measure.map_prod_map Ppath clockExpLaw
      (Preorder.measurable_restrictLe n) (measurable_preG n)
    rw [map_preG_clockExpLaw n] at h
    exact h.symm
  have hpair_meas : Measurable (Prod.map yMap gMap) := hyMap_meas.prodMap hgMap_meas
  rw [hΦ_eq, ← Measure.map_map measurable_swap4 hpair_meas, hprod, hy_law, hg_law]
  change (((Ppath.map (Preorder.restrictLe (π := fun _ : ℕ ↦ S) n)) ⊗ₘ tailPreKernel κ n).prod
      ((Measure.pi fun _ : Fin n ↦ (expMeasure (1 : ℝ) : Measure ℝ)).prod
        ((expMeasure (1 : ℝ)).prod clockExpLaw))).map swap4 = _
  rw [hswap, hpast_eq, future3Kernel]

end FutureLaw

section FutureShift

variable {S : Type*} [MeasurableSpace S]

private lemma shiftResidual_eq_toSeq (n : ℕ) (a : ℝ) (g : ℕ → ℝ) :
    shiftResidual n a g = toSeq (g n - a, tailG n g) := by
  funext k
  by_cases hk : k = 0
  · subst hk
    simp [shiftResidual, toSeq]
  · have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hk)
    simp only [shiftResidual, toSeq, hk, ↓reduceIte]
    congr 1
    omega

private lemma pastShiftA_nonneg (α : Kernel S S) (n : ℕ) (s : ℝ≥0) {pre : Past S n}
    (hpre : pastHoldingSum α n pre ≤ (s : ℝ≥0∞)) : 0 ≤ pastShiftA α n s pre := by
  have hs_ne_top : (s : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hτ : (pastHoldingSum α n pre).toReal ≤ (s : ℝ) := by
    have := ENNReal.toReal_mono hs_ne_top hpre
    simpa using this
  have hrate : 0 ≤ (α (lastY n pre.1) Set.univ).toReal := ENNReal.toReal_nonneg
  exact mul_nonneg (sub_nonneg.2 hτ) hrate

/-- The future map from a pair `(past, (yTail, (cur, tail)))` to `(past, (yTail, shifted clock))`.
-/
private noncomputable def futureShiftMap (α : Kernel S S) (n : ℕ) (s : ℝ≥0) :
    Past S n × ((ℕ → S) × (ℝ × (ℕ → ℝ))) → Past S n × ((ℕ → S) × (ℕ → ℝ)) :=
  fun q ↦ (q.1, (q.2.1, toSeq (q.2.2.1 - pastShiftA α n s q.1, q.2.2.2)))

private lemma measurable_futureShiftMap (α : Kernel S S) (n : ℕ) (s : ℝ≥0) :
    Measurable (futureShiftMap α n s) := by
  refine measurable_fst.prodMk ?_
  refine (measurable_fst.comp measurable_snd).prodMk ?_
  have hcur : Measurable fun q : Past S n × ((ℕ → S) × (ℝ × (ℕ → ℝ))) ↦ q.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have htail : Measurable fun q : Past S n × ((ℕ → S) × (ℝ × (ℕ → ℝ))) ↦ q.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hpre : Measurable fun q : Past S n × ((ℕ → S) × (ℝ × (ℕ → ℝ))) ↦ q.1 := measurable_fst
  have ha : Measurable fun q : Past S n × ((ℕ → S) × (ℝ × (ℕ → ℝ))) ↦
      pastShiftA α n s q.1 := (measurable_pastShiftA α n s).comp hpre
  exact measurable_toSeq.comp ((hcur.sub ha).prodMk htail)

/-- The set of pairs `(past, future)` where the current clock is still running at time `s`. -/
private noncomputable def futureRestrictSet (α : Kernel S S) (n : ℕ) (s : ℝ≥0) :
    Set (Past S n × ((ℕ → S) × (ℝ × (ℕ → ℝ)))) :=
  {q | pastHoldingSum α n q.1 ≤ (s : ℝ≥0∞) ∧
    q.2.2.1 > pastShiftA α n s q.1}

private lemma measurableSet_futureRestrictSet (α : Kernel S S) (n : ℕ) (s : ℝ≥0) :
    MeasurableSet (futureRestrictSet α n s) := by
  have h1 : MeasurableSet {q : Past S n × ((ℕ → S) × (ℝ × (ℕ → ℝ))) |
      pastHoldingSum α n q.1 ≤ (s : ℝ≥0∞)} :=
    ((measurable_pastHoldingSum α n).comp measurable_fst) measurableSet_Iic
  have hcur : Measurable fun q : Past S n × ((ℕ → S) × (ℝ × (ℕ → ℝ))) ↦ q.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have ha : Measurable fun q : Past S n × ((ℕ → S) × (ℝ × (ℕ → ℝ))) ↦
      pastShiftA α n s q.1 := (measurable_pastShiftA α n s).comp measurable_fst
  have h2 : MeasurableSet {q : Past S n × ((ℕ → S) × (ℝ × (ℕ → ℝ))) |
      pastShiftA α n s q.1 < q.2.2.1} :=
    measurableSet_lt ha hcur
  exact h1.inter h2

/-- The set of clock-chain pairs where the clock has not jumped at time `s`. -/
private noncomputable def futureGoodSet (α : Kernel S S) (n : ℕ) (s : ℝ≥0) :
    Set ((ℕ → S) × (ℕ → ℝ)) :=
  {p | pastHoldingSum α n (pastOf n p) ≤ (s : ℝ≥0∞) ∧
    p.2 n > pastShiftA α n s (pastOf n p)}

private lemma measurableSet_futureGoodSet (α : Kernel S S) (n : ℕ) (s : ℝ≥0) :
    MeasurableSet (futureGoodSet α n s) := by
  have hpast : Measurable (pastOf (S := S) n) := measurable_pastOf n
  have h1 : MeasurableSet {p : (ℕ → S) × (ℕ → ℝ) |
      pastHoldingSum α n (pastOf n p) ≤ (s : ℝ≥0∞)} :=
    ((measurable_pastHoldingSum α n).comp hpast) measurableSet_Iic
  have h2 : MeasurableSet {p : (ℕ → S) × (ℕ → ℝ) |
      pastShiftA α n s (pastOf n p) < p.2 n} :=
    measurableSet_lt ((measurable_pastShiftA α n s).comp hpast) (measurable_pi_apply n |>.comp measurable_snd)
  exact h1.inter h2

private instance future3Kernel_isMarkovKernel (κ : Kernel S S) [IsMarkovKernel κ] (n : ℕ) :
    IsMarkovKernel (future3Kernel κ n) := by
  unfold future3Kernel
  infer_instance

private lemma futureWeight_le_one (α : Kernel S S) (n : ℕ) (s : ℝ≥0) (pre : Past S n) :
    futureWeight α n s pre ≤ 1 := by
  unfold futureWeight
  split_ifs with hpre
  · have ha : 0 ≤ pastShiftA α n s pre := pastShiftA_nonneg α n s hpre
    have hexp : Real.exp (-(pastShiftA α n s pre)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hexp
  · exact zero_le

private instance futureKernel_isFiniteKernel (α : Kernel S S) (n : ℕ) (s : ℝ≥0) :
    IsFiniteKernel (futureKernel α n s) := by
  refine ⟨⟨1, ENNReal.one_lt_top, fun pre => ?_⟩⟩
  rw [futureKernel_apply, Measure.smul_apply, smul_eq_mul]
  have h1 : (clockChainLawKernel α (lastY n pre.1)) Set.univ = 1 := by
    rw [clockChainLawKernel_apply, ← Set.univ_prod_univ, Measure.prod_prod,
      measure_univ, measure_univ, mul_one]
  rw [h1, mul_one]
  exact futureWeight_le_one α n s pre

end FutureShift

private lemma future3Kernel_measure_shift (α : Kernel S S) (n : ℕ) (s : ℝ≥0)
    (pre : Past S n) (hpre : pastHoldingSum α n pre ≤ (s : ℝ≥0∞)) {B1 : Set (ℕ → S)}
    (_hB1 : MeasurableSet B1) {B2 : Set (ℕ → ℝ)} (hB2 : MeasurableSet B2) :
    future3Kernel α.jumpKernel n pre
      (B1 ×ˢ {q : ℝ × (ℕ → ℝ) | q.1 > pastShiftA α n s pre ∧
        toSeq (q.1 - pastShiftA α n s pre, q.2) ∈ B2}) =
      (tailPreKernel α.jumpKernel n pre.1 B1) *
        (ENNReal.ofReal (Real.exp (-(pastShiftA α n s pre))) * clockExpLaw B2) := by
  rw [future3Kernel_apply, Measure.prod_prod]
  have ha : 0 ≤ pastShiftA α n s pre := pastShiftA_nonneg α n s hpre
  rw [pair_restrict_shift_toSeq ha hB2]

/-- Conditional on the past, the future with the residual clock shifted has law given by
`futureKernel`. -/
private lemma map_futureShiftMap_compProd (α : Kernel S S) (n : ℕ) (s : ℝ≥0)
    (μ : Measure (Past S n)) [IsProbabilityMeasure μ] :
    (((μ ⊗ₘ future3Kernel α.jumpKernel n).restrict
        (futureRestrictSet α n s)).map (futureShiftMap α n s)) =
      (μ.restrict {pre | pastHoldingSum α n pre ≤ (s : ℝ≥0∞)}) ⊗ₘ
        futureKernel α n s := by
  classical
  let K : Kernel (Past S n) ((ℕ → S) × (ℝ × (ℕ → ℝ))) := future3Kernel α.jumpKernel n
  let FK : Kernel (Past S n) ((ℕ → S) × (ℕ → ℝ)) := futureKernel α n s
  let H : Set (Past S n × ((ℕ → S) × (ℝ × (ℕ → ℝ)))) := futureRestrictSet α n s
  let F : Past S n × ((ℕ → S) × (ℝ × (ℕ → ℝ))) → Past S n × ((ℕ → S) × (ℕ → ℝ)) :=
    futureShiftMap α n s
  let T : Set (Past S n) := {pre | pastHoldingSum α n pre ≤ (s : ℝ≥0∞)}
  have hF_meas : Measurable F := measurable_futureShiftMap α n s
  have hH_meas : MeasurableSet H := measurableSet_futureRestrictSet α n s
  have hT_meas : MeasurableSet T := (measurable_pastHoldingSum α n) measurableSet_Iic
  have hK_prob : IsProbabilityMeasure (μ ⊗ₘ K) :=
    ⟨by rw [Measure.compProd_apply_univ]; exact measure_univ⟩
  have hfin : IsFiniteMeasure (((μ ⊗ₘ K).restrict H).map F) := inferInstance
  refine ext_prod_of_rect fun {C B1 B2} hC hB1 hB2 ↦ ?_
  let S0 : Set (Past S n × ((ℕ → S) × (ℝ × (ℕ → ℝ)))) :=
    {q | q.1 ∈ C ∧ pastHoldingSum α n q.1 ≤ (s : ℝ≥0∞) ∧ q.2.1 ∈ B1 ∧
      q.2.2.1 > pastShiftA α n s q.1 ∧
      toSeq (q.2.2.1 - pastShiftA α n s q.1, q.2.2.2) ∈ B2}
  have hS0_meas : MeasurableSet S0 := by
    have hq1 : Measurable fun q : Past S n × ((ℕ → S) × (ℝ × (ℕ → ℝ))) ↦ q.1 := measurable_fst
    have hy : Measurable fun q : Past S n × ((ℕ → S) × (ℝ × (ℕ → ℝ))) ↦ q.2.1 :=
      measurable_fst.comp measurable_snd
    have hcur : Measurable fun q : Past S n × ((ℕ → S) × (ℝ × (ℕ → ℝ))) ↦ q.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have htail : Measurable fun q : Past S n × ((ℕ → S) × (ℝ × (ℕ → ℝ))) ↦ q.2.2.2 :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    have ha : Measurable fun q : Past S n × ((ℕ → S) × (ℝ × (ℕ → ℝ))) ↦
        pastShiftA α n s q.1 := (measurable_pastShiftA α n s).comp hq1
    have hto : Measurable fun q : Past S n × ((ℕ → S) × (ℝ × (ℕ → ℝ))) ↦
        toSeq (q.2.2.1 - pastShiftA α n s q.1, q.2.2.2) :=
      measurable_toSeq.comp ((hcur.sub ha).prodMk htail)
    have h1 : MeasurableSet {q : Past S n × ((ℕ → S) × (ℝ × (ℕ → ℝ))) | q.1 ∈ C} :=
      hC.preimage hq1
    have h2 : MeasurableSet {q : Past S n × ((ℕ → S) × (ℝ × (ℕ → ℝ))) |
        pastHoldingSum α n q.1 ≤ (s : ℝ≥0∞)} :=
      (((measurable_pastHoldingSum α n).comp hq1) measurableSet_Iic)
    have h3 : MeasurableSet {q : Past S n × ((ℕ → S) × (ℝ × (ℕ → ℝ))) | q.2.1 ∈ B1} :=
      hB1.preimage hy
    have h4 : MeasurableSet {q : Past S n × ((ℕ → S) × (ℝ × (ℕ → ℝ))) |
        pastShiftA α n s q.1 < q.2.2.1} := measurableSet_lt ha hcur
    have h5 : MeasurableSet {q : Past S n × ((ℕ → S) × (ℝ × (ℕ → ℝ))) |
        toSeq (q.2.2.1 - pastShiftA α n s q.1, q.2.2.2) ∈ B2} := hB2.preimage hto
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  have hpre_set : F ⁻¹' (C ×ˢ (B1 ×ˢ B2)) ∩ H = S0 := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, S0, F, H, futureShiftMap,
      futureRestrictSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hqC, hqB1, hqB2⟩, hτ, hcur⟩
      exact ⟨hqC, hτ, hqB1, hcur, hqB2⟩
    · rintro ⟨hqC, hτ, hqB1, hcur, hqB2⟩
      exact ⟨⟨hqC, hqB1, hqB2⟩, hτ, hcur⟩
  have hL : (((μ ⊗ₘ K).restrict H).map F) (C ×ˢ (B1 ×ˢ B2)) =
      ∫⁻ pre, (if pre ∈ C ∧ pre ∈ T then
        (tailPreKernel α.jumpKernel n pre.1 B1) *
          (ENNReal.ofReal (Real.exp (-(pastShiftA α n s pre))) * clockExpLaw B2)
        else 0) ∂μ := by
    rw [Measure.map_apply hF_meas (hC.prod (hB1.prod hB2)),
      Measure.restrict_apply (hF_meas (hC.prod (hB1.prod hB2))), hpre_set,
      Measure.compProd_apply hS0_meas]
    refine lintegral_congr fun pre ↦ ?_
    by_cases hcond : pre ∈ C ∧ pre ∈ T
    · have hτ : pastHoldingSum α n pre ≤ (s : ℝ≥0∞) := hcond.2
      have hset : Prod.mk pre ⁻¹' S0 =
          B1 ×ˢ {q : ℝ × (ℕ → ℝ) | q.1 > pastShiftA α n s pre ∧
            toSeq (q.1 - pastShiftA α n s pre, q.2) ∈ B2} := by
        ext q
        simp only [Set.mem_preimage, Set.mem_prod, S0, Set.mem_ofPred_eq, hcond, true_and]
        tauto
      rw [hset, ite_eq_left hcond]
      exact future3Kernel_measure_shift α n s pre hτ hB1 hB2
    · have hset : Prod.mk pre ⁻¹' S0 = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro q hq
        simp only [Set.mem_preimage, S0, Set.mem_ofPred_eq] at hq
        obtain ⟨hCpre, hτ, _⟩ := hq
        exact hcond ⟨hCpre, hτ⟩
      rw [hset, measure_empty, ite_eq_right hcond]
  have hR : ((μ.restrict T) ⊗ₘ FK) (C ×ˢ (B1 ×ˢ B2)) =
      ∫⁻ pre, (if pre ∈ C ∧ pre ∈ T then FK pre (B1 ×ˢ B2) else 0) ∂μ := by
    rw [Measure.compProd_apply_prod hC (hB1.prod hB2)]
    have hrest : ∫⁻ pre in C, FK pre (B1 ×ˢ B2) ∂(μ.restrict T) =
        ∫⁻ pre, (C ∩ T).indicator (fun pre ↦ FK pre (B1 ×ˢ B2)) pre ∂μ := by
      rw [show ∫⁻ pre in C, FK pre (B1 ×ˢ B2) ∂(μ.restrict T) =
          ∫⁻ pre, FK pre (B1 ×ˢ B2) ∂((μ.restrict T).restrict C) from rfl,
        Measure.restrict_restrict hC, ← lintegral_indicator (hC.inter hT_meas)]
    rw [hrest]
    refine lintegral_congr fun pre ↦ ?_
    by_cases hcond : pre ∈ C ∧ pre ∈ T
    · simp [Set.indicator, hcond]
    · simp [Set.indicator, hcond]
  rw [hL, hR]
  refine lintegral_congr fun pre ↦ ?_
  by_cases hcond : pre ∈ C ∧ pre ∈ T
  · have hτ : pastHoldingSum α n pre ≤ (s : ℝ≥0∞) := hcond.2
    rw [ite_eq_left hcond, ite_eq_left hcond]
    rw [futureKernel_apply, Measure.smul_apply, smul_eq_mul]
    unfold futureWeight
    rw [ite_eq_left hτ]
    rw [clockChainLawKernel_apply, Measure.prod_prod]
    have htail : tailPreKernel α.jumpKernel n pre.1 = (α.jumpKernel).pathKernel (lastY n pre.1) :=
      rfl
    rw [htail]
    ac_rfl
  · rw [ite_eq_right hcond, ite_eq_right hcond]

/-- The conditional law of the clock path at time `s` and its future, after restricting to the
event that the clock has not jumped at time `s`. -/
private lemma map_restrict_futureShifted (α : Kernel S S) {ν : Measure S}
    [IsProbabilityMeasure ν] (n : ℕ) (s : ℝ≥0) :
    let Ppath : Measure (ℕ → S) := ν.bind α.jumpKernel.pathKernel
    let Q : Measure ((ℕ → S) × (ℕ → ℝ)) := Ppath.prod clockExpLaw
    (Q.restrict (futureGoodSet α n s)).map
      (fun p ↦ (pastOf n p, (shiftPath n p.1,
        shiftResidual n (pastShiftA α n s (pastOf n p)) p.2))) =
      (Q.map (pastOf n)).restrict {pre | pastHoldingSum α n pre ≤ (s : ℝ≥0∞)} ⊗ₘ
        futureKernel α n s := by
  intro Ppath Q
  have hQ : IsProbabilityMeasure Q := inferInstance
  have hμ : IsProbabilityMeasure (Q.map (pastOf (S := S) n)) :=
    ⟨by rw [Measure.map_apply (measurable_pastOf n) MeasurableSet.univ]; simp⟩
  let Φ3 : (ℕ → S) × (ℕ → ℝ) → Past S n × ((ℕ → S) × (ℝ × (ℕ → ℝ))) :=
    fun p ↦ (pastOf n p, (shiftPath n p.1, (p.2 n, tailG n p.2)))
  let Ψ : (ℕ → S) × (ℕ → ℝ) → Past S n × ((ℕ → S) × (ℕ → ℝ)) :=
    fun p ↦ (pastOf n p, (shiftPath n p.1,
      shiftResidual n (pastShiftA α n s (pastOf n p)) p.2))
  have hΦ3_meas : Measurable Φ3 := by
    refine (measurable_pastOf n).prodMk ?_
    have hy : Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦ shiftPath n p.1 :=
      (Measurable.of_eval fun k ↦ measurable_pi_apply (k + n)).comp measurable_fst
    have hcur : Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦ p.2 n :=
      (measurable_pi_apply n).comp measurable_snd
    have htail : Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦ tailG n p.2 :=
      (measurable_tailG n).comp measurable_snd
    exact hy.prodMk (hcur.prodMk htail)
  have hΨ_eq : Ψ = futureShiftMap α n s ∘ Φ3 := by
    funext p
    simp only [Function.comp_apply, Ψ, Φ3, futureShiftMap]
    rw [shiftResidual_eq_toSeq]
  have hH_meas : MeasurableSet (futureRestrictSet α n s) :=
    measurableSet_futureRestrictSet α n s
  have hG_eq : futureGoodSet α n s = Φ3 ⁻¹' futureRestrictSet α n s := by
    ext p
    simp [futureGoodSet, futureRestrictSet, Φ3, pastOf]
  change ((Q.restrict (futureGoodSet α n s)).map Ψ) = _
  rw [hΨ_eq, ← Measure.map_map (measurable_futureShiftMap α n s) hΦ3_meas,
    hG_eq, ← Measure.restrict_map hΦ3_meas hH_meas]
  rw [map_future3 (α.jumpKernel) (ν := ν) n]
  exact map_futureShiftMap_compProd α n s (Q.map (pastOf (S := S) n))

/-! ### The clock path as a pure jump path -/

section ClockPathProperties

private lemma tendsto_sum_range_nhds_top_iff_synth (f : ℕ → ℝ≥0∞) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, f k) atTop (𝓝 ∞) ↔ ∑' k, f k = ∞ := by
  constructor
  · intro h
    rw [ENNReal.tsum_eq_iSup_nat, iSup_eq_top]
    intro a ha
    obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt ha.ne
    have hfreq := (ENNReal.tendsto_nhds_top_iff_nat.1 h) M
    obtain ⟨N, hN⟩ := hfreq.exists
    exact ⟨N, lt_trans hM hN⟩
  · intro h
    refine ENNReal.tendsto_nhds_top fun M ↦ ?_
    rw [ENNReal.tsum_eq_iSup_nat] at h
    obtain ⟨N, hN⟩ := (iSup_eq_top.mp h) (M : ℝ≥0∞) (by simp)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun k _ _ ↦ zero_le)

private lemma tendsto_holdingSum_iff_tsum (α : Kernel S S) (y : ℕ → S) (g : ℕ → ℝ) :
    Tendsto (holdingSum α y g) atTop (𝓝 ∞) ↔
      ∑' n, ENNReal.ofReal (g n) / α (y n) Set.univ = ∞ :=
  tendsto_sum_range_nhds_top_iff_synth _

private lemma holdingSum_lt_succ_of_ne_top (α : Kernel S S) (hfin : α.IsPointwiseFinite)
    (y : ℕ → S) (g : ℕ → ℝ) (n : ℕ) (hg : 0 < g n)
    (hne : holdingSum α y g n ≠ ∞) :
    holdingSum α y g n < holdingSum α y g (n + 1) := by
  change (∑ k ∈ Finset.range n, ENNReal.ofReal (g k) / α (y k) Set.univ) <
    (∑ k ∈ Finset.range (n + 1), ENNReal.ofReal (g k) / α (y k) Set.univ)
  rw [Finset.sum_range_succ]
  refine ENNReal.lt_add_right hne ?_
  exact (ENNReal.div_pos (ENNReal.ofReal_pos.2 hg).ne' (hfin (y n)).ne).ne' 

private lemma exists_holdingSum_le_lt (τ : ℕ → ℝ≥0∞) (s : ℝ≥0) (h0 : τ 0 ≤ (s : ℝ≥0∞))
    (hτ : Tendsto τ atTop (𝓝 ∞)) :
    ∃ n, τ n ≤ (s : ℝ≥0∞) ∧ (s : ℝ≥0∞) < τ (n + 1) ∧
      sSup {m | τ m ≤ (s : ℝ≥0∞)} = n := by
  obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt (show (s : ℝ≥0∞) ≠ ∞ by simp)
  have hev : ∀ᶠ m in atTop, (M : ℝ≥0∞) < τ m :=
    (ENNReal.tendsto_nhds_top_iff_nat.1 hτ) M
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let N' := max N 1
  have hN'_ge : N ≤ N' := le_max_left _ _
  have hN'_pos : 0 < N' := lt_of_lt_of_le (by norm_num : 0 < 1) (le_max_right _ _)
  have hgt : ∀ m, N' ≤ m → (s : ℝ≥0∞) < τ m := by
    intro m hm
    exact lt_trans hM (hN m (le_trans hN'_ge hm))
  let A : Finset ℕ := (Finset.range (N' + 1)).filter (fun m ↦ τ m ≤ (s : ℝ≥0∞))
  have h0A : 0 ∈ A := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, h0⟩
  have hAne : A.Nonempty := ⟨0, h0A⟩
  let n := A.max' hAne
  have hnA : n ∈ A := Finset.max'_mem A hAne
  have hn_le : τ n ≤ (s : ℝ≥0∞) := (Finset.mem_filter.mp hnA).2
  have hn_next : (s : ℝ≥0∞) < τ (n + 1) := by
    by_contra hle
    have hn1le : τ (n + 1) ≤ (s : ℝ≥0∞) := le_of_not_gt hle
    have hn1_lt : n + 1 < N' + 1 := by
      by_contra hge
      have hN'le : N' ≤ n + 1 := by omega
      exact (not_lt.mpr hn1le) (hgt (n + 1) hN'le)
    have hn1A : n + 1 ∈ A := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hn1_lt, hn1le⟩
    have hle_max : n + 1 ≤ n := Finset.le_max' A (n + 1) hn1A
    omega
  have hbdd : BddAbove {m | τ m ≤ (s : ℝ≥0∞)} := by
    refine ⟨N', ?_⟩
    intro m hm
    by_contra hmn
    have hN'le : N' ≤ m := by omega
    exact (not_lt.mpr hm) (hgt m hN'le)
  have hsup : sSup {m | τ m ≤ (s : ℝ≥0∞)} = n := by
    apply le_antisymm
    · refine csSup_le ⟨0, h0⟩ ?_
      intro m hm
      by_contra hmn
      have hlt : n < m := by omega
      have hmle : m ≤ N' := by
        by_contra hge
        have hN'le : N' ≤ m := by omega
        exact (not_lt.mpr hm) (hgt m hN'le)
      have hmA : m ∈ A := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hm⟩
      exact (not_lt.mpr (Finset.le_max' A m hmA)) hlt
    · exact le_csSup hbdd hn_le
  exact ⟨n, hn_le, hn_next, hsup⟩

end ClockPathProperties

private lemma sSup_holdingSum_eq_of_tendsto (α : Kernel S S) (y : ℕ → S) (g : ℕ → ℝ)
    (s : ℝ≥0) (hτ : Tendsto (holdingSum α y g) atTop (𝓝 ∞)) {n : ℕ}
    (h1 : holdingSum α y g n ≤ (s : ℝ≥0∞))
    (h2 : (s : ℝ≥0∞) < holdingSum α y g (n + 1)) :
    sSup {m | holdingSum α y g m ≤ (s : ℝ≥0∞)} = n := by
  obtain ⟨n0, _, hn0gt, _⟩ :=
    exists_holdingSum_le_lt (holdingSum α y g) s (by simp [holdingSum]) hτ
  have hbdd : BddAbove {m | holdingSum α y g m ≤ (s : ℝ≥0∞)} := by
    refine ⟨n0, ?_⟩
    intro m hm
    by_contra hmn
    have hle : n0 + 1 ≤ m := by omega
    exact (not_lt.mpr hm) (lt_of_lt_of_le hn0gt (holdingSum_mono_synth α y g hle))
  apply le_antisymm
  · refine csSup_le ⟨0, by simp [holdingSum]⟩ ?_
    intro m hm
    by_contra hmn
    have hle : n + 1 ≤ m := by omega
    exact (not_lt.mpr hm) (lt_of_lt_of_le h2 (holdingSum_mono_synth α y g hle))
  · exact le_csSup hbdd h1

private lemma clockPath_eq_of_le_lt (α : Kernel S S) (y : ℕ → S) (g : ℕ → ℝ) (s : ℝ≥0)
    (hτ : Tendsto (holdingSum α y g) atTop (𝓝 ∞)) {n : ℕ}
    (h1 : holdingSum α y g n ≤ (s : ℝ≥0∞))
    (h2 : (s : ℝ≥0∞) < holdingSum α y g (n + 1)) :
    clockPath α y g s = y n := by
  unfold clockPath
  rw [sSup_holdingSum_eq_of_tendsto α y g s hτ h1 h2]

private lemma clockPath_zero_of_pos (α : Kernel S S) (hfin : α.IsPointwiseFinite)
    (y : ℕ → S) (g : ℕ → ℝ) (hg0 : 0 < g 0)
    (hτ : Tendsto (holdingSum α y g) atTop (𝓝 ∞)) :
    clockPath α y g 0 = y 0 := by
  refine clockPath_eq_of_le_lt α y g 0 hτ (by simp [holdingSum]) ?_
  have hst := holdingSum_lt_succ_of_ne_top α hfin y g 0 hg0 (by simp [holdingSum])
  simpa [holdingSum] using hst

private lemma exists_nnreal_gt_lt_coe {a : ℝ≥0} {b : ℝ≥0∞} (h : (a : ℝ≥0∞) < b) :
    ∃ u : ℝ≥0, a < u ∧ (u : ℝ≥0∞) < b := by
  obtain ⟨u, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  refine ⟨u, ?_, h2⟩
  exact_mod_cast h1

private lemma exists_nnreal_lt_gt_coe {a : ℝ≥0∞} {b : ℝ≥0} (h : a < (b : ℝ≥0∞)) :
    ∃ u : ℝ≥0, a < (u : ℝ≥0∞) ∧ u < b := by
  obtain ⟨u, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  refine ⟨u, h1, ?_⟩
  exact_mod_cast h2

private lemma clockPath_isPureJumpPath_of_good (α : Kernel S S) (hfin : α.IsPointwiseFinite)
    (y : ℕ → S) (g : ℕ → ℝ) (hpos : ∀ n, 0 < g n)
    (hτ : Tendsto (holdingSum α y g) atTop (𝓝 ∞)) :
    IsPureJumpPath (clockPath α y g) := by
  constructor
  · intro t
    obtain ⟨n, h1, h2, _⟩ :=
      exists_holdingSum_le_lt (holdingSum α y g) t (by simp [holdingSum]) hτ
    have hyt : clockPath α y g t = y n := clockPath_eq_of_le_lt α y g t hτ h1 h2
    obtain ⟨u, htu, hu⟩ := exists_nnreal_gt_lt_coe h2
    have hmem : Set.Ioo t u ∈ 𝓝[>] t := Ioo_mem_nhdsGT htu
    refine Filter.mem_of_superset hmem ?_
    intro s hs
    have h1s : holdingSum α y g n ≤ (s : ℝ≥0∞) :=
      le_trans h1 (by exact_mod_cast le_of_lt hs.1)
    have h2s : (s : ℝ≥0∞) < holdingSum α y g (n + 1) :=
      lt_trans (by exact_mod_cast hs.2) hu
    simp only [Set.mem_ofPred_eq]
    rw [clockPath_eq_of_le_lt α y g s hτ h1s h2s, hyt]
  · intro t
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from t.coe_nonneg) with ht0 | htpos
    · have ht0' : t = 0 := ht0.symm
      subst ht0'
      refine ⟨y 0, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact absurd hs (not_lt_of_ge s.coe_nonneg)
    · obtain ⟨n, h1, h2, _⟩ :=
        exists_holdingSum_le_lt (holdingSum α y g) t (by simp [holdingSum]) hτ
      have hyt : clockPath α y g t = y n := clockPath_eq_of_le_lt α y g t hτ h1 h2
      rcases lt_or_eq_of_le h1 with hlt | heq
      · -- the jump time is strictly before `t`
        obtain ⟨u, hnu, hut⟩ := exists_nnreal_lt_gt_coe
          (show holdingSum α y g n < (t : ℝ≥0∞) from hlt)
        refine ⟨y n, ?_⟩
        refine Filter.mem_of_superset (Ioo_mem_nhdsLT hut) ?_
        intro s hs
        have h1s : holdingSum α y g n ≤ (s : ℝ≥0∞) :=
          le_of_lt (lt_trans hnu (by exact_mod_cast hs.1))
        have h2s : (s : ℝ≥0∞) < holdingSum α y g (n + 1) :=
          lt_trans (by exact_mod_cast hs.2) h2
        simp only [Set.mem_ofPred_eq]
        rw [clockPath_eq_of_le_lt α y g s hτ h1s h2s]
      · -- `t` is itself a jump time
        have hn0 : n ≠ 0 := by
          intro hn
          subst hn
          have htne : (t : ℝ≥0∞) ≠ 0 := by
            exact_mod_cast ne_of_gt htpos
          exact htne (by rw [← heq, holdingSum]; simp)
        have hprev_le : holdingSum α y g (n - 1) ≤ holdingSum α y g n :=
          holdingSum_mono_synth α y g (Nat.sub_le n 1)
        have hne_top : holdingSum α y g (n - 1) ≠ ∞ :=
          ne_top_of_le_ne_top (by rw [heq]; exact ENNReal.coe_ne_top) hprev_le
        have hstrict : holdingSum α y g (n - 1) < holdingSum α y g n := by
          have hsucc : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn0)
          rw [← hsucc]
          exact holdingSum_lt_succ_of_ne_top α hfin y g (n - 1) (hpos (n - 1)) hne_top
        obtain ⟨u, hnu, hut⟩ := exists_nnreal_lt_gt_coe
          (show holdingSum α y g (n - 1) < (t : ℝ≥0∞) by rw [← heq]; exact hstrict)
        refine ⟨y (n - 1), ?_⟩
        refine Filter.mem_of_superset (Ioo_mem_nhdsLT hut) ?_
        intro s hs
        have h1s : holdingSum α y g (n - 1) ≤ (s : ℝ≥0∞) :=
          le_of_lt (lt_trans hnu (by exact_mod_cast hs.1))
        have h2s : (s : ℝ≥0∞) < holdingSum α y g (n - 1 + 1) := by
          have hsucc : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn0)
          rw [hsucc, heq]
          exact_mod_cast hs.2
        simp only [Set.mem_ofPred_eq]
        rw [clockPath_eq_of_le_lt α y g s hτ h1s h2s]

private lemma holdingSum_succ_eq (α : Kernel S S) (y : ℕ → S) (g : ℕ → ℝ) (n : ℕ) :
    holdingSum α y g (n + 1) =
      holdingSum α y g n + ENNReal.ofReal (g n) / α (y n) Set.univ := by
  rw [holdingSum, holdingSum, Finset.sum_range_succ]

private lemma lt_holdingSum_succ_iff (α : Kernel S S) (hfin : α.IsPointwiseFinite)
    (y : ℕ → S) (g : ℕ → ℝ) (n : ℕ) (s : ℝ≥0) (hgn : 0 < g n)
    (h1 : holdingSum α y g n ≤ (s : ℝ≥0∞)) :
    (s : ℝ≥0∞) < holdingSum α y g (n + 1) ↔
      g n > ((s : ℝ) - (holdingSum α y g n).toReal) *
        (α (y n) Set.univ).toReal := by
  have hτ_fin : holdingSum α y g n ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top h1
  have hc_fin : α (y n) Set.univ ≠ ∞ := (hfin (y n)).ne
  have hτ_le_s : (holdingSum α y g n).toReal ≤ (s : ℝ) := by
    have := ENNReal.toReal_mono ENNReal.coe_ne_top h1
    simpa using this
  set c := α (y n) Set.univ
  rw [holdingSum_succ_eq]
  by_cases hc0 : c = 0
  · have hdiv : ENNReal.ofReal (g n) / c = ∞ := by
      rw [hc0, ENNReal.div_zero (ENNReal.ofReal_pos.2 hgn).ne']
    have hright : g n > ((s : ℝ) - (holdingSum α y g n).toReal) * c.toReal := by
      rw [hc0]
      simp only [ENNReal.toReal_zero, mul_zero]
      exact hgn
    rw [hdiv]
    simp [hright]
  · have hcpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hc_fin
    have hc_coe : (c : ℝ≥0∞) = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc_fin).symm
    have hτ_coe : holdingSum α y g n = ENNReal.ofReal (holdingSum α y g n).toReal :=
      (ENNReal.ofReal_toReal hτ_fin).symm
    have hs_coe : (s : ℝ≥0∞) = ENNReal.ofReal (s : ℝ) := by simp
    have hdiv : ENNReal.ofReal (g n) / c = ENNReal.ofReal (g n / c.toReal) := by
      have h1 : ENNReal.ofReal (g n) / c = ENNReal.ofReal (g n) / ENNReal.ofReal c.toReal :=
        congrArg (fun x => ENNReal.ofReal (g n) / x) hc_coe
      rw [h1, ENNReal.ofReal_div_of_pos hcpos]
    rw [hτ_coe, hdiv, ← ENNReal.ofReal_add (ENNReal.toReal_nonneg) (div_nonneg hgn.le hcpos.le),
      hs_coe, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    constructor
    · intro h
      have h' : (s : ℝ) < (holdingSum α y g n).toReal + g n / c.toReal := by
        simpa using h
      have hmul : ((s : ℝ) - (holdingSum α y g n).toReal) * c.toReal < g n := by
        have : ((s : ℝ) - (holdingSum α y g n).toReal) < g n / c.toReal := by linarith
        exact (lt_div_iff₀ hcpos).1 this
      simpa [c] using hmul
    · intro h
      have hmul : ((s : ℝ) - (holdingSum α y g n).toReal) * c.toReal < g n := by
        simpa [c] using h
      have : ((s : ℝ) - (holdingSum α y g n).toReal) < g n / c.toReal :=
        (lt_div_iff₀ hcpos).2 hmul
      linarith [hτ_le_s]

private lemma holdingSum_shift_one (α : Kernel S S) (hfin : α.IsPointwiseFinite)
    (y : ℕ → S) (g : ℕ → ℝ) (n : ℕ) (s : ℝ≥0) (_hgn : 0 < g n)
    (h1 : holdingSum α y g n ≤ (s : ℝ≥0∞))
    (hcpos : 0 < α (y n) Set.univ)
    (hga : ((s : ℝ) - (holdingSum α y g n).toReal) * (α (y n) Set.univ).toReal ≤ g n) :
    holdingSum α y g (n + 1) =
      (s : ℝ≥0∞) + holdingSum α (shiftPath n y)
        (shiftResidual n (((s : ℝ) - (holdingSum α y g n).toReal) *
          (α (y n) Set.univ).toReal) g) 1 := by
  set τ := holdingSum α y g n with hτdef
  set c := α (y n) Set.univ with hcdef
  let a : ℝ := ((s : ℝ) - τ.toReal) * c.toReal
  have hτ_fin : τ ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top h1
  have hc_fin : c ≠ ∞ := (hfin (y n)).ne
  have hcpos_real : 0 < c.toReal := ENNReal.toReal_pos hcpos.ne' hc_fin
  have hτ_le_s : τ.toReal ≤ (s : ℝ) := by
    have := ENNReal.toReal_mono ENNReal.coe_ne_top h1
    simpa using this
  have ha_nonneg : 0 ≤ a := mul_nonneg (sub_nonneg.2 hτ_le_s) ENNReal.toReal_nonneg
  have hga_nonneg : 0 ≤ g n - a := sub_nonneg.2 hga
  have hτ_coe : τ = ENNReal.ofReal τ.toReal := (ENNReal.ofReal_toReal hτ_fin).symm
  have hc_coe : c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc_fin).symm
  have hs_coe : (s : ℝ≥0∞) = ENNReal.ofReal (s : ℝ) := by simp
  have hdiv_a : ENNReal.ofReal a / c = ENNReal.ofReal ((s : ℝ) - τ.toReal) := by
    have h1' : ENNReal.ofReal a / c = ENNReal.ofReal a / ENNReal.ofReal c.toReal :=
      congrArg (fun x => ENNReal.ofReal a / x) hc_coe
    rw [h1', ← ENNReal.ofReal_div_of_pos hcpos_real]
    congr 1
    simp only [a]
    field_simp [hcpos_real.ne']
  have hτ_add : τ + ENNReal.ofReal ((s : ℝ) - τ.toReal) = (s : ℝ≥0∞) := by
    have h1' : τ + ENNReal.ofReal ((s : ℝ) - τ.toReal) =
        ENNReal.ofReal τ.toReal + ENNReal.ofReal ((s : ℝ) - τ.toReal) :=
      congrArg (fun x => x + ENNReal.ofReal ((s : ℝ) - τ.toReal)) hτ_coe
    rw [h1', ← ENNReal.ofReal_add ENNReal.toReal_nonneg (sub_nonneg.2 hτ_le_s), hs_coe]
    congr 1
    ring
  have hdiv_g : ENNReal.ofReal (g n) / c =
      ENNReal.ofReal a / c + ENNReal.ofReal (g n - a) / c := by
    have hsum : g n = a + (g n - a) := by ring
    calc
      ENNReal.ofReal (g n) / c
          = ENNReal.ofReal (a + (g n - a)) / c := by rw [← hsum]
      _ = (ENNReal.ofReal a + ENNReal.ofReal (g n - a)) / c := by
            rw [ENNReal.ofReal_add ha_nonneg hga_nonneg]
      _ = ENNReal.ofReal a / c + ENNReal.ofReal (g n - a) / c := ENNReal.add_div
  have hrhs : holdingSum α (shiftPath n y) (shiftResidual n a g) 1 =
      ENNReal.ofReal (g n - a) / c := by
    rw [holdingSum]
    simp [shiftPath, shiftResidual, c]
  rw [holdingSum_succ_eq, hrhs]
  change τ + ENNReal.ofReal (g n) / c = (s : ℝ≥0∞) + ENNReal.ofReal (g n - a) / c
  rw [hdiv_g, ← add_assoc, hdiv_a, hτ_add]

private lemma holdingSum_shift_eq (α : Kernel S S) (hfin : α.IsPointwiseFinite)
    (y : ℕ → S) (g : ℕ → ℝ) (n : ℕ) (s : ℝ≥0) (hpos : ∀ k, 0 < g k)
    (h1 : holdingSum α y g n ≤ (s : ℝ≥0∞))
    (hcpos : 0 < α (y n) Set.univ)
    (hga : ((s : ℝ) - (holdingSum α y g n).toReal) * (α (y n) Set.univ).toReal ≤ g n) :
    ∀ k, 1 ≤ k →
      holdingSum α y g (n + k) = (s : ℝ≥0∞) +
        holdingSum α (shiftPath n y)
          (shiftResidual n (((s : ℝ) - (holdingSum α y g n).toReal) *
            (α (y n) Set.univ).toReal) g) k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
      exact holdingSum_shift_one α hfin y g n s (hpos n) h1 hcpos hga
  | succ k hk ih =>
      have hkpos : 1 ≤ k := hk
      have hrel1 : shiftResidual n (((s : ℝ) - (holdingSum α y g n).toReal) *
          (α (y n) Set.univ).toReal) g k = g (n + k) := by
        have hk0 : k ≠ 0 := by omega
        simp [shiftResidual, hk0]
      have hrel2 : shiftPath n y k = y (n + k) := by
        simp only [shiftPath]
        congr 1
        omega
      have hstep : holdingSum α y g (n + k + 1) =
          holdingSum α y g (n + k) + ENNReal.ofReal (g (n + k)) / α (y (n + k)) Set.univ := by
        rw [holdingSum_succ_eq]
      change holdingSum α y g (n + (k + 1)) = (s : ℝ≥0∞) +
        holdingSum α (shiftPath n y)
          (shiftResidual n (((s : ℝ) - (holdingSum α y g n).toReal) *
            (α (y n) Set.univ).toReal) g) (k + 1)
      rw [show n + (k + 1) = n + k + 1 by omega]
      rw [holdingSum_succ_eq, ih, add_assoc]
      congr 1
      rw [holdingSum_succ_eq, ← hrel1, ← hrel2]

private lemma mem_futureGoodSet_iff (α : Kernel S S) (hfin : α.IsPointwiseFinite)
    (p : (ℕ → S) × (ℕ → ℝ)) (n : ℕ) (s : ℝ≥0) (hgn : 0 < p.2 n) :
    p ∈ futureGoodSet α n s ↔
      holdingSum α p.1 p.2 n ≤ (s : ℝ≥0∞) ∧
        (s : ℝ≥0∞) < holdingSum α p.1 p.2 (n + 1) := by
  have hshift : pastShiftA α n s (pastOf n p) =
      ((s : ℝ) - (holdingSum α p.1 p.2 n).toReal) * (α (p.1 n) Set.univ).toReal := by
    unfold pastShiftA pastOf lastY
    rw [pastHoldingSum_pastOf]
    rfl
  simp only [futureGoodSet, Set.mem_ofPred_eq]
  rw [pastHoldingSum_pastOf, hshift]
  constructor
  · rintro ⟨h1, hga⟩
    refine ⟨h1, (lt_holdingSum_succ_iff α hfin p.1 p.2 n s hgn h1).2 ?_⟩
    exact hga
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    exact (lt_holdingSum_succ_iff α hfin p.1 p.2 n s hgn h1).1 h2

private lemma tendsto_holdingSum_shift (α : Kernel S S) (hfin : α.IsPointwiseFinite)
    (y : ℕ → S) (g : ℕ → ℝ) (n : ℕ) (s : ℝ≥0) (hpos : ∀ k, 0 < g k)
    (hτ : Tendsto (holdingSum α y g) atTop (𝓝 ∞))
    (h1 : holdingSum α y g n ≤ (s : ℝ≥0∞))
    (hcpos : 0 < α (y n) Set.univ)
    (hga : ((s : ℝ) - (holdingSum α y g n).toReal) * (α (y n) Set.univ).toReal ≤ g n) :
    Tendsto (holdingSum α (shiftPath n y)
      (shiftResidual n (((s : ℝ) - (holdingSum α y g n).toReal) *
        (α (y n) Set.univ).toReal) g)) atTop (𝓝 ∞) := by
  let a : ℝ := ((s : ℝ) - (holdingSum α y g n).toReal) * (α (y n) Set.univ).toReal
  let τ' := holdingSum α (shiftPath n y) (shiftResidual n a g)
  refine ENNReal.tendsto_nhds_top fun R ↦ ?_
  obtain ⟨R', hR'⟩ := ENNReal.exists_nat_gt
    (show (s : ℝ≥0∞) + (R : ℝ≥0∞) ≠ ∞ by simp)
  have hev : ∀ᶠ m in atTop, (R' : ℝ≥0∞) < holdingSum α y g m :=
    (ENNReal.tendsto_nhds_top_iff_nat.1 hτ) R'
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  filter_upwards [eventually_ge_atTop (max N n + 1)] with k hk
  have hk1 : 1 ≤ k := by omega
  have hrel : holdingSum α y g (n + k) = (s : ℝ≥0∞) + τ' k :=
    holdingSum_shift_eq α hfin y g n s hpos h1 hcpos hga k hk1
  have hNk : (R' : ℝ≥0∞) < holdingSum α y g (n + k) := by
    apply hN
    have h1 : N ≤ max N n := le_max_left _ _
    have h2 : n ≤ max N n := le_max_right _ _
    omega
  rw [hrel] at hNk
  by_contra hle
  push Not at hle
  have hsle : (s : ℝ≥0∞) + τ' k ≤ (s : ℝ≥0∞) + (R : ℝ≥0∞) :=
    add_le_add le_rfl hle
  exact (not_lt.mpr (le_trans hsle (le_of_lt hR'))) hNk

private lemma clockPath_add_eq_shift (α : Kernel S S) (hfin : α.IsPointwiseFinite)
    (y : ℕ → S) (g : ℕ → ℝ) (n : ℕ) (s u : ℝ≥0) (hpos : ∀ k, 0 < g k)
    (hτ : Tendsto (holdingSum α y g) atTop (𝓝 ∞))
    (h1 : holdingSum α y g n ≤ (s : ℝ≥0∞))
    (_h2 : (s : ℝ≥0∞) < holdingSum α y g (n + 1))
    (hcpos : 0 < α (y n) Set.univ)
    (hga : ((s : ℝ) - (holdingSum α y g n).toReal) * (α (y n) Set.univ).toReal < g n) :
    clockPath α y g (s + u) =
      clockPath α (shiftPath n y)
        (shiftResidual n (((s : ℝ) - (holdingSum α y g n).toReal) *
          (α (y n) Set.univ).toReal) g) u := by
  let a : ℝ := ((s : ℝ) - (holdingSum α y g n).toReal) * (α (y n) Set.univ).toReal
  let τ' := holdingSum α (shiftPath n y) (shiftResidual n a g)
  have hτ' : Tendsto τ' atTop (𝓝 ∞) :=
    tendsto_holdingSum_shift α hfin y g n s hpos hτ h1 hcpos (le_of_lt hga)
  obtain ⟨K, hK1, hK2, _⟩ :=
    exists_holdingSum_le_lt (holdingSum α y g) (s + u)
      (by simp [holdingSum]) hτ
  have hKge : n ≤ K := by
    by_contra hKn
    have hK1n : K + 1 ≤ n := by omega
    have hsu : (s : ℝ≥0∞) ≤ ((s + u : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast le_self_add
    have hle : holdingSum α y g (K + 1) ≤ ((s + u : ℝ≥0) : ℝ≥0∞) :=
      le_trans (holdingSum_mono_synth α y g hK1n) (le_trans h1 hsu)
    exact (not_lt.mpr hle) hK2
  obtain ⟨k0, hk0⟩ : ∃ k0, K = n + k0 := ⟨K - n, by omega⟩
  have horig : clockPath α y g (s + u) = y (n + k0) := by
    rw [clockPath_eq_of_le_lt α y g (s + u) hτ hK1 hK2, hk0]
  by_cases hk0z : k0 = 0
  · subst k0
    have hK2' : ((s + u : ℝ≥0) : ℝ≥0∞) < holdingSum α y g (n + 1) := by
      have := hK2
      rw [hk0] at this
      simpa [Nat.add_assoc] using this
    have hrel1 : holdingSum α y g (n + 1) = (s : ℝ≥0∞) + τ' 1 :=
      holdingSum_shift_eq α hfin y g n s hpos h1 hcpos (le_of_lt hga) 1 (by norm_num)
    have hu_lt : (u : ℝ≥0∞) < τ' 1 := by
      have hlt : (s : ℝ≥0∞) + u < (s : ℝ≥0∞) + τ' 1 := by
        rw [← hrel1]
        simpa [add_comm, add_left_comm, add_assoc] using hK2'
      exact (ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top).1 hlt
    have hsup0 : sSup {k | τ' k ≤ (u : ℝ≥0∞)} = 0 := by
      apply le_antisymm
      · refine csSup_le ⟨0, by simp [τ', holdingSum]⟩ ?_
        intro m hm
        by_contra hm0
        have hm1 : 1 ≤ m := by omega
        have hle : τ' 1 ≤ τ' m :=
          holdingSum_mono_synth α (shiftPath n y) (shiftResidual n a g) hm1
        exact (not_lt.mpr hm) (lt_of_lt_of_le hu_lt hle)
      · refine le_csSup ?_ (by simp [τ', holdingSum])
        refine ⟨0, ?_⟩
        intro m hm
        by_contra hm0
        have hm1 : 1 ≤ m := by omega
        have hle : τ' 1 ≤ τ' m :=
          holdingSum_mono_synth α (shiftPath n y) (shiftResidual n a g) hm1
        exact (not_lt.mpr hm) (lt_of_lt_of_le hu_lt hle)
    rw [horig]
    change y (n + 0) = clockPath α (shiftPath n y) (shiftResidual n a g) u
    rw [Nat.add_zero]
    change y n = (shiftPath n y) (sSup {k | τ' k ≤ (u : ℝ≥0∞)})
    rw [hsup0]
    simp only [shiftPath]
    congr 1
    omega
  · have hk0pos : 1 ≤ k0 := by omega
    have hrelK : holdingSum α y g (n + k0) = (s : ℝ≥0∞) + τ' k0 :=
      holdingSum_shift_eq α hfin y g n s hpos h1 hcpos (le_of_lt hga) k0 hk0pos
    have hrelK1 : holdingSum α y g (n + k0 + 1) = (s : ℝ≥0∞) + τ' (k0 + 1) := by
      have := holdingSum_shift_eq α hfin y g n s hpos h1 hcpos (le_of_lt hga) (k0 + 1) (by omega)
      simpa [Nat.add_assoc] using this
    have hτ'_le : τ' k0 ≤ (u : ℝ≥0∞) := by
      have hle : (s : ℝ≥0∞) + τ' k0 ≤ (s : ℝ≥0∞) + u := by
        rw [← hrelK]
        have hK1' : holdingSum α y g (n + k0) ≤ ((s + u : ℝ≥0) : ℝ≥0∞) := by
          simpa [hk0] using hK1
        simpa [add_comm, add_left_comm, add_assoc] using hK1'
      exact (ENNReal.add_le_add_iff_left ENNReal.coe_ne_top).1 hle
    have hu_lt : (u : ℝ≥0∞) < τ' (k0 + 1) := by
      have hlt : (s : ℝ≥0∞) + u < (s : ℝ≥0∞) + τ' (k0 + 1) := by
        rw [← hrelK1]
        have hK2' : ((s + u : ℝ≥0) : ℝ≥0∞) < holdingSum α y g (n + k0 + 1) := by
          have := hK2
          rw [hk0] at this
          simpa [Nat.add_assoc] using this
        simpa [add_comm, add_left_comm, add_assoc] using hK2'
      exact (ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top).1 hlt
    have hsup : sSup {k | τ' k ≤ (u : ℝ≥0∞)} = k0 :=
      sSup_holdingSum_eq_of_tendsto α (shiftPath n y) (shiftResidual n a g) u hτ' hτ'_le hu_lt
    rw [horig]
    change y (n + k0) = (shiftPath n y) (sSup {k | τ' k ≤ (u : ℝ≥0∞)})
    rw [hsup]
    simp only [shiftPath]
    congr 1
    omega

section PastClock

variable {S : Type*} [MeasurableSpace S]

private noncomputable def pastSumAt (α : Kernel S S) (n : ℕ) (pre : Past S n)
    (k : Fin (n + 1)) : ℝ≥0∞ :=
  ∑ j : Fin k.1, ENNReal.ofReal (pre.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.lt_succ_iff.mp k.2)⟩) /
    α (pre.1 ⟨j.1, Set.mem_Iic.2 (Nat.le_of_lt (Nat.lt_of_lt_of_le j.2
      (Nat.lt_succ_iff.mp k.2)))⟩) Set.univ

private lemma pastSumAt_pastOf (α : Kernel S S) (n : ℕ)
    (p : (ℕ → S) × (ℕ → ℝ)) (k : Fin (n + 1)) :
    pastSumAt α n (pastOf n p) k = holdingSum α p.1 p.2 k.1 := by
  unfold pastSumAt holdingSum
  have hpoint : ∀ j : Fin k.1,
      ENNReal.ofReal ((pastOf n p).2 ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.lt_succ_iff.mp k.2)⟩) /
        α ((pastOf n p).1 ⟨j.1, Set.mem_Iic.2 (Nat.le_of_lt (Nat.lt_of_lt_of_le j.2
          (Nat.lt_succ_iff.mp k.2)))⟩) Set.univ =
      ENNReal.ofReal (p.2 j.1) / α (p.1 j.1) Set.univ := by
    intro j
    rfl
  simp_rw [hpoint]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ENNReal.ofReal (p.2 j) / α (p.1 j) Set.univ)]

private noncomputable def pastIndex (α : Kernel S S) (n : ℕ) (r : ℝ≥0) (pre : Past S n) : ℕ :=
  (Finset.univ : Finset (Fin (n + 1))).sup fun k ↦
    if pastSumAt α n pre k ≤ (r : ℝ≥0∞) then k.1 else 0

private lemma pastIndex_le (α : Kernel S S) (n : ℕ) (r : ℝ≥0) (pre : Past S n) :
    pastIndex α n r pre ≤ n := by
  unfold pastIndex
  refine Finset.sup_le fun k hk ↦ ?_
  split_ifs
  · omega
  · omega

private lemma measurable_pastSumAt (α : Kernel S S) (n : ℕ) (k : Fin (n + 1)) :
    Measurable fun pre : Past S n ↦ pastSumAt α n pre k := by
  unfold pastSumAt
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  have hg : Measurable fun pre : Past S n ↦
      ENNReal.ofReal (pre.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.lt_succ_iff.mp k.2)⟩) :=
    ((measurable_pi_apply _).comp measurable_snd).ennreal_ofReal
  have hr : Measurable fun pre : Past S n ↦
      α (pre.1 ⟨j.1, Set.mem_Iic.2 (Nat.le_of_lt (Nat.lt_of_lt_of_le j.2
        (Nat.lt_succ_iff.mp k.2)))⟩) Set.univ :=
    (α.measurable_coe MeasurableSet.univ).comp ((measurable_pi_apply _).comp measurable_fst)
  exact hg.div hr

private lemma measurable_pastIndex (α : Kernel S S) (n : ℕ) (r : ℝ≥0) :
    Measurable (pastIndex α n r) := by
  classical
  unfold pastIndex
  let f : Fin (n + 1) → Past S n → ℕ := fun k pre ↦
    if pastSumAt α n pre k ≤ (r : ℝ≥0∞) then k.1 else 0
  have hf (k : Fin (n + 1)) : Measurable (f k) := by
    have hmeas : MeasurableSet {pre : Past S n | pastSumAt α n pre k ≤ (r : ℝ≥0∞)} :=
      (measurable_pastSumAt α n k) measurableSet_Iic
    exact Measurable.ite hmeas measurable_const measurable_const
  have h : ∀ t : Finset (Fin (n + 1)), Measurable fun pre : Past S n ↦ t.sup (fun k ↦ f k pre) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        simp only [Finset.sup_empty]
        exact measurable_const
    | insert a t ha ih =>
        simpa [Finset.sup_insert] using (hf a).max ih
  exact h Finset.univ

private noncomputable def pastClock (α : Kernel S S) (n : ℕ) (r : ℝ≥0) (pre : Past S n) : S :=
  pre.1 ⟨pastIndex α n r pre, Set.mem_Iic.2 (pastIndex_le α n r pre)⟩

private lemma measurable_pastClock (α : Kernel S S) (n : ℕ) (r : ℝ≥0) :
    Measurable (pastClock α n r) := by
  intro B hB
  have hpre : (pastClock α n r) ⁻¹' B =
      ⋃ k : Fin (n + 1), {pre : Past S n | pastIndex α n r pre = k.1} ∩
        {pre : Past S n | pre.1 ⟨k.1, Set.mem_Iic.2 (Nat.lt_succ_iff.mp k.2)⟩ ∈ B} := by
    ext pre
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      pastClock]
    constructor
    · intro h
      let k : Fin (n + 1) := ⟨pastIndex α n r pre, Nat.lt_succ_of_le (pastIndex_le α n r pre)⟩
      refine ⟨k, rfl, ?_⟩
      simpa using h
    · rintro ⟨k, hk, hmem⟩
      have hidx : pastIndex α n r pre = k.1 := hk
      have : (⟨pastIndex α n r pre, Set.mem_Iic.2 (pastIndex_le α n r pre)⟩ : Set.Iic n) =
          ⟨k.1, Set.mem_Iic.2 (Nat.lt_succ_iff.mp k.2)⟩ := by
        ext
        exact hidx
      rw [this]
      exact hmem
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦
    ((measurable_pastIndex α n r) (measurableSet_singleton k.1)).inter
      ((measurable_pi_apply _).comp measurable_fst hB)

end PastClock

private lemma pastIndex_eq_of (α : Kernel S S) (n : ℕ) (r : ℝ≥0) (pre : Past S n)
    {k0 : Fin (n + 1)} (h1 : pastSumAt α n pre k0 ≤ (r : ℝ≥0∞))
    (hmax : ∀ k : Fin (n + 1), pastSumAt α n pre k ≤ (r : ℝ≥0∞) → k.1 ≤ k0.1) :
    pastIndex α n r pre = k0.1 := by
  unfold pastIndex
  apply le_antisymm
  · refine Finset.sup_le fun k hk ↦ ?_
    by_cases hkP : pastSumAt α n pre k ≤ (r : ℝ≥0∞)
    · simp [hkP, hmax k hkP]
    · simp [hkP]
  · have hle := Finset.le_sup (f := fun k : Fin (n + 1) ↦
      if pastSumAt α n pre k ≤ (r : ℝ≥0∞) then k.1 else 0) (Finset.mem_univ k0)
    simpa [h1] using hle

private lemma clockPath_eq_pastClock (α : Kernel S S) (hfin : α.IsPointwiseFinite)
    (y : ℕ → S) (g : ℕ → ℝ) (hpos : ∀ k, 0 < g k)
    (hτ : Tendsto (holdingSum α y g) atTop (𝓝 ∞)) (n : ℕ) (s r : ℝ≥0)
    (hgood : (y, g) ∈ futureGoodSet α n s) (hrs : r ≤ s) :
    clockPath α y g r = pastClock α n r (pastOf n (y, g)) := by
  have hgn : 0 < g n := hpos n
  obtain ⟨h1, h2⟩ := (mem_futureGoodSet_iff α hfin (y, g) n s hgn).1 hgood
  obtain ⟨n0, hn0le, hn0gt, _⟩ :=
    exists_holdingSum_le_lt (holdingSum α y g) r (by simp [holdingSum]) hτ
  have hn0n : n0 ≤ n := by
    by_contra h
    have hle : n + 1 ≤ n0 := by omega
    have hle' : holdingSum α y g (n + 1) ≤ holdingSum α y g n0 :=
      holdingSum_mono_synth α y g hle
    have hrs' : (r : ℝ≥0∞) ≤ (s : ℝ≥0∞) := by exact_mod_cast hrs
    exact (not_lt.mpr (le_trans (le_trans hle' hn0le) hrs')) h2
  let k0 : Fin (n + 1) := ⟨n0, Nat.lt_succ_of_le hn0n⟩
  have hsum0 : pastSumAt α n (pastOf n (y, g)) k0 = holdingSum α y g n0 := by
    simpa [k0] using pastSumAt_pastOf α n (y, g) k0
  have hpi : pastIndex α n r (pastOf n (y, g)) = n0 := by
    refine pastIndex_eq_of α n r (pastOf n (y, g)) (k0 := ⟨n0, Nat.lt_succ_of_le hn0n⟩) ?_ ?_
    · rw [hsum0]; exact hn0le
    · intro k hk
      change k.1 ≤ n0
      rw [pastSumAt_pastOf] at hk
      by_contra hklt
      have hle : n0 + 1 ≤ k.1 := by omega
      have hmono := holdingSum_mono_synth α y g hle
      exact (not_lt.mpr (le_trans hmono hk)) hn0gt
  have hleft : clockPath α y g r = y n0 :=
    clockPath_eq_of_le_lt α y g r hτ hn0le hn0gt
  have hright : pastClock α n r (pastOf n (y, g)) = y n0 := by
    have harg : (⟨pastIndex α n r (pastOf n (y, g)),
        Set.mem_Iic.2 (pastIndex_le α n r (pastOf n (y, g)))⟩ : Set.Iic n) =
        ⟨n0, Set.mem_Iic.2 hn0n⟩ := Subtype.ext hpi
    unfold pastClock
    change (pastOf n (y, g)).1 (⟨pastIndex α n r (pastOf n (y, g)),
        Set.mem_Iic.2 (pastIndex_le α n r (pastOf n (y, g)))⟩ : Set.Iic n) = y n0
    rw [harg]
    rfl
  rw [hleft, hright]

private lemma pow_jumpKernel_dirac {S : Type*} [MeasurableSpace S] {α : Kernel S S} {x : S}
    (hx : α x Set.univ = 0) (n : ℕ) :
    (α.jumpKernel ^ n) x = Measure.dirac x := by
  induction n with
  | zero => change (1 : Kernel S S) x = Measure.dirac x; rfl
  | succ n ih =>
      rw [pow_succ']
      change (α.jumpKernel ∘ₖ (α.jumpKernel ^ n)) x = Measure.dirac x
      rw [Kernel.comp_apply]
      rw [show (α.jumpKernel ^ n) x = Measure.dirac x from ih]
      have hκx : α.jumpKernel x = Measure.dirac x := by
        unfold Kernel.jumpKernel
        change (if α x Set.univ = 0 ∨ α x Set.univ = ∞ then Measure.dirac x else _) = _
        rw [ite_eq_left (Or.inl hx)]
      change (Measure.dirac x).bind α.jumpKernel = Measure.dirac x
      rw [Measure.dirac_bind (Kernel.measurable α.jumpKernel), hκx]

private lemma clockSemigroup_eq_dirac_of_rate_zero {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (α : Kernel S S) (_hfin : α.IsPointwiseFinite)
    {x : S} (hx : α x Set.univ = 0) (u : ℝ≥0) :
    clockSemigroup α u x = Measure.dirac x := by
  let κ := α.jumpKernel
  let Ppath : Measure (ℕ → S) := κ.pathKernel x
  let Q : Measure ((ℕ → S) × (ℕ → ℝ)) := chainClockLaw α (Measure.dirac x)
  have hκx : κ x = Measure.dirac x := by
    unfold κ Kernel.jumpKernel
    change (if α x Set.univ = 0 ∨ α x Set.univ = ∞ then Measure.dirac x else _) = _
    rw [ite_eq_left (Or.inl hx)]
  have hcoord : ∀ n, ∀ᵐ w ∂Ppath, w n = x := by
    intro n
    have hmap : Ppath.map (fun w ↦ w n) = Measure.dirac x := by
      rw [Kallenberg.Internal.Markov.map_eval_pathKernel κ n x]
      exact pow_jumpKernel_dirac hx n
    have hd : ∀ᵐ z ∂(Measure.dirac x), z = x := by
      have hset0 : (Measure.dirac x) {z : S | ¬ z = x} = 0 := by simp
      exact ae_iff.2 hset0
    have h' : ∀ᵐ z ∂(Ppath.map (fun w ↦ w n)), z = x := by
      rw [hmap]; exact hd
    exact ae_of_ae_map (measurable_pi_apply n).aemeasurable h'
  have hy : ∀ᵐ w ∂Ppath, ∀ n, w n = x := by
    rw [ae_all_iff]; exact hcoord
  have hg : ∀ᵐ g ∂clockExpLaw, 0 < g 0 := by
    have hm : clockExpLaw.map (fun g : ℕ → ℝ ↦ g 0) = expMeasure (1 : ℝ) := by
      simpa [clockExpLaw] using Measure.infinitePi_map_eval
        (μ := fun _ : ℕ ↦ (expMeasure (1 : ℝ) : Measure ℝ)) 0
    have h0 : (expMeasure (1 : ℝ)) {z : ℝ | z ≤ 0} = 0 := by
      have hset : {z : ℝ | z ≤ 0} = Set.Iic 0 := rfl
      rw [hset, ← ofReal_cdf (expMeasure (1 : ℝ)) 0, cdf_expMeasure_eq one_pos 0]
      simp
    have hposz : ∀ᵐ z ∂(expMeasure (1 : ℝ)), 0 < z := by
      have hset0 : (expMeasure (1 : ℝ)) {z : ℝ | ¬ (0 < z)} = 0 := by
        have hset : {z : ℝ | ¬ (0 < z)} = Set.Iic 0 := by ext; simp
        rw [hset]; exact h0
      exact ae_iff.2 hset0
    have h' : ∀ᵐ z ∂(clockExpLaw.map (fun g : ℕ → ℝ ↦ g 0)), 0 < z := by
      rw [hm]; exact hposz
    exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h'
  have hQ : Q = Ppath.prod clockExpLaw := by
    change chainClockLaw α (Measure.dirac x) = Ppath.prod clockExpLaw
    rw [chainClockLaw_eq_apply, clockChainLawKernel_apply]
  have hae_y : ∀ᵐ p ∂Q, ∀ n, p.1 n = x := by
    have hfst : Q.map Prod.fst = Ppath := by
      rw [hQ, Measure.map_fst_prod]
      simp [clockExpLaw]
    have h' : ∀ᵐ w ∂(Q.map Prod.fst), ∀ n, w n = x := by
      rw [hfst]; exact hy
    exact ae_of_ae_map measurable_fst.aemeasurable h'
  have hae_g : ∀ᵐ p ∂Q, 0 < p.2 0 := by
    have hsnd : Q.map Prod.snd = clockExpLaw := by
      rw [hQ, Measure.map_snd_prod]
      have _ : IsProbabilityMeasure Ppath := inferInstance
      simp
    have h' : ∀ᵐ g ∂(Q.map Prod.snd), 0 < g 0 := by
      rw [hsnd]; exact hg
    exact ae_of_ae_map measurable_snd.aemeasurable h'
  have hae : ∀ᵐ p ∂Q, clockPath α p.1 p.2 u = x := by
    filter_upwards [hae_y, hae_g] with p hy' hg0
    have hterm : ENNReal.ofReal (p.2 0) / α (p.1 0) Set.univ = ∞ := by
      rw [hy' 0, hx]
      exact ENNReal.div_zero (ENNReal.ofReal_pos.2 hg0).ne'
    have hτ1 : holdingSum α p.1 p.2 1 = ∞ := by
      rw [show holdingSum α p.1 p.2 1 =
        ENNReal.ofReal (p.2 0) / α (p.1 0) Set.univ from by
          unfold holdingSum; simp]
      exact hterm
    have hset : {m : ℕ | holdingSum α p.1 p.2 m ≤ (u : ℝ≥0∞)} = {0} := by
      ext m
      constructor
      · intro hm
        rw [Set.mem_singleton_iff]
        by_contra hm0
        have hm1 : 1 ≤ m := by omega
        have hle : holdingSum α p.1 p.2 1 ≤ holdingSum α p.1 p.2 m :=
          holdingSum_mono_synth α p.1 p.2 hm1
        rw [hτ1] at hle
        exact not_lt_of_ge hm (lt_of_lt_of_le ENNReal.coe_lt_top hle)
      · intro hm
        rw [Set.mem_singleton_iff] at hm
        subst hm
        simp [holdingSum]
    have hsup : sSup {m : ℕ | holdingSum α p.1 p.2 m ≤ (u : ℝ≥0∞)} = 0 := by
      rw [hset]; simp
    unfold clockPath
    rw [hsup]
    exact hy' 0
  rw [clockSemigroup_apply]
  have hfun : (fun p : (ℕ → S) × (ℕ → ℝ) ↦ clockPath α p.1 p.2 u) =ᵐ[Q] fun _ ↦ x := by
    filter_upwards [hae] with p hp using hp
  rw [Measure.map_congr hfun, Measure.map_const]
  have hQprob : IsProbabilityMeasure Q := by
    change IsProbabilityMeasure (chainClockLaw α (Measure.dirac x))
    rw [chainClockLaw_eq_apply]
    infer_instance
  rw [measure_univ, one_smul]

private lemma measurable_shiftResidual_dep {Ω : Type*} [MeasurableSpace Ω] {a : Ω → ℝ}
    (ha : Measurable a) {g : Ω → ℕ → ℝ} (hg : Measurable g) (n : ℕ) :
    Measurable fun ω ↦ shiftResidual n (a ω) (g ω) := by
  refine measurable_pi_iff.2 fun k ↦ ?_
  by_cases hk : k = 0
  · simp only [shiftResidual, hk, ↓reduceIte]
    exact ((measurable_pi_apply n).comp hg).sub ha
  · simp only [shiftResidual, hk, ↓reduceIte]
    exact (measurable_pi_apply (n + k)).comp hg

private lemma clockChainLawKernel_univ (α : Kernel S S) (x : S) :
    clockChainLawKernel α x Set.univ = 1 := by
  rw [clockChainLawKernel_apply, ← Set.univ_prod_univ, Measure.prod_prod,
    measure_univ, measure_univ, mul_one]

private lemma map_fst_futureShifted_restrict (α : Kernel S S) {ν : Measure S}
    [IsProbabilityMeasure ν] (n : ℕ) (s : ℝ≥0) :
    let Ppath : Measure (ℕ → S) := ν.bind α.jumpKernel.pathKernel
    let Q : Measure ((ℕ → S) × (ℕ → ℝ)) := Ppath.prod clockExpLaw
    (Q.restrict (futureGoodSet α n s)).map (pastOf n) =
      (Q.map (pastOf n)).withDensity (futureWeight α n s) := by
  intro Ppath Q
  let G : Set ((ℕ → S) × (ℕ → ℝ)) := futureGoodSet α n s
  let T : Set (Past S n) := {pre | pastHoldingSum α n pre ≤ (s : ℝ≥0∞)}
  let Ψ : (ℕ → S) × (ℕ → ℝ) → Past S n × ((ℕ → S) × (ℕ → ℝ)) :=
    fun p ↦ (pastOf n p, (shiftPath n p.1,
      shiftResidual n (pastShiftA α n s (pastOf n p)) p.2))
  have hT_meas : MeasurableSet T := (measurable_pastHoldingSum α n) measurableSet_Iic
  have hΨ_meas : Measurable Ψ := by
    have hy : Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦ shiftPath n p.1 :=
      (Measurable.of_eval fun k ↦ measurable_pi_apply (k + n)).comp measurable_fst
    have ha : Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦ pastShiftA α n s (pastOf n p) :=
      (measurable_pastShiftA α n s).comp (measurable_pastOf n)
    have hg : Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦
        shiftResidual n (pastShiftA α n s (pastOf n p)) p.2 :=
      measurable_shiftResidual_dep ha measurable_snd n
    exact (measurable_pastOf n).prodMk (hy.prodMk hg)
  have hmap := map_restrict_futureShifted α (ν := ν) n s
  change (Q.restrict G).map Ψ =
    ((Q.map (pastOf n)).restrict T) ⊗ₘ futureKernel α n s at hmap
  have hfst := congrArg (fun η : Measure (Past S n × ((ℕ → S) × (ℕ → ℝ))) ↦
    η.map Prod.fst) hmap
  have hleft : (((Q.restrict G).map Ψ).map Prod.fst) = (Q.restrict G).map (pastOf n) := by
    rw [Measure.map_map measurable_fst hΨ_meas]
    congr 1
  rw [hleft] at hfst
  have hright : ((((Q.map (pastOf n)).restrict T) ⊗ₘ futureKernel α n s).map Prod.fst) =
      (Q.map (pastOf n)).withDensity (futureWeight α n s) := by
    let μ := Q.map (pastOf n)
    refine Measure.ext fun E hE ↦ ?_
    rw [Measure.map_apply measurable_fst hE,
      show Prod.fst ⁻¹' E = E ×ˢ Set.univ by ext; simp,
      Measure.compProd_apply_prod hE MeasurableSet.univ]
    simp_rw [futureKernel_apply, Measure.smul_apply, smul_eq_mul, clockChainLawKernel_univ, mul_one]
    have hEint : ∫⁻ pre in E, futureWeight α n s pre ∂(μ.restrict T) =
        ∫⁻ pre in E ∩ T, futureWeight α n s pre ∂μ := by
      rw [show ∫⁻ pre in E, futureWeight α n s pre ∂(μ.restrict T) =
          ∫⁻ pre, futureWeight α n s pre ∂((μ.restrict T).restrict E) from rfl,
        Measure.restrict_restrict hE, ← lintegral_indicator (hE.inter hT_meas)]
    rw [hEint]
    have hind : (E ∩ T).indicator (futureWeight α n s) = E.indicator (futureWeight α n s) := by
      funext pre
      by_cases hEpre : pre ∈ E
      · by_cases hTpre : pre ∈ T
        · simp [Set.indicator, hEpre, hTpre]
        · have hf0 : futureWeight α n s pre = 0 := by
            unfold futureWeight
            have hnot : ¬ (pastHoldingSum α n pre ≤ (s : ℝ≥0∞)) := hTpre
            simp [hnot]
          simp [Set.indicator, hEpre, hTpre, hf0]
      · simp [Set.indicator, hEpre]
    rw [← lintegral_indicator (hE.inter hT_meas), hind, lintegral_indicator hE]
    exact (withDensity_apply (futureWeight α n s) hE).symm
  rw [hright] at hfst
  exact hfst

/-! ### Monotonicity of `timeToENNReal` and (`ii`) implies (`i`) -/

private lemma timeToENNReal_mono {a b : WithTop ℝ≥0} (h : a ≤ b) :
    timeToENNReal a ≤ timeToENNReal b := by
  rcases a with _ | a <;> rcases b with _ | b
  · exact le_rfl
  · exact absurd h (not_le.mpr (WithTop.coe_lt_top b))
  · change (a : ℝ≥0∞) ≤ ∞
    exact le_top
  · change (a : ℝ≥0∞) ≤ (b : ℝ≥0∞)
    exact_mod_cast (WithTop.coe_le_coe.1 h)

private lemma measurableSet_tsum_div_eq_top {S : Type*} [MeasurableSpace S] (α : Kernel S S) :
    MeasurableSet {p : (ℕ → S) × (ℕ → ℝ) |
      ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞} := by
  have hterm : ∀ n : ℕ, Measurable (fun p : (ℕ → S) × (ℕ → ℝ) ↦
      ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ) := by
    intro n
    have h1 : Measurable (fun p : (ℕ → S) × (ℕ → ℝ) ↦ p.1 n) :=
      (measurable_pi_apply n).comp measurable_fst
    have h2 : Measurable (fun p : (ℕ → S) × (ℕ → ℝ) ↦ p.2 n) :=
      (measurable_pi_apply n).comp measurable_snd
    exact (h2.ennreal_ofReal).div ((α.measurable_coe MeasurableSet.univ).comp h1)
  exact (Measurable.tsum hterm) (measurableSet_singleton ∞)

private lemma tendsto_holdingSum_of_isPureJumpPath {S : Type*} [MeasurableSpace S]
    (α : Kernel S S) (y : ℕ → S) (g : ℕ → ℝ) {x : ℝ≥0 → S} (hx : IsPureJumpPath x)
    (hτ : ∀ n, timeToENNReal (jumpTime x n) = holdingSum α y g n) :
    Tendsto (holdingSum α y g) atTop (𝓝 ∞) := by
  refine (ENNReal.tendsto_nhds_top_iff_nat).2 fun M ↦ ?_
  let u : ℝ≥0 := ((M + 1 : ℕ) : ℝ≥0)
  obtain ⟨n0, hn0⟩ := exists_lt_jumpTime hx u
  filter_upwards [eventually_ge_atTop n0] with n hn
  have hmono : jumpTime x n0 ≤ jumpTime x n := jumpTime_mono x hn
  have hconv : timeToENNReal (jumpTime x n0) ≤ timeToENNReal (jumpTime x n) :=
    timeToENNReal_mono hmono
  have hle_u : (u : ℝ≥0∞) ≤ timeToENNReal (jumpTime x n0) := by
    rw [← show timeToENNReal ((u : ℝ≥0) : WithTop ℝ≥0) = (u : ℝ≥0∞) from rfl]
    exact timeToENNReal_mono (le_of_lt hn0)
  have hMu : (M : ℝ≥0∞) < (u : ℝ≥0∞) := by
    change (M : ℝ≥0∞) < ((M + 1 : ℕ) : ℝ≥0∞)
    exact_mod_cast (Nat.lt_succ_self M : M < M + 1)
  calc
    (M : ℝ≥0∞) < (u : ℝ≥0∞) := hMu
    _ ≤ timeToENNReal (jumpTime x n0) := hle_u
    _ = holdingSum α y g n0 := hτ n0
    _ ≤ holdingSum α y g n := by
          rw [← hτ n0, ← hτ n]
          exact hconv
    _ = holdingSum α y g n := rfl

private lemma hasTransitionKernels_pureJumpPath_synth {S : Type*} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} (hQ : IsPureJumpFamily μ Q) (x : S) :
    HasTransitionKernels (fun (t : ℝ≥0) (y : PureJumpPath S) ↦ y.1 t)
      (Filtration.induced (fun (t : ℝ≥0) (y : PureJumpPath S) ↦ y.1 t)
        measurable_pureJumpPath_apply)
      (fun s t ↦ μ (t - s)) (Q x) := by
  have _ : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  refine Kallenberg.Internal.Markov.hasTransitionKernels_induced_of_map
    (X := fun (t : ℝ≥0) (y : PureJumpPath S) ↦ y.1 t)
    (μ := fun s t ↦ μ (t - s)) (P := Q x) measurable_pureJumpPath_apply ?_
  simpa using (hQ.isPathLaw x).hasTransitionKernels

private lemma ae_chainClockLaw_dirac_tsum_eq_top {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] {α : Kernel S S} {μ : ℝ≥0 → Kernel S S}
    (hμ : HasRateKernel μ α) {x : S} :
    ∀ᵐ p ∂chainClockLaw α (Measure.dirac x),
      ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞ := by
  obtain ⟨Q, hQ, hαeq⟩ := hμ
  have hμ' : HasRateKernel μ α := ⟨Q, hQ, hαeq⟩
  have _ : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  let Xcan : ℝ≥0 → PureJumpPath S → S := fun t y ↦ y.1 t
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (PureJumpPath S)) :=
    Filtration.induced Xcan measurable_pureJumpPath_apply
  have hXcan : HasTransitionKernels Xcan 𝓕 (fun s t ↦ μ (t - s)) (Q x) :=
    hasTransitionKernels_pureJumpPath_synth hQ x
  obtain ⟨Ω', m', P', π, Y, γ, hP', hπ, _hsurj, hEmb⟩ :=
    exists_isEmbeddedChain (Ω := PureJumpPath S) hμ' hXcan
      (ae_of_all _ fun y ↦ y.2)
  have _ : IsProbabilityMeasure P' := hP'
  have hY0 : P'.map (Y 0) = Measure.dirac x := by
    have hae : (fun ω : Ω' ↦ Y 0 ω) =ᵐ[P'] fun ω ↦ (π ω).1 0 := by
      filter_upwards [hEmb.eq_chain] with ω hω
      have h1 : jumpTime (fun s : ℝ≥0 ↦ (π ω).1 s) 0 ≤ (0 : WithTop ℝ≥0) := by simp
      have h2 : (0 : WithTop ℝ≥0) < jumpTime (fun s : ℝ≥0 ↦ (π ω).1 s) (0 + 1) := by
        simpa [jumpTime_one] using lt_nextJump (π ω).2 0
      exact (hω 0 0 h1 h2).symm
    rw [Measure.map_congr hae]
    calc
      P'.map (fun ω : Ω' ↦ (π ω).1 0)
          = (P'.map π).map (fun y : PureJumpPath S ↦ y.1 0) := by
            rw [Measure.map_map (measurable_pureJumpPath_apply (S := S) 0) hπ.measurable]
            rfl
      _ = (Q x).map (fun y : PureJumpPath S ↦ y.1 0) := by rw [hπ.map_eq]
      _ = Measure.dirac x := map_apply_zero_of_isPureJumpFamily hQ x
  have hpair : P'.map (fun ω : Ω' ↦ (fun n ↦ Y n ω, fun n ↦ γ n ω)) =
      chainClockLaw α (Measure.dirac x) := by
    have h := map_chain_clocks_eq hEmb.isChainWithClocks
    rwa [hY0] at h
  have htsumP' : ∀ᵐ ω ∂P',
      ∑' n, ENNReal.ofReal (γ n ω) / α (Y n ω) Set.univ = ∞ := by
    filter_upwards [hEmb.jumpTime_eq] with ω hω
    have hx : IsPureJumpPath (fun s : ℝ≥0 ↦ (π ω).1 s) := (π ω).2
    have htime : ∀ n, timeToENNReal (jumpTime (fun s : ℝ≥0 ↦ (π ω).1 s) n) =
        holdingSum α (fun k ↦ Y k ω) (fun k ↦ γ k ω) n := by
      intro n
      simpa [Xcan] using hω n
    have ht := tendsto_holdingSum_of_isPureJumpPath α (fun k ↦ Y k ω) (fun k ↦ γ k ω) hx htime
    exact (tendsto_holdingSum_iff_tsum α (fun k ↦ Y k ω) (fun k ↦ γ k ω)).1 ht
  let pairMap : Ω' → (ℕ → S) × (ℕ → ℝ) := fun ω ↦ (fun n ↦ Y n ω, fun n ↦ γ n ω)
  have hpairMeas : Measurable pairMap :=
    (measurable_pi_iff.2 hEmb.isChainWithClocks.measurable_chain).prodMk
      (measurable_pi_iff.2 hEmb.isChainWithClocks.measurable_clock)
  have hset := measurableSet_tsum_div_eq_top α
  rw [← hpair]
  exact (ae_map_iff hpairMeas.aemeasurable hset).2 (by simpa [pairMap] using htsumP')

private lemma chainClockLaw_bind_dirac {S : Type*} [MeasurableSpace S] (α : Kernel S S)
    {ν : Measure S} [IsProbabilityMeasure ν] :
    chainClockLaw α ν = ν.bind (fun x ↦ chainClockLaw α (Measure.dirac x)) := by
  have hmeas_f : Measurable (fun x : S ↦ chainClockLaw α (Measure.dirac x)) := by
    have hfun : (fun x : S ↦ chainClockLaw α (Measure.dirac x)) =
        (clockChainLawKernel α : Kernel S ((ℕ → S) × (ℕ → ℝ))) := by
      funext x
      exact chainClockLaw_eq_apply α x
    rw [hfun]
    exact (clockChainLawKernel α).measurable
  have _ : IsProbabilityMeasure (chainClockLaw α ν) := by
    unfold chainClockLaw
    infer_instance
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [chainClockLaw, Measure.prod_prod]
  rw [Measure.bind_apply (hA.prod hB) hmeas_f.aemeasurable]
  let η : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ (expMeasure (1 : ℝ) : Measure ℝ)
  have hterm (x : S) : chainClockLaw α (Measure.dirac x) (A ×ˢ B) =
      α.jumpKernel.pathKernel x A * η B := by
    rw [chainClockLaw, Measure.dirac_bind (Kernel.measurable _), Measure.prod_prod]
  simp_rw [hterm]
  rw [lintegral_mul_const'' (η B) ((Kernel.measurable_coe (α.jumpKernel.pathKernel) hA).aemeasurable)]
  rw [← Measure.bind_apply hA (α.jumpKernel.pathKernel).measurable.aemeasurable]

private lemma ae_tsum_eq_top_of_hasRateKernel {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] {α : Kernel S S} (hα : ∃ μ : ℝ≥0 → Kernel S S, HasRateKernel μ α)
    (ν : Measure S) [IsProbabilityMeasure ν] :
    ∀ᵐ p ∂chainClockLaw α ν,
      ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞ := by
  obtain ⟨μ, hμ⟩ := hα
  let f : S → Measure ((ℕ → S) × (ℕ → ℝ)) := fun x ↦ chainClockLaw α (Measure.dirac x)
  have hfmeas : Measurable f := by
    have hfun : f = (clockChainLawKernel α : Kernel S ((ℕ → S) × (ℕ → ℝ))) := by
      funext x
      exact chainClockLaw_eq_apply α x
    rw [hfun]
    exact (clockChainLawKernel α).measurable
  let N : Set ((ℕ → S) × (ℕ → ℝ)) := {p | ¬ (∑' n, ENNReal.ofReal (p.2 n) /
    α (p.1 n) Set.univ = ∞)}
  have hN : MeasurableSet N := (measurableSet_tsum_div_eq_top α).compl
  have hgood (x : S) : f x N = 0 :=
    ae_iff.1 (ae_chainClockLaw_dirac_tsum_eq_top (x := x) hμ)
  have hzero : chainClockLaw α ν N = 0 := by
    rw [chainClockLaw_bind_dirac]
    rw [Measure.bind_apply hN hfmeas.aemeasurable]
    have hgmeas : Measurable fun x ↦ f x N := (Measure.measurable_coe hN).comp hfmeas
    rw [lintegral_eq_zero_iff hgmeas]
    exact ae_of_all _ hgood
  exact ae_iff.2 hzero

/-! ### Good-set calculus and the Markov property at a deterministic time -/

private lemma shiftResidual_zero_congr (n : ℕ) (g : ℕ → ℝ) :
    shiftResidual n 0 g = fun k ↦ if k = 0 then g n else g (n + k) := by
  funext k
  by_cases hk : k = 0 <;> simp [shiftResidual, hk]

private lemma clockPath_add_eq_shift_of_good {S : Type*} [MeasurableSpace S] {α : Kernel S S}
    (hfin : α.IsPointwiseFinite) (y : ℕ → S) (g : ℕ → ℝ) (n : ℕ) (s u : ℝ≥0)
    (hpos : ∀ k, 0 < g k) (hτ : Tendsto (holdingSum α y g) atTop (𝓝 ∞))
    (hgood : (y, g) ∈ futureGoodSet α n s) :
    clockPath α y g (s + u) =
      clockPath α (shiftPath n y)
        (shiftResidual n (((s : ℝ) - (holdingSum α y g n).toReal) *
          (α (y n) Set.univ).toReal) g) u := by
  let a : ℝ := ((s : ℝ) - (holdingSum α y g n).toReal) * (α (y n) Set.univ).toReal
  have haeq : pastShiftA α n s (pastOf n (y, g)) = a := by
    unfold pastShiftA pastOf lastY
    rw [pastHoldingSum_pastOf]
    rfl
  have hgood' : holdingSum α y g n ≤ (s : ℝ≥0∞) ∧
      g n > pastShiftA α n s (pastOf n (y, g)) := by
    have h' := hgood
    simp only [futureGoodSet, Set.mem_ofPred_eq, pastHoldingSum_pastOf] at h'
    exact h'
  have h1 : holdingSum α y g n ≤ (s : ℝ≥0∞) := hgood'.1
  have hga_pre : g n > pastShiftA α n s (pastOf n (y, g)) := hgood'.2
  have hga : g n > a := by rwa [haeq] at hga_pre
  have h2 : (s : ℝ≥0∞) < holdingSum α y g (n + 1) :=
    (mem_futureGoodSet_iff α hfin (y, g) n s (hpos n)).1 hgood |>.2
  by_cases hc0 : α (y n) Set.univ = 0
  · have ha0 : a = 0 := by simp [a, hc0]
    have hsh1 : holdingSum α (shiftPath n y) (shiftResidual n a g) 1 = ∞ := by
      unfold holdingSum
      rw [Finset.sum_range_one]
      have hnum : shiftResidual n a g 0 = g n := by simp [shiftResidual, ha0]
      have hden : shiftPath n y 0 = y n := by simp [shiftPath]
      rw [hnum, hden, hc0]
      exact ENNReal.div_zero (ENNReal.ofReal_pos.2 (hpos n)).ne'
    have hleft : clockPath α y g (s + u) = y n := by
      refine clockPath_eq_of_le_lt α y g (s + u) hτ ?_ ?_
      · exact le_trans h1 (by exact_mod_cast le_self_add)
      · have hsh : holdingSum α y g (n + 1) = ∞ := by
          rw [holdingSum_succ_eq]
          have hterm : ENNReal.ofReal (g n) / α (y n) Set.univ = ∞ := by
            rw [hc0]
            exact ENNReal.div_zero (ENNReal.ofReal_pos.2 (hpos n)).ne'
          rw [hterm]
          simp
        rw [hsh]
        exact ENNReal.coe_lt_top
    have hsup0 : sSup {m : ℕ | holdingSum α (shiftPath n y) (shiftResidual n a g) m ≤
        (u : ℝ≥0∞)} = 0 := by
      have hset : {m : ℕ | holdingSum α (shiftPath n y) (shiftResidual n a g) m ≤
          (u : ℝ≥0∞)} = {0} := by
        ext m
        constructor
        · intro hm
          rw [Set.mem_singleton_iff]
          by_contra hm0
          have hm1 : 1 ≤ m := by omega
          have hle := holdingSum_mono_synth α (shiftPath n y) (shiftResidual n a g) hm1
          rw [hsh1] at hle
          exact not_lt_of_ge hm (lt_of_lt_of_le ENNReal.coe_lt_top hle)
        · intro hm
          rw [Set.mem_singleton_iff] at hm
          subst hm
          simp [holdingSum]
      rw [hset]
      simp
    rw [hleft]
    unfold clockPath
    rw [hsup0]
    simp [shiftPath]
  · have hcpos : 0 < α (y n) Set.univ := lt_of_le_of_ne zero_le (Ne.symm hc0)
    exact clockPath_add_eq_shift α hfin y g n s u hpos hτ h1 h2 hcpos hga

private lemma ae_clockExpLaw_pos :
    ∀ᵐ g ∂clockExpLaw, ∀ n : ℕ, 0 < g n := by
  have hcoord : ∀ n : ℕ, ∀ᵐ g ∂clockExpLaw, 0 < g n := by
    intro n
    have hm : clockExpLaw.map (fun g : ℕ → ℝ ↦ g n) = expMeasure (1 : ℝ) := by
      simpa [clockExpLaw] using Measure.infinitePi_map_eval
        (μ := fun _ : ℕ ↦ (expMeasure (1 : ℝ) : Measure ℝ)) n
    have hposz : ∀ᵐ z ∂(expMeasure (1 : ℝ)), 0 < z := by
      have h0 : (expMeasure (1 : ℝ)) {z : ℝ | z ≤ 0} = 0 := by
        rw [show {z : ℝ | z ≤ 0} = Set.Iic 0 from rfl, ← ofReal_cdf (expMeasure (1 : ℝ)) 0,
          cdf_expMeasure_eq one_pos 0]
        simp
      have hset0 : (expMeasure (1 : ℝ)) {z : ℝ | ¬ (0 < z)} = 0 := by
        simpa using h0
      exact ae_iff.2 hset0
    have h' : ∀ᵐ z ∂(clockExpLaw.map (fun g : ℕ → ℝ ↦ g n)), 0 < z := by
      rw [hm]
      exact hposz
    exact ae_of_ae_map (measurable_pi_apply n).aemeasurable h'
  exact ae_all_iff.2 hcoord

private lemma ae_chainClockLaw_clocks_pos {S : Type*} [MeasurableSpace S] (α : Kernel S S)
    {ν : Measure S} [IsProbabilityMeasure ν] :
    ∀ᵐ p ∂chainClockLaw α ν, ∀ n : ℕ, 0 < p.2 n := by
  let Ppath : Measure (ℕ → S) := ν.bind α.jumpKernel.pathKernel
  have _ : IsProbabilityMeasure Ppath := inferInstance
  have hQ : chainClockLaw α ν = Ppath.prod clockExpLaw := rfl
  have hsnd : (chainClockLaw α ν).map Prod.snd = clockExpLaw := by
    rw [hQ, Measure.map_snd_prod]
    simp [clockExpLaw]
  have h' : ∀ᵐ g ∂(chainClockLaw α ν).map Prod.snd, ∀ n : ℕ, 0 < g n := by
    rw [hsnd]
    exact ae_clockExpLaw_pos
  exact ae_of_ae_map measurable_snd.aemeasurable h'

private lemma ae_exists_mem_futureGoodSet {S : Type*} [MeasurableSpace S] {α : Kernel S S}
    (hfin : α.IsPointwiseFinite) {ν : Measure S} [IsProbabilityMeasure ν]
    (h : ∀ᵐ p ∂chainClockLaw α ν,
      Tendsto (holdingSum α p.1 p.2) atTop (𝓝 ∞) ∧ ∀ n : ℕ, 0 < p.2 n) (s : ℝ≥0) :
    ∀ᵐ p ∂chainClockLaw α ν, ∃ n : ℕ, p ∈ futureGoodSet α n s := by
  filter_upwards [h] with p hp
  obtain ⟨hτ, hpos⟩ := hp
  obtain ⟨n, h1, h2, _⟩ :=
    exists_holdingSum_le_lt (holdingSum α p.1 p.2) s (by simp [holdingSum]) hτ
  exact ⟨n, (mem_futureGoodSet_iff α hfin p n s (hpos n)).2 ⟨h1, h2⟩⟩

private lemma comap_restrictPath_eq_induced {S Ω : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω] {X : ℝ≥0 → Ω → S} (hm : ∀ t, Measurable (X t)) (s : ℝ≥0) :
    MeasurableSpace.comap (fun ω ↦ fun r : Set.Iic s ↦ X r.1 ω) inferInstance =
      Filtration.induced X hm s := by
  apply le_antisymm
  · rw [MeasurableSpace.comap_le_iff_le_map]
    have hmeas : @Measurable Ω (Set.Iic s → S) (Filtration.induced X hm s)
        (inferInstance : MeasurableSpace (Set.Iic s → S))
        (fun ω ↦ fun r : Set.Iic s ↦ X r.1 ω) := by
      refine (@measurable_pi_iff Ω (Set.Iic s) (fun _ ↦ S)
        (Filtration.induced X hm s) (fun _ ↦ (inferInstance : MeasurableSpace S))
        (fun ω ↦ fun r : Set.Iic s ↦ X r.1 ω)).2 fun r ↦ ?_
      exact (measurable_iff_comap_le
        (m₁ := Filtration.induced X hm s)
        (m₂ := (inferInstance : MeasurableSpace S))).2
        (le_iSup₂ (f := fun t (_ : t ≤ s) ↦ MeasurableSpace.comap (X t) inferInstance) r.1 r.2)
    intro T hT
    exact hmeas hT
  · refine iSup₂_le fun t ht ↦ ?_
    intro s hs
    rcases hs with ⟨B, hB, rfl⟩
    exact ⟨{v : Set.Iic s → S | v ⟨t, ht⟩ ∈ B}, hB.preimage (measurable_pi_apply _), rfl⟩

private lemma measurable_restrictPath {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → S} (hm : ∀ t, Measurable (X t)) (s : ℝ≥0) :
    Measurable fun ω ↦ fun r : Set.Iic s ↦ X r.1 ω :=
  measurable_pi_iff.2 fun r ↦ hm r.1

private noncomputable def pastPath {S : Type*} [MeasurableSpace S] (α : Kernel S S)
    (n : ℕ) (s : ℝ≥0) (pre : Past S n) : Set.Iic s → S :=
  fun r ↦ pastClock α n r.1 pre

private lemma measurable_pastPath {S : Type*} [MeasurableSpace S] (α : Kernel S S)
    (n : ℕ) (s : ℝ≥0) :
    Measurable (pastPath α n s) :=
  measurable_pi_iff.2 fun r ↦ measurable_pastClock α n r.1

private lemma futureKernel_eval_eq {S : Type*} [MeasurableSpace S] (α : Kernel S S)
    (n : ℕ) (s u : ℝ≥0) (pre : Past S n) (B : Set S) (hB : MeasurableSet B) :
    futureKernel α n s pre {q : (ℕ → S) × (ℕ → ℝ) | clockPath α q.1 q.2 u ∈ B} =
      futureWeight α n s pre * clockSemigroup α u (lastY n pre.1) B := by
  rw [futureKernel_apply, Measure.smul_apply, smul_eq_mul]
  congr 1
  rw [clockSemigroup_apply, chainClockLaw_eq_apply,
    Measure.map_apply (measurable_clockPath_coord_synth α u) hB]
  rfl

private lemma measurable_clockSemigroup_coe {S : Type*} [MeasurableSpace S] (α : Kernel S S)
    (u : ℝ≥0) {B : Set S} (hB : MeasurableSet B) :
    Measurable fun x : S ↦ clockSemigroup α u x B :=
  Kernel.measurable_coe (clockSemigroup α u) hB

private lemma measure_futureGoodSet_shifted_eval {S : Type*} [MeasurableSpace S] {α : Kernel S S}
    {ν : Measure S} [IsProbabilityMeasure ν]
    (n : ℕ) (s u : ℝ≥0)
    {E : Set (Past S n)} (hE : MeasurableSet E) (B : Set S) (hB : MeasurableSet B) :
    let Q := chainClockLaw α ν
    Q (futureGoodSet α n s ∩ (pastOf n)⁻¹' E ∩
        (fun p ↦ (shiftPath n p.1,
          shiftResidual n (pastShiftA α n s (pastOf n p)) p.2)) ⁻¹'
          {q : (ℕ → S) × (ℕ → ℝ) | clockPath α q.1 q.2 u ∈ B}) =
      ∫⁻ pre in E, futureWeight α n s pre * clockSemigroup α u (lastY n pre.1) B ∂
        ((Q.map (pastOf n)).restrict {pre | pastHoldingSum α n pre ≤ (s : ℝ≥0∞)}) := by
  intro Q
  have hQprob : IsProbabilityMeasure Q := by
    dsimp only [Q]
    unfold chainClockLaw
    infer_instance
  have hpastprob : IsProbabilityMeasure (Q.map (pastOf n)) :=
    ⟨by rw [Measure.map_apply (measurable_pastOf n) MeasurableSet.univ]; simp⟩
  let G : Set ((ℕ → S) × (ℕ → ℝ)) := futureGoodSet α n s
  let T : Set (Past S n) := {pre | pastHoldingSum α n pre ≤ (s : ℝ≥0∞)}
  have hfinT : IsFiniteMeasure ((Q.map (pastOf n)).restrict T) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ]
    simp
  let Ψ : (ℕ → S) × (ℕ → ℝ) → Past S n × ((ℕ → S) × (ℕ → ℝ)) :=
    fun p ↦ (pastOf n p, (shiftPath n p.1,
      shiftResidual n (pastShiftA α n s (pastOf n p)) p.2))
  let Bfut : Set ((ℕ → S) × (ℕ → ℝ)) := {q | clockPath α q.1 q.2 u ∈ B}
  have hBfut : MeasurableSet Bfut := hB.preimage (measurable_clockPath_coord_synth α u)
  have hT : MeasurableSet T := (measurable_pastHoldingSum α n) measurableSet_Iic
  have hG : MeasurableSet G := measurableSet_futureGoodSet α n s
  have hΨ_meas : Measurable Ψ := by
    have hy : Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦ shiftPath n p.1 :=
      (Measurable.of_eval fun k ↦ measurable_pi_apply (k + n)).comp measurable_fst
    have ha : Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦ pastShiftA α n s (pastOf n p) :=
      (measurable_pastShiftA α n s).comp (measurable_pastOf n)
    have hg : Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦
        shiftResidual n (pastShiftA α n s (pastOf n p)) p.2 :=
      measurable_shiftResidual_dep ha measurable_snd n
    exact (measurable_pastOf n).prodMk (hy.prodMk hg)
  have hpre_eq : Ψ ⁻¹' (E ×ˢ Bfut) =
      (pastOf n)⁻¹' E ∩
        (fun p ↦ (shiftPath n p.1,
          shiftResidual n (pastShiftA α n s (pastOf n p)) p.2)) ⁻¹' Bfut := by
    ext p
    simp [Ψ, Set.mem_prod, Set.mem_preimage]
  have hstep : Q (G ∩ (pastOf n)⁻¹' E ∩
      (fun p ↦ (shiftPath n p.1,
        shiftResidual n (pastShiftA α n s (pastOf n p)) p.2)) ⁻¹' Bfut) =
      ((Q.restrict G).map Ψ) (E ×ˢ Bfut) := by
    rw [Measure.map_apply hΨ_meas (hE.prod hBfut), Measure.restrict_apply (hΨ_meas (hE.prod hBfut))]
    congr 1
    rw [hpre_eq]
    ext p
    simp only [Set.mem_inter_iff]
    tauto
  calc
    Q (G ∩ (pastOf n)⁻¹' E ∩
        (fun p ↦ (shiftPath n p.1,
          shiftResidual n (pastShiftA α n s (pastOf n p)) p.2)) ⁻¹' Bfut)
        = ((Q.restrict G).map Ψ) (E ×ˢ Bfut) := hstep
    _ = (((Q.map (pastOf n)).restrict T) ⊗ₘ futureKernel α n s) (E ×ˢ Bfut) := by
          have hmap := map_restrict_futureShifted α (ν := ν) n s
          simpa [Q, G, Ψ, T, chainClockLaw, clockExpLaw] using congrArg
            (fun m : Measure (Past S n × ((ℕ → S) × (ℕ → ℝ))) ↦ m (E ×ˢ Bfut)) hmap
    _ = ∫⁻ pre in E, futureKernel α n s pre Bfut ∂((Q.map (pastOf n)).restrict T) := by
          rw [Measure.compProd_apply_prod hE hBfut]
    _ = ∫⁻ pre in E, futureWeight α n s pre * clockSemigroup α u (lastY n pre.1) B ∂
          ((Q.map (pastOf n)).restrict T) := by
          refine lintegral_congr fun pre ↦ ?_
          exact futureKernel_eval_eq α n s u pre B hB

private lemma measure_futureGoodSet_shifted_eval_Q {S : Type*} [MeasurableSpace S]
    {α : Kernel S S} {ν : Measure S} [IsProbabilityMeasure ν]
    (n : ℕ) (s u : ℝ≥0)
    {E : Set (Past S n)} (hE : MeasurableSet E) (B : Set S) (hB : MeasurableSet B) :
    let Q := chainClockLaw α ν
    Q (futureGoodSet α n s ∩ (pastOf n)⁻¹' E ∩
        (fun p ↦ (shiftPath n p.1,
          shiftResidual n (pastShiftA α n s (pastOf n p)) p.2)) ⁻¹'
          {q : (ℕ → S) × (ℕ → ℝ) | clockPath α q.1 q.2 u ∈ B}) =
      ∫⁻ p in futureGoodSet α n s ∩ (pastOf n)⁻¹' E,
        clockSemigroup α u (p.1 n) B ∂chainClockLaw α ν := by
  intro Q
  let G : Set ((ℕ → S) × (ℕ → ℝ)) := futureGoodSet α n s
  let T : Set (Past S n) := {pre | pastHoldingSum α n pre ≤ (s : ℝ≥0∞)}
  let F : Past S n → ℝ≥0∞ := fun pre ↦ clockSemigroup α u (lastY n pre.1) B
  have hT : MeasurableSet T := (measurable_pastHoldingSum α n) measurableSet_Iic
  have hG : MeasurableSet G := measurableSet_futureGoodSet α n s
  have hF_meas : Measurable F :=
    (measurable_clockSemigroup_coe α u hB).comp ((measurable_lastY n).comp measurable_fst)
  have hw : Measurable (futureWeight α n s) := measurable_futureWeight α n s
  have hw_zero : ∀ pre : Past S n, pre ∉ T → futureWeight α n s pre = 0 := by
    intro pre hpre
    unfold futureWeight
    split_ifs with hle
    · exact absurd hle (by simpa only [T, Set.mem_ofPred_eq] using hpre)
    · rfl
  have hdrop : ∫⁻ pre in E, futureWeight α n s pre * F pre ∂((Q.map (pastOf n)).restrict T) =
      ∫⁻ pre in E, futureWeight α n s pre * F pre ∂(Q.map (pastOf n)) := by
    let μ := Q.map (pastOf n)
    let f : Past S n → ℝ≥0∞ := fun pre ↦ futureWeight α n s pre * F pre
    have hEint : ∫⁻ pre in E, f pre ∂(μ.restrict T) = ∫⁻ pre in E ∩ T, f pre ∂μ := by
      rw [show ∫⁻ pre in E, f pre ∂(μ.restrict T) =
          ∫⁻ pre, f pre ∂((μ.restrict T).restrict E) from rfl,
        Measure.restrict_restrict hE, ← lintegral_indicator (hE.inter hT)]
    have hind : (E ∩ T).indicator f = E.indicator f := by
      funext pre
      by_cases hEpre : pre ∈ E
      · by_cases hTpre : pre ∈ T
        · simp [Set.indicator, hEpre, hTpre]
        · have hf0 : f pre = 0 := by simp [f, hw_zero pre hTpre]
          simp [Set.indicator, hEpre, hTpre, hf0]
      · simp [Set.indicator, hEpre]
    calc
      ∫⁻ pre in E, f pre ∂(μ.restrict T) = ∫⁻ pre in E ∩ T, f pre ∂μ := hEint
      _ = ∫⁻ pre, (E ∩ T).indicator f pre ∂μ := (lintegral_indicator (hE.inter hT) f).symm
      _ = ∫⁻ pre, E.indicator f pre ∂μ := by rw [hind]
      _ = ∫⁻ pre in E, f pre ∂μ := lintegral_indicator hE f
  have hmap_restr : (Q.restrict G).map (pastOf n) =
      (Q.map (pastOf n)).withDensity (futureWeight α n s) := by
    have hmap := map_fst_futureShifted_restrict α (ν := ν) n s
    simpa [Q, G, chainClockLaw, clockExpLaw] using hmap
  have hdens : ∫⁻ pre in E, F pre ∂((Q.restrict G).map (pastOf n)) =
      ∫⁻ pre in E, futureWeight α n s pre * F pre ∂(Q.map (pastOf n)) := by
    have hind : Measurable (E.indicator F) := hF_meas.indicator hE
    calc
      ∫⁻ pre in E, F pre ∂((Q.restrict G).map (pastOf n))
          = ∫⁻ pre, E.indicator F pre ∂((Q.restrict G).map (pastOf n)) :=
              (lintegral_indicator hE F).symm
      _ = ∫⁻ pre, E.indicator F pre ∂((Q.map (pastOf n)).withDensity (futureWeight α n s)) := by
              rw [hmap_restr]
      _ = ∫⁻ pre, futureWeight α n s pre * E.indicator F pre ∂(Q.map (pastOf n)) :=
              lintegral_withDensity_eq_lintegral_mul (Q.map (pastOf n)) hw hind
      _ = ∫⁻ pre in E, futureWeight α n s pre * F pre ∂(Q.map (pastOf n)) := by
              rw [← lintegral_indicator hE]
              congr 1
              funext pre
              by_cases hEpre : pre ∈ E <;> simp [Set.indicator, hEpre]
  have hQint : ∫⁻ pre in E, F pre ∂((Q.restrict G).map (pastOf n)) =
      ∫⁻ p in G ∩ (pastOf n)⁻¹' E, F (pastOf n p) ∂Q := by
    have hpreE : MeasurableSet ((pastOf n)⁻¹' E) := hE.preimage (measurable_pastOf n)
    calc
      ∫⁻ pre in E, F pre ∂((Q.restrict G).map (pastOf n))
          = ∫⁻ p, (E.indicator F) (pastOf n p) ∂(Q.restrict G) := by
              rw [← lintegral_indicator hE]
              exact lintegral_map (hF_meas.indicator hE) (measurable_pastOf n)
      _ = ∫⁻ p in G, (E.indicator F) (pastOf n p) ∂Q := rfl
      _ = ∫⁻ p in G ∩ (pastOf n)⁻¹' E, F (pastOf n p) ∂Q := by
              rw [← lintegral_indicator hG, ← lintegral_indicator (hG.inter hpreE)]
              congr 1
              funext p
              by_cases hpG : p ∈ G <;> by_cases hpE : pastOf n p ∈ E <;>
                simp [Set.indicator, hpG, hpE]
  have hbase := measure_futureGoodSet_shifted_eval (α := α) (ν := ν) n s u hE B hB
  -- unfold the `let` in `hbase`
  simp only at hbase
  calc
    Q (G ∩ (pastOf n)⁻¹' E ∩
        (fun p ↦ (shiftPath n p.1,
          shiftResidual n (pastShiftA α n s (pastOf n p)) p.2)) ⁻¹'
          {q : (ℕ → S) × (ℕ → ℝ) | clockPath α q.1 q.2 u ∈ B})
        = ∫⁻ pre in E, futureWeight α n s pre * F pre ∂((Q.map (pastOf n)).restrict T) := hbase
    _ = ∫⁻ pre in E, futureWeight α n s pre * F pre ∂(Q.map (pastOf n)) := hdrop
    _ = ∫⁻ pre in E, F pre ∂((Q.restrict G).map (pastOf n)) := hdens.symm
    _ = ∫⁻ p in G ∩ (pastOf n)⁻¹' E, F (pastOf n p) ∂Q := hQint
    _ = ∫⁻ p in futureGoodSet α n s ∩ (pastOf n)⁻¹' E,
          clockSemigroup α u (p.1 n) B ∂chainClockLaw α ν := by
        rfl

private lemma lintegral_inter_of_ae_mem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S T : Set Ω} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hae : ∀ᵐ p ∂μ, p ∈ S) (f : Ω → ℝ≥0∞) :
    ∫⁻ p in S ∩ T, f p ∂μ = ∫⁻ p in T, f p ∂μ := by
  rw [← lintegral_indicator (hS.inter hT), ← lintegral_indicator hT]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with p hp
  by_cases hpT : p ∈ T
  · simp [Set.indicator, hpT, hp]
  · simp [Set.indicator, hpT]

private lemma measure_restrict_eval_eq {S : Type*} [MeasurableSpace S] {α : Kernel S S}
    (hfin : α.IsPointwiseFinite) {ν : Measure S} [IsProbabilityMeasure ν]
    (s u : ℝ≥0)
    (hτ : ∀ᵐ p ∂chainClockLaw α ν, Tendsto (holdingSum α p.1 p.2) atTop (𝓝 ∞))
    (hpos : ∀ᵐ p ∂chainClockLaw α ν, ∀ k : ℕ, 0 < p.2 k)
    {A' : Set (Set.Iic s → S)} (hA' : MeasurableSet A')
    (B : Set S) (hB : MeasurableSet B) :
    let Q := chainClockLaw α ν
    let Φ : (ℕ → S) × (ℕ → ℝ) → (Set.Iic s → S) :=
      fun p r ↦ clockPath α p.1 p.2 r.1
    Q (Φ ⁻¹' A' ∩ (fun p ↦ clockPath α p.1 p.2 (s + u)) ⁻¹' B) =
      ∫⁻ p in Φ ⁻¹' A', clockSemigroup α u (clockPath α p.1 p.2 s) B ∂Q := by
  intro Q Φ
  let Good : Set ((ℕ → S) × (ℕ → ℝ)) :=
    {p | Tendsto (holdingSum α p.1 p.2) atTop (𝓝 ∞) ∧ ∀ n : ℕ, 0 < p.2 n}
  let G' : ℕ → Set ((ℕ → S) × (ℕ → ℝ)) := fun n ↦ Good ∩ futureGoodSet α n s
  let A : Set ((ℕ → S) × (ℕ → ℝ)) := Φ ⁻¹' A'
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.2 fun r ↦ measurable_clockPath_coord_synth α r.1
  have hA_meas : MeasurableSet A := hA'.preimage hΦ_meas
  have hGood_meas : MeasurableSet Good := by
    have hset : Good = {p : (ℕ → S) × (ℕ → ℝ) |
        ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞} ∩
        {p | ∀ n : ℕ, 0 < p.2 n} := by
      ext p
      simp only [Good, Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact and_congr_left' (tendsto_holdingSum_iff_tsum α p.1 p.2)
    rw [hset]
    refine (measurableSet_tsum_div_eq_top α).inter ?_
    have hpos' : MeasurableSet
        (⋂ n : ℕ, {p : (ℕ → S) × (ℕ → ℝ) | 0 < p.2 n}) :=
      MeasurableSet.iInter fun n ↦ by
        have hcoord : Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦ p.2 n :=
          (measurable_pi_apply n).comp measurable_snd
        have hzero : Measurable fun _ : (ℕ → S) × (ℕ → ℝ) ↦ (0 : ℝ) := measurable_const
        exact measurableSet_lt hzero hcoord
    rw [show {p : (ℕ → S) × (ℕ → ℝ) | ∀ n : ℕ, 0 < p.2 n} =
        ⋂ n : ℕ, {p : (ℕ → S) × (ℕ → ℝ) | 0 < p.2 n} by ext p; simp]
    exact hpos'
  have hgood_ae : ∀ᵐ p ∂Q, p ∈ Good := by
    filter_upwards [hτ, hpos] with p hp1 hp2
    exact ⟨hp1, hp2⟩
  have hG'_meas (n : ℕ) : MeasurableSet (G' n) :=
    hGood_meas.inter (measurableSet_futureGoodSet α n s)
  have hG'_disj : Pairwise fun n m ↦ Disjoint (G' n) (G' m) := by
    have hlt : ∀ {n m : ℕ}, n < m → Disjoint (G' n) (G' m) := by
      intro n m hnm
      rw [Set.disjoint_left]
      intro p hpn hpm
      obtain ⟨h1n, h2n⟩ :=
        (mem_futureGoodSet_iff α hfin p n s (hpn.1.2 n)).1 hpn.2
      obtain ⟨h1m, _⟩ :=
        (mem_futureGoodSet_iff α hfin p m s (hpm.1.2 m)).1 hpm.2
      have hmono := holdingSum_mono_synth α p.1 p.2 (show n + 1 ≤ m by omega)
      exact (not_lt_of_ge (le_trans hmono h1m)) h2n
    intro n m hnm
    rcases lt_or_gt_of_ne hnm with h | h
    · exact hlt h
    · exact (hlt h).symm
  have hG'_union : (⋃ n, G' n) = Good := by
    ext p
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hp⟩
      exact hp.1
    · intro hp
      obtain ⟨n, h1, h2, _⟩ := exists_holdingSum_le_lt
        (holdingSum α p.1 p.2) s (by simp [holdingSum]) hp.1
      exact ⟨n, hp, (mem_futureGoodSet_iff α hfin p n s (hp.2 n)).2 ⟨h1, h2⟩⟩
  have hT_meas : MeasurableSet (A ∩ (fun p ↦ clockPath α p.1 p.2 (s + u)) ⁻¹' B) :=
    hA_meas.inter (hB.preimage (measurable_clockPath_coord_synth α (s + u)))
  have hT_good : Q (A ∩ (fun p ↦ clockPath α p.1 p.2 (s + u)) ⁻¹' B) =
      ∑' n, Q (G' n ∩ (A ∩ (fun p ↦ clockPath α p.1 p.2 (s + u)) ⁻¹' B)) := by
    rw [← Measure.measure_inter_eq_of_ae (μ := Q) (t := Good)
      (s := A ∩ (fun p ↦ clockPath α p.1 p.2 (s + u)) ⁻¹' B) hgood_ae]
    rw [show Good ∩ (A ∩ (fun p ↦ clockPath α p.1 p.2 (s + u)) ⁻¹' B) =
        ⋃ n, (G' n ∩ (A ∩ (fun p ↦ clockPath α p.1 p.2 (s + u)) ⁻¹' B)) by
      rw [← hG'_union, Set.iUnion_inter]]
    rw [measure_iUnion]
    · intro n m hnm
      have hsubn : G' n ∩ (A ∩ (fun p ↦ clockPath α p.1 p.2 (s + u)) ⁻¹' B) ⊆ G' n :=
        Set.inter_subset_left
      have hsubm : G' m ∩ (A ∩ (fun p ↦ clockPath α p.1 p.2 (s + u)) ⁻¹' B) ⊆ G' m :=
        Set.inter_subset_left
      exact (hG'_disj hnm).mono hsubn hsubm
    · intro n
      exact (hG'_meas n).inter hT_meas
  have hshiftA_eq (n : ℕ) (p : (ℕ → S) × (ℕ → ℝ)) :
      pastShiftA α n s (pastOf n p) =
        ((s : ℝ) - (holdingSum α p.1 p.2 n).toReal) *
          (α (p.1 n) Set.univ).toReal := by
    unfold pastShiftA pastOf lastY
    rw [pastHoldingSum_pastOf]
    rfl
  have hΦ_on_good (n : ℕ) {p : (ℕ → S) × (ℕ → ℝ)} (hp : p ∈ G' n) :
      Φ p = pastPath α n s (pastOf n p) := by
    funext r
    exact clockPath_eq_pastClock α hfin p.1 p.2 hp.1.2 hp.1.1 n s r.1 hp.2 r.2
  have hset_n (n : ℕ) :
      G' n ∩ (A ∩ (fun p ↦ clockPath α p.1 p.2 (s + u)) ⁻¹' B) =
        G' n ∩ (pastOf n)⁻¹' (pastPath α n s ⁻¹' A') ∩
          (fun p ↦ (shiftPath n p.1,
            shiftResidual n (pastShiftA α n s (pastOf n p)) p.2)) ⁻¹'
            {q : (ℕ → S) × (ℕ → ℝ) | clockPath α q.1 q.2 u ∈ B} := by
    ext p
    constructor
    · rintro ⟨hpG, hpA, hpB⟩
      have hApre : p ∈ (pastOf n)⁻¹' (pastPath α n s ⁻¹' A') := by
        change pastPath α n s (pastOf n p) ∈ A'
        rw [← hΦ_on_good n hpG]
        exact hpA
      refine ⟨⟨hpG, hApre⟩, ?_⟩
      change clockPath α (shiftPath n p.1)
        (shiftResidual n (pastShiftA α n s (pastOf n p)) p.2) u ∈ B
      change clockPath α p.1 p.2 (s + u) ∈ B at hpB
      have hshift := clockPath_add_eq_shift_of_good (α := α) hfin p.1 p.2 n s u
        hpG.1.2 hpG.1.1 hpG.2
      have hcongr : shiftResidual n (pastShiftA α n s (pastOf n p)) p.2 =
          shiftResidual n (((s : ℝ) - (holdingSum α p.1 p.2 n).toReal) *
            (α (p.1 n) Set.univ).toReal) p.2 := by rw [hshiftA_eq n p]
      rw [hcongr, ← hshift]
      exact hpB
    · rintro ⟨⟨hpG, hApre⟩, hpB⟩
      have hA : p ∈ A := by
        change Φ p ∈ A'
        rw [hΦ_on_good n hpG]
        exact hApre
      refine ⟨hpG, hA, ?_⟩
      change clockPath α p.1 p.2 (s + u) ∈ B
      have hshift := clockPath_add_eq_shift_of_good (α := α) hfin p.1 p.2 n s u
        hpG.1.2 hpG.1.1 hpG.2
      have hcongr : shiftResidual n (pastShiftA α n s (pastOf n p)) p.2 =
          shiftResidual n (((s : ℝ) - (holdingSum α p.1 p.2 n).toReal) *
            (α (p.1 n) Set.univ).toReal) p.2 := by rw [hshiftA_eq n p]
      rw [hshift, ← hcongr]
      exact hpB
  have hterm (n : ℕ) :
      Q (G' n ∩ (A ∩ (fun p ↦ clockPath α p.1 p.2 (s + u)) ⁻¹' B)) =
        ∫⁻ p in G' n ∩ (pastOf n)⁻¹' (pastPath α n s ⁻¹' A'),
          clockSemigroup α u (p.1 n) B ∂Q := by
    rw [hset_n n]
    have hEpre_meas : MeasurableSet (pastPath α n s ⁻¹' A') :=
      hA'.preimage (measurable_pastPath α n s)
    have hApre_meas : MeasurableSet ((pastOf n)⁻¹' (pastPath α n s ⁻¹' A')) :=
      hEpre_meas.preimage (measurable_pastOf n)
    have hSfn_meas : MeasurableSet
        ((fun p ↦ (shiftPath n p.1,
          shiftResidual n (pastShiftA α n s (pastOf n p)) p.2)) ⁻¹'
          {q : (ℕ → S) × (ℕ → ℝ) | clockPath α q.1 q.2 u ∈ B}) := by
      have hy : Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦ shiftPath n p.1 :=
        (Measurable.of_eval fun k ↦ measurable_pi_apply (k + n)).comp measurable_fst
      have ha : Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦ pastShiftA α n s (pastOf n p) :=
        (measurable_pastShiftA α n s).comp (measurable_pastOf n)
      have hg : Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦
          shiftResidual n (pastShiftA α n s (pastOf n p)) p.2 :=
        measurable_shiftResidual_dep ha measurable_snd n
      exact (hB.preimage (measurable_clockPath_coord_synth α u)).preimage (hy.prodMk hg)
    have hGrewrite : G' n ∩ (pastOf n)⁻¹' (pastPath α n s ⁻¹' A') ∩
        (fun p ↦ (shiftPath n p.1,
          shiftResidual n (pastShiftA α n s (pastOf n p)) p.2)) ⁻¹'
          {q : (ℕ → S) × (ℕ → ℝ) | clockPath α q.1 q.2 u ∈ B} =
        Good ∩ (futureGoodSet α n s ∩ (pastOf n)⁻¹' (pastPath α n s ⁻¹' A') ∩
          (fun p ↦ (shiftPath n p.1,
            shiftResidual n (pastShiftA α n s (pastOf n p)) p.2)) ⁻¹'
            {q : (ℕ → S) × (ℕ → ℝ) | clockPath α q.1 q.2 u ∈ B}) := by
      ext p
      simp only [G', Set.mem_inter_iff]
      tauto
    rw [hGrewrite, Measure.measure_inter_eq_of_ae (μ := Q) (t := Good) hgood_ae]
    have hbase := measure_futureGoodSet_shifted_eval_Q (α := α) (ν := ν)
      (E := pastPath α n s ⁻¹' A') n s u hEpre_meas B hB
    simp only at hbase
    rw [hbase]
    have hFG_meas : MeasurableSet (futureGoodSet α n s) := measurableSet_futureGoodSet α n s
    have hG'eq : G' n ∩ (pastOf n)⁻¹' (pastPath α n s ⁻¹' A') =
        Good ∩ (futureGoodSet α n s ∩ (pastOf n)⁻¹' (pastPath α n s ⁻¹' A')) := by
      ext p
      simp only [G', Set.mem_inter_iff]
      tauto
    rw [hG'eq]
    exact (lintegral_inter_of_ae_mem hGood_meas (hFG_meas.inter hApre_meas) hgood_ae _).symm
  have hintegrand (n : ℕ) :
      ∫⁻ p in G' n ∩ (pastOf n)⁻¹' (pastPath α n s ⁻¹' A'),
          clockSemigroup α u (p.1 n) B ∂Q =
        ∫⁻ p in G' n ∩ (pastOf n)⁻¹' (pastPath α n s ⁻¹' A'),
          clockSemigroup α u (clockPath α p.1 p.2 s) B ∂Q := by
    have hU_meas : MeasurableSet (G' n ∩ (pastOf n)⁻¹' (pastPath α n s ⁻¹' A')) :=
      (hG'_meas n).inter ((hA'.preimage (measurable_pastPath α n s)).preimage (measurable_pastOf n))
    rw [← lintegral_indicator hU_meas, ← lintegral_indicator hU_meas]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ G' n ∩ (pastOf n)⁻¹' (pastPath α n s ⁻¹' A')
    · have hmem := (mem_futureGoodSet_iff α hfin p n s (hp.1.1.2 n)).1 hp.1.2
      have hcp : clockPath α p.1 p.2 s = p.1 n :=
        clockPath_eq_of_le_lt α p.1 p.2 s hp.1.1.1 hmem.1 hmem.2
      simp [Set.indicator, hp, hcp]
    · simp [Set.indicator, hp]
  have hU_meas (n : ℕ) : MeasurableSet (G' n ∩ (pastOf n)⁻¹' (pastPath α n s ⁻¹' A')) :=
    (hG'_meas n).inter ((hA'.preimage (measurable_pastPath α n s)).preimage (measurable_pastOf n))
  have hU_disj : Pairwise fun n m ↦
      Disjoint (G' n ∩ (pastOf n)⁻¹' (pastPath α n s ⁻¹' A'))
        (G' m ∩ (pastOf m)⁻¹' (pastPath α m s ⁻¹' A')) := by
    intro n m hnm
    have hsubn : G' n ∩ (pastOf n)⁻¹' (pastPath α n s ⁻¹' A') ⊆ G' n :=
      Set.inter_subset_left
    have hsubm : G' m ∩ (pastOf m)⁻¹' (pastPath α m s ⁻¹' A') ⊆ G' m :=
      Set.inter_subset_left
    exact (hG'_disj hnm).mono hsubn hsubm
  have hU_union : (⋃ n, G' n ∩ (pastOf n)⁻¹' (pastPath α n s ⁻¹' A')) = A ∩ Good := by
    ext p
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hp⟩
      have hpG : p ∈ G' n := hp.1
      have hpApre : p ∈ (pastOf n)⁻¹' (pastPath α n s ⁻¹' A') := hp.2
      refine ⟨?_, hpG.1⟩
      change Φ p ∈ A'
      rw [hΦ_on_good n hpG]
      exact hpApre
    · rintro ⟨hpA, hpG⟩
      obtain ⟨n, h1, h2, _⟩ := exists_holdingSum_le_lt
        (holdingSum α p.1 p.2) s (by simp [holdingSum]) hpG.1
      have hpFG : p ∈ futureGoodSet α n s :=
        (mem_futureGoodSet_iff α hfin p n s (hpG.2 n)).2 ⟨h1, h2⟩
      have hpG' : p ∈ G' n := ⟨hpG, hpFG⟩
      exact ⟨n, hpG', by
        change pastPath α n s (pastOf n p) ∈ A'
        rw [← hΦ_on_good n hpG']
        exact hpA⟩
  change Q (A ∩ (fun p ↦ clockPath α p.1 p.2 (s + u)) ⁻¹' B) =
    ∫⁻ p in A, clockSemigroup α u (clockPath α p.1 p.2 s) B ∂Q
  rw [hT_good]
  have hsum_eq : ∑' n, Q (G' n ∩ (A ∩ (fun p ↦ clockPath α p.1 p.2 (s + u)) ⁻¹' B)) =
      ∑' n, ∫⁻ p in G' n ∩ (pastOf n)⁻¹' (pastPath α n s ⁻¹' A'),
        clockSemigroup α u (p.1 n) B ∂Q :=
    tsum_congr hterm
  rw [hsum_eq]
  calc
    ∑' n, ∫⁻ p in G' n ∩ (pastOf n)⁻¹' (pastPath α n s ⁻¹' A'),
        clockSemigroup α u (p.1 n) B ∂Q
        = ∑' n, ∫⁻ p in G' n ∩ (pastOf n)⁻¹' (pastPath α n s ⁻¹' A'),
            clockSemigroup α u (clockPath α p.1 p.2 s) B ∂Q :=
          tsum_congr hintegrand
    _ = ∫⁻ p in ⋃ n, G' n ∩ (pastOf n)⁻¹' (pastPath α n s ⁻¹' A'),
          clockSemigroup α u (clockPath α p.1 p.2 s) B ∂Q :=
          (lintegral_iUnion hU_meas hU_disj _).symm
    _ = ∫⁻ p in A ∩ Good, clockSemigroup α u (clockPath α p.1 p.2 s) B ∂Q := by
          rw [hU_union]
    _ = ∫⁻ p in A, clockSemigroup α u (clockPath α p.1 p.2 s) B ∂Q := by
          rw [Set.inter_comm]
          exact lintegral_inter_of_ae_mem hGood_meas hA_meas hgood_ae _
    _ = ∫⁻ p in Φ ⁻¹' A', clockSemigroup α u (clockPath α p.1 p.2 s) B ∂Q := rfl

private lemma hasTransitionKernels_clockPath_chainClockLaw {S : Type*} [MeasurableSpace S]
    {α : Kernel S S} (hfin : α.IsPointwiseFinite) {ν : Measure S} [IsProbabilityMeasure ν]
    (h : ∀ᵐ p ∂chainClockLaw α ν,
      ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞) :
    HasTransitionKernels
      (fun (t : ℝ≥0) (p : (ℕ → S) × (ℕ → ℝ)) ↦ clockPath α p.1 p.2 t)
      (Filtration.induced
        (fun (t : ℝ≥0) (p : (ℕ → S) × (ℕ → ℝ)) ↦ clockPath α p.1 p.2 t)
        (fun t ↦ measurable_clockPath_coord_synth α t))
      (fun s t ↦ clockSemigroup α (t - s)) (chainClockLaw α ν) := by
  let X : ℝ≥0 → (ℕ → S) × (ℕ → ℝ) → S := fun t p ↦ clockPath α p.1 p.2 t
  let hm : ∀ t, Measurable (X t) := fun t ↦ measurable_clockPath_coord_synth α t
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace ((ℕ → S) × (ℕ → ℝ))) :=
    Filtration.induced X hm
  let Q : Measure ((ℕ → S) × (ℕ → ℝ)) := chainClockLaw α ν
  have hQprob : IsProbabilityMeasure Q := by
    dsimp only [Q]
    unfold chainClockLaw
    infer_instance
  change HasTransitionKernels X 𝓕 (fun s t ↦ clockSemigroup α (t - s)) Q
  have hτ : ∀ᵐ p ∂Q, Tendsto (holdingSum α p.1 p.2) atTop (𝓝 ∞) := by
    filter_upwards [h] with p hp
    exact (tendsto_holdingSum_iff_tsum α p.1 p.2).2 hp
  have hpos : ∀ᵐ p ∂Q, ∀ k : ℕ, 0 < p.2 k := ae_chainClockLaw_clocks_pos α (ν := ν)
  have hadapted : Adapted 𝓕 X := by
    intro t
    exact (measurable_iff_comap_le (m₁ := 𝓕 t) (m₂ := (inferInstance : MeasurableSpace S))).2
      (le_iSup₂ (f := fun r (_ : r ≤ t) ↦ MeasurableSpace.comap (X r) inferInstance) t le_rfl)
  refine ⟨hadapted, ?_, ?_⟩
  · intro s t _hst
    exact clockSemigroup_isMarkovKernel α (t - s)
  · intro s t hst B hB
    refine (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict
      (P := Q) (𝓕.le s) (hadapted s) (hm t) (clockSemigroup α (t - s))).2
      (fun A hA ↦ ?_) hB
    let Φs : (ℕ → S) × (ℕ → ℝ) → (Set.Iic s → S) :=
      fun p r ↦ clockPath α p.1 p.2 r.1
    have hcomap : MeasurableSpace.comap Φs inferInstance = 𝓕 s :=
      comap_restrictPath_eq_induced (X := X) hm s
    rw [← hcomap] at hA
    rcases hA with ⟨A', hA', hEq⟩
    rw [← hEq]
    have hA'_meas : MeasurableSet A' := hA'
    refine Measure.ext fun D hD ↦ ?_
    have hL : ((Q.restrict (Φs ⁻¹' A')).map (X t)) D =
        Q (Φs ⁻¹' A' ∩ X t ⁻¹' D) := by
      rw [Measure.map_apply (hm t) hD, Measure.restrict_apply (hm t hD), Set.inter_comm]
    have hR : (((clockSemigroup α (t - s)) ∘ₘ ((Q.restrict (Φs ⁻¹' A')).map (X s))) D) =
        ∫⁻ p in Φs ⁻¹' A', clockSemigroup α (t - s) (X s p) D ∂Q := by
      rw [Measure.bind_apply hD (clockSemigroup α (t - s)).aemeasurable]
      rw [lintegral_map (measurable_clockSemigroup_coe α (t - s) hD) (hm s)]
    rw [hL, hR]
    have hEval := measure_restrict_eval_eq (α := α) hfin (ν := ν)
      (s := s) (u := t - s) hτ hpos hA'_meas D hD
    have hsu : s + (t - s) = t := add_tsub_cancel_of_le hst
    have hfun : X t = X (s + (t - s)) := by rw [hsu]
    rw [hfun]
    exact hEval

private lemma clockSemigroup_zero_of_tendsto {S : Type*} [MeasurableSpace S] {α : Kernel S S}
    (hfin : α.IsPointwiseFinite)
    (h : ∀ ν : Measure S, IsProbabilityMeasure ν → ∀ᵐ p ∂chainClockLaw α ν,
      ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞) :
    clockSemigroup α 0 = Kernel.id := by
  refine Kernel.ext fun x ↦ ?_
  let Q : Measure ((ℕ → S) × (ℕ → ℝ)) := chainClockLaw α (Measure.dirac x)
  have hτQ : ∀ᵐ p ∂Q, Tendsto (holdingSum α p.1 p.2) atTop (𝓝 ∞) := by
    filter_upwards [h (Measure.dirac x) inferInstance] with p hp
    exact (tendsto_holdingSum_iff_tsum α p.1 p.2).2 hp
  have hpos : ∀ᵐ p ∂Q, ∀ k : ℕ, 0 < p.2 k :=
    ae_chainClockLaw_clocks_pos α (ν := Measure.dirac x)
  have hclock0 : ∀ᵐ p ∂Q, clockPath α p.1 p.2 0 = p.1 0 := by
    filter_upwards [hτQ, hpos] with p hpτ hpPos
    exact clockPath_zero_of_pos α hfin p.1 p.2 (hpPos 0) hpτ
  have hQfst : Q.map Prod.fst = α.jumpKernel.pathKernel x := by
    rw [show Q = chainClockLaw α (Measure.dirac x) from rfl, chainClockLaw,
      Measure.dirac_bind (Kernel.measurable _), Measure.map_fst_prod]
    simp
  have hlaw0 : Q.map (fun p ↦ p.1 0) = Measure.dirac x := by
    calc
      Q.map (fun p : (ℕ → S) × (ℕ → ℝ) ↦ p.1 0)
          = (Q.map Prod.fst).map (fun w : ℕ → S ↦ w 0) := by
              rw [Measure.map_map (measurable_pi_apply 0) measurable_fst]
              rfl
      _ = (α.jumpKernel.pathKernel x).map (fun w : ℕ → S ↦ w 0) := by rw [hQfst]
      _ = Measure.dirac x :=
            (Kallenberg.Internal.Markov.isPathLaw_pathKernel (κ := α.jumpKernel) x).map_bot
  rw [clockSemigroup_apply]
  change Q.map (fun p ↦ clockPath α p.1 p.2 0) = Measure.dirac x
  rw [Measure.map_congr hclock0, hlaw0]

private lemma clockSemigroup_add_of_tendsto {S : Type*} [MeasurableSpace S] {α : Kernel S S}
    (hfin : α.IsPointwiseFinite)
    (h : ∀ ν : Measure S, IsProbabilityMeasure ν → ∀ᵐ p ∂chainClockLaw α ν,
      ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞)
    (s u : ℝ≥0) :
    clockSemigroup α (s + u) = clockSemigroup α u ∘ₖ clockSemigroup α s := by
  refine Kernel.ext fun x ↦ ?_
  let Q : Measure ((ℕ → S) × (ℕ → ℝ)) := chainClockLaw α (Measure.dirac x)
  let X : ℝ≥0 → (ℕ → S) × (ℕ → ℝ) → S := fun t p ↦ clockPath α p.1 p.2 t
  let hm : ∀ t, Measurable (X t) := fun t ↦ measurable_clockPath_coord_synth α t
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace ((ℕ → S) × (ℕ → ℝ))) :=
    Filtration.induced X hm
  have hQprob : IsProbabilityMeasure Q := by
    dsimp only [Q]
    unfold chainClockLaw
    infer_instance
  have hX : HasTransitionKernels X 𝓕 (fun a b ↦ clockSemigroup α (b - a)) Q :=
    hasTransitionKernels_clockPath_chainClockLaw (α := α) hfin
      (ν := Measure.dirac x) (h (Measure.dirac x) inferInstance)
  have hcond : ∀ ⦃B : Set S⦄, MeasurableSet B →
      Q⟦X (s + u) ⁻¹' B | 𝓕 s⟧ =ᵐ[Q]
        fun ω ↦ (clockSemigroup α u (X s ω)).real B := by
    intro B hB
    simpa only [add_tsub_cancel_left] using hX.condProb (le_self_add : s ≤ s + u) hB
  have hmap := (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict
    (P := Q) (𝓕.le s) (hX.adapted s) (hm (s + u))
    (clockSemigroup α u)).1 hcond Set.univ MeasurableSet.univ
  have hmap' : Q.map (X (s + u)) = (clockSemigroup α u) ∘ₘ (Q.map (X s)) := by
    simpa using hmap
  rw [Kernel.comp_apply]
  have hL : clockSemigroup α (s + u) x = Q.map (X (s + u)) := by
    rw [clockSemigroup_apply]
  have hR : clockSemigroup α s x = Q.map (X s) := by
    rw [clockSemigroup_apply]
  rw [hL, hR, hmap']

private lemma clockSemigroup_isTransitionSemigroup {S : Type*} [MeasurableSpace S]
    {α : Kernel S S} (hfin : α.IsPointwiseFinite)
    (h : ∀ ν : Measure S, IsProbabilityMeasure ν → ∀ᵐ p ∂chainClockLaw α ν,
      ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞) :
    Kernel.IsTransitionSemigroup (clockSemigroup α) :=
  ⟨clockSemigroup_isMarkovKernel α,
    clockSemigroup_zero_of_tendsto hfin h,
    clockSemigroup_add_of_tendsto hfin h⟩

private lemma exists_isPureJumpFamily_clockSemigroup {S : Type*} [MeasurableSpace S]
    {α : Kernel S S} (hfin : α.IsPointwiseFinite)
    (h : ∀ ν : Measure S, IsProbabilityMeasure ν → ∀ᵐ p ∂chainClockLaw α ν,
      ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞) :
    ∃ Q : Kernel S (PureJumpPath S), IsPureJumpFamily (clockSemigroup α) Q := by
  have hμ : Kernel.IsTransitionSemigroup (clockSemigroup α) :=
    clockSemigroup_isTransitionSemigroup hfin h
  have hprob (x : S) : IsProbabilityMeasure (chainClockLaw α (Measure.dirac x)) := by
    unfold chainClockLaw
    infer_instance
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace ((ℕ → S) × (ℕ → ℝ))) :=
    Filtration.induced
      (fun (t : ℝ≥0) (p : (ℕ → S) × (ℕ → ℝ)) ↦ clockPath α p.1 p.2 t)
      (fun t ↦ measurable_clockPath_coord_synth α t)
  have hX : ∀ x : S, HasTransitionKernels
      (fun (t : ℝ≥0) (p : (ℕ → S) × (ℕ → ℝ)) ↦ clockPath α p.1 p.2 t)
      𝓕 (fun s t ↦ clockSemigroup α (t - s)) (chainClockLaw α (Measure.dirac x)) :=
    fun x ↦ hasTransitionKernels_clockPath_chainClockLaw (α := α) hfin
      (ν := Measure.dirac x) (h (Measure.dirac x) inferInstance)
  have hzero := clockSemigroup_zero_of_tendsto hfin h
  have h0 : ∀ x : S, (chainClockLaw α (Measure.dirac x)).map
      (fun p : (ℕ → S) × (ℕ → ℝ) ↦ clockPath α p.1 p.2 0) = Measure.dirac x := by
    intro x
    have h' := congrArg (fun κ : Kernel S S ↦ κ x) hzero
    rw [clockSemigroup_apply, Kernel.id_apply] at h'
    exact h'
  have hj : ∀ x : S, ∀ᵐ p ∂chainClockLaw α (Measure.dirac x),
      IsPureJumpPath fun t ↦ clockPath α p.1 p.2 t := by
    intro x
    filter_upwards [h (Measure.dirac x) inferInstance,
      ae_chainClockLaw_clocks_pos α (ν := Measure.dirac x)] with p hp hpPos
    exact clockPath_isPureJumpPath_of_good α hfin p.1 p.2 hpPos
      ((tendsto_holdingSum_iff_tsum α p.1 p.2).2 hp)
  exact exists_isPureJumpFamily (μ := clockSemigroup α) hμ (Ω := fun _ : S ↦ (ℕ → S) × (ℕ → ℝ))
    (m := fun _ ↦ inferInstance) (P := fun x ↦ chainClockLaw α (Measure.dirac x))
    (𝓕 := fun _ ↦ 𝓕) (X := fun _ t p ↦ clockPath α p.1 p.2 t) hX h0 hj

private lemma map_clockPath_eq_kernel_raw {S : Type*} [MeasurableSpace S] {α : Kernel S S}
    (hfin : α.IsPointwiseFinite)
    (h : ∀ ν : Measure S, IsProbabilityMeasure ν → ∀ᵐ p ∂chainClockLaw α ν,
      ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞)
    {Q : Kernel S (PureJumpPath S)} (hQ : IsPureJumpFamily (clockSemigroup α) Q) (x : S) :
    (Q x).map Subtype.val =
      (chainClockLaw α (Measure.dirac x)).map (fun p t ↦ clockPath α p.1 p.2 t) := by
  have hlaw : IsPathLaw (fun s t ↦ clockSemigroup α (t - s)) (Measure.dirac x)
      ((chainClockLaw α (Measure.dirac x)).map (fun p t ↦ clockPath α p.1 p.2 t)) := by
    have hzero := clockSemigroup_zero_of_tendsto hfin h
    have hX := hasTransitionKernels_clockPath_chainClockLaw (α := α) hfin
      (ν := Measure.dirac x) (h (Measure.dirac x) inferInstance)
    have hmap0 : (chainClockLaw α (Measure.dirac x)).map
        (fun p : (ℕ → S) × (ℕ → ℝ) ↦ clockPath α p.1 p.2 0) = Measure.dirac x := by
      have h' := congrArg (fun κ : Kernel S S ↦ κ x) hzero
      rw [clockSemigroup_apply, Kernel.id_apply] at h'
      exact h'
    have hprob : IsProbabilityMeasure (chainClockLaw α (Measure.dirac x)) := by
      unfold chainClockLaw
      infer_instance
    have hpath := Kallenberg.Internal.Markov.isPathLaw_map hX
    simpa [hmap0] using hpath
  have hmix := Kallenberg.Internal.Markov.pathLaw_mixture (μ := fun s t ↦ clockSemigroup α (t - s))
    (Q := fun y ↦ (Q y).map Subtype.val) (fun y ↦ hQ.isPathLaw y)
  have hEq := hmix.2 (Measure.dirac x)
    ((chainClockLaw α (Measure.dirac x)).map (fun p t ↦ clockPath α p.1 p.2 t)) hlaw
  refine Measure.ext fun A hA ↦ ?_
  have h := hEq A hA
  have hmapQ : Measurable fun y : S ↦ (Q y).map Subtype.val := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    simp only [Measure.map_apply measurable_subtype_coe hB]
    exact Q.measurable_coe (hB.preimage measurable_subtype_coe)
  have hmeas : Measurable fun y : S ↦ (Q y).map Subtype.val A :=
    (Measure.measurable_coe hA).comp hmapQ
  rw [lintegral_dirac' x hmeas] at h
  exact h.symm

private lemma lintegral_ofReal_id_expMeasure_one :
    ∫⁻ x : ℝ, ENNReal.ofReal x ∂(expMeasure (1 : ℝ)) = 1 := by
  have hnn : 0 ≤ᵐ[expMeasure (1 : ℝ)] (fun x : ℝ ↦ x) := by
    filter_upwards [ae_nonneg_expMeasure 1] with x hx using hx
  rw [lintegral_eq_lintegral_meas_lt (expMeasure (1 : ℝ)) hnn measurable_id.aemeasurable]
  have h1 : ∀ t : ℝ, 0 < t →
      (expMeasure (1 : ℝ)) {a : ℝ | t < a} = ENNReal.ofReal (Real.exp (-t)) := by
    intro t ht
    rw [show {a : ℝ | t < a} = Set.Ioi t from rfl,
      ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    change ENNReal.ofReal ((expMeasure (1 : ℝ)).real (Set.Ioi t)) = ENNReal.ofReal (Real.exp (-t))
    rw [measureReal_Ioi_expMeasure one_pos ht.le]
    norm_num
  have h2 : (∫⁻ t : ℝ in Set.Ioi 0, (expMeasure (1 : ℝ)) {a : ℝ | t < a})
      = ∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal (Real.exp (-t)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ h1 t ht
  rw [h2, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]
  · simpa only [neg_one_mul, IntegrableOn] using (exp_neg_integrableOn_Ioi (0 : ℝ) one_pos)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (Real.exp_pos (-t)).le

private lemma lintegral_expMeasure_one_div (c : ℝ≥0∞) :
    ∫⁻ z : ℝ, ENNReal.ofReal z / c ∂(expMeasure (1 : ℝ)) = c⁻¹ := by
  have hmeas : Measurable fun z : ℝ ↦ ENNReal.ofReal z := measurable_id.ennreal_ofReal
  simp_rw [ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul (c⁻¹) hmeas, lintegral_ofReal_id_expMeasure_one, mul_one]

private lemma map_snd_chainClockLaw_of_prob {S : Type*} [MeasurableSpace S] (α : Kernel S S)
    {ν : Measure S} [IsProbabilityMeasure ν] :
    (chainClockLaw α ν).map Prod.snd = clockExpLaw := by
  let Ppath : Measure (ℕ → S) := ν.bind α.jumpKernel.pathKernel
  have _ : IsProbabilityMeasure Ppath := inferInstance
  have hQ : chainClockLaw α ν = Ppath.prod clockExpLaw := rfl
  rw [hQ, Measure.map_snd_prod]
  simp [clockExpLaw]

private lemma lintegral_chainClockLaw_clock_div {S : Type*} [MeasurableSpace S]
    (α : Kernel S S) {x : S} (c : ℝ≥0∞) :
    ∫⁻ p : (ℕ → S) × (ℕ → ℝ), ENNReal.ofReal (p.2 0) / c ∂
      chainClockLaw α (Measure.dirac x) = c⁻¹ := by
  let Q := chainClockLaw α (Measure.dirac x)
  have hmeas : Measurable fun g : ℕ → ℝ ↦ ENNReal.ofReal (g 0) / c :=
    ((measurable_pi_apply 0).ennreal_ofReal).div measurable_const
  have hmeas2 : Measurable fun z : ℝ ↦ ENNReal.ofReal z / c :=
    measurable_id.ennreal_ofReal.div measurable_const
  calc
    ∫⁻ p : (ℕ → S) × (ℕ → ℝ), ENNReal.ofReal (p.2 0) / c ∂Q
        = ∫⁻ g : ℕ → ℝ, ENNReal.ofReal (g 0) / c ∂(Q.map Prod.snd) :=
            (lintegral_map hmeas measurable_snd).symm
    _ = ∫⁻ g : ℕ → ℝ, ENNReal.ofReal (g 0) / c ∂clockExpLaw := by
            rw [map_snd_chainClockLaw_of_prob α (ν := Measure.dirac x)]
    _ = ∫⁻ z : ℝ, ENNReal.ofReal z / c ∂((clockExpLaw).map (fun g : ℕ → ℝ ↦ g 0)) :=
            (lintegral_map hmeas2 (measurable_pi_apply 0)).symm
    _ = ∫⁻ z : ℝ, ENNReal.ofReal z / c ∂(expMeasure (1 : ℝ)) := by
            have h0 : clockExpLaw.map (fun g : ℕ → ℝ ↦ g 0) = expMeasure (1 : ℝ) := by
              simpa [clockExpLaw] using Measure.infinitePi_map_eval
                (μ := fun _ : ℕ ↦ (expMeasure (1 : ℝ) : Measure ℝ)) 0
            rw [h0]
    _ = c⁻¹ := lintegral_expMeasure_one_div c

private lemma ae_chainClockLaw_fst_zero {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (α : Kernel S S) (x : S) :
    ∀ᵐ p ∂chainClockLaw α (Measure.dirac x), p.1 0 = x := by
  let Q := chainClockLaw α (Measure.dirac x)
  have hfst : Q.map Prod.fst = α.jumpKernel.pathKernel x := by
    rw [show Q = chainClockLaw α (Measure.dirac x) from rfl, chainClockLaw,
      Measure.dirac_bind (Kernel.measurable _), Measure.map_fst_prod]
    simp
  have h0 : (α.jumpKernel.pathKernel x).map (fun w : ℕ → S ↦ w 0) = Measure.dirac x :=
    (Kallenberg.Internal.Markov.isPathLaw_pathKernel (κ := α.jumpKernel) x).map_bot
  have hmap0 : Q.map (fun p ↦ p.1 0) = Measure.dirac x := by
    calc
      Q.map (fun p : (ℕ → S) × (ℕ → ℝ) ↦ p.1 0)
          = (Q.map Prod.fst).map (fun w : ℕ → S ↦ w 0) := by
              rw [Measure.map_map (measurable_pi_apply 0) measurable_fst]
              rfl
      _ = (α.jumpKernel.pathKernel x).map (fun w : ℕ → S ↦ w 0) := by rw [hfst]
      _ = Measure.dirac x := h0
  have hd : ∀ᵐ z ∂Measure.dirac x, z = x := by
    exact ae_iff.2 (by simp)
  have h' : ∀ᵐ z ∂(Q.map (fun p ↦ p.1 0)), z = x := by
    rw [hmap0]
    exact hd
  exact ae_of_ae_map ((measurable_pi_apply 0).comp measurable_fst).aemeasurable h'

private lemma ae_chainClockLaw_fst_one_ne {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (α : Kernel S S) {x : S} (hx : α.jumpKernel x {x} = 0) :
    ∀ᵐ p ∂chainClockLaw α (Measure.dirac x), p.1 1 ≠ x := by
  let Q := chainClockLaw α (Measure.dirac x)
  have hfst : Q.map Prod.fst = α.jumpKernel.pathKernel x := by
    rw [show Q = chainClockLaw α (Measure.dirac x) from rfl, chainClockLaw,
      Measure.dirac_bind (Kernel.measurable _), Measure.map_fst_prod]
    simp
  have h1 : (α.jumpKernel.pathKernel x).map (fun w : ℕ → S ↦ w 1) =
      α.jumpKernel x := by
    rw [Kallenberg.Internal.Markov.map_eval_pathKernel (κ := α.jumpKernel) 1 x, pow_one]
  have hmap1 : Q.map (fun p ↦ p.1 1) = α.jumpKernel x := by
    calc
      Q.map (fun p : (ℕ → S) × (ℕ → ℝ) ↦ p.1 1)
          = (Q.map Prod.fst).map (fun w : ℕ → S ↦ w 1) := by
              rw [Measure.map_map (measurable_pi_apply 1) measurable_fst]
              rfl
      _ = (α.jumpKernel.pathKernel x).map (fun w : ℕ → S ↦ w 1) := by rw [hfst]
      _ = α.jumpKernel x := h1
  have hmeas : Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦ p.1 1 :=
    (measurable_pi_apply 1).comp measurable_fst
  have hzero : Q {p | p.1 1 = x} = 0 := by
    have h := congrArg (fun μ : Measure S ↦ μ {x}) hmap1
    rw [hx] at h
    rw [Measure.map_apply hmeas (measurableSet_singleton x)] at h
    exact h
  have heq : {p : (ℕ → S) × (ℕ → ℝ) | ¬ p.1 1 ≠ x} = {p | p.1 1 = x} := by
    ext p
    simp
  refine ae_iff.2 ?_
  rw [heq]
  exact hzero

private lemma jumpTime_clockPath_one_of_pos {S : Type*} [MeasurableSpace S]
    {α : Kernel S S} (hfin : α.IsPointwiseFinite) (y : ℕ → S) (g : ℕ → ℝ) {x : S}
    (hx0 : y 0 = x) (hg0 : 0 < g 0) (hg1 : 0 < g 1) (hne : y 1 ≠ x)
    (hτ : Tendsto (holdingSum α y g) atTop (𝓝 ∞))
    (hpure : IsPureJumpPath (clockPath α y g)) {c : ℝ≥0∞} (hcx : c = α x Set.univ)
    (hc0 : c ≠ 0) (hctop : c ≠ ∞) :
    let t : ℝ≥0 := ⟨g 0 / c.toReal, div_nonneg hg0.le (ENNReal.toReal_pos hc0 hctop).le⟩
    jumpTime (clockPath α y g) 1 = (t : WithTop ℝ≥0) ∧ clockPath α y g t = y 1 := by
  intro t
  have cpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hctop
  have hc_coe : c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hctop).symm
  have hsum1 : holdingSum α y g 1 = (t : ℝ≥0∞) := by
    unfold holdingSum
    rw [Finset.sum_range_one, hx0, ← hcx, hc_coe, ← ENNReal.ofReal_div_of_pos cpos]
    rw [ENNReal.coe_nnreal_eq]
    rfl
  have hsum1_ne_top : holdingSum α y g 1 ≠ ∞ := by
    rw [hsum1]
    exact ENNReal.coe_ne_top
  have hsum2_gt : holdingSum α y g 1 < holdingSum α y g 2 :=
    holdingSum_lt_succ_of_ne_top α hfin y g 1 hg1 hsum1_ne_top
  have htpos : 0 < t := div_pos hg0 cpos
  have hcp0 : clockPath α y g 0 = y 0 := by
    refine clockPath_eq_of_le_lt (n := 0) α y g 0 hτ (by simp [holdingSum]) ?_
    rw [hsum1]
    exact ENNReal.coe_pos.2 htpos
  have hcpt : clockPath α y g t = y 1 :=
    clockPath_eq_of_le_lt (n := 1) α y g t hτ (by rw [hsum1])
      (by rw [← hsum1]; exact hsum2_gt)
  have hnext : nextJump (clockPath α y g) 0 = (t : WithTop ℝ≥0) := by
    refine (nextJump_eq_coe_iff hpure 0 t).2 ⟨htpos, ?_, ?_⟩
    · rw [hcpt, hcp0, hx0]
      exact hne
    · intro r _hr hrt
      rw [clockPath_eq_of_le_lt (n := 0) α y g r hτ (by simp [holdingSum]) ?_, hcp0]
      rw [hsum1]
      exact_mod_cast hrt
  exact ⟨by simpa [jumpTime_one] using hnext, hcpt⟩

private lemma jumpTime_one_eq_top_of_const {S : Type*} [MeasurableSpace S]
    {z : ℝ≥0 → S} {a : S} (hz : ∀ t, z t = a) : jumpTime z 1 = ⊤ := by
  rw [jumpTime_one]
  refine eq_top_iff.mpr (le_nextJump fun r _hr hne => ?_)
  exact absurd ((hz r).trans (hz 0).symm) hne

private lemma ae_clockPath_const_of_rate_zero {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {α : Kernel S S} {x : S} (hx : α x Set.univ = 0) :
    ∀ᵐ p ∂chainClockLaw α (Measure.dirac x), ∀ t : ℝ≥0, clockPath α p.1 p.2 t = x := by
  have hpos := ae_chainClockLaw_clocks_pos α (ν := Measure.dirac x)
  have h0 := ae_chainClockLaw_fst_zero α x
  filter_upwards [hpos, h0] with p hpPos hp0
  have hterm : ENNReal.ofReal (p.2 0) / α (p.1 0) Set.univ = ∞ := by
    rw [hp0, hx]
    exact ENNReal.div_zero (ENNReal.ofReal_pos.2 (hpPos 0)).ne'
  have hsum1 : holdingSum α p.1 p.2 1 = ∞ := by
    unfold holdingSum
    rw [Finset.sum_range_one]
    exact hterm
  intro t
  have hset : {m : ℕ | holdingSum α p.1 p.2 m ≤ (t : ℝ≥0∞)} = {0} := by
    ext m
    constructor
    · intro hm
      rw [Set.mem_singleton_iff]
      by_contra hm0
      have hm1 : 1 ≤ m := by omega
      have hle := holdingSum_mono_synth α p.1 p.2 hm1
      rw [hsum1] at hle
      exact not_lt_of_ge hm (lt_of_lt_of_le ENNReal.coe_lt_top hle)
    · intro hm
      rw [Set.mem_singleton_iff] at hm
      subst hm
      simp [holdingSum]
  unfold clockPath
  rw [hset]
  simp [hp0]

private lemma exists_pureJumpPath_representation {S : Type*} [MeasurableSpace S]
    {α : Kernel S S} (hfin : α.IsPointwiseFinite)
    (h : ∀ ν : Measure S, IsProbabilityMeasure ν → ∀ᵐ p ∂chainClockLaw α ν,
      ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞)
    {Q : Kernel S (PureJumpPath S)} (hQ : IsPureJumpFamily (clockSemigroup α) Q) (x : S) :
    ∃ Y : ((ℕ → S) × (ℕ → ℝ)) → PureJumpPath S,
      Measurable Y ∧
      (∀ᵐ p ∂chainClockLaw α (Measure.dirac x),
        (Y p).1 = fun t ↦ clockPath α p.1 p.2 t) ∧
      Q x = (chainClockLaw α (Measure.dirac x)).map Y := by
  have _ : Nonempty S := ⟨x⟩
  let P : Measure ((ℕ → S) × (ℕ → ℝ)) := chainClockLaw α (Measure.dirac x)
  have hXm : ∀ t, Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦ clockPath α p.1 p.2 t :=
    fun t ↦ measurable_clockPath_coord_synth α t
  have hj : ∀ᵐ p ∂P, IsPureJumpPath fun t ↦ clockPath α p.1 p.2 t := by
    filter_upwards [h (Measure.dirac x) inferInstance,
      ae_chainClockLaw_clocks_pos α (ν := Measure.dirac x)] with p hp hpPos
    exact clockPath_isPureJumpPath_of_good α hfin p.1 p.2 hpPos
      ((tendsto_holdingSum_iff_tsum α p.1 p.2).2 hp)
  obtain ⟨Y, hYm, hYeq⟩ := exists_measurable_pureJumpPath (P := P) hXm hj
  refine ⟨Y, hYm, hYeq, ?_⟩
  apply map_subtype_val_injective
  change (Q x).map Subtype.val =
    (Measure.map Y (chainClockLaw α (Measure.dirac x))).map Subtype.val
  rw [Measure.map_map measurable_subtype_coe hYm]
  have hcomp : (Subtype.val ∘ Y) =ᵐ[P] (fun p t ↦ clockPath α p.1 p.2 t) := by
    filter_upwards [hYeq] with p hp
    exact hp
  rw [Measure.map_congr hcomp]
  simpa [P] using map_clockPath_eq_kernel_raw hfin h hQ x

private lemma hasRateKernel_clockSemigroup {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] {α : Kernel S S} (hfin : α.IsPointwiseFinite)
    (hself : ∀ x, α x {x} = 0)
    (h : ∀ ν : Measure S, IsProbabilityMeasure ν → ∀ᵐ p ∂chainClockLaw α ν,
      ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞) :
    HasRateKernel (clockSemigroup α) α := by
  obtain ⟨Q, hQ⟩ := exists_isPureJumpFamily_clockSemigroup hfin h
  refine ⟨Q, hQ, fun x B hB ↦ ?_⟩
  obtain ⟨Y, hYm, hYeq, hQeq⟩ := exists_pureJumpPath_representation hfin h hQ x
  let P : Measure ((ℕ → S) × (ℕ → ℝ)) := chainClockLaw α (Measure.dirac x)
  have hTime : Measurable timeToENNReal := by
    refine WithTop.measurable_of_measurable_comp_coe ?_
    change Measurable fun p : ℝ≥0 => (p : ℝ≥0∞)
    exact ENNReal.continuous_coe.measurable
  have hEmeas : MeasurableSet {y : PureJumpPath S |
      ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B} :=
    measurableSet_apply_jumpTime_mem (S := S) 1 hB
  have hPprob : IsProbabilityMeasure P := by
    dsimp only [P]
    unfold chainClockLaw
    infer_instance
  by_cases hc0 : α x Set.univ = 0
  · have hconst := ae_clockPath_const_of_rate_zero (α := α) (x := x) hc0
    have hlin : ∫⁻ y, timeToENNReal (jumpTime y.1 1) ∂(Q x) = ∞ := by
      have hf : Measurable fun y : PureJumpPath S ↦ timeToENNReal (jumpTime y.1 1) :=
        hTime.comp (measurable_jumpTime (S := S) 1)
      rw [hQeq, lintegral_map hf hYm]
      have hae : (fun p : (ℕ → S) × (ℕ → ℝ) ↦ timeToENNReal (jumpTime (Y p).1 1))
          =ᵐ[P] fun _ => (∞ : ℝ≥0∞) := by
        filter_upwards [hYeq, hconst] with p hpY hc
        rw [hpY]
        have hjt : jumpTime (fun t ↦ clockPath α p.1 p.2 t) 1 = ⊤ :=
          jumpTime_one_eq_top_of_const hc
        rw [hjt]
        rfl
      rw [lintegral_congr_ae hae]
      simp
    have hrate : holdingRate (Q x) = 0 := by
      rw [holdingRate, hlin]
      simp
    have hzero_ev : Q x {y : PureJumpPath S |
        ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B} = 0 := by
      rw [hQeq, Measure.map_apply hYm hEmeas]
      have hae_not : ∀ᵐ p ∂P, p ∉ Y ⁻¹' {y : PureJumpPath S |
          ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B} := by
        filter_upwards [hYeq, hconst] with p hpY hc
        intro hmem
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hmem
        rw [hpY] at hmem
        obtain ⟨t, ht, _⟩ := hmem
        have hjt : jumpTime (fun s ↦ clockPath α p.1 p.2 s) 1 = ⊤ :=
          jumpTime_one_eq_top_of_const hc
        rw [hjt] at ht
        exact WithTop.top_ne_coe ht
      have hz := ae_iff.1 hae_not
      simpa [P] using hz
    have hαB : α x B = 0 := by
      have hle : α x B ≤ α x Set.univ := measure_mono (Set.subset_univ B)
      rw [hc0] at hle
      exact le_antisymm hle zero_le
    rw [hαB, hzero_ev, hrate, mul_zero]
  · have hcpos : 0 < α x Set.univ := lt_of_le_of_ne zero_le (Ne.symm hc0)
    have hctop : α x Set.univ ≠ ∞ := ne_of_lt (hfin x)
    let c : ℝ≥0∞ := α x Set.univ
    have hc_coe : c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hctop).symm
    have hcRpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hctop
    have hjump_eq : α.jumpKernel x = c⁻¹ • α x := by
      simp [Kernel.jumpKernel, hc0, hctop, c]
    have hself_jump : α.jumpKernel x {x} = 0 := by
      rw [hjump_eq, Measure.smul_apply, smul_eq_mul, hself x, mul_zero]
    have hpath1 : P.map (fun p ↦ p.1 1) = α.jumpKernel x := by
      have hfst : P.map Prod.fst = α.jumpKernel.pathKernel x := by
        dsimp [P]
        rw [chainClockLaw, Measure.dirac_bind (Kernel.measurable _), Measure.map_fst_prod]
        simp
      calc
        P.map (fun p : (ℕ → S) × (ℕ → ℝ) ↦ p.1 1)
            = (P.map Prod.fst).map (fun w : ℕ → S ↦ w 1) := by
                rw [Measure.map_map (measurable_pi_apply 1) measurable_fst]
                rfl
        _ = (α.jumpKernel.pathKernel x).map (fun w : ℕ → S ↦ w 1) := by rw [hfst]
        _ = α.jumpKernel x := by
              rw [Kallenberg.Internal.Markov.map_eval_pathKernel (κ := α.jumpKernel) 1 x, pow_one]
    have hae_info : ∀ᵐ p ∂P,
        (Y p).1 = (fun t ↦ clockPath α p.1 p.2 t) ∧
        (∀ k : ℕ, 0 < p.2 k) ∧ p.1 0 = x ∧ p.1 1 ≠ x ∧
        Tendsto (holdingSum α p.1 p.2) atTop (𝓝 ∞) := by
      filter_upwards [hYeq, ae_chainClockLaw_clocks_pos α (ν := Measure.dirac x),
        ae_chainClockLaw_fst_zero α x, ae_chainClockLaw_fst_one_ne α hself_jump,
        h (Measure.dirac x) inferInstance] with p hpY hpPos hp0 hp1 hpτ
      exact ⟨hpY, hpPos, hp0, hp1, (tendsto_holdingSum_iff_tsum α p.1 p.2).2 hpτ⟩
    have hae_lin : (fun p : (ℕ → S) × (ℕ → ℝ) ↦ timeToENNReal (jumpTime (Y p).1 1))
        =ᵐ[P] fun p ↦ ENNReal.ofReal (p.2 0) / c := by
      filter_upwards [hae_info] with p hp
      obtain ⟨hpY, hpPos, hp0, hp1, hpτ⟩ := hp
      have hpure : IsPureJumpPath (clockPath α p.1 p.2) :=
        clockPath_isPureJumpPath_of_good α hfin p.1 p.2 hpPos hpτ
      have hjump := jumpTime_clockPath_one_of_pos (α := α) hfin p.1 p.2 (x := x)
        hp0 (hpPos 0) (hpPos 1) hp1 hpτ hpure (c := c) rfl hc0 hctop
      rw [hpY]
      let τ : ℝ≥0 := ⟨p.2 0 / c.toReal, div_nonneg (hpPos 0).le hcRpos.le⟩
      obtain ⟨hjt, _⟩ := hjump
      rw [hjt]
      have htc : timeToENNReal (τ : WithTop ℝ≥0) = ENNReal.ofReal (p.2 0 / c.toReal) := by
        rw [show timeToENNReal (τ : WithTop ℝ≥0) = (τ : ℝ≥0∞) from rfl, ENNReal.coe_nnreal_eq]
        rfl
      rw [htc]
      conv_rhs => rw [hc_coe, ← ENNReal.ofReal_div_of_pos hcRpos]
    have hae_mem : ∀ᵐ p ∂P,
        Y p ∈ {y : PureJumpPath S | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B} ↔
          p.1 1 ∈ B := by
      filter_upwards [hae_info] with p hp
      obtain ⟨hpY, hpPos, hp0, hp1, hpτ⟩ := hp
      have hpure : IsPureJumpPath (clockPath α p.1 p.2) :=
        clockPath_isPureJumpPath_of_good α hfin p.1 p.2 hpPos hpτ
      have hjump := jumpTime_clockPath_one_of_pos (α := α) hfin p.1 p.2 (x := x)
        hp0 (hpPos 0) (hpPos 1) hp1 hpτ hpure (c := c) rfl hc0 hctop
      obtain ⟨hjt, hpos_at⟩ := hjump
      change (Y p).1 = fun t ↦ clockPath α p.1 p.2 t at hpY
      let τ : ℝ≥0 := ⟨p.2 0 / c.toReal, div_nonneg (hpPos 0).le hcRpos.le⟩
      have hjtY : jumpTime (Y p).1 1 = (τ : WithTop ℝ≥0) := by
        rw [hpY]
        exact hjt
      have hposY : (Y p).1 τ = p.1 1 := by
        rw [hpY]
        exact hpos_at
      constructor
      · rintro ⟨t, ht, hmem⟩
        have hteq : t = τ := by
          have := ht.symm.trans hjtY
          exact WithTop.coe_eq_coe.1 this
        rw [hteq] at hmem
        simpa [hposY] using hmem
      · intro hpB
        refine ⟨τ, hjtY, ?_⟩
        rwa [hposY]
    have hlin : ∫⁻ y, timeToENNReal (jumpTime y.1 1) ∂(Q x) = c⁻¹ := by
      have hf : Measurable fun y : PureJumpPath S ↦ timeToENNReal (jumpTime y.1 1) :=
        hTime.comp (measurable_jumpTime (S := S) 1)
      rw [hQeq, lintegral_map hf hYm]
      rw [lintegral_congr_ae hae_lin]
      exact lintegral_chainClockLaw_clock_div α c
    have hrate : holdingRate (Q x) = c := by
      rw [holdingRate, hlin, inv_inv]
    have hQev : Q x {y : PureJumpPath S | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B} =
        α.jumpKernel x B := by
      rw [hQeq, Measure.map_apply hYm hEmeas]
      have hseteq : Y ⁻¹' {y : PureJumpPath S | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B}
          =ᵐ[P] {p | p.1 1 ∈ B} := by
        filter_upwards [hae_mem] with p hp
        simp only [Set.mem_preimage]
        exact propext hp
      rw [measure_congr hseteq]
      have hmeas1 : Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦ p.1 1 :=
        (measurable_pi_apply 1).comp measurable_fst
      rw [← hpath1, Measure.map_apply hmeas1 hB]
      rfl
    have hjumpB : α.jumpKernel x B = c⁻¹ * α x B := by
      rw [hjump_eq, Measure.smul_apply, smul_eq_mul]
    rw [hrate, hQev, hjumpB, ← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul]

private lemma ae_clockPath_isPureJumpPath_of_tendsto {S : Type*} [MeasurableSpace S]
    {α : Kernel S S} (hfin : α.IsPointwiseFinite) {ν : Measure S} [IsProbabilityMeasure ν]
    (h : ∀ᵐ p ∂chainClockLaw α ν,
      ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞) :
    ∀ᵐ p ∂chainClockLaw α ν, IsPureJumpPath fun t ↦ clockPath α p.1 p.2 t := by
  filter_upwards [h, ae_chainClockLaw_clocks_pos α (ν := ν)] with p hp hpPos
  exact clockPath_isPureJumpPath_of_good α hfin p.1 p.2 hpPos
    ((tendsto_holdingSum_iff_tsum α p.1 p.2).2 hp)

private lemma ae_clockPath_zero_of_tendsto {S : Type*} [MeasurableSpace S]
    {α : Kernel S S} (hfin : α.IsPointwiseFinite) {ν : Measure S} [IsProbabilityMeasure ν]
    (h : ∀ᵐ p ∂chainClockLaw α ν,
      ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞) :
    ∀ᵐ p ∂chainClockLaw α ν, clockPath α p.1 p.2 0 = p.1 0 := by
  filter_upwards [h, ae_chainClockLaw_clocks_pos α (ν := ν)] with p hp hpPos
  exact clockPath_zero_of_pos α hfin p.1 p.2 (hpPos 0)
    ((tendsto_holdingSum_iff_tsum α p.1 p.2).2 hp)

/-- [kallenberg2021], Theorem 13.4: let `α = c μ` be a kernel on `S`, finite at each state, with
`α(x, {x}) = 0`. For `Y` a Markov chain with transition kernel `μ`, and `γ_n` independent of `Y`,
i.i.d. and exponential with mean `1`, the following are equivalent: (i) `∑ γ_n / c(Y_{n-1}) = ∞`
almost surely, for every initial distribution of `Y`; (ii) `α` is the rate kernel of a pure
jump-type Markov process on `ℝ≥0`, which exists from every state. -/
theorem tsum_eq_top_iff_exists_hasRateKernel {S : Type*} [MeasurableSpace S] {α : Kernel S S}
    [StandardBorelSpace S] (hfin : α.IsPointwiseFinite) (hself : ∀ x, α x {x} = 0) :
    (∀ ν : Measure S, IsProbabilityMeasure ν → ∀ᵐ p ∂chainClockLaw α ν,
        ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞) ↔
      ∃ μ : ℝ≥0 → Kernel S S, HasRateKernel μ α := by
  constructor
  · intro h
    exact ⟨clockSemigroup α, hasRateKernel_clockSemigroup hfin hself h⟩
  · intro hα
    exact ae_tsum_eq_top_of_hasRateKernel hα

/-- [kallenberg2021], Theorem 13.4, the construction: under (i), for any chain `Y` and clocks `γ`,
the process `X` equal to `Y_n` on `[τ_n, τ_{n+1})`, with `τ_n = ∑_{k ≤ n} γ_k / c(Y_{k-1})`, is a
pure jump-type Markov process with rate kernel `α`, for its induced filtration, and it starts from
`Y 0`. -/
theorem hasTransitionKernels_clockPath {S : Type*} [MeasurableSpace S] {α : Kernel S S}
    [StandardBorelSpace S] (hfin : α.IsPointwiseFinite) (hself : ∀ x, α x {x} = 0)
    (h : ∀ ν : Measure S, IsProbabilityMeasure ν → ∀ᵐ p ∂chainClockLaw α ν,
      ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞)
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → S}
    {γ : ℕ → Ω → ℝ} (hY : IsChainWithClocks α.jumpKernel Y γ P) :
    ∃ (μ : ℝ≥0 → Kernel S S)
      (hm : ∀ t, Measurable fun ω ↦ clockPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω) t),
      HasRateKernel μ α ∧
        HasTransitionKernels (fun t ω ↦ clockPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω) t)
          (Filtration.induced _ hm) (fun s t ↦ μ (t - s)) P ∧
        (∀ᵐ ω ∂P, IsPureJumpPath (clockPath α (fun n ↦ Y n ω) fun n ↦ γ n ω)) ∧
        ∀ᵐ ω ∂P, clockPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω) 0 = Y 0 ω := by
  let X : ℝ≥0 → Ω → S := fun t ω ↦ clockPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω) t
  let hm : ∀ t, Measurable (X t) :=
    fun t ↦ measurable_clockPath_of_chain α hY.measurable_chain hY.measurable_clock t
  let 𝓕 : Filtration ℝ≥0 m := Filtration.induced X hm
  let pairMap : Ω → (ℕ → S) × (ℕ → ℝ) := fun ω ↦ (fun n ↦ Y n ω, fun n ↦ γ n ω)
  have hpair_meas : Measurable pairMap :=
    (measurable_pi_iff.2 hY.measurable_chain).prodMk (measurable_pi_iff.2 hY.measurable_clock)
  let Q : Measure ((ℕ → S) × (ℕ → ℝ)) := chainClockLaw α (P.map (Y 0))
  have hPmap : P.map pairMap = Q := map_chain_clocks_eq hY
  have hQprob : IsProbabilityMeasure Q := by
    dsimp only [Q]
    unfold chainClockLaw
    infer_instance
  let Xcan : ℝ≥0 → (ℕ → S) × (ℕ → ℝ) → S := fun t p ↦ clockPath α p.1 p.2 t
  let hmQ : ∀ t, Measurable (Xcan t) := fun t ↦ measurable_clockPath_coord_synth α t
  let 𝓕Q : Filtration ℝ≥0 (inferInstance : MeasurableSpace ((ℕ → S) × (ℕ → ℝ))) :=
    Filtration.induced Xcan hmQ
  have hQhk : HasTransitionKernels Xcan 𝓕Q (fun s t ↦ clockSemigroup α (t - s)) Q :=
    hasTransitionKernels_clockPath_chainClockLaw (α := α) hfin
      (ν := P.map (Y 0)) (h (P.map (Y 0)) inferInstance)
  have hadapted : Adapted 𝓕 X := by
    intro t
    exact (measurable_iff_comap_le (m₁ := 𝓕 t) (m₂ := (inferInstance : MeasurableSpace S))).2
      (le_iSup₂ (f := fun r (_ : r ≤ t) ↦ MeasurableSpace.comap (X r) inferInstance) t le_rfl)
  have htrans : HasTransitionKernels X 𝓕 (fun s t ↦ clockSemigroup α (t - s)) P := by
    refine ⟨hadapted, ?_, ?_⟩
    · intro s t _hst
      exact clockSemigroup_isMarkovKernel α (t - s)
    · intro s t hst B hB
      refine (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict
        (P := P) (𝓕.le s) (hadapted s) (hm t) (clockSemigroup α (t - s))).2
        (fun A hA ↦ ?_) hB
      let Φs : Ω → (Set.Iic s → S) := fun ω r ↦ X r.1 ω
      let ΦQ_s : (ℕ → S) × (ℕ → ℝ) → (Set.Iic s → S) := fun p r ↦ Xcan r.1 p
      have hcomap : MeasurableSpace.comap Φs inferInstance = 𝓕 s :=
        comap_restrictPath_eq_induced (X := X) hm s
      rw [← hcomap] at hA
      rcases hA with ⟨A', hA', hEq⟩
      rw [← hEq]
      have hΦQ_meas : Measurable ΦQ_s :=
        measurable_pi_iff.2 fun r ↦ measurable_clockPath_coord_synth α r.1
      have hAQ_meas : MeasurableSet (ΦQ_s ⁻¹' A') := hA'.preimage hΦQ_meas
      have hcomapQ : MeasurableSpace.comap ΦQ_s inferInstance = 𝓕Q s :=
        comap_restrictPath_eq_induced (X := Xcan) hmQ s
      have hAQ_filtr : MeasurableSet[𝓕Q s] (ΦQ_s ⁻¹' A') := by
        rw [← hcomapQ]
        exact ⟨A', hA', rfl⟩
      have hmapQ : (Q.restrict (ΦQ_s ⁻¹' A')).map (Xcan t) =
          clockSemigroup α (t - s) ∘ₘ (Q.restrict (ΦQ_s ⁻¹' A')).map (Xcan s) :=
        (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict
          (P := Q) (𝓕Q.le s) (hQhk.adapted s) (hmQ t) (clockSemigroup α (t - s))).1
          (hQhk.condProb hst) (ΦQ_s ⁻¹' A') hAQ_filtr
      have ht_eq : (P.restrict (Φs ⁻¹' A')).map (X t) =
          (Q.restrict (ΦQ_s ⁻¹' A')).map (Xcan t) := by
        calc
          (P.restrict (Φs ⁻¹' A')).map (X t)
              = (P.restrict (pairMap ⁻¹' (ΦQ_s ⁻¹' A'))).map (Xcan t ∘ pairMap) := rfl
          _ = ((P.restrict (pairMap ⁻¹' (ΦQ_s ⁻¹' A'))).map pairMap).map (Xcan t) := by
                rw [Measure.map_map (hmQ t) hpair_meas]
          _ = ((P.map pairMap).restrict (ΦQ_s ⁻¹' A')).map (Xcan t) := by
                rw [← Measure.restrict_map hpair_meas hAQ_meas]
          _ = (Q.restrict (ΦQ_s ⁻¹' A')).map (Xcan t) := by rw [hPmap]
      have hs_eq : (Q.restrict (ΦQ_s ⁻¹' A')).map (Xcan s) =
          (P.restrict (Φs ⁻¹' A')).map (X s) := by
        calc
          (Q.restrict (ΦQ_s ⁻¹' A')).map (Xcan s)
              = ((P.map pairMap).restrict (ΦQ_s ⁻¹' A')).map (Xcan s) := by rw [hPmap]
          _ = ((P.restrict (pairMap ⁻¹' (ΦQ_s ⁻¹' A'))).map pairMap).map (Xcan s) := by
                rw [Measure.restrict_map hpair_meas hAQ_meas]
          _ = (P.restrict (pairMap ⁻¹' (ΦQ_s ⁻¹' A'))).map (Xcan s ∘ pairMap) := by
                rw [Measure.map_map (hmQ s) hpair_meas]
          _ = (P.restrict (Φs ⁻¹' A')).map (X s) := rfl
      rw [ht_eq, hmapQ, hs_eq]
  have hpureP : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω := by
    have hQpure := ae_clockPath_isPureJumpPath_of_tendsto (α := α) hfin
      (ν := P.map (Y 0)) (h (P.map (Y 0)) inferInstance)
    have h' : ∀ᵐ p ∂(P.map pairMap), IsPureJumpPath fun t ↦ Xcan t p := by
      rwa [hPmap]
    exact ae_of_ae_map hpair_meas.aemeasurable h'
  have hzeroP : ∀ᵐ ω ∂P, X 0 ω = Y 0 ω := by
    have hQzero := ae_clockPath_zero_of_tendsto (α := α) hfin
      (ν := P.map (Y 0)) (h (P.map (Y 0)) inferInstance)
    have h' : ∀ᵐ p ∂(P.map pairMap), clockPath α p.1 p.2 0 = p.1 0 := by
      rwa [hPmap]
    filter_upwards [ae_of_ae_map hpair_meas.aemeasurable h'] with ω hω
    simpa [X, pairMap] using hω
  refine ⟨clockSemigroup α, hm, hasRateKernel_clockSemigroup hfin hself h, htrans, hpureP, hzeroP⟩
