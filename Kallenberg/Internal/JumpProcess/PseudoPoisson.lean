/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.Internal.JumpProcess.Paths
public import Kallenberg.Internal.JumpProcess.RateKernel
public import Kallenberg.Internal.JumpProcess.EmbeddedChain
public import Kallenberg.Internal.JumpProcess.Synthesis
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.Markov.PathKernel
public import Kallenberg.Internal.Markov.MarkovProperty
public import Kallenberg.Internal.JumpProcess.StrongMarkov
public import Kallenberg.Internal.JumpProcess.BackwardEquation
public import Kallenberg.Internal.InfinitelyDivisible.PoissonExistence
public import Kallenberg.Conditioning.Disintegration

/-! # Auxiliary results ([kallenberg2021], 13.7)

Lemmas for the proofs of the statements of `Kallenberg.JumpProcess.Poisson`. -/

@[expose] public section

set_option linter.style.longFile 1800

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.JumpProcess

section PseudoPoisson

variable {Ω : Type u} {S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [StandardBorelSpace S] {X : ℝ≥0 → Ω → S}

omit [MeasurableSpace S] [StandardBorelSpace S] in
/-- Composing a sequence with a path of pure jump type is a path of pure jump type. -/
theorem isPureJumpPath_comp_of_isPureJumpPath {N : ℝ≥0 → ℕ} {Y : ℕ → S}
    (hN : IsPureJumpPath N) : IsPureJumpPath fun t ↦ Y (N t) where
  eventually_right t := (hN.eventually_right t).mono fun s hs ↦ congrArg Y hs
  eventually_left t := by
    obtain ⟨a, ha⟩ := hN.eventually_left t
    exact ⟨Y a, ha.mono fun s hs ↦ congrArg Y hs⟩

omit [IsProbabilityMeasure P] [StandardBorelSpace S] in
/-- In a pseudo-Poisson representation, the paths of `X` are almost surely of pure jump type. -/
theorem isPseudoPoisson_ae_isPureJumpPath {Y : ℕ → Ω → S} {N : ℝ≥0 → Ω → ℕ}
    {κ : Kernel S S} {c : ℝ≥0} (h : IsPseudoPoisson X Y N κ c P) :
    ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω := by
  filter_upwards [h.ae_eq, h.isPoissonCounting.pureJump_ae] with ω heq hpj
  have hcomp : IsPureJumpPath fun t ↦ Y (N t ω) ω :=
    isPureJumpPath_comp_of_isPureJumpPath (Y := fun n ↦ Y n ω) hpj
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · filter_upwards [hcomp.eventually_right t] with s hs
    rw [heq s, heq t, hs]
  · obtain ⟨a, ha⟩ := hcomp.eventually_left t
    refine ⟨a, ?_⟩
    filter_upwards [ha] with s hs
    rw [heq s, hs]

omit [StandardBorelSpace S] in
/-- Powers of a Markov kernel are Markov kernels. -/
theorem isMarkovKernel_pow (κ : Kernel S S) [IsMarkovKernel κ] :
    ∀ n : ℕ, IsMarkovKernel (κ ^ n)
  | 0 => by
      rw [pow_zero]
      change IsMarkovKernel (Kernel.id : Kernel S S)
      infer_instance
  | n + 1 => by
      have := isMarkovKernel_pow κ n
      rw [pow_succ]
      change IsMarkovKernel ((κ ^ n) ∘ₖ κ)
      infer_instance

/-- The Poissonization of a Markov kernel: `∑_k e^{-ct}(ct)^k/k! κ^k`. -/
noncomputable def poissonMixture (κ : Kernel S S) [IsMarkovKernel κ] (c : ℝ≥0) (t : ℝ≥0) :
    Kernel S S where
  toFun x := Measure.sum fun k : ℕ => (poissonMeasure (c * t) {k}) • ((κ ^ k) x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    simp only [Measure.sum_apply _ hB, Measure.smul_apply, smul_eq_mul]
    exact Measurable.tsum fun k ↦
      measurable_const.mul ((κ ^ k).measurable_coe hB)

/-- The Poissonization is a Markov kernel. -/
instance nodePoissonMixtureMarkov (κ : Kernel S S) [IsMarkovKernel κ] (c : ℝ≥0) (t : ℝ≥0) :
    IsMarkovKernel (poissonMixture κ c t) where
  isProbabilityMeasure x := by
    refine ⟨?_⟩
    change (Measure.sum fun k : ℕ => (poissonMeasure (c * t) {k}) • ((κ ^ k) x)) Set.univ = 1
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, smul_eq_mul]
    have h1 : ∀ k, ((κ ^ k) x) Set.univ = 1 := fun k ↦ by
      have := (isMarkovKernel_pow κ k).isProbabilityMeasure x
      exact measure_univ
    simp only [h1, mul_one]
    have h2 : (poissonMeasure (c * t)) Set.univ = ∑' k : ℕ, poissonMeasure (c * t) {k} := by
      rw [poissonMeasure, Measure.sum_apply _ MeasurableSet.univ]
      simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
      exact tsum_congr fun k ↦ (poissonMeasure_singleton (c * t) k).symm
    rw [← h2, measure_univ]

omit [StandardBorelSpace S] in
/-- At time `0`, the Poissonization is the identity kernel. -/
theorem poissonMixture_zero (κ : Kernel S S) [IsMarkovKernel κ] (c : ℝ≥0) :
    poissonMixture κ c 0 = Kernel.id := by
  ext x B hB
  change (Measure.sum fun k : ℕ => (poissonMeasure (c * 0) {k}) • ((κ ^ k) x)) B = Kernel.id x B
  rw [Measure.sum_apply _ hB, Kernel.id_apply]
  simp only [Measure.smul_apply, smul_eq_mul]
  have h0 : poissonMeasure (c * 0) {0} = 1 := by
    rw [mul_zero, poissonMeasure_singleton]
    simp
  have hne : ∀ k : ℕ, k ≠ 0 → poissonMeasure (c * 0) {k} = 0 := by
    intro k hk
    rw [mul_zero, poissonMeasure_singleton]
    simp [hk]
  rw [tsum_eq_single 0 (fun k hk => by rw [hne k hk, zero_mul])]
  have hpow : ((κ ^ 0) x) = Measure.dirac x := by
    rw [pow_zero]
    exact Kernel.id_apply x
  rw [h0, hpow]
  simp

end PseudoPoisson

end Kallenberg.Internal.JumpProcess

namespace Kallenberg.Internal.JumpProcess

section LazyKernel

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]

/-- The kernel `κ(x, ·) = c⁻¹ (α(x, ·) + (c - α(x, S)) δ_x)`, the normalized jump kernel of a rate
kernel bounded by `c > 0`. It has the same off-diagonal values as `α / c` and keeps the state with
the remaining mass. -/
noncomputable def lazyKernel (α : Kernel S S) (c : ℝ≥0) : Kernel S S where
  toFun x := (c : ℝ≥0∞)⁻¹ • (α x + ((c : ℝ≥0∞) - α x Set.univ) • Measure.dirac x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul]
    have h1 : Measurable fun x : S ↦ α x B := α.measurable_coe hB
    have h2 : Measurable fun x : S ↦ α x Set.univ := α.measurable_coe MeasurableSet.univ
    have h3 : Measurable fun x : S ↦ (Measure.dirac x : Measure S) B :=
      (Measure.measurable_coe hB).comp Measure.measurable_dirac
    have h4 : Measurable fun x : S ↦ (c : ℝ≥0∞) - α x Set.univ := measurable_const.sub h2
    exact measurable_const.mul (h1.add (h4.mul h3))

/-- A rate kernel `α` with `α(x, S) ≤ c` and `α(x, {x}) = 0`, `c > 0`, is of the form
`c κ(x, · \ {x})` for a Markov kernel `κ`: the lazy version of `α / c`. -/
theorem exists_kernel_of_rateKernel_le {α : Kernel S S} {c : ℝ≥0} (hc : 0 < c)
    (hfin : α.IsPointwiseFinite) (hself : ∀ x, α x {x} = 0) (hbdd : ∀ x, α x Set.univ ≤ c) :
    ∃ κ : Kernel S S, IsMarkovKernel κ ∧
      ∀ x B, MeasurableSet B → α x B = (c : ℝ≥0∞) * κ x (B \ {x}) := by
  classical
  have _ := hfin
  refine ⟨lazyKernel α c, ?_, ?_⟩
  · refine ⟨fun x ↦ ⟨?_⟩⟩
    change ((c : ℝ≥0∞)⁻¹ • (α x + ((c : ℝ≥0∞) - α x Set.univ) • Measure.dirac x)) Set.univ = 1
    rw [Measure.smul_apply, Measure.add_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [show (Measure.dirac x : Measure S) Set.univ = 1 from measure_univ, mul_one]
    have hcne0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast (ne_of_gt hc)
    have hcne : (c : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
    have hadd : α x Set.univ + ((c : ℝ≥0∞) - α x Set.univ) = (c : ℝ≥0∞) := by
      exact add_tsub_cancel_of_le (by exact_mod_cast hbdd x)
    rw [hadd, ENNReal.inv_mul_cancel hcne0 hcne]
  · intro x B hB
    have hcmul : (c : ℝ≥0∞) * ((c : ℝ≥0∞)⁻¹ * α x (B \ {x})) = α x (B \ {x}) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast (ne_of_gt hc)) ENNReal.coe_ne_top,
        one_mul]
    have hdirac : (Measure.dirac x : Measure S) (B \ {x}) = 0 := by
      rw [Measure.dirac_apply' _ (hB.diff (measurableSet_singleton x))]
      simp
    have hsub : α x (B \ {x}) = α x B := by
      have hB_eq : B = (B \ {x}) ∪ (B ∩ {x}) := by ext y; simp
      have hBint : MeasurableSet (B ∩ {x}) := hB.inter (measurableSet_singleton x)
      have hdisj : Disjoint (B \ {x}) (B ∩ {x}) := by
        rw [Set.disjoint_left]; intro y hy1 hy2; exact hy1.2 hy2.2
      have hsing : α x (B ∩ {x}) = 0 := by
        refine le_antisymm ?_ bot_le
        calc α x (B ∩ {x}) ≤ α x {x} := measure_mono (Set.inter_subset_right)
          _ = 0 := hself x
      have hcalc : α x B = α x (B \ {x}) := by
        calc α x B = α x ((B \ {x}) ∪ (B ∩ {x})) := congrArg (α x) hB_eq
          _ = α x (B \ {x}) + α x (B ∩ {x}) := measure_union hdisj hBint
          _ = α x (B \ {x}) := by rw [hsing, add_zero]
      exact hcalc.symm
    change α x B = (c : ℝ≥0∞) * (((c : ℝ≥0∞)⁻¹ • (α x +
      ((c : ℝ≥0∞) - α x Set.univ) • Measure.dirac x)) (B \ {x}))
    simp only [Measure.smul_apply, Measure.add_apply, hdirac, mul_zero, add_zero, smul_eq_mul]
    rw [← hsub, hcmul]

omit [StandardBorelSpace S] in
/-- For a positive `c`, the lazy kernel of `0` is the identity kernel. -/
theorem lazyKernel_zero {c : ℝ≥0} (hc : 0 < c) :
    lazyKernel (0 : Kernel S S) c = Kernel.id := by
  ext x B hB
  rw [Kernel.id_apply]
  have hzero_univ : (0 : Measure S) Set.univ = 0 := by simp
  change ((c : ℝ≥0∞)⁻¹ • ((0 : Measure S) +
    ((c : ℝ≥0∞) - (0 : Measure S) Set.univ) • Measure.dirac x)) B = (Measure.dirac x) B
  rw [hzero_univ]
  simp only [Measure.smul_apply, smul_eq_mul, zero_add]
  have hcne0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast (ne_of_gt hc)
  have hcne : (c : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  rw [tsub_zero, ← mul_assoc, ENNReal.inv_mul_cancel hcne0 hcne, one_mul]

/-- A kernel of the form `α(x, B) = c κ(x, B \ {x})` with `κ` Markov has rate at most `c` and does
not charge the current state. -/
theorem rateKernel_bounded_and_self_zero {κ α : Kernel S S} [IsMarkovKernel κ] {c : ℝ≥0}
    (hformula : ∀ x B, MeasurableSet B → α x B = (c : ℝ≥0∞) * κ x (B \ {x})) :
    (∀ x, α x Set.univ ≤ c) ∧ (∀ x, α x {x} = 0) := by
  constructor
  · intro x
    rw [hformula x Set.univ MeasurableSet.univ]
    calc (c : ℝ≥0∞) * κ x (Set.univ \ {x})
        ≤ (c : ℝ≥0∞) * 1 := by
          gcongr
          simpa using measure_mono (Set.subset_univ (s := (Set.univ \ {x} : Set S))) (μ := κ x)
      _ = (c : ℝ≥0∞) := mul_one _
  · intro x
    rw [hformula x {x} (measurableSet_singleton x)]
    simp

end LazyKernel

section PseudoPoissonTransition

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {N : ℝ≥0 → Ω → ℕ}

private lemma prefix_indep_sub (hN : ∀ t, Measurable (N t)) (h0 : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ N t ω) (hI : HasIndepIncrements N P)
    {I : Finset ℝ≥0} {s t : ℝ≥0} (hsI : s ∈ I) (hIle : ∀ i ∈ I, i ≤ s) (hst : s ≤ t) :
    IndepFun (fun ω (i : I) => N i.1 ω) (fun ω => N t ω - N s ω) P := by
  classical
  by_cases hEq : s = t
  · subst hEq
    simpa using (indepFun_const_right (μ := P) (X := fun ω (i : I) => N i.1 ω) 0)
  have hlt : s < t := lt_of_le_of_ne hst hEq
  let I0 : Finset ℝ≥0 := insert 0 I
  have hI0ne : I0.Nonempty := ⟨0, by simp [I0]⟩
  let k : ℕ := I0.card
  have hkpos : 0 < k := Finset.card_pos.2 hI0ne
  have hkm1lt : k - 1 < k := Nat.sub_lt hkpos (Nat.succ_pos 0)
  let u0 : Fin k ↪o ℝ≥0 := I0.orderEmbOfFin rfl
  have hu0zero : u0 ⟨0, hkpos⟩ = 0 := by
    change (I0.orderEmbOfFin rfl) ⟨0, show 0 < I0.card from hkpos⟩ = 0
    rw [Finset.orderEmbOfFin_zero (s := I0) (k := k) (h := rfl) (show 0 < k from hkpos)]
    apply le_antisymm _ zero_le
    exact Finset.min'_le I0 0 (by simp [I0])
  have hu0max : u0 ⟨k - 1, hkm1lt⟩ = s := by
    change (I0.orderEmbOfFin rfl) ⟨k - 1, show k - 1 < I0.card from hkm1lt⟩ = s
    rw [Finset.orderEmbOfFin_last (s := I0) (k := k) (h := rfl) (show 0 < k from hkpos)]
    apply le_antisymm
    · refine Finset.max'_le I0 hI0ne s ?_
      intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hbI
      · exact zero_le
      · exact hIle b hbI
    · exact Finset.le_max' I0 s (by simp [I0, hsI])
  let τ : Fin (k + 1) → ℝ≥0 := Fin.snoc (fun i : Fin k => u0 i) t
  have hτmono : Monotone τ := by
    intro i j hij
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · simp only [τ, Fin.snoc_castSucc]
        exact u0.monotone (by simpa using hij)
      · simp only [τ, Fin.snoc_castSucc, Fin.snoc_last]
        have hi'last : i' ≤ (⟨k - 1, hkm1lt⟩ : Fin k) :=
          Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i'.isLt)
        calc u0 i' ≤ u0 ⟨k - 1, hkm1lt⟩ := u0.monotone hi'last
          _ = s := hu0max
          _ ≤ t := hst
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · exact absurd hij (not_le.mpr (Fin.castSucc_lt_last j'))
      · rfl
  let d : Fin k → Ω → ℕ := fun j ω => N (τ j.succ) ω - N (τ j.castSucc) ω
  have hinc_nat : iIndepFun d P := hI k τ hτmono
  let lastk : Fin k := ⟨k - 1, hkm1lt⟩
  let S : Set (Fin k) := {j | j.val < k - 1}
  let T : Set (Fin k) := {lastk}
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_left]
    intro j hjS hjT
    have hj : j = lastk := hjT
    subst hj
    exact Nat.lt_irrefl _ hjS
  have hdmeas : ∀ j : Fin k, Measurable (d j) := fun j => (hN _).sub (hN _)
  have hind_nat := hinc_nat.indepFun_set S T hdisj hdmeas
  let castVec (v : S → ℕ) : S → ℤ := fun j => (v j : ℤ)
  let castVecT (v : T → ℕ) : T → ℤ := fun j => (v j : ℤ)
  have hcastV : Measurable castVec :=
    measurable_pi_iff.2 fun j => (measurable_of_countable _).comp (measurable_pi_apply j)
  have hcastVT : Measurable castVecT :=
    measurable_pi_iff.2 fun j => (measurable_of_countable _).comp (measurable_pi_apply j)
  have hind_cast := hind_nat.comp hcastV hcastVT
  let incZ : Fin k → Ω → ℤ := fun j ω => (N (τ j.succ) ω : ℤ) - (N (τ j.castSucc) ω : ℤ)
  have hincrel : ∀ j : Fin k, ∀ᵐ ω ∂P, ((d j ω : ℕ) : ℤ) = incZ j ω := by
    intro j
    filter_upwards [hmono] with ω hm
    have hle : N (τ j.castSucc) ω ≤ N (τ j.succ) ω := hm (hτmono (Fin.castSucc_le_succ j))
    exact Nat.cast_sub hle
  have hleft_ae_vec : (fun ω (j : S) => ((d j.1 ω : ℕ) : ℤ)) =ᵐ[P]
      (fun ω (j : S) => incZ j.1 ω) := by
    have hall : ∀ᵐ ω ∂P, ∀ j : S, ((d j.1 ω : ℕ) : ℤ) = incZ j.1 ω :=
      Filter.eventually_all.2 fun j => hincrel j.1
    filter_upwards [hall] with ω hω
    funext j
    exact hω j
  have hright_ae_vec : (fun ω (j : T) => ((d j.1 ω : ℕ) : ℤ)) =ᵐ[P]
      (fun ω (j : T) => incZ lastk ω) := by
    filter_upwards [hincrel lastk] with ω hω
    funext j
    have hj : j.1 = lastk := j.2
    rw [hj]
    exact hω
  have hind_inc := hind_cast.congr hleft_ae_vec hright_ae_vec
  let t0 : T := ⟨lastk, by simp [T]⟩
  have hind' : IndepFun (fun ω (j : S) => incZ j.1 ω) (fun ω => incZ lastk ω) P :=
    hind_inc.comp measurable_id (measurable_pi_apply t0)
  let pos (i : I) : Fin k :=
    ((I0.orderIsoOfFin rfl).symm ⟨i.1, by simp [I0, i.2]⟩)
  have hpos_apply (i : I) : u0 (pos i) = i.1 := by
    change (I0.orderIsoOfFin rfl) ((I0.orderIsoOfFin rfl).symm ⟨i.1, _⟩) = i.1
    exact congrArg Subtype.val (OrderIso.apply_symm_apply _ _)
  let G : (S → ℤ) → (I → ℤ) := fun v i =>
    ∑ j ∈ (Finset.range (pos i).val).attach,
      v ⟨⟨j.1, lt_of_lt_of_le (Finset.mem_range.1 j.2) (le_of_lt (pos i).isLt)⟩,
        lt_of_lt_of_le (Finset.mem_range.1 j.2) (Nat.le_sub_one_of_lt (pos i).isLt)⟩
  have hGmeas : Measurable G := by
    refine measurable_pi_iff.2 fun i => ?_
    refine Finset.measurable_sum _ fun j _ => ?_
    exact measurable_pi_apply _
  have hleft_ae : (fun ω (i : I) => (N i.1 ω : ℤ)) =ᵐ[P] G ∘ (fun ω (j : S) => incZ j.1 ω) := by
    filter_upwards [h0] with ω h0ω
    funext i
    let n := (pos i).val
    have hn : n < k := (pos i).isLt
    have hnle : n ≤ k - 1 := Nat.le_sub_one_of_lt hn
    let f : ℕ → ℤ := fun j => if hj : j < k then (N (u0 ⟨j, hj⟩) ω : ℤ) else 0
    let toFin : ℕ → Fin k := fun j => if h : j < k then ⟨j, h⟩ else ⟨0, hkpos⟩
    have htoFin : ∀ j (hj : j < k), toFin j = ⟨j, hj⟩ := by
      intro j hj
      simp [toFin, hj]
    have hGval : G (fun j : S => incZ j.1 ω) i =
        ∑ j ∈ Finset.range n, incZ (toFin j) ω := by
      simp only [G, n]
      calc
        (∑ x ∈ (Finset.range n).attach,
            incZ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.1 x.2) (le_of_lt hn)⟩ ω)
            = ∑ x ∈ (Finset.range n).attach, incZ (toFin x.1) ω := by
              refine Finset.sum_congr rfl fun x _ => ?_
              have hjk : x.1 < k :=
                lt_of_lt_of_le (Finset.mem_range.1 x.2) (le_of_lt hn)
              rw [htoFin x.1 hjk]
        _ = ∑ j ∈ Finset.range n, incZ (toFin j) ω :=
              Finset.sum_attach (Finset.range n) (fun j => incZ (toFin j) ω)
    have hterm : ∀ j ∈ Finset.range n, incZ (toFin j) ω = f (j + 1) - f j := by
      intro j hj
      have hjn : j < n := Finset.mem_range.1 hj
      have hjk : j < k := lt_of_lt_of_le hjn (le_of_lt hn)
      have hj1k : j + 1 < k := lt_of_le_of_lt (Nat.succ_le_of_lt hjn) hn
      rw [htoFin j hjk]
      have hcast : τ (⟨j, hjk⟩ : Fin k).castSucc = u0 ⟨j, hjk⟩ := by
        simp only [τ, Fin.snoc_castSucc]
      have hsucc : τ (⟨j, hjk⟩ : Fin k).succ = u0 ⟨j + 1, hj1k⟩ := by
        have heq : (⟨j, hjk⟩ : Fin k).succ = (⟨j + 1, hj1k⟩ : Fin k).castSucc := by
          ext
          simp
        rw [heq]
        simp only [τ, Fin.snoc_castSucc]
      simp only [incZ, hcast, hsucc, f, dite_eq_left hjk, dite_eq_left hj1k]
    have hsum : ∑ j ∈ Finset.range n, incZ (toFin j) ω =
        ∑ j ∈ Finset.range n, (f (j + 1) - f j) := Finset.sum_congr rfl hterm
    have hfn : f n = (N i.1 ω : ℤ) := by
      simp only [f, dite_eq_left hn]
      have hpos : (⟨n, hn⟩ : Fin k) = pos i := Fin.ext rfl
      rw [hpos, hpos_apply i]
    have hf0 : f 0 = 0 := by
      simp only [f, dite_eq_left hkpos]
      rw [hu0zero, h0ω]
      simp
    change (N i.1 ω : ℤ) = G (fun j : S => incZ j.1 ω) i
    rw [hGval, hsum, Finset.sum_range_sub, hfn, hf0]
    simp
  have hleft_indep : IndepFun (fun ω (i : I) => (N i.1 ω : ℤ)) (fun ω => incZ lastk ω) P := by
    have hcomp := hind'.comp (φ := G) hGmeas (ψ := id) measurable_id
    exact hcomp.congr hleft_ae.symm Filter.EventuallyEq.rfl
  have hK_ae : (fun ω => ((N t ω - N s ω : ℕ) : ℤ)) =ᵐ[P] (fun ω => incZ lastk ω) := by
    filter_upwards [hmono] with ω hm
    have hsucc : lastk.succ = Fin.last k := by
      ext
      simp [lastk, Nat.sub_add_cancel hkpos]
    simp only [incZ, hsucc, τ, Fin.snoc_last, Fin.snoc_castSucc]
    rw [hu0max]
    exact Nat.cast_sub (hm hst)
  have hleft_nat : IndepFun (fun ω (i : I) => N i.1 ω) (fun ω => incZ lastk ω) P := by
    have hcomp := hleft_indep.comp
      (φ := fun v : I → ℤ => fun i => (v i).toNat)
      (ψ := id)
      (measurable_pi_iff.2 fun i => (measurable_of_countable (f := fun x : ℤ => x.toNat)).comp (measurable_pi_apply i))
      measurable_id
    refine hcomp.congr ?_ Filter.EventuallyEq.rfl
    filter_upwards with ω
    funext i
    exact Int.toNat_natCast (N i.1 ω)
  have hright_nat : IndepFun (fun ω (i : I) => N i.1 ω)
      (fun ω => ((N t ω - N s ω : ℕ) : ℤ)) P :=
    hleft_nat.congr Filter.EventuallyEq.rfl hK_ae.symm
  have hright_toNat := hright_nat.comp
    (φ := id) measurable_id
    (ψ := fun z : ℤ => z.toNat) (measurable_of_countable (f := fun z : ℤ => z.toNat))
  refine hright_toNat.congr Filter.EventuallyEq.rfl ?_
  filter_upwards with ω
  exact Int.toNat_natCast _

end PseudoPoissonTransition

section Cyl

variable {Ω : Type u} {S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] {Y : ℕ → Ω → S} {N : ℝ≥0 → Ω → ℕ}
  {κ : Kernel S S} [IsMarkovKernel κ] {c : ℝ≥0}

private theorem poissonMixture_apply' (κ : Kernel S S) [IsMarkovKernel κ] (c t : ℝ≥0) (x : S)
    {B : Set S} (hB : MeasurableSet B) :
    poissonMixture κ c t x B = ∑' k : ℕ, (poissonMeasure (c * t) {k}) * (κ ^ k) x B := by
  change (Measure.sum fun k : ℕ => (poissonMeasure (c * t) {k}) • ((κ ^ k) x)) B = _
  rw [Measure.sum_apply _ hB]
  simp only [Measure.smul_apply, smul_eq_mul]

private theorem pathLaw_condProb' {P : Measure (ℕ → S)} [IsProbabilityMeasure P]
    {κ : Kernel S S} {n m' : ℕ} (hnm : n ≤ m')
    (hP : HasTransitionKernels (fun (k : ℕ) (y : ℕ → S) => y k) Filtration.piLE
      (fun k l ↦ κ ^ (l - k)) P)
    {A : Set (ℕ → S)} (hA : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) n] A)
    {B : Set S} (hB : MeasurableSet B) :
    P (A ∩ (fun y : ℕ → S => y m') ⁻¹' B) =
      ∫⁻ y in A, (κ ^ (m' - n)) (y n) B ∂P := by
  have hM : IsMarkovKernel (κ ^ (m' - n)) := hP.isMarkovKernel hnm
  have hmap := (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict
    (P := P) (𝓖 := Filtration.piLE (X := fun _ : ℕ ↦ S) n)
    (Filtration.piLE.le n) (hP.adapted n) (measurable_pi_apply m') (κ ^ (m' - n))).1
    (hP.condProb hnm) A hA
  have hBval := congrArg (fun ν : Measure S => ν B) hmap
  rw [Measure.map_apply (measurable_pi_apply m') hB,
    Measure.restrict_apply ((measurable_pi_apply m') hB), Set.inter_comm] at hBval
  rw [hBval]
  rw [Measure.bind_apply hB (κ ^ (m' - n)).aemeasurable]
  rw [lintegral_map ((κ ^ (m' - n)).measurable_coe hB) (measurable_pi_apply n)]

private lemma measurable_family {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] {f : ι → α → β}
    (hf : ∀ i, Measurable (f i)) :
    Measurable fun p : α × ι => f p.2 p.1 := by
  intro B hB
  have hpre : (fun p : α × ι => f p.2 p.1) ⁻¹' B =
      ⋃ i : ι, (f i ⁻¹' B) ×ˢ ({i} : Set ι) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · intro hp; exact ⟨p.2, hp, rfl⟩
    · rintro ⟨i, hp, rfl⟩; exact hp
  rw [hpre]
  exact MeasurableSet.iUnion fun i => ((hf i) hB).prod (measurableSet_singleton i)

private theorem piLE_eq_iSup {ι S : Type*} [Preorder ι] [MeasurableSpace S] (i : ι) :
    Filtration.piLE (X := fun _ : ι ↦ S) i =
      ⨆ s ≤ i, MeasurableSpace.comap (fun x : ι → S ↦ x s) inferInstance := by
  change MeasurableSpace.comap (Preorder.restrictLe (π := fun _ : ι ↦ S) i)
    (⨆ a : Set.Iic i, MeasurableSpace.comap (fun x : Set.Iic i → S ↦ x a) inferInstance) = _
  rw [MeasurableSpace.comap_iSup, iSup_subtype]
  simp only [MeasurableSpace.comap_comp]
  rfl

private lemma piLE_eval_meas {S : Type*} [MeasurableSpace S] {n r : ℕ} (hr : r ≤ n) :
    Measurable[Filtration.piLE (X := fun _ : ℕ ↦ S) n] (fun y : ℕ → S => y r) := by
  rw [measurable_iff_comap_le, piLE_eq_iSup]
  exact le_iSup₂_of_le r hr le_rfl

private theorem cylinder_integral_eq
    (h : IsPseudoPoisson (fun t ω => Y (N t ω) ω) Y N κ c P)
    {s t : ℝ≥0} (hst : s ≤ t) (J : Finset ℝ≥0) (hJle : ∀ j ∈ J, j ≤ s)
    (C : J → Set S) (hC : ∀ j, MeasurableSet (C j)) {B : Set S} (hB : MeasurableSet B) :
    let X' : ℝ≥0 → Ω → S := fun r ω => Y (N r ω) ω
    P ({ω | ∀ j : J, X' j.1 ω ∈ C j} ∩ (X' t) ⁻¹' B) =
      ∫⁻ ω in {ω | ∀ j : J, X' j.1 ω ∈ C j},
        poissonMixture κ c (t - s) (X' s ω) B ∂P := by
  intro X'
  let I : Finset ℝ≥0 := insert s J
  have hsI : s ∈ I := by simp [I]
  have hIle : ∀ i ∈ I, i ≤ s := by
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hiJ
    · exact le_rfl
    · exact hJle i hiJ
  have hNmeas : ∀ r, Measurable (N r) := h.isPoissonCounting.measurable
  have hPseq_indep : IndepFun (fun ω (i : I) => N i.1 ω) (fun ω => N t ω - N s ω) P :=
    prefix_indep_sub hNmeas h.isPoissonCounting.zero_ae h.isPoissonCounting.monotone_ae
      h.isPoissonCounting.hasIndepIncrements hsI hIle hst
  let Yseq : Ω → (ℕ → S) := fun ω n => Y n ω
  let Nseq : Ω → (ℝ≥0 → ℕ) := fun ω r => N r ω
  let Ppast : Ω → (J → ℕ) × ℕ := fun ω => (fun j : J => N j.1 ω, N s ω)
  let K : Ω → ℕ := fun ω => N t ω - N s ω
  let Z : Ω → ((J → ℕ) × ℕ) × ℕ := fun ω => (Ppast ω, K ω)
  have hYseq_meas : Measurable Yseq := measurable_pi_iff.2 h.measurable_chain
  have hNseq_meas : Measurable Nseq := measurable_pi_iff.2 hNmeas
  have hPpast_meas : Measurable Ppast := by
    dsimp only [Ppast]
    exact (measurable_pi_iff.2 fun j : J => hNmeas j.1).prodMk (hNmeas s)
  have hK_meas : Measurable K := (hNmeas t).sub (hNmeas s)
  have hZ_meas : Measurable Z := hPpast_meas.prodMk hK_meas
  -- independence pieces
  have hY_Nseq : IndepFun Yseq Nseq P := h.indepFun
  have hYpastK : IndepFun Yseq Z P := by
    have hNZ : Measurable fun ν : ℝ≥0 → ℕ => ((fun j : J => ν j.1, ν s), ν t - ν s) := by
      refine ((measurable_pi_iff.2 fun j => measurable_pi_apply j.1).prodMk (measurable_pi_apply s)).prodMk ?_
      exact (measurable_pi_apply t).sub (measurable_pi_apply s)
    have hZeq : Z = (fun ν : ℝ≥0 → ℕ => ((fun j : J => ν j.1, ν s), ν t - ν s)) ∘ Nseq := rfl
    rw [hZeq]
    exact hY_Nseq.comp measurable_id hNZ
  have hPastK : IndepFun Ppast K P := by
    have hmap : Measurable fun v : I → ℕ => (fun j : J => v ⟨j.1, by simp [I, j.2]⟩, v ⟨s, by simp [I]⟩) := by
      refine (measurable_pi_iff.2 fun j => measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have hPK : Ppast = (fun v : I → ℕ => (fun j : J => v ⟨j.1, by simp [I, j.2]⟩, v ⟨s, by simp [I]⟩)) ∘
        (fun ω (i : I) => N i.1 ω) := rfl
    rw [hPK]
    have htmp := hPseq_indep.comp hmap measurable_id
    refine htmp.congr Filter.EventuallyEq.rfl ?_
    filter_upwards with ω
    simp [K]
  have hZ_law : P.map Z = (P.map Ppast).prod (P.map K) := by
    exact (indepFun_iff_map_prod_eq_prod_map_map hPpast_meas.aemeasurable hK_meas.aemeasurable).1 hPastK
  have hYZ_law : P.map (fun ω => (Yseq ω, Z ω)) = (P.map Yseq).prod (P.map Z) :=
    (indepFun_iff_map_prod_eq_prod_map_map hYseq_meas.aemeasurable hZ_meas.aemeasurable).1 hYpastK
  -- law of K
  have hKlaw : P.map K = poissonMeasure (c * (t - s)) := by
    have h1 := (h.isPoissonCounting.hasLaw_increment s (t - s)).map_eq
    simpa [K, add_tsub_cancel_of_le hst] using h1
  -- Y path transition kernels
  have hPYtr : HasTransitionKernels (fun (k : ℕ) (y : ℕ → S) => y k) Filtration.piLE
      (fun k l => κ ^ (l - k)) (P.map Yseq) :=
    Kallenberg.Internal.Markov.hasTransitionKernels_eval_map h.chain
  -- definitions for events
  let Yevent : (J → ℕ) → Set (ℕ → S) := fun v => {y | ∀ j : J, y (v j) ∈ C j}
  have hYevent_meas : ∀ v, MeasurableSet (Yevent v) := by
    intro v
    have : Yevent v = ⋂ j : J, (fun y : ℕ → S => y (v j)) ⁻¹' C j := by ext y; simp [Yevent]
    rw [this]
    exact MeasurableSet.iInter fun j => (measurable_pi_apply (v j)) (hC j)
  have hYevent_filtr : ∀ v (n : ℕ), (∀ j : J, v j ≤ n) →
      MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) n] (Yevent v) := by
    intro v n hv
    have : Yevent v = ⋂ j : J, (fun y : ℕ → S => y (v j)) ⁻¹' C j := by ext y; simp [Yevent]
    rw [this]
    exact MeasurableSet.iInter fun j => (piLE_eval_meas (hv j)) (hC j)
  -- some definitions
  let Xplus : Ω → S := fun ω => Y ((Ppast ω).2 + K ω) ω
  have hXteq : ∀ᵐ ω ∂P, X' t ω = Xplus ω := by
    filter_upwards [h.isPoissonCounting.monotone_ae] with ω hm
    have hle : N s ω ≤ N t ω := hm hst
    have hsum : N s ω + (N t ω - N s ω) = N t ω := Nat.add_sub_of_le hle
    simp [X', Xplus, Ppast, K, hsum]
  have hL0 : P ({ω | ∀ j : J, X' j.1 ω ∈ C j} ∩ (X' t) ⁻¹' B) =
      P ({ω | ∀ j : J, X' j.1 ω ∈ C j} ∩ Xplus ⁻¹' B) := by
    refine measure_congr ?_
    filter_upwards [hXteq] with ω hω
    simp [hω]
  let PY : Measure (ℕ → S) := P.map Yseq
  let PZ : Measure (((J → ℕ) × ℕ) × ℕ) := P.map Z
  let Vp : Type := (J → ℕ) × ℕ
  let um : ℝ≥0 := t - s
  -- LHS integrand on product
  let ΦL : (ℕ → S) × (Vp × ℕ) → ℝ≥0∞ := fun q =>
    (Yevent q.2.1.1 ∩ (fun y : ℕ → S => y (q.2.1.2 + q.2.2)) ⁻¹' B).indicator 1 q.1
  have hEval : Measurable fun p : (ℕ → S) × ℕ => p.1 p.2 :=
    measurable_family (f := fun n (y : ℕ → S) => y n) (fun n => measurable_pi_apply n)
  have hYset_param : MeasurableSet {q : (ℕ → S) × (Vp × ℕ) | q.1 ∈ Yevent q.2.1.1} := by
    have hEq : {q : (ℕ → S) × (Vp × ℕ) | q.1 ∈ Yevent q.2.1.1} =
        ⋃ v : J → ℕ, (Yevent v) ×ˢ ({z : Vp × ℕ | z.1.1 = v}) := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod]
      constructor
      · intro hq
        exact ⟨q.2.1.1, hq, rfl⟩
      · rintro ⟨v, hq, hv⟩
        have hv' : q.2.1.1 = v := hv
        simpa [hv'] using hq
    rw [hEq]
    refine MeasurableSet.iUnion fun v => (hYevent_meas v).prod ?_
    exact (measurable_fst.comp measurable_fst) (measurableSet_singleton v)
  have hBset_param : MeasurableSet
      {q : (ℕ → S) × (Vp × ℕ) | q.1 (q.2.1.2 + q.2.2) ∈ B} := by
    have hsum_meas : Measurable fun q : (ℕ → S) × (Vp × ℕ) => q.2.1.2 + q.2.2 :=
      ((measurable_snd.comp (measurable_fst.comp measurable_snd)).add
        (measurable_snd.comp measurable_snd))
    have hfun : Measurable fun q : (ℕ → S) × (Vp × ℕ) => q.1 (q.2.1.2 + q.2.2) :=
      hEval.comp (measurable_fst.prodMk hsum_meas)
    exact hfun hB

  have hX'm : ∀ r, Measurable (X' r) := fun r =>
    hEval.comp (hYseq_meas.prodMk (hNmeas r))
  let cyl : Set Ω := {ω | ∀ j : J, X' j.1 ω ∈ C j}
  have hcyl_meas : MeasurableSet cyl := by
    have : cyl = ⋂ j : J, (X' j.1) ⁻¹' C j := by ext ω; simp [cyl]
    rw [this]
    exact MeasurableSet.iInter fun j => (hX'm j.1) (hC j)
  have hΦL_meas : Measurable ΦL := by
    dsimp only [ΦL]
    exact measurable_const.indicator (hYset_param.inter hBset_param)
  have hXplus_meas : Measurable Xplus := by
    simp only [Xplus]
    refine hEval.comp (hYseq_meas.prodMk ?_)
    exact (measurable_snd.comp hPpast_meas).add hK_meas
  have hEplus_meas : MeasurableSet (cyl ∩ Xplus ⁻¹' B) :=
    hcyl_meas.inter (hXplus_meas hB)

  have hL1 : P (cyl ∩ Xplus ⁻¹' B) =
      ∫⁻ z : Vp × ℕ, ∫⁻ y : ℕ → S, ΦL (y, z) ∂PY ∂PZ := by
    calc
      P (cyl ∩ Xplus ⁻¹' B) = ∫⁻ ω, (cyl ∩ Xplus ⁻¹' B).indicator 1 ω ∂P := by
        rw [lintegral_indicator_one hEplus_meas]
      _ = ∫⁻ q, ΦL q ∂(P.map (fun ω => (Yseq ω, Z ω))) := by
        rw [lintegral_map hΦL_meas (hYseq_meas.prodMk hZ_meas)]
        apply lintegral_congr
        intro ω
        simp only [ΦL, Yevent, cyl, Xplus, Z, Ppast, K, Yseq, X', Set.indicator]
        rfl
      _ = ∫⁻ q, ΦL q ∂(PY.prod PZ) := by rw [hYZ_law]
      _ = ∫⁻ z : Vp × ℕ, ∫⁻ y : ℕ → S, ΦL (y, z) ∂PY ∂PZ := by
        rw [lintegral_prod_symm ΦL hΦL_meas.aemeasurable]
  have hPZsing : ∀ z : Vp × ℕ, PZ {z} = (P.map Ppast) {z.1} * (P.map K) {z.2} := by
    intro z
    change (P.map Z) {z} = _
    rw [hZ_law]
    have hz : ({z} : Set (Vp × ℕ)) = ({z.1} : Set Vp) ×ˢ ({z.2} : Set ℕ) := by
      ext p; simp [Prod.ext_iff]
    rw [hz, Measure.prod_prod]
  have hLsum : (∫⁻ z : Vp × ℕ, ∫⁻ y : ℕ → S, ΦL (y, z) ∂PY ∂PZ) =
      ∑' z : Vp × ℕ, (∫⁻ y : ℕ → S, ΦL (y, z) ∂PY) * PZ {z} := by
    rw [lintegral_countable' (fun z : Vp × ℕ => ∫⁻ y : ℕ → S, ΦL (y, z) ∂PY)]

  -- RHS
  have hY_Ppast : IndepFun Yseq Ppast P := by
    have hNZ : Measurable fun ν : ℝ≥0 → ℕ => (fun j : J => ν j.1, ν s) :=
      (measurable_pi_iff.2 fun j => measurable_pi_apply j.1).prodMk (measurable_pi_apply s)
    have hPeq : Ppast = (fun ν : ℝ≥0 → ℕ => (fun j : J => ν j.1, ν s)) ∘ Nseq := rfl
    rw [hPeq]
    exact hY_Nseq.comp measurable_id hNZ
  have hYPast_law : P.map (fun ω => (Yseq ω, Ppast ω)) =
      PY.prod (P.map Ppast) :=
    (indepFun_iff_map_prod_eq_prod_map_map hYseq_meas.aemeasurable hPpast_meas.aemeasurable).1 hY_Ppast
  let ΨR : (ℕ → S) × Vp → ℝ≥0∞ := fun q =>
    (Yevent q.2.1).indicator 1 q.1 * poissonMixture κ c um (q.1 q.2.2) B
  have hYsetR : MeasurableSet {q : (ℕ → S) × Vp | q.1 ∈ Yevent q.2.1} := by
    have hEq : {q : (ℕ → S) × Vp | q.1 ∈ Yevent q.2.1} =
        ⋃ v : J → ℕ, (Yevent v) ×ˢ ({p : Vp | p.1 = v}) := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod]
      constructor
      · intro hq; exact ⟨q.2.1, hq, rfl⟩
      · rintro ⟨v, hq, hv⟩
        have hv' : q.2.1 = v := hv
        simpa [hv'] using hq
    rw [hEq]
    refine MeasurableSet.iUnion fun v => (hYevent_meas v).prod ?_
    exact measurable_fst (measurableSet_singleton v)
  have hμevalR : Measurable fun q : (ℕ → S) × Vp =>
      poissonMixture κ c um (q.1 q.2.2) B := by
    refine (Kernel.measurable_coe (poissonMixture κ c um) hB).comp ?_
    have hfun : Measurable fun q : (ℕ → S) × Vp => q.1 (q.2.2) :=
      hEval.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    exact hfun
  have hΨR_meas : Measurable ΨR := by
    dsimp only [ΨR]
    exact (measurable_const.indicator hYsetR).mul hμevalR
  have hR1 : (∫⁻ ω in cyl, poissonMixture κ c um (X' s ω) B ∂P) =
      ∫⁻ p : Vp, ∫⁻ y : ℕ → S, ΨR (y, p) ∂PY ∂(P.map Ppast) := by
    calc
      (∫⁻ ω in cyl, poissonMixture κ c um (X' s ω) B ∂P)
          = ∫⁻ ω, cyl.indicator (fun ω => poissonMixture κ c um (X' s ω) B) ω ∂P := by
              rw [lintegral_indicator hcyl_meas]
      _ = ∫⁻ q : (ℕ → S) × Vp, ΨR q ∂(P.map (fun ω => (Yseq ω, Ppast ω))) := by
              rw [lintegral_map hΨR_meas (hYseq_meas.prodMk hPpast_meas)]
              apply lintegral_congr
              intro ω
              by_cases hc : ω ∈ cyl
              · have hY : Yseq ω ∈ Yevent (Ppast ω).1 := hc
                simp [cyl, X', Yseq, Ppast, ΨR, Yevent, Set.indicator]
              · have hY : Yseq ω ∉ Yevent (Ppast ω).1 := hc
                simp [cyl, X', Yseq, Ppast, ΨR, Yevent, Set.indicator]
      _ = ∫⁻ q : (ℕ → S) × Vp, ΨR q ∂(PY.prod (P.map Ppast)) := by rw [hYPast_law]
      _ = ∫⁻ p : Vp, ∫⁻ y : ℕ → S, ΨR (y, p) ∂PY ∂(P.map Ppast) := by
              rw [lintegral_prod_symm ΨR hΨR_meas.aemeasurable]
  have hRsum : (∫⁻ p : Vp, ∫⁻ y : ℕ → S, ΨR (y, p) ∂PY ∂(P.map Ppast)) =
      ∑' p : Vp, (∫⁻ y in Yevent p.1, poissonMixture κ c um (y p.2) B ∂PY) *
        (P.map Ppast) {p} := by
    rw [lintegral_countable' (fun p : Vp => ∫⁻ y : ℕ → S, ΨR (y, p) ∂PY)]
    refine tsum_congr fun p => ?_
    congr 1
    have hfun : (fun y : ℕ → S => ΨR (y, p)) =
        (Yevent p.1).indicator (fun y : ℕ → S => poissonMixture κ c um (y p.2) B) := by
      funext y
      by_cases hy : y ∈ Yevent p.1 <;> simp [ΨR, Set.indicator, hy]
    rw [hfun, lintegral_indicator (hYevent_meas p.1)]

  -- bad fibers have zero probability
  have hbad : ∀ p : Vp, ¬ (∀ j : J, p.1 j ≤ p.2) → (P.map Ppast) {p} = 0 := by
    intro p hp
    push Not at hp
    obtain ⟨j, hj⟩ := hp
    have hlt : p.2 < p.1 j := hj
    have hsub : Ppast ⁻¹' ({p} : Set Vp) ⊆ {ω : Ω | N s ω < N j.1 ω} := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
      have h1 : p.1 j = N j.1 ω := by
        have := congrArg (fun q : Vp => q.1 j) hω
        simpa [Ppast] using this.symm
      have h2 : p.2 = N s ω := by
        have := congrArg (fun q : Vp => q.2) hω
        simpa [Ppast] using this.symm
      show N s ω < N j.1 ω
      rw [← h2, ← h1]
      exact hlt
    have hnull : P {ω : Ω | N s ω < N j.1 ω} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [h.isPoissonCounting.monotone_ae] with ω hm hmem
      have hle : N j.1 ω ≤ N s ω := hm (hJle j.1 j.2)
      exact not_lt_of_ge hle hmem
    rw [Measure.map_apply hPpast_meas (measurableSet_singleton p)]
    exact measure_mono_null hsub hnull
  have hKLW_sing : ∀ k : ℕ, (P.map K) {k} = poissonMeasure (c * um) {k} := by
    intro k
    change (P.map K) {k} = poissonMeasure (c * (t - s)) {k}
    rw [hKlaw]
  have hFiber_meas : ∀ (p : Vp) (k : ℕ),
      MeasurableSet (Yevent p.1 ∩ (fun y : ℕ → S => y (p.2 + k)) ⁻¹' B) :=
    fun p k => (hYevent_meas p.1).inter ((measurable_pi_apply (p.2 + k)) hB)
  have hinner : ∀ (p : Vp) (k : ℕ), (∀ j : J, p.1 j ≤ p.2) →
      ∫⁻ y : ℕ → S, ΦL (y, (p, k)) ∂PY =
        ∫⁻ y in Yevent p.1, (κ ^ k) (y p.2) B ∂PY := by
    intro p k hg
    have hset : (fun y : ℕ → S => ΦL (y, (p, k))) =
        (Yevent p.1 ∩ (fun y : ℕ → S => y (p.2 + k)) ⁻¹' B).indicator 1 := rfl
    rw [hset, lintegral_indicator_one (hFiber_meas p k)]
    have hc := pathLaw_condProb' (P := PY) (κ := κ) (n := p.2) (m' := p.2 + k)
      (Nat.le_add_right _ _) hPYtr (hYevent_filtr p.1 p.2 hg) hB
    simpa [Nat.add_sub_cancel_left] using hc
  have hterm_good : ∀ p : Vp, (∀ j : J, p.1 j ≤ p.2) →
      (∑' k : ℕ, (∫⁻ y : ℕ → S, ΦL (y, (p, k)) ∂PY) * (P.map K) {k}) =
        ∫⁻ y in Yevent p.1, poissonMixture κ c um (y p.2) B ∂PY := by
    intro p hg
    calc
      (∑' k : ℕ, (∫⁻ y : ℕ → S, ΦL (y, (p, k)) ∂PY) * (P.map K) {k})
          = ∑' k : ℕ, (P.map K) {k} * ∫⁻ y in Yevent p.1, (κ ^ k) (y p.2) B ∂PY := by
              refine tsum_congr fun k => ?_
              rw [hinner p k hg, mul_comm]
      _ = ∑' k : ℕ, ∫⁻ y in Yevent p.1, (P.map K) {k} * (κ ^ k) (y p.2) B ∂PY := by
              refine tsum_congr fun k => ?_
              have hmeas : Measurable fun y : ℕ → S => (κ ^ k) (y p.2) B :=
                ((κ ^ k).measurable_coe hB).comp (measurable_pi_apply p.2)
              rw [lintegral_const_mul _ hmeas]
      _ = ∫⁻ y in Yevent p.1, ∑' k : ℕ, (P.map K) {k} * (κ ^ k) (y p.2) B ∂PY := by
              rw [lintegral_tsum (μ := PY.restrict (Yevent p.1))
                (f := fun (k : ℕ) (y : ℕ → S) => (P.map K) {k} * (κ ^ k) (y p.2) B)]
              exact fun k => by
                have hmeas : Measurable fun y : ℕ → S => (κ ^ k) (y p.2) B :=
                  ((κ ^ k).measurable_coe hB).comp (measurable_pi_apply p.2)
                exact (measurable_const.mul hmeas).aemeasurable
      _ = ∫⁻ y in Yevent p.1, poissonMixture κ c um (y p.2) B ∂PY := by
              refine lintegral_congr fun y => ?_
              rw [poissonMixture_apply' κ c um (y p.2) hB]
              refine tsum_congr fun k => ?_
              rw [hKLW_sing k, mul_comm]
  have hL2 : (∑' z : Vp × ℕ, (∫⁻ y : ℕ → S, ΦL (y, z) ∂PY) * PZ {z}) =
      ∑' p : Vp, (P.map Ppast) {p} *
        ∑' k : ℕ, (∫⁻ y : ℕ → S, ΦL (y, (p, k)) ∂PY) * (P.map K) {k} := by
    calc
      (∑' z : Vp × ℕ, (∫⁻ y : ℕ → S, ΦL (y, z) ∂PY) * PZ {z})
          = ∑' z : Vp × ℕ, (P.map Ppast) {z.1} *
              ((∫⁻ y : ℕ → S, ΦL (y, z) ∂PY) * (P.map K) {z.2}) := by
              refine tsum_congr fun z => ?_
              rw [hPZsing z]
              simp only [mul_assoc, mul_comm, mul_left_comm]
      _ = ∑' p : Vp, ∑' k : ℕ, (P.map Ppast) {p} *
              ((∫⁻ y : ℕ → S, ΦL (y, (p, k)) ∂PY) * (P.map K) {k}) := by
              rw [ENNReal.tsum_prod']
      _ = ∑' p : Vp, (P.map Ppast) {p} *
              ∑' k : ℕ, ((∫⁻ y : ℕ → S, ΦL (y, (p, k)) ∂PY) * (P.map K) {k}) := by
              refine tsum_congr fun p => ?_
              exact ENNReal.tsum_mul_left
  have hL3 : (∑' p : Vp, (P.map Ppast) {p} *
        ∑' k : ℕ, (∫⁻ y : ℕ → S, ΦL (y, (p, k)) ∂PY) * (P.map K) {k}) =
      ∑' p : Vp, (P.map Ppast) {p} *
        (∫⁻ y in Yevent p.1, poissonMixture κ c um (y p.2) B ∂PY) := by
    refine tsum_congr fun p => ?_
    by_cases hg : ∀ j : J, p.1 j ≤ p.2
    · rw [hterm_good p hg]
    · rw [hbad p hg]
      simp
  have hRcomm : (∑' p : Vp, (∫⁻ y in Yevent p.1, poissonMixture κ c um (y p.2) B ∂PY) *
        (P.map Ppast) {p}) =
      ∑' p : Vp, (P.map Ppast) {p} *
        (∫⁻ y in Yevent p.1, poissonMixture κ c um (y p.2) B ∂PY) := by
    refine tsum_congr fun p => mul_comm _ _
  calc
    P ({ω | ∀ j : J, X' j.1 ω ∈ C j} ∩ (X' t) ⁻¹' B)
        = P (cyl ∩ Xplus ⁻¹' B) := hL0
    _ = ∫⁻ z : Vp × ℕ, ∫⁻ y : ℕ → S, ΦL (y, z) ∂PY ∂PZ := hL1
    _ = ∑' z : Vp × ℕ, (∫⁻ y : ℕ → S, ΦL (y, z) ∂PY) * PZ {z} := hLsum
    _ = ∑' p : Vp, (P.map Ppast) {p} *
          ∑' k : ℕ, (∫⁻ y : ℕ → S, ΦL (y, (p, k)) ∂PY) * (P.map K) {k} := hL2
    _ = ∑' p : Vp, (P.map Ppast) {p} *
          (∫⁻ y in Yevent p.1, poissonMixture κ c um (y p.2) B ∂PY) := hL3
    _ = ∑' p : Vp, (∫⁻ y in Yevent p.1, poissonMixture κ c um (y p.2) B ∂PY) *
          (P.map Ppast) {p} := hRcomm.symm
    _ = ∫⁻ p : Vp, ∫⁻ y : ℕ → S, ΨR (y, p) ∂PY ∂(P.map Ppast) := hRsum.symm
    _ = ∫⁻ ω in cyl, poissonMixture κ c um (X' s ω) B ∂P := hR1.symm
    _ = ∫⁻ ω in {ω | ∀ j : J, X' j.1 ω ∈ C j},
          poissonMixture κ c (t - s) (X' s ω) B ∂P := rfl

end Cyl

section Transition

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {S : Type*} [MeasurableSpace S] {X : ℝ≥0 → Ω → S}
  {Y : ℕ → Ω → S} {N : ℝ≥0 → Ω → ℕ}
  {κ : Kernel S S} {c : ℝ≥0}

private lemma comap_restrictPath_eq_induced' {S Ω : Type*} [MeasurableSpace S]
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

private lemma lintegral_eq_of_isPiSystem_aux {α : Type*} {m m0 : MeasurableSpace α}
    {P : @Measure α m} {S : Set (Set α)} {f g : α → ℝ≥0∞}
    (hm : m0 ≤ m) (h_eq : m0 = MeasurableSpace.generateFrom S) (h_inter : IsPiSystem S)
    (h_univ : Set.univ ∈ S)
    (hbasic : ∀ A ∈ S, ∫⁻ ω in A, f ω ∂P = ∫⁻ ω in A, g ω ∂P)
    (hf_int : ∫⁻ ω, f ω ∂P ≠ ∞) :
    ∀ A, @MeasurableSet α m0 A → ∫⁻ ω in A, f ω ∂P = ∫⁻ ω in A, g ω ∂P := by
  let : MeasurableSpace α := m
  have huniv_eq : ∫⁻ ω, f ω ∂P = ∫⁻ ω, g ω ∂P := by simpa using hbasic Set.univ h_univ
  refine fun A hA => ?_
  refine MeasurableSpace.induction_on_inter
    (C := fun A _ => ∫⁻ ω in A, f ω ∂P = ∫⁻ ω in A, g ω ∂P)
    (m := m0) h_eq h_inter ?_ ?_ ?_ ?_ A hA
  · simp
  · intro t ht
    exact hbasic t ht
  · intro t htm ih
    have htm' : MeasurableSet t := hm t htm
    rw [setLIntegral_compl htm', setLIntegral_compl htm', ih, huniv_eq]
    · refine ne_of_lt ?_
      calc ∫⁻ x in t, g x ∂P
          ≤ ∫⁻ x, g x ∂P := setLIntegral_le_lintegral t _
        _ < ∞ := by rw [← huniv_eq]; exact hf_int.lt_top
    · refine ne_of_lt ?_
      calc ∫⁻ x in t, f x ∂P
          ≤ ∫⁻ x, f x ∂P := setLIntegral_le_lintegral t _
        _ < ∞ := hf_int.lt_top
  · intro F hFd hFm ih
    have hFm' : ∀ i, MeasurableSet (F i) := fun i => hm _ (hFm i)
    simp_rw [lintegral_iUnion hFm' hFd, ih]

private lemma setLIntegral_indicator_one {α : Type*} [MeasurableSpace α] {P : Measure α}
    (A : Set α) {E : Set α} (hE : MeasurableSet E) :
    ∫⁻ ω in A, E.indicator 1 ω ∂P = P (A ∩ E) := by
  rw [show (∫⁻ ω in A, E.indicator 1 ω ∂P) =
    ∫⁻ ω, E.indicator 1 ω ∂(P.restrict A) from rfl]
  rw [lintegral_indicator_one hE, Measure.restrict_apply hE, Set.inter_comm]

private theorem hasTransitionKernels_comp [IsMarkovKernel κ]
    (hXm : ∀ t, Measurable fun ω ↦ Y (N t ω) ω)
    (h : IsPseudoPoisson (fun t ω ↦ Y (N t ω) ω) Y N κ c P) :
    HasTransitionKernels (fun t ω ↦ Y (N t ω) ω)
      (Filtration.induced (fun t ω ↦ Y (N t ω) ω) hXm)
      (fun s t ↦ poissonMixture κ c (t - s)) P := by
  classical
  let X' : ℝ≥0 → Ω → S := fun t ω ↦ Y (N t ω) ω
  have hadapted : Adapted (Filtration.induced X' hXm) X' :=
    (Kallenberg.Internal.Markov.Filtration_induced_le_iff hXm).1 le_rfl
  refine ⟨hadapted, fun s t _ ↦ nodePoissonMixtureMarkov κ c (t - s), fun s t hst ↦ ?_⟩
  have hAint_all : ∀ B, MeasurableSet B → ∀ A, MeasurableSet[Filtration.induced X' hXm s] A →
      P (A ∩ (X' t) ⁻¹' B) =
        ∫⁻ ω in A, poissonMixture κ c (t - s) (X' s ω) B ∂P := by
    intro B hB A hA
    let ρ : Ω → (Set.Iic s → S) := fun ω r ↦ X' r.1 ω
    let Sq : Set (Set (Set.Iic s → S)) :=
      squareCylinders (fun _ : Set.Iic s ↦ {A : Set S | MeasurableSet A})
    let C : Set (Set Ω) := (fun D : Set (Set.Iic s → S) ↦ ρ ⁻¹' D) '' Sq
    have hρmeas : Measurable ρ := measurable_pi_iff.2 fun r ↦ hXm r.1
    have hgen : Filtration.induced X' hXm s = MeasurableSpace.generateFrom C := by
      rw [← comap_restrictPath_eq_induced' hXm s]
      change MeasurableSpace.comap ρ MeasurableSpace.pi = _
      rw [← generateFrom_squareCylinders (α := fun _ : Set.Iic s ↦ S)]
      rw [MeasurableSpace.comap_generateFrom]
    have hsqpi : IsPiSystem Sq :=
      isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
        (fun _ ↦ by simp)
    have hCpi : IsPiSystem C := by
      rintro _ ⟨D, hD, rfl⟩ _ ⟨E, hE, rfl⟩ hne
      rw [← Set.preimage_inter] at hne ⊢
      refine ⟨D ∩ E, hsqpi D hD E hE ?_, rfl⟩
      obtain ⟨x, hx⟩ := hne
      exact ⟨ρ x, hx⟩
    have hCuniv : Set.univ ∈ C := by
      refine ⟨Set.univ, ?_, by simp⟩
      refine ⟨∅, fun _ ↦ Set.univ, ?_, by ext x; simp⟩
      simp [MeasurableSet.univ]
    have hbasic : ∀ A ∈ C,
        ∫⁻ ω in A, (X' t ⁻¹' B).indicator 1 ω ∂P =
          ∫⁻ ω in A, poissonMixture κ c (t - s) (X' s ω) B ∂P := by
      rintro _ ⟨D, hD, rfl⟩
      rcases hD with ⟨K, tset, htset, rfl⟩
      have htsetm : ∀ i : Set.Iic s, MeasurableSet (tset i) := by
        intro i
        have := htset i (Set.mem_univ i)
        simpa using this
      let J : Finset ℝ≥0 := K.image (fun i : Set.Iic s ↦ i.1)
      have hJle : ∀ j ∈ J, j ≤ s := by
        intro j hj
        rcases Finset.mem_image.1 hj with ⟨i, _, rfl⟩
        exact i.2
      let C' : J → Set S := fun j ↦ tset ⟨j.1, hJle j.1 j.2⟩
      have hC'm : ∀ j : J, MeasurableSet (C' j) := fun j => htsetm _
      have hcylEq : ρ ⁻¹' ((K : Set (Set.Iic s)).pi tset) =
          {ω | ∀ j : J, X' j.1 ω ∈ C' j} := by
        ext ω
        constructor
        · intro h j
          rcases Finset.mem_image.1 j.2 with ⟨i, hi, hval⟩
          have hsub : (⟨j.1, hJle j.1 j.2⟩ : Set.Iic s) = i := Subtype.ext hval.symm
          have := h i hi
          simpa [ρ, C', hsub, hval] using this
        · intro h i hi
          have hj : i.1 ∈ J := Finset.mem_image_of_mem _ hi
          have hsub : (⟨i.1, hJle i.1 hj⟩ : Set.Iic s) = i := Subtype.ext rfl
          have := h ⟨i.1, hj⟩
          simpa [ρ, C', hsub] using this
      have hleft := setLIntegral_indicator_one (P := P) (ρ ⁻¹' ((K : Set (Set.Iic s)).pi tset))
        ((hXm t) hB)
      have hci := cylinder_integral_eq (h := h) hst J hJle C' hC'm hB
      rw [hleft]
      change P ((ρ ⁻¹' ((K : Set (Set.Iic s)).pi tset)) ∩ (X' t) ⁻¹' B) =
        ∫⁻ ω in (ρ ⁻¹' ((K : Set (Set.Iic s)).pi tset)),
          poissonMixture κ c (t - s) (X' s ω) B ∂P
      rw [hcylEq]
      simpa [X'] using hci
    have hAint' : ∀ A, MeasurableSet[Filtration.induced X' hXm s] A →
        ∫⁻ ω in A, (X' t ⁻¹' B).indicator 1 ω ∂P =
          ∫⁻ ω in A, poissonMixture κ c (t - s) (X' s ω) B ∂P := by
      intro A hA'
      have hf_int : ∫⁻ ω, (X' t ⁻¹' B).indicator 1 ω ∂P ≠ ∞ := by
        rw [lintegral_indicator_one ((hXm t) hB)]
        exact measure_ne_top P _
      exact lintegral_eq_of_isPiSystem_aux (P := P)
        ((Filtration.induced X' hXm).le s) hgen hCpi hCuniv hbasic hf_int A hA'
    have hleft := setLIntegral_indicator_one (P := P) A ((hXm t) hB)
    have := hAint' A hA
    rw [hleft] at this
    exact this
  refine (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict (P := P)
    ((Filtration.induced X' hXm).le s) (hadapted s) (hXm t)
    (poissonMixture κ c (t - s))).2 ?_
  intro A hA
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply (hXm t) hB, Measure.restrict_apply ((hXm t) hB), Set.inter_comm]
  rw [Measure.bind_apply hB (poissonMixture κ c (t - s)).aemeasurable]
  rw [lintegral_map ((poissonMixture κ c (t - s)).measurable_coe hB) (hXm s)]
  exact hAint_all B hB A hA
private lemma hasTransitionKernels_of_ae_eq
    {X X' : ℝ≥0 → Ω → S} (hXm : ∀ t, Measurable (X t)) (hX'm : ∀ t, Measurable (X' t))
    (hae : ∀ᵐ ω ∂P, ∀ t, X t ω = X' t ω)
    {μ : ℝ≥0 → Kernel S S}
    (hX' : HasTransitionKernels X' (Filtration.induced X' hX'm) (fun s t ↦ μ (t - s)) P) :
    HasTransitionKernels X (Filtration.induced X hXm) (fun s t ↦ μ (t - s)) P := by
  classical
  have hadapted : Adapted (Filtration.induced X hXm) X :=
    (Kallenberg.Internal.Markov.Filtration_induced_le_iff hXm).1 le_rfl
  have hadapted' : Adapted (Filtration.induced X' hX'm) X' :=
    (Kallenberg.Internal.Markov.Filtration_induced_le_iff hX'm).1 le_rfl
  refine ⟨hadapted, fun s t hst ↦ hX'.isMarkovKernel hst, fun s t hst ↦ ?_⟩
  have : IsMarkovKernel (μ (t - s)) := hX'.isMarkovKernel hst
  refine (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict (P := P)
    ((Filtration.induced X hXm).le s) (hadapted s) (hXm t) (μ (t - s))).2 ?_
  intro A hA
  let ρX : Ω → (Set.Iic s → S) := fun ω r ↦ X r.1 ω
  let ρX' : Ω → (Set.Iic s → S) := fun ω r ↦ X' r.1 ω
  have hAE : ∃ E : Set (Set.Iic s → S), MeasurableSet E ∧ ρX ⁻¹' E = A := by
    rw [← comap_restrictPath_eq_induced' hXm s] at hA
    exact hA
  obtain ⟨E, hE, rfl⟩ := hAE
  let A' : Set Ω := ρX' ⁻¹' E
  have hpaths : ρX =ᵐ[P] ρX' := by
    filter_upwards [hae] with ω hω
    funext r
    exact hω r.1
  have hAset : ρX ⁻¹' E =ᵐ[P] A' := by
    filter_upwards [hpaths] with ω hω
    simp [A', hω]
  have hA'meas : MeasurableSet[Filtration.induced X' hX'm s] A' := by
    rw [← comap_restrictPath_eq_induced' hX'm s]
    exact ⟨E, hE, rfl⟩
  have hmap' := (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict (P := P)
    ((Filtration.induced X' hX'm).le s) (hadapted' s) (hX'm t) (μ (t - s))).1
    (hX'.condProb hst) A' hA'meas
  have hae_A : ∀ᵐ ω ∂(P.restrict (ρX ⁻¹' E)), ∀ r : ℝ≥0, X r ω = X' r ω :=
    ae_restrict_of_ae hae
  have hXt_ae : (fun ω ↦ X t ω) =ᵐ[P.restrict (ρX ⁻¹' E)] (fun ω ↦ X' t ω) :=
    hae_A.mono fun ω hω ↦ hω t
  have hXs_ae : (fun ω ↦ X s ω) =ᵐ[P.restrict (ρX ⁻¹' E)] (fun ω ↦ X' s ω) :=
    hae_A.mono fun ω hω ↦ hω s
  calc
    (P.restrict (ρX ⁻¹' E)).map (X t) = (P.restrict (ρX ⁻¹' E)).map (X' t) :=
      Measure.map_congr hXt_ae
    _ = (P.restrict A').map (X' t) := by rw [Measure.restrict_congr_set hAset]
    _ = (μ (t - s)) ∘ₘ (P.restrict A').map (X' s) := hmap'
    _ = (μ (t - s)) ∘ₘ (P.restrict (ρX ⁻¹' E)).map (X' s) := by
      rw [Measure.restrict_congr_set hAset]
    _ = (μ (t - s)) ∘ₘ (P.restrict (ρX ⁻¹' E)).map (X s) := by
      rw [Measure.map_congr hXs_ae]

/-- A pseudo-Poisson process has the transition kernels `poissonMixture κ c (t - s)`, for the
filtration it induces. -/
theorem poissonMixture_hasTransitionKernels [IsMarkovKernel κ]
    (hXm : ∀ t, Measurable (X t))
    (h : IsPseudoPoisson X Y N κ c P) :
    HasTransitionKernels X (Filtration.induced X hXm) (fun s t ↦ poissonMixture κ c (t - s)) P := by
  let X' : ℝ≥0 → Ω → S := fun t ω ↦ Y (N t ω) ω
  have hYseq_meas : Measurable fun ω n ↦ Y n ω := measurable_pi_iff.2 h.measurable_chain
  have hEval : Measurable fun p : (ℕ → S) × ℕ ↦ p.1 p.2 :=
    measurable_family (f := fun n (y : ℕ → S) ↦ y n) (fun n ↦ measurable_pi_apply n)
  have hX'm : ∀ t, Measurable (X' t) := fun t ↦
    hEval.comp (hYseq_meas.prodMk (h.isPoissonCounting.measurable t))
  have h' : IsPseudoPoisson X' Y N κ c P :=
    { h with ae_eq := by filter_upwards with ω; intro t; rfl }
  exact hasTransitionKernels_of_ae_eq hXm hX'm h.ae_eq (hasTransitionKernels_comp hX'm h')

end Transition

section Semigroup

private lemma poisson_conv_tsum {f : ℕ → ℝ≥0∞} (hf : Measurable f) (a b : ℝ≥0) :
    (∑' n : ℕ, poissonMeasure (a + b) {n} * f n) =
      ∑' j : ℕ, poissonMeasure a {j} *
        ∑' k : ℕ, poissonMeasure b {k} * f (j + k) := by
  have hinner : ∀ j : ℕ, (∑' k : ℕ, poissonMeasure b {k} * f (j + k)) =
      ∫⁻ k : ℕ, f (j + k) ∂(poissonMeasure b) := by
    intro j
    rw [lintegral_countable' (fun k : ℕ => f (j + k))]
    exact tsum_congr fun k => mul_comm _ _
  rw [show (∑' j : ℕ, poissonMeasure a {j} *
      ∑' k : ℕ, poissonMeasure b {k} * f (j + k)) =
      ∑' j : ℕ, poissonMeasure a {j} * ∫⁻ k : ℕ, f (j + k) ∂(poissonMeasure b) by
        exact tsum_congr fun j => by rw [hinner j]]
  rw [show (∑' j : ℕ, poissonMeasure a {j} * ∫⁻ k : ℕ, f (j + k) ∂(poissonMeasure b)) =
      ∑' j : ℕ, (∫⁻ k : ℕ, f (j + k) ∂(poissonMeasure b)) * poissonMeasure a {j} by
        exact tsum_congr fun j => mul_comm _ _]
  rw [← lintegral_countable' (fun j : ℕ => ∫⁻ k : ℕ, f (j + k) ∂(poissonMeasure b))]
  have hmul : Measurable fun p : ℕ × ℕ => p.1 + p.2 := measurable_of_countable _
  have hprod : ∫⁻ p : ℕ × ℕ, f (p.1 + p.2) ∂((poissonMeasure a).prod (poissonMeasure b)) =
      ∫⁻ n : ℕ, f n ∂(poissonMeasure a ∗ poissonMeasure b) := by
    rw [Measure.conv, lintegral_map hf hmul]
  rw [← lintegral_prod (fun p : ℕ × ℕ => f (p.1 + p.2)) (by exact (hf.comp hmul).aemeasurable)]
  rw [hprod]
  rw [poissonMeasure_conv_poissonMeasure]
  rw [lintegral_countable' f]
  exact tsum_congr fun n => mul_comm _ _

variable {S : Type*} [MeasurableSpace S]

private lemma poissonMixture_add (κ : Kernel S S) [IsMarkovKernel κ] (c s t : ℝ≥0) :
    poissonMixture κ c (s + t) = poissonMixture κ c t ∘ₖ poissonMixture κ c s := by
  ext x B hB
  rw [poissonMixture_apply' κ c (s + t) x hB]
  rw [Kernel.comp_apply, Measure.bind_apply hB (poissonMixture κ c t).aemeasurable]
  have houter : ∫⁻ y, poissonMixture κ c t y B ∂(poissonMixture κ c s x) =
      ∑' j : ℕ, poissonMeasure (c * s) {j} *
        ∫⁻ y, poissonMixture κ c t y B ∂((κ ^ j) x) := by
    change ∫⁻ y, poissonMixture κ c t y B ∂
      (Measure.sum fun j : ℕ => (poissonMeasure (c * s) {j}) • ((κ ^ j) x)) = _
    rw [lintegral_sum_measure]
    refine tsum_congr fun j => ?_
    rw [lintegral_smul_measure]
    rfl
  have hinner : ∀ j : ℕ, ∫⁻ y, poissonMixture κ c t y B ∂((κ ^ j) x) =
      ∑' k : ℕ, poissonMeasure (c * t) {k} * ((κ ^ (j + k)) x) B := by
    intro j
    have hstep : ∫⁻ y, poissonMixture κ c t y B ∂((κ ^ j) x) =
        ∑' k : ℕ, ∫⁻ y, poissonMeasure (c * t) {k} * ((κ ^ k) y) B ∂((κ ^ j) x) := by
      have hfun : (fun y : S => poissonMixture κ c t y B) =
          fun y => ∑' k : ℕ, poissonMeasure (c * t) {k} * ((κ ^ k) y) B := by
        funext y; rw [poissonMixture_apply' κ c t y hB]
      rw [hfun, lintegral_tsum]
      intro k
      exact (measurable_const.mul ((κ ^ k).measurable_coe hB)).aemeasurable
    rw [hstep]
    refine tsum_congr fun k => ?_
    rw [lintegral_const_mul _ ((κ ^ k).measurable_coe hB)]
    have hcomp : ∫⁻ y, ((κ ^ k) y) B ∂((κ ^ j) x) = ((κ ^ k) ∘ₖ (κ ^ j)) x B := by
      rw [Kernel.comp_apply, Measure.bind_apply hB (κ ^ k).aemeasurable]
    rw [hcomp, ← Kernel.pow_add, Nat.add_comm k j]
  rw [houter]
  simp_rw [hinner]
  have hf : Measurable fun n : ℕ => ((κ ^ n) x) B := measurable_of_countable _
  rw [show c * (s + t) = c * s + c * t by rw [mul_add]]
  rw [poisson_conv_tsum hf (c * s) (c * t)]

private theorem poissonMixture_isTransitionSemigroup (κ : Kernel S S) [IsMarkovKernel κ] (c : ℝ≥0) :
    Kernel.IsTransitionSemigroup (poissonMixture κ c) where
  isMarkovKernel := fun t => nodePoissonMixtureMarkov κ c t
  zero := poissonMixture_zero κ c
  add := fun s t => poissonMixture_add κ c s t

end Semigroup

/-! ### A model for every kernel, rate and initial law -/

section Model

/-- A homogeneous Poisson process of any rate exists. -/
private theorem exists_isPoissonCounting (c : ℝ≥0) :
    ∃ (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (N : ℝ≥0 → Ω₁ → ℕ),
      IsProbabilityMeasure P₁ ∧ IsPoissonCounting N c P₁ := by
  have hσ := sigmaFinite_lebesgueNNReal
  obtain ⟨Ω₁, mΩ₁, P₁, ξ, hP₁, hξ⟩ :=
    Kallenberg.Internal.InfinitelyDivisible.exists_isPoissonProcess (c • lebesgueNNReal)
  have hN : ∀ t : ℝ≥0, Measurable fun ω ↦ ⌊(ξ ω (Set.Iic t)).toReal⌋₊ := fun t ↦
    Nat.measurable_floor.comp (ENNReal.measurable_toReal.comp
      ((Measure.measurable_coe measurableSet_Iic).comp hξ.measurable))
  refine ⟨Ω₁, mΩ₁, P₁, fun t ω ↦ ⌊(ξ ω (Set.Iic t)).toReal⌋₊, hP₁,
    (isPoissonCounting_iff hN).2 ⟨ξ, hξ, ?_⟩⟩
  filter_upwards [ae_isSimplePointMeasure_of_isPoissonProcess hξ] with ω hω t
  obtain ⟨n, hn⟩ := hω.1 (Set.Iic t) measurableSet_Iic
    ((Metric.isBounded_Icc 0 t).subset fun x hx ↦ ⟨zero_le, hx⟩)
  rw [hn, ENNReal.toReal_natCast, Nat.floor_natCast]

/-- A process with non-decreasing paths of pure jump type and with the law of a homogeneous Poisson
process is a homogeneous Poisson process. -/
private theorem isPoissonCounting_of_identDistrib {Ω Ω' : Type*} {m : MeasurableSpace Ω}
    {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {N : ℝ≥0 → Ω → ℕ} {N' : ℝ≥0 → Ω' → ℕ} {c : ℝ≥0}
    (hN : ∀ t, Measurable (N t))
    (h : IdentDistrib (fun ω t ↦ N t ω) (fun ω t ↦ N' t ω) P P')
    (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ N t ω) (hj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ N t ω)
    (hN' : IsPoissonCounting N' c P') : IsPoissonCounting N c P where
  measurable := hN
  zero_ae := by
    have h0 := h.comp (measurable_pi_apply (0 : ℝ≥0))
    exact h0.symm.ae_snd (p := fun n : ℕ ↦ n = 0) (measurableSet_singleton 0) hN'.zero_ae
  monotone_ae := hmono
  pureJump_ae := hj
  hasLaw_increment s u := by
    have hg : Measurable fun x : ℝ≥0 → ℕ ↦ x (s + u) - x s :=
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    exact (h.comp hg).symm.hasLaw (hN'.hasLaw_increment s u)
  hasIndepIncrements n t ht := by
    have hind := hN'.hasIndepIncrements n t ht
    let g : (ℝ≥0 → ℕ) → Fin n → ℕ := fun x i ↦ x (t i.succ) - x (t i.castSucc)
    have hg : Measurable g := measurable_pi_iff.2 fun i ↦
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun i : Fin n ↦
      ((hN'.measurable (t i.succ)).sub (hN'.measurable (t i.castSucc))).aemeasurable).1 hind
    refine (iIndepFun_iff_map_fun_eq_pi_map fun i : Fin n ↦
      ((hN (t i.succ)).sub (hN (t i.castSucc))).aemeasurable).2 ?_
    refine (h.comp hg).map_eq.trans (h1.trans ?_)
    congr 1
    funext i
    exact (h.comp ((measurable_pi_apply i).comp hg)).map_eq.symm

/-- For every probability kernel `κ`, rate `c > 0` and initial law `ν` there is a pseudo-Poisson
process. -/
private theorem exists_pseudoPoisson_model {S : Type*} [MeasurableSpace S] (κ : Kernel S S)
    [IsMarkovKernel κ] {c : ℝ≥0} (hc : 0 < c) (ν : Measure S) [IsProbabilityMeasure ν] :
    ∃ (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (P₁ : Measure ((ℕ → S) × Ω₁))
      (N : ℝ≥0 → (ℕ → S) × Ω₁ → ℕ), IsProbabilityMeasure P₁ ∧
        IsPseudoPoisson (fun t p ↦ p.1 (N t p)) (fun n p ↦ p.1 n) N κ c P₁ ∧
          P₁.map (fun p ↦ p.1 0) = ν := by
  obtain ⟨Ω₁, mΩ₁, P₀, N, hP₀, hN⟩ := exists_isPoissonCounting c
  have hν : IsPathLaw (fun s t ↦ κ ^ (t - s)) ν (ν.bind κ.pathKernel) :=
    (Kallenberg.Internal.Markov.isPathLaw_iff_eq_bind_pathKernel κ ν _).2 rfl
  have hνp : IsProbabilityMeasure (ν.bind κ.pathKernel) := hν.isProbabilityMeasure
  have hfst : MeasurePreserving Prod.fst ((ν.bind κ.pathKernel).prod P₀) (ν.bind κ.pathKernel) :=
    measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd ((ν.bind κ.pathKernel).prod P₀) P₀ :=
    measurePreserving_snd
  have hNm : Measurable fun ω t ↦ N t ω := measurable_pi_iff.2 hN.measurable
  refine ⟨Ω₁, mΩ₁, (ν.bind κ.pathKernel).prod P₀, fun t p ↦ N t p.2, inferInstance, ?_, ?_⟩
  · refine ⟨inferInstance, fun n ↦ (measurable_pi_apply n).comp measurable_fst, ?_, hc, ?_, ?_, ?_⟩
    · refine Kallenberg.Internal.Markov.hasTransitionKernels_induced_of_map _ ?_
      have h1 : ((ν.bind κ.pathKernel).prod P₀).map (fun p n ↦ p.1 n) = ν.bind κ.pathKernel :=
        hfst.map_eq
      rw [h1]
      exact hν.hasTransitionKernels
    · refine isPoissonCounting_of_identDistrib (N' := N) (P' := P₀)
        (fun t ↦ (hN.measurable t).comp measurable_snd) ?_
        (hsnd.quasiMeasurePreserving.ae hN.monotone_ae)
        (hsnd.quasiMeasurePreserving.ae hN.pureJump_ae) hN
      refine ⟨(hNm.comp measurable_snd).aemeasurable, hNm.aemeasurable, ?_⟩
      have h1 := Measure.map_map (μ := (ν.bind κ.pathKernel).prod P₀) hNm measurable_snd
      rw [hsnd.map_eq] at h1
      exact h1.symm
    · exact indepFun_prod measurable_id hNm
    · exact ae_of_all _ fun _ _ ↦ rfl
  · have h1 := Measure.map_map (μ := (ν.bind κ.pathKernel).prod P₀)
      (measurable_pi_apply (X := fun _ : ℕ ↦ S) 0) measurable_fst
    rw [hfst.map_eq] at h1
    exact h1.symm.trans hν.map_bot

/-- The composition of a sequence of variables with an integer valued process is measurable. -/
private theorem measurable_comp_counting {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]
    {Y : ℕ → Ω → S} {N : ℝ≥0 → Ω → ℕ} (hY : ∀ n, Measurable (Y n)) (hN : ∀ t, Measurable (N t))
    (t : ℝ≥0) : Measurable fun ω ↦ Y (N t ω) ω :=
  (measurable_family (f := fun n (y : ℕ → S) ↦ y n) fun n ↦ measurable_pi_apply n).comp
    ((measurable_pi_iff.2 hY).prodMk (hN t))

/-- The semigroup of a pseudo-Poisson process has a rate kernel. -/
private theorem exists_hasRateKernel_poissonMixture {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] (κ : Kernel S S) [IsMarkovKernel κ] {c : ℝ≥0} (hc : 0 < c) :
    ∃ α : Kernel S S, HasRateKernel (poissonMixture κ c) α := by
  choose Ω₁ mΩ₁ P₁ N hP₁ hpp h0 using fun x : S ↦
    exists_pseudoPoisson_model κ hc (Measure.dirac x)
  have hm (x : S) (t : ℝ≥0) : Measurable fun p : (ℕ → S) × Ω₁ x ↦ p.1 (N x t p) :=
    measurable_comp_counting (hpp x).measurable_chain (hpp x).isPoissonCounting.measurable t
  obtain ⟨Q, hQ⟩ := exists_isPureJumpFamily (poissonMixture_isTransitionSemigroup κ c)
    (P := P₁) (X := fun x t p ↦ p.1 (N x t p))
    (fun x ↦ poissonMixture_hasTransitionKernels (hm x) (hpp x))
    (fun x ↦ by
      refine Eq.trans (Measure.map_congr ?_) (h0 x)
      filter_upwards [(hpp x).isPoissonCounting.zero_ae] with p hp
      rw [hp])
    (fun x ↦ isPseudoPoisson_ae_isPureJumpPath (hpp x))
  obtain ⟨α, ⟨hα, -, -⟩, -⟩ := existsUnique_hasRateKernel hQ
  exact ⟨α, hα⟩

end Model

/-! ### The rate kernel of the Poisson mixture -/

section RateOfMixture

variable {S : Type*} [MeasurableSpace S]

/-- The first order expansion of the Poisson mixture: outside the state `x`, `μ_s(x, B)` is
`c s κ(x, B)`, up to a factor `exp (-c s)` and an error at most `(c s)²`. -/
private theorem abs_poissonMixture_sub_le (κ : Kernel S S) [IsMarkovKernel κ] (c s : ℝ≥0) {x : S}
    {B : Set S} (hB : MeasurableSet B) (hx : x ∉ B) :
    |(poissonMixture κ c s x).real B - Real.exp (-(c * s : ℝ)) * (c * s) * (κ x).real B| ≤
      (c * s : ℝ) ^ 2 := by
  have hpow := isMarkovKernel_pow κ
  set r : ℝ≥0 := c * s with hr
  let R : ℝ≥0∞ := ∑' k : ℕ, poissonMeasure r {k + 2} * (κ ^ (k + 2)) x B
  have hsum : poissonMixture κ c s x B = poissonMeasure r {1} * κ x B + R := by
    rw [poissonMixture_apply' κ c s x hB, ← hr,
      ← ENNReal.summable.sum_add_tsum_nat_add' (k := 2), Finset.sum_range_succ, Finset.sum_range_one,
      pow_one]
    have h0 : (κ ^ 0) x B = 0 := by
      have h1 : (κ ^ 0) x = Measure.dirac x := Kernel.id_apply x
      rw [h1, Measure.dirac_apply' _ hB, Set.indicator_of_notMem hx]
    rw [h0, mul_zero, zero_add]
  have hR : R ≤ ENNReal.ofReal ((r : ℝ) ^ 2) := by
    refine le_trans ?_ (poissonMeasure_two_le r)
    have hset : {n : ℕ | 2 ≤ n} = ⋃ k : ℕ, {k + 2} := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨n - 2, by omega⟩, fun ⟨k, hk⟩ ↦ by omega⟩
    rw [hset, measure_iUnion ?_ fun k ↦ measurableSet_singleton _]
    · exact ENNReal.tsum_le_tsum fun k ↦ mul_le_of_le_one_right' prob_le_one
    · intro i j hij
      exact Set.disjoint_singleton.2 fun h ↦ hij (by omega)
  have hRtop : R ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR
  have hreal : (poissonMixture κ c s x).real B =
      Real.exp (-(c * s : ℝ)) * (c * s) * (κ x).real B + R.toReal := by
    rw [measureReal_def, hsum, ENNReal.toReal_add (by finiteness) hRtop, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def, poissonMeasure_real_singleton]
    simp [hr]
  rw [hreal, add_sub_cancel_left, abs_of_nonneg ENNReal.toReal_nonneg]
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hR).trans (le_of_eq ?_)
  simp [hr]

/-- For `x ∉ B`, the right derivative of `s ↦ μ_s(x, B)` at `0` is `c κ(x, B)`. -/
private theorem hasDerivWithinAt_poissonMixture (κ : Kernel S S) [IsMarkovKernel κ] (c : ℝ≥0) {x : S}
    {B : Set S} (hB : MeasurableSet B) (hx : x ∉ B) :
    HasDerivWithinAt (fun s : ℝ ↦ (poissonMixture κ c s.toNNReal x).real B) (c * (κ x).real B)
      (Set.Ici 0) 0 := by
  let F : ℝ → ℝ := fun s ↦ (poissonMixture κ c s.toNNReal x).real B
  let G : ℝ → ℝ := fun s ↦ Real.exp (-(c * s)) * (c * s) * (κ x).real B
  have hG : HasDerivWithinAt G (c * (κ x).real B) (Set.Ici 0) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (c : ℝ) * s) c 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (c : ℝ)
    have h2 := (h1.neg.exp.mul h1).mul_const ((κ x).real B)
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    simp
  have hFG : HasDerivWithinAt (fun s ↦ F s - G s) 0 (Set.Ici 0) 0 := by
    have hO : (fun s ↦ F s - G s) =O[𝓝[Set.Ici 0] 0] fun s : ℝ ↦ ‖s - 0‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound ((c : ℝ) ^ 2) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have h := abs_poissonMixture_sub_le κ c s.toNNReal hB hx
      rw [Real.coe_toNNReal s hs] at h
      rw [Real.norm_eq_abs, sub_zero, norm_pow, norm_norm, Real.norm_eq_abs, sq_abs, ← mul_pow]
      exact h
    have h := hO.hasFDerivWithinAt (𝕜 := ℝ) Set.self_mem_Ici one_lt_two
    simpa using h.hasDerivWithinAt
  have h := hFG.add hG
  rw [zero_add] at h
  exact h.congr_of_mem (fun s _ ↦ (sub_add_cancel (F s) (G s)).symm) Set.self_mem_Ici

/-- [kallenberg2021], Proposition 13.7, formula (5): the rate kernel of the semigroup of a
pseudo-Poisson process. -/
private theorem rateKernel_poissonMixture_apply [StandardBorelSpace S] {κ α : Kernel S S}
    [IsMarkovKernel κ] {c : ℝ≥0} (hα : HasRateKernel (poissonMixture κ c) α) (x : S) {B : Set S}
    (hB : MeasurableSet B) : α x B = c * κ x (B \ {x}) := by
  obtain ⟨hfin, hself, -⟩ := HasRateKernel_properties hα
  have hB' : MeasurableSet (B \ {x}) := hB.diff (measurableSet_singleton x)
  have hx : x ∉ B \ {x} := fun h ↦ h.2 rfl
  have hint (ρ : Measure S) : ∫ z, (B \ {x}).indicator (1 : S → ℝ) z ∂ρ = ρ.real (B \ {x}) :=
    integral_indicator_one hB'
  have hd := (hasDerivWithinAt_semigroup hα (f := (B \ {x}).indicator 1)
    (measurable_one.indicator hB') ⟨1, fun z ↦ by
      by_cases hz : z ∈ B \ {x}
      · rw [Set.indicator_of_mem hz]; simp
      · rw [Set.indicator_of_notMem hz]; simp⟩ x).1 0
  have hzero (y : S) : ∫ z, (B \ {x}).indicator (1 : S → ℝ) z ∂poissonMixture κ c 0 y =
      (B \ {x}).indicator 1 y := by
    rw [poissonMixture_zero, Kernel.id_apply]
    exact integral_dirac' _ _ (measurable_one.indicator hB').stronglyMeasurable
  simp only [hzero, Set.indicator_of_notMem hx, sub_zero, hint, NNReal.coe_zero] at hd
  have heq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd
    (hasDerivWithinAt_poissonMixture κ c hB' hx)
  have hαtop : α x (B \ {x}) ≠ ∞ :=
    ((measure_mono (Set.subset_univ _)).trans_lt (hfin x)).ne
  rw [← measure_sdiff_null (hself x) (s := B)]
  refine (ENNReal.toReal_eq_toReal_iff' hαtop (by finiteness)).1 ?_
  rw [ENNReal.toReal_mul]
  exact heq

end RateOfMixture

/-! ### Counting paths recovered from a dense sequence of times -/

section RightInf

/-- The right-continuous path with values in `ℕ` read from the values `v k` at the times `d k`: at
time `t` it is the least value at a time `d k > t`. -/
private noncomputable def rightInf (d : ℕ → ℝ≥0) (v : ℕ → ℕ) (t : ℝ≥0) : ℕ :=
  sInf (v '' {k | t < d k})

variable {d : ℕ → ℝ≥0}

private theorem rightInf_le (v : ℕ → ℕ) {t : ℝ≥0} {k : ℕ} (hk : t < d k) : rightInf d v t ≤ v k :=
  Nat.sInf_le ⟨k, hk, rfl⟩

/-- The infimum in `rightInf` is attained. -/
private theorem exists_rightInf_eq (hd : DenseRange d) (v : ℕ → ℕ) (t : ℝ≥0) :
    ∃ k, t < d k ∧ rightInf d v t = v k := by
  obtain ⟨_, ⟨k, rfl⟩, hk, -⟩ := hd.exists_between (lt_add_one t)
  obtain ⟨l, hl, h⟩ := Nat.sInf_mem (s := v '' {k | t < d k}) ⟨v k, k, hk, rfl⟩
  exact ⟨l, hl, h.symm⟩

private theorem monotone_rightInf (hd : DenseRange d) (v : ℕ → ℕ) : Monotone (rightInf d v) := by
  intro s t hst
  obtain ⟨k, hk, h⟩ := exists_rightInf_eq hd v t
  exact h ▸ rightInf_le v (hst.trans_lt hk)

private theorem isPureJumpPath_rightInf (hd : DenseRange d) (v : ℕ → ℕ) :
    IsPureJumpPath (rightInf d v) where
  eventually_right t := by
    obtain ⟨k, hk, h⟩ := exists_rightInf_eq hd v t
    filter_upwards [Ioo_mem_nhdsGT hk] with s hs
    exact le_antisymm (h ▸ rightInf_le v hs.2) (monotone_rightInf hd v hs.1.le)
  eventually_left t := by
    rcases eq_zero_or_pos t with rfl | ht
    · refine ⟨0, ?_⟩
      have h0 : Set.Iio (0 : ℝ≥0) = ∅ := by
        ext x
        simp
      rw [h0, nhdsWithin_empty]
      exact eventually_bot
    · have hbdd : BddAbove (rightInf d v '' Set.Iio t) :=
        ⟨rightInf d v t, by rintro _ ⟨s, hs, rfl⟩; exact monotone_rightInf hd v (le_of_lt hs)⟩
      have hne : (rightInf d v '' Set.Iio t).Nonempty := ⟨rightInf d v 0, 0, ht, rfl⟩
      obtain ⟨u, hu, hmax⟩ := Nat.sSup_mem hne hbdd
      refine ⟨rightInf d v u, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hu] with s hs
      exact le_antisymm (hmax ▸ le_csSup hbdd ⟨s, hs.2, rfl⟩) (monotone_rightInf hd v hs.1.le)

private theorem measurable_rightInf (d : ℕ → ℝ≥0) : Measurable (rightInf d) :=
  measurable_pi_iff.2 fun t ↦ Measurable.sInf (f := fun (k : ℕ) (v : ℕ → ℕ) ↦ v k)
    (Set.to_countable {k | t < d k}) fun k _ ↦ measurable_pi_apply k

/-- A non-decreasing path of pure jump type is recovered from its values at a dense sequence of
times. -/
private theorem rightInf_eq_of_monotone (hd : DenseRange d) {n : ℝ≥0 → ℕ} (hm : Monotone n)
    (hj : IsPureJumpPath n) (t : ℝ≥0) : rightInf d (fun k ↦ n (d k)) t = n t := by
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hj.eventually_right t)
    obtain ⟨_, ⟨k, rfl⟩, hk, hku⟩ := hd.exists_between hu
    exact (rightInf_le _ hk).trans (hsub ⟨hk, hku⟩ : n (d k) = n t).le
  · obtain ⟨k, hk, h⟩ := exists_rightInf_eq hd (fun k ↦ n (d k)) t
    exact h ▸ hm hk.le

/-- If a path of pure jump type is `y (v k)` at the times `d k`, and `v` is non-decreasing along
these times, then it is the composition of `y` with `rightInf d v`. -/
private theorem eq_comp_rightInf {S : Type*} (hd : DenseRange d) {x : ℝ≥0 → S} (hx : IsPureJumpPath x)
    {y : ℕ → S} {v : ℕ → ℕ} (hxy : ∀ k, x (d k) = y (v k)) (hv : ∀ k l, d k ≤ d l → v k ≤ v l)
    (t : ℝ≥0) : x t = y (rightInf d v t) := by
  obtain ⟨k, hk, h⟩ := exists_rightInf_eq hd v t
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hx.eventually_right t)
  obtain ⟨_, ⟨l, rfl⟩, hl, hlu⟩ := hd.exists_between (lt_min hu hk)
  have h1 : x (d l) = x t := hsub ⟨hl, hlu.trans_le (min_le_left _ _)⟩
  have h2 : v l = rightInf d v t :=
    le_antisymm (h ▸ hv l k (hlu.trans_le (min_le_right _ _)).le) (rightInf_le v hl)
  rw [← h1, hxy, h2]

end RightInf

/-! ### 13.7 -/

section Targets

variable {Ω : Type u} {S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [StandardBorelSpace S] {X : ℝ≥0 → Ω → S}

/-- [kallenberg2021], Proposition 13.7 (Feller), (i) ⇒ (ii), with formula (5): if `X = Y ∘ N` almost
surely, for a chain `Y` with transition kernel `κ` and an independent Poisson process `N` of rate
`c > 0`, then `X` is a pure jump-type Markov process, and its rate kernel is
`α(x, B) = c κ(x, B \ {x})`, which is bounded by `c`. -/
theorem hasRateKernel_of_isPseudoPoisson (hXm : ∀ t, Measurable (X t)) {Y : ℕ → Ω → S}
    {N : ℝ≥0 → Ω → ℕ} {κ : Kernel S S} {c : ℝ≥0} (h : IsPseudoPoisson X Y N κ c P) :
    (∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω) ∧
      ∃ (μ : ℝ≥0 → Kernel S S) (α : Kernel S S), HasRateKernel μ α ∧
        (∀ x B, MeasurableSet B → α x B = c * κ x (B \ {x})) ∧ (∀ x, α x Set.univ ≤ c) ∧
        HasTransitionKernels X (Filtration.induced X hXm) (fun s t ↦ μ (t - s)) P := by
  have hκ : IsMarkovKernel κ := h.isMarkovKernel
  refine ⟨isPseudoPoisson_ae_isPureJumpPath h, ?_⟩
  obtain ⟨α, hα⟩ := exists_hasRateKernel_poissonMixture κ h.rate_pos
  have hf : ∀ x B, MeasurableSet B → α x B = c * κ x (B \ {x}) := fun x _ hB ↦
    rateKernel_poissonMixture_apply hα x hB
  exact ⟨poissonMixture κ c, α, hα, hf, (rateKernel_bounded_and_self_zero hf).1,
    poissonMixture_hasTransitionKernels hXm h⟩

/-- [kallenberg2021], Proposition 13.7 (Feller), (ii) ⇒ (i), with formula (5): let `X` be a pure
jump-type Markov process with bounded rate kernel `α`. For every `c > 0` with `α(x, S) ≤ c` for all
`x`, there is a kernel `κ` with `α(x, B) = c κ(x, B \ {x})` such that, on an extension of the
probability space, `X = Y ∘ N` almost surely, for a chain `Y` with transition kernel `κ` and an
independent Poisson process `N` of rate `c`. The rate `c` must be positive even if `α = 0`. -/
theorem exists_isPseudoPoisson {𝓕 : Filtration ℝ≥0 m} {μ : ℝ≥0 → Kernel S S} {α : Kernel S S}
    (hα : HasRateKernel μ α) (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    (hj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω) {c : ℝ≥0} (hc : 0 < c)
    (hbdd : ∀ x, α x Set.univ ≤ c) :
    ∃ κ : Kernel S S, (∀ x B, MeasurableSet B → α x B = c * κ x (B \ {x})) ∧
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Y : ℕ → Ω' → S)
        (N : ℝ≥0 → Ω' → ℕ), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧
          Function.Surjective π ∧ IsPseudoPoisson (fun t ↦ X t ∘ π) Y N κ c P' := by
  obtain ⟨hfin, hself, -⟩ := HasRateKernel_properties hα
  obtain ⟨κ, hκ, hform⟩ := exists_kernel_of_rateKernel_le hc hfin hself hbdd
  refine ⟨κ, hform, ?_⟩
  -- the semigroup of `X` is the one of the pseudo-Poisson process
  have hμ : μ = poissonMixture κ c := by
    obtain ⟨α', hα'⟩ := exists_hasRateKernel_poissonMixture κ hc
    have h : α' = α := Kernel.ext fun x ↦ Measure.ext fun B hB ↦
      (rateKernel_poissonMixture_apply hα' x hB).trans (hform x B hB).symm
    exact HasRateKernel_semigroup_unique hα (h ▸ hα')
  subst hμ
  have hXm (t : ℝ≥0) : Measurable (X t) := (hX.adapted t).mono (𝓕.le t) le_rfl
  have hν : IsProbabilityMeasure (P.map (X 0)) := inferInstance
  obtain ⟨Ω₁, mΩ₁, P₁, N', hP₁, hpp, h0⟩ := exists_pseudoPoisson_model κ hc (P.map (X 0))
  have hN'm := hpp.isPoissonCounting.measurable
  have hZm : ∀ t, Measurable fun p : (ℕ → S) × Ω₁ ↦ p.1 (N' t p) :=
    measurable_comp_counting hpp.measurable_chain hN'm
  -- the two processes have the same law
  have hlaw : P.map (fun ω t ↦ X t ω) = P₁.map (fun p t ↦ p.1 (N' t p)) := by
    refine Kallenberg.Internal.Markov.map_path_eq_of_hasTransitionKernels hX
      (poissonMixture_hasTransitionKernels hZm hpp) ?_
    refine h0.symm.trans (Measure.map_congr ?_)
    filter_upwards [hpp.isPoissonCounting.zero_ae] with p hp
    exact congrArg p.1 hp.symm
  let d : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq ℝ≥0
  have hpath : IdentDistrib (fun ω t ↦ X t ω) (fun (p : (ℕ → S) × Ω₁) t ↦ p.1 (N' t p)) P P₁ :=
    ⟨(measurable_pi_iff.2 hXm).aemeasurable, (measurable_pi_iff.2 hZm).aemeasurable, hlaw⟩
  have hid : IdentDistrib (fun ω (k : ℕ) ↦ X (d k) ω)
      (fun (p : (ℕ → S) × Ω₁) (k : ℕ) ↦ p.1 (N' (d k) p)) P P₁ :=
    hpath.comp (u := fun (x : ℝ≥0 → S) (k : ℕ) ↦ x (d k))
      (measurable_pi_iff.2 fun k ↦ measurable_pi_apply (d k))
  -- transfer of the chain and of the Poisson process at the times `d k`
  let η₀ : (ℕ → S) × Ω₁ → (ℕ → S) × (ℕ → ℕ) := fun p ↦ (p.1, fun k ↦ N' (d k) p)
  have hη₀ : Measurable η₀ :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun k ↦ hN'm (d k))
  obtain ⟨Ω', mΩ', P', π, η, hP', hπ, hπs, hη, hjoint, -⟩ :=
    Kallenberg.exists_extension_transfer (η := η₀) (ζ := fun _ : Ω ↦ ())
      (measurable_pi_iff.2 fun k ↦ hZm (d k)) hη₀ (measurable_pi_iff.2 fun k ↦ hXm (d k))
      measurable_const hid
  have hηid : IdentDistrib η η₀ P' P₁ := hjoint.comp measurable_snd
  have hNm : Measurable fun ω ↦ rightInf d (η ω).2 :=
    (measurable_rightInf d).comp (measurable_snd.comp hη)
  refine ⟨Ω', mΩ', P', π, fun n ω ↦ (η ω).1 n, fun t ω ↦ rightInf d (η ω).2 t, hP', hπ, hπs,
    hκ, fun n ↦ (measurable_pi_apply n).comp (measurable_fst.comp hη), ?_, hc, ?_, ?_, ?_⟩
  · refine Kallenberg.Internal.Markov.hasTransitionKernels_induced_of_map _ ?_
    have h1 : P'.map (fun ω n ↦ (η ω).1 n) = P₁.map fun p n ↦ p.1 n :=
      (hηid.comp measurable_fst).map_eq
    rw [h1]
    exact Kallenberg.Internal.Markov.hasTransitionKernels_eval_map hpp.chain
  · refine isPoissonCounting_of_identDistrib (N' := N') (P' := P₁)
      (fun t ↦ (measurable_pi_apply t).comp hNm) ?_ (ae_of_all _ fun ω ↦ monotone_rightInf hd _)
      (ae_of_all _ fun ω ↦ isPureJumpPath_rightInf hd _) hpp.isPoissonCounting
    have h1 : IdentDistrib (fun ω ↦ rightInf d (η ω).2) (fun p ↦ rightInf d (η₀ p).2) P' P₁ :=
      hηid.comp ((measurable_rightInf d).comp measurable_snd)
    refine h1.trans (IdentDistrib.of_ae_eq h1.aemeasurable_snd ?_)
    filter_upwards [hpp.isPoissonCounting.monotone_ae, hpp.isPoissonCounting.pureJump_ae]
      with p hp1 hp2
    exact funext fun t ↦ rightInf_eq_of_monotone hd hp1 hp2 t
  · have h1 : IndepFun (fun p ↦ (η₀ p).1) (fun p ↦ (η₀ p).2) P₁ :=
      hpp.indepFun.comp (φ := id) (ψ := fun (x : ℝ≥0 → ℕ) (k : ℕ) ↦ x (d k)) measurable_id
        (measurable_pi_iff.2 fun k ↦ measurable_pi_apply (d k))
    have h2 : IndepFun (fun ω ↦ (η ω).1) (fun ω ↦ (η ω).2) P' := by
      refine (indepFun_iff_map_prod_eq_prod_map_map (measurable_fst.comp hη).aemeasurable
        (measurable_snd.comp hη).aemeasurable).2 ?_
      have h3 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_fst.comp hη₀).aemeasurable
        (measurable_snd.comp hη₀).aemeasurable).1 h1
      rw [(hηid.comp measurable_fst).map_eq, (hηid.comp measurable_snd).map_eq]
      exact hηid.map_eq.trans h3
    exact h2.comp measurable_id (measurable_rightInf d)
  · -- the relation at the times `d k` passes to the extension, then to all times
    have hE : MeasurableSet {q : (ℕ → S) × ((ℕ → S) × (ℕ → ℕ)) |
        (∀ k, q.1 k = q.2.1 (q.2.2 k)) ∧ ∀ k l, d k ≤ d l → q.2.2 k ≤ q.2.2 l} := by
      have hv (k : ℕ) : Measurable fun q : (ℕ → S) × ((ℕ → S) × (ℕ → ℕ)) ↦ q.2.2 k :=
        (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
      have hset : {q : (ℕ → S) × ((ℕ → S) × (ℕ → ℕ)) |
          (∀ k, q.1 k = q.2.1 (q.2.2 k)) ∧ ∀ k l, d k ≤ d l → q.2.2 k ≤ q.2.2 l} =
          (⋂ k, {q | q.1 k = q.2.1 (q.2.2 k)}) ∩
            ⋂ k, ⋂ l, {q | d k ≤ d l → q.2.2 k ≤ q.2.2 l} := by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      rw [hset]
      refine (MeasurableSet.iInter fun k ↦ ?_).inter
        (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun l ↦ ?_)
      · refine measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_fst) ?_
        exact (measurable_family (f := fun n (y : ℕ → S) ↦ y n) fun n ↦ measurable_pi_apply n).comp
          ((measurable_fst.comp measurable_snd).prodMk (hv k))
      · by_cases hkl : d k ≤ d l
        · simpa only [hkl, forall_true_left] using measurableSet_le (hv k) (hv l)
        · simp [hkl]
    have hae := hjoint.symm.ae_snd hE (by
      filter_upwards [hpp.isPoissonCounting.monotone_ae] with p hp
      exact ⟨fun _ ↦ rfl, fun _ _ hkl ↦ hp hkl⟩)
    filter_upwards [hae, hπ.quasiMeasurePreserving.ae hj] with ω hω hjω t
    exact eq_comp_rightInf hd hjω hω.1 hω.2 t

/-- [kallenberg2021], Proposition 13.7 (Feller), the equivalence, for a process `X` with almost
surely paths of pure jump type: `X` is pseudo-Poisson, on an extension of the probability space, iff
it is Markov with a bounded rate kernel. -/
theorem isPseudoPoisson_iff_bounded (hXm : ∀ t, Measurable (X t))
    (hj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω) :
    (∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Y : ℕ → Ω' → S)
        (N : ℝ≥0 → Ω' → ℕ) (κ : Kernel S S) (c : ℝ≥0), IsProbabilityMeasure P' ∧
          MeasurePreserving π P' P ∧ Function.Surjective π ∧
            IsPseudoPoisson (fun t ↦ X t ∘ π) Y N κ c P') ↔
      ∃ (μ : ℝ≥0 → Kernel S S) (α : Kernel S S) (c : ℝ≥0), HasRateKernel μ α ∧
        (∀ x, α x Set.univ ≤ c) ∧
        HasTransitionKernels X (Filtration.induced X hXm) (fun s t ↦ μ (t - s)) P := by
  constructor
  · rintro ⟨Ω', mΩ', P', π, Y, N, κ, c, hP', hπ, -, h⟩
    obtain ⟨-, μ, α, hα, -, hb, hT⟩ :=
      hasRateKernel_of_isPseudoPoisson (fun t ↦ (hXm t).comp hπ.measurable) h
    refine ⟨μ, α, c, hα, hb, Kallenberg.Internal.Markov.hasTransitionKernels_induced_of_map hXm ?_⟩
    have h1 := Kallenberg.Internal.Markov.hasTransitionKernels_eval_map hT
    have h2 : P'.map (fun ω t ↦ (X t ∘ π) ω) = P.map fun ω t ↦ X t ω := by
      rw [← hπ.map_eq]
      exact (Measure.map_map (measurable_pi_iff.2 hXm) hπ.measurable).symm
    rwa [h2] at h1
  · rintro ⟨μ, α, c, hα, hb, hT⟩
    have hb' (x : S) : α x Set.univ ≤ (max c 1 : ℝ≥0) :=
      (hb x).trans (ENNReal.coe_le_coe.2 (le_max_left c 1))
    obtain ⟨κ, -, Ω', mΩ', P', π, Y, N, h1, h2, h3, h4⟩ :=
      exists_isPseudoPoisson hα hT hj (lt_max_of_lt_right one_pos) hb'
    exact ⟨Ω', mΩ', P', π, Y, N, κ, max c 1, h1, h2, h3, h4⟩

end Targets

end Kallenberg.Internal.JumpProcess
