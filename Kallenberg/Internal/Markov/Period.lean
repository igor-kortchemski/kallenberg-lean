/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Markov.Definitions
public import Kallenberg.Markov.ChainDefinitions
public import Kallenberg.Internal.Markov.PathKernel
public import Kallenberg.Internal.Markov.Recurrence
public import Kallenberg.Internal.Markov.StrongMarkov
public import Kallenberg.Internal.Markov.Visits

/-! # Auxiliary results ([kallenberg2021], 11.18, 11.20, 11.21)

Lemmas for the proofs of the statements of `Kallenberg.Markov.Irreducibility`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Kallenberg.Internal.Markov

/-! ### Chapman-Kolmogorov through one state -/

section Powers

variable {S : Type*} [MeasurableSpace S]

/-- The Chapman-Kolmogorov inequality through one state: `p^m_{xy} p^n(y, A) ≤ p^{m+n}(x, A)`. -/
theorem pow_mul_pow_le_pow_add (κ : Kernel S S) (m n : ℕ) (x y : S) {A : Set S}
    (hA : MeasurableSet A) : (κ ^ m) x {y} * (κ ^ n) y A ≤ (κ ^ (m + n)) x A := by
  rw [Kernel.pow_add_apply_eq_lintegral κ m n x hA, mul_comm,
    ← lintegral_singleton' ((κ ^ n).measurable_coe hA) y]
  exact setLIntegral_le_lintegral _ _

/-- Positive probabilities can be chained through one state. -/
theorem pow_add_pos {κ : Kernel S S} {m n : ℕ} {x y : S} {A : Set S} (hA : MeasurableSet A)
    (hm : 0 < (κ ^ m) x {y}) (hn : 0 < (κ ^ n) y A) : 0 < (κ ^ (m + n)) x A :=
  (ENNReal.mul_pos hm.ne' hn.ne').trans_le (pow_mul_pow_le_pow_add κ m n x y hA)

/-- A nonzero measure on a countable space charges some state. -/
theorem exists_singleton_pos [Countable S] (ν : Measure S) [NeZero ν] : ∃ j, 0 < ν {j} := by
  by_contra! h
  refine NeZero.ne ν (Measure.measure_univ_eq_zero.1 ?_)
  rw [← Set.iUnion_of_singleton S]
  exact measure_iUnion_null fun j ↦ le_antisymm (h j) zero_le

end Powers

/-! ### The period -/

section Period

variable {S : Type*} [MeasurableSpace S] (κ : Kernel S S)

/-- The period of a state that can be revisited is the greatest common divisor of the return times.
-/
private theorem period_of_exists {x : S} (h : ∃ n, 1 ≤ n ∧ 0 < (κ ^ n) x {x}) :
    κ.period x = (Nat.setGcd {n | 1 ≤ n ∧ 0 < (κ ^ n) x {x}} : ℕ∞) := ite_eq_left h

/-- The period of a state that cannot be revisited is infinite. -/
private theorem period_of_not_exists {x : S} (h : ¬ ∃ n, 1 ≤ n ∧ 0 < (κ ^ n) x {x}) :
    κ.period x = ⊤ := ite_eq_right h

/-- The period is the natural number `d` iff `x` can be revisited and the common divisors of the
return times are the divisors of `d`. Then `d ≥ 1`. It is `∞` iff `x` cannot be revisited. -/
theorem period_eq_iff (x : S) :
    (∀ d : ℕ, κ.period x = d ↔ (∃ n, 1 ≤ n ∧ 0 < (κ ^ n) x {x}) ∧
      ∀ m : ℕ, m ∣ d ↔ ∀ n, 1 ≤ n → 0 < (κ ^ n) x {x} → m ∣ n) ∧
    (κ.period x = ⊤ ↔ ∀ n, 1 ≤ n → (κ ^ n) x {x} = 0) ∧ 1 ≤ κ.period x := by
  by_cases h : ∃ n, 1 ≤ n ∧ 0 < (κ ^ n) x {x}
  · have hdvd (m : ℕ) : m ∣ Nat.setGcd {n | 1 ≤ n ∧ 0 < (κ ^ n) x {x}} ↔
        ∀ n, 1 ≤ n → 0 < (κ ^ n) x {x} → m ∣ n :=
      Nat.dvd_setGcd_iff.trans ⟨fun H n h1 h2 ↦ H n ⟨h1, h2⟩, fun H n hn ↦ H n hn.1 hn.2⟩
    rw [period_of_exists κ h]
    obtain ⟨n, h1, hn⟩ := h
    refine ⟨fun d ↦ ⟨fun hd ↦ ⟨⟨n, h1, hn⟩, ?_⟩, fun hd ↦ ?_⟩,
      iff_of_false (ENat.natCast_ne_top _) fun H ↦ hn.ne' (H n h1), ?_⟩
    · rw [← Nat.cast_inj.1 hd]
      exact hdvd
    · exact congrArg _ (Nat.dvd_antisymm ((hd.2 _).2 ((hdvd _).1 dvd_rfl))
        ((hdvd _).2 ((hd.2 _).1 dvd_rfl)))
    · refine Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 fun h0 ↦ ?_)
      have := Nat.setGcd_eq_zero_iff.1 h0 ⟨h1, hn⟩
      rw [Set.mem_singleton_iff] at this
      omega
  · rw [period_of_not_exists κ h]
    refine ⟨fun d ↦ iff_of_false (ENat.top_ne_natCast d) fun H ↦ h H.1,
      iff_of_true rfl fun n h1 ↦ ?_, le_top⟩
    by_contra hn
    exact h ⟨n, h1, pos_iff_ne_zero.2 hn⟩

variable {κ}

/-- [kallenberg2021], Lemma 11.18: if the state `x` has a finite period `d`, then `p^{nd}_{xx} > 0`
for all but finitely many `n`. A state that cannot be revisited has period `∞` and is excluded. -/
theorem eventually_pow_mul_period_pos [IsMarkovKernel κ] {x : S} (hx : MeasurableSet {x}) {d : ℕ}
    (hd : κ.period x = d) : ∀ᶠ n in atTop, 0 < (κ ^ (n * d)) x {x} := by
  have hex := (((period_eq_iff κ x).1 d).1 hd).1
  have hd1 : 1 ≤ d := by
    have := (period_eq_iff κ x).2.2
    rw [hd] at this
    exact_mod_cast this
  rw [period_of_exists κ hex, Nat.cast_inj] at hd
  have hcl : ∀ n ∈ AddSubmonoid.closure {n | 1 ≤ n ∧ 0 < (κ ^ n) x {x}}, 0 < (κ ^ n) x {x} := by
    intro n hn
    induction hn using AddSubmonoid.closure_induction with
    | mem n hn => exact hn.2
    | zero =>
      have h0 : (κ ^ 0) x = Measure.dirac x := Kernel.id_apply x
      rw [h0, Measure.dirac_apply' _ hx]
      simp
    | add m n _ _ hm hn => exact pow_add_pos hx hm hn
  obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge {n | 1 ≤ n ∧ 0 < (κ ^ n) x {x}}
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hcl _ (hN _ (hn.trans (Nat.le_mul_of_pos_right n hd1)) (hd ▸ Nat.dvd_mul_left d n))

/-- If `i` and `j` can be reached from each other, the greatest common divisor of the return times
of `j` divides that of `i`. -/
private theorem setGcd_dvd_setGcd {i j : S} (hj : MeasurableSet {j}) {a b : ℕ} (hb1 : 1 ≤ b)
    (ha : 0 < (κ ^ a) i {j}) (hb : 0 < (κ ^ b) j {i}) :
    Nat.setGcd {n | 1 ≤ n ∧ 0 < (κ ^ n) j {j}} ∣ Nat.setGcd {n | 1 ≤ n ∧ 0 < (κ ^ n) i {i}} := by
  refine Nat.dvd_setGcd_iff.2 fun n hn ↦ ?_
  have h1 : b + a ∈ {n | 1 ≤ n ∧ 0 < (κ ^ n) j {j}} := ⟨by omega, pow_add_pos hj hb ha⟩
  have h2 : b + (n + a) ∈ {n | 1 ≤ n ∧ 0 < (κ ^ n) j {j}} :=
    ⟨by omega, pow_add_pos hj hb (pow_add_pos hj hn.2 ha)⟩
  have h3 : b + (n + a) = b + a + n := by omega
  exact (Nat.dvd_add_right (Nat.setGcd_dvd_of_mem h1)).1 (h3 ▸ Nat.setGcd_dvd_of_mem h2)

end Period

/-! ### The Markov property at a fixed time, and 11.21 -/

section Recurrence

variable {S : Type*} [MeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ]

/-- The Markov property at the fixed time `n`: `P_x(θ_n X ∈ A) = ∫ P_y(A) p^n(x, dy)`. -/
theorem pathKernel_shiftPath_preimage (x : S) (n : ℕ) {A : Set (ℕ → S)} (hA : MeasurableSet A) :
    κ.pathKernel x (shiftPath n ⁻¹' A) = ∫⁻ y, κ.pathKernel y A ∂(κ ^ n) x := by
  have hs : Measurable (shiftPath n : (ℕ → S) → ℕ → S) :=
    Measurable.of_eval fun s ↦ measurable_pi_apply (s + n)
  have hτ := isStoppingTime_const (Filtration.piLE (X := fun _ : ℕ ↦ S)) n
  have hle : hτ.ambientSpace ≤ MeasurableSpace.pi := fun _ hB ↦ hB.1
  have h := condLExp_comp_shiftPath_ae_eq (μ := fun n ↦ κ ^ n) (isPathLaw_pathKernel κ)
    (isPathLaw_pathKernel κ x) hτ (Set.to_countable _) (σ := fun _ ↦ n) (fun _ _ ↦ rfl)
    (ξ := A.indicator 1) (measurable_one.indicator hA)
  have hind (s : Set (ℕ → S)) (f : (ℕ → S) → ℝ≥0∞) (hs : s = Set.univ) : s.indicator f = f := by
    rw [hs, Set.indicator_univ]
  rw [← map_eval_pathKernel κ n x,
    lintegral_map (κ.pathKernel.measurable_coe hA) (measurable_pi_apply n),
    ← lintegral_indicator_one (hs hA)]
  refine (lintegral_condLExp hle _ _).symm.trans (lintegral_congr_ae ?_)
  filter_upwards [h] with w hw
  have hw' := hw WithTop.coe_ne_top
  rw [lintegral_indicator_one hA] at hw'
  refine Eq.trans ?_ hw'
  refine congrArg (fun f ↦ ((κ.pathKernel x)⁻[f | hτ.ambientSpace]) w) (hind _ _ ?_).symm
  exact Set.eq_univ_of_forall fun _ ↦ WithTop.coe_ne_top

omit [MeasurableSpace S] in
/-- A path that visits `y` infinitely often still does so after any fixed time. -/
private theorem hitTime_shiftPath_lt_top {y : S} {w : ℕ → S} (h : occupation y w = ⊤) (n : ℕ) :
    hitTime y (shiftPath n w) < ⊤ := by
  obtain ⟨m, hm, hnm⟩ := (Set.encard_eq_top_iff.1 h).exists_gt n
  refine (hitTime_lt_top_iff y _).2 ⟨m - n, by omega, ?_⟩
  rw [shiftPath, Nat.sub_add_cancel hnm.le]
  exact hm.2

/-- The event of a visit after time `0` is measurable. -/
private theorem measurableSet_hitTime_lt_top {y : S} (hy : MeasurableSet {y}) :
    MeasurableSet {w : ℕ → S | hitTime y w < ⊤} := by
  have h : {w : ℕ → S | hitTime y w < ⊤} = ⋃ n ∈ {n : ℕ | 1 ≤ n}, (fun w ↦ w n) ⁻¹' {y} := by
    ext w
    simp [hitTime_lt_top_iff]
  rw [h]
  exact MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦ measurable_pi_apply n hy

/-- [kallenberg2021], in the proof of Lemma 11.21: if `i` is recurrent and `j` can be reached from
`i`, then `r_{ji} = 1`. -/
theorem hitProb_eq_one_of_reached {i j : S} (hmi : MeasurableSet {i}) (hmj : MeasurableSet {j})
    (hi : κ.IsRecurrentState i) (hj : 0 < κ.hitProb i j) : κ.hitProb j i = 1 := by
  obtain ⟨n, -, hn⟩ := (hitProb_pos_iff κ i hmj).1 hj
  have hA := measurableSet_hitTime_lt_top hmi
  have h0 : κ.pathKernel i (shiftPath n ⁻¹' {w : ℕ → S | hitTime i w < ⊤}ᶜ) = 0 := by
    have h1 : κ.pathKernel i {w | occupation i w = ⊤}ᶜ = 0 := (isRecurrentState_iff_ae κ hmi).1 hi
    refine measure_mono_null ?_ h1
    intro w hw htop
    exact hw (hitTime_shiftPath_lt_top htop n)
  rw [pathKernel_shiftPath_preimage i n hA.compl,
    lintegral_eq_zero_iff (κ.pathKernel.measurable_coe hA.compl)] at h0
  by_contra hne
  refine hn.ne' (measure_mono_null ?_ h0)
  rintro _ rfl hz
  exact hne ((prob_compl_eq_zero_iff hA).1 hz)

/-- [kallenberg2021], in the proof of Lemma 11.21: a state that can be reached from a recurrent
state is recurrent. Only the sets `{i}` and `{j}` have to be measurable. -/
theorem isRecurrentState_of_reached {i j : S} (hmi : MeasurableSet {i}) (hmj : MeasurableSet {j})
    (hi : κ.IsRecurrentState i) (hj : 0 < κ.hitProb i j) : κ.IsRecurrentState j := by
  have hji : 0 < κ.hitProb j i := by
    rw [hitProb_eq_one_of_reached hmi hmj hi hj]
    exact zero_lt_one
  obtain ⟨a, -, ha⟩ := (hitProb_pos_iff κ i hmj).1 hj
  obtain ⟨b, -, hb⟩ := (hitProb_pos_iff κ j hmi).1 hji
  by_contra hrec
  have hE := ((isTransientState_iff_ae κ hmj).2 ((not_isRecurrentState_iff κ j).1 hrec))
  have hfin : ∑' n : ℕ, (κ ^ (n + 1)) j {j} ≠ ∞ := by
    rw [← lintegral_occupation_eq_tsum_pow j hmj]
    exact ne_top_of_le_ne_top (hE.1 ▸ hE.2.ne) le_self_add
  have hii : ∑' n : ℕ, (κ ^ (n + 1)) i {i} = ∞ := by
    rw [← lintegral_occupation_eq_tsum_pow i hmi]
    have h1 : κ.hitProb i i = 1 := hi
    exact (lintegral_occupation_eq i hmi).2.1 (h1 ▸ one_ne_zero) h1
  refine hfin (top_le_iff.1 ?_)
  calc ∞ = (κ ^ b) j {i} * ((∑' n : ℕ, (κ ^ (n + 1)) i {i}) * (κ ^ a) i {j}) := by
        rw [hii, ENNReal.top_mul ha.ne', ENNReal.mul_top hb.ne']
    _ = ∑' n : ℕ, (κ ^ b) j {i} * ((κ ^ (n + 1)) i {i} * (κ ^ a) i {j}) := by
        rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    _ ≤ ∑' n : ℕ, (κ ^ (b + n + a + 1)) j {j} := ENNReal.tsum_le_tsum fun n ↦ by
        have h3 : b + n + a + 1 = b + (n + 1 + a) := by omega
        rw [h3]
        exact (mul_le_mul_right (pow_mul_pow_le_pow_add κ (n + 1) a i i hmj) _).trans
          (pow_mul_pow_le_pow_add κ b (n + 1 + a) j i hmj)
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective (f := fun n ↦ b + n + a)
        (fun m n h ↦ by simp only at h; omega) fun n ↦ (κ ^ (n + 1)) j {j}

/-- Reachability is transitive. -/
theorem hitProb_pos_trans {i j k : S} (hmj : MeasurableSet {j}) (hmk : MeasurableSet {k})
    (hij : 0 < κ.hitProb i j) (hjk : 0 < κ.hitProb j k) : 0 < κ.hitProb i k := by
  obtain ⟨a, ha1, ha⟩ := (hitProb_pos_iff κ i hmj).1 hij
  obtain ⟨b, -, hb⟩ := (hitProb_pos_iff κ j hmk).1 hjk
  exact (hitProb_pos_iff κ i hmk).2 ⟨a + b, by omega, pow_add_pos hmk ha hb⟩

end Recurrence

/-! ### 11.20 and 11.21 -/

section Irreducible

variable {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]

/-- On a countable space, the chain is irreducible iff its kernel is irreducible in Mathlib's sense
for the counting measure. -/
theorem isIrreducibleChain_iff_isIrreducible_count [Countable S] [MeasurableSingletonClass S] :
    κ.IsIrreducibleChain ↔ Kernel.IsIrreducible Measure.count κ := by
  refine ⟨fun h ↦ ⟨fun A _ hA a ↦ ?_⟩, fun h i j ↦ ?_⟩
  · obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero hA.ne'
    obtain ⟨n, -, hn⟩ := (hitProb_pos_iff κ a (measurableSet_singleton y)).1 (h a y)
    exact ⟨n, hn.trans_le (measure_mono (Set.singleton_subset_iff.2 hy))⟩
  · obtain ⟨b, hb⟩ := exists_singleton_pos (κ i)
    obtain ⟨n, hn⟩ := h.irreducible (measurableSet_singleton j) (by simp) b
    refine (hitProb_pos_iff κ i (measurableSet_singleton j)).2 ⟨1 + n, by omega, ?_⟩
    exact pow_add_pos (measurableSet_singleton j) (by rwa [pow_one]) hn

end Irreducible

section Countable

variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ]

set_option linter.unusedSectionVars false in -- the main statement assumes `[Countable S]`
/-- [kallenberg2021], Lemma 11.21 (ii): if `i` is recurrent, then all states of
`S_i = {j ; r_{ij} > 0}` are recurrent. -/
theorem isRecurrentState_of_hitProb_pos {i : S} (hi : κ.IsRecurrentState i) {j : S}
    (hj : 0 < κ.hitProb i j) : κ.IsRecurrentState j :=
  isRecurrentState_of_reached (measurableSet_singleton i) (measurableSet_singleton j) hi hj

/-- [kallenberg2021], Lemma 11.21 (i): if `i` is recurrent and `S_i = {j ; r_{ij} > 0}`, then
`r_{jk} = 1` for all `j`, `k` in `S_i`. -/
theorem hitProb_eq_one_of_isRecurrentState {i : S} (hi : κ.IsRecurrentState i) {j k : S}
    (hj : 0 < κ.hitProb i j) (hk : 0 < κ.hitProb i k) : κ.hitProb j k = 1 := by
  have hm (x : S) : MeasurableSet {x} := measurableSet_singleton x
  have hki : 0 < κ.hitProb k i := by
    rw [hitProb_eq_one_of_reached (hm i) (hm k) hi hk]
    exact zero_lt_one
  exact hitProb_eq_one_of_reached (hm k) (hm j) (isRecurrentState_of_hitProb_pos hi hk)
    (hitProb_pos_trans (hm i) (hm j) hki hj)

/-- [kallenberg2021], Proposition 11.20 (i): for an irreducible chain, either all states are
recurrent or all are transient. -/
theorem forall_isRecurrentState_or_forall_isTransientState (hκ : κ.IsIrreducibleChain) :
    (∀ i, κ.IsRecurrentState i) ∨ ∀ i, κ.IsTransientState i := by
  by_cases h : ∃ i, κ.IsRecurrentState i
  · obtain ⟨i, hi⟩ := h
    exact .inl fun j ↦ isRecurrentState_of_hitProb_pos hi (hκ i j)
  · exact .inr fun i ↦ (not_isRecurrentState_iff κ i).1 fun hi ↦ h ⟨i, hi⟩

set_option linter.unusedSectionVars false in -- the main statement assumes `[Countable S]`
/-- [kallenberg2021], Proposition 11.20 (ii): for an irreducible chain, all states have the same
period, which is finite. -/
theorem period_eq_period (hκ : κ.IsIrreducibleChain) :
    (∀ i j, κ.period i = κ.period j) ∧ ∀ i, κ.period i ≠ ⊤ := by
  have hm (x : S) : MeasurableSet {x} := measurableSet_singleton x
  have hex (i j : S) := (hitProb_pos_iff κ i (hm j)).1 (hκ i j)
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨a, ha1, ha⟩ := hex i j
    obtain ⟨b, hb1, hb⟩ := hex j i
    rw [period_of_exists κ (hex i i), period_of_exists κ (hex j j)]
    exact congrArg _ (Nat.dvd_antisymm (setGcd_dvd_setGcd (hm i) ha1 hb ha)
      (setGcd_dvd_setGcd (hm j) hb1 ha hb))
  · rw [period_of_exists κ (hex i i)]
    exact ENat.natCast_ne_top _

/-- [kallenberg2021], Proposition 11.20 (iii): for an irreducible chain, an invariant measure `ν`
satisfies `ν {i} > 0` for every `i`. Here `ν` is any nonzero measure; the book's case is an
invariant distribution. -/
theorem invariant_singleton_pos (hκ : κ.IsIrreducibleChain) {ν : Measure S} [NeZero ν]
    (hν : κ.Invariant ν) (i : S) : 0 < ν {i} := by
  have hi : MeasurableSet {i} := measurableSet_singleton i
  obtain ⟨j, hj⟩ := exists_singleton_pos ν
  obtain ⟨n, -, hn⟩ := (hitProb_pos_iff κ j hi).1 (hκ j i)
  have hinv : (κ ^ n).Invariant ν := by
    clear hn
    induction n with
    | zero => exact Measure.id_comp
    | succ n ih =>
      rw [Kernel.pow_add, pow_one]
      exact ih.comp hν
  calc 0 < (κ ^ n) j {i} * ν {j} := ENNReal.mul_pos hn.ne' hj.ne'
    _ = ∫⁻ z in {j}, (κ ^ n) z {i} ∂ν :=
        (lintegral_singleton' ((κ ^ n).measurable_coe hi) j).symm
    _ ≤ ∫⁻ z, (κ ^ n) z {i} ∂ν := setLIntegral_le_lintegral _ _
    _ = ν {i} := by rw [← Measure.bind_apply hi (κ ^ n).aemeasurable, hinv]

end Countable

end Kallenberg.Internal.Markov
