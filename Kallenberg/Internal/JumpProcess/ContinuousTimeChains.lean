/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.Internal.JumpProcess.Synthesis
public import Kallenberg.Internal.Markov.Period

/-! # Auxiliary results ([kallenberg2021], 13.11)

Lemmas for the proofs of the statements of `Kallenberg.JumpProcess.ContinuousTimeChains`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.style.longFile 1900

namespace Kallenberg.Internal.JumpProcess

/-! ### Basic path and exponential helpers -/

/-- Under `P_x`, the law of the path at time `t` is the transition kernel `μ t x`. -/
private lemma map_eval_eq_mu {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S}
    {Q : Kernel S (PureJumpPath S)} (hQ : IsPureJumpFamily μ Q) (x : S) (t : ℝ≥0) :
    (Q x).map (fun y : PureJumpPath S ↦ y.1 t) = μ t x := by
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have hmap := Kallenberg.Internal.Markov.map_eq_bind_initial (hQ.isPathLaw x).hasTransitionKernels t
  have hzero : ((Q x).map Subtype.val).map (fun z : ℝ≥0 → S ↦ z 0) = Measure.dirac x := by
    simpa using (hQ.isPathLaw x).map_bot
  have hzero' : (Q x).map (fun y : PureJumpPath S ↦ y.1 0) = Measure.dirac x := by
    calc
      (Q x).map (fun y : PureJumpPath S ↦ y.1 0)
          = (Q x).map ((fun z : ℝ≥0 → S ↦ z 0) ∘ Subtype.val) := rfl
      _ = ((Q x).map Subtype.val).map (fun z : ℝ≥0 → S ↦ z 0) :=
        (Measure.map_map (measurable_pi_apply (0 : ℝ≥0)) measurable_subtype_coe).symm
      _ = Measure.dirac x := hzero
  have hzeroRaw : ((Q x).map Subtype.val).map (fun z : ℝ≥0 → S ↦ z 0) =
      (Q x).map (fun y : PureJumpPath S ↦ y.1 0) :=
    Measure.map_map (measurable_pi_apply (0 : ℝ≥0)) measurable_subtype_coe
  have hmap' : (Q x).map (fun y : PureJumpPath S ↦ y.1 t) =
      ((Q x).map (fun y : PureJumpPath S ↦ y.1 0)).bind (μ t) := by
    calc
      (Q x).map (fun y : PureJumpPath S ↦ y.1 t)
          = ((Q x).map Subtype.val).map (fun z : ℝ≥0 → S ↦ z t) :=
        (Measure.map_map (measurable_pi_apply t) measurable_subtype_coe).symm
      _ = (μ t) ∘ₘ ((Q x).map Subtype.val).map (fun z : ℝ≥0 → S ↦ z 0) := hmap
      _ = (μ t) ∘ₘ (Q x).map (fun y : PureJumpPath S ↦ y.1 0) := by rw [hzeroRaw]
  rw [hmap', hzero', Measure.dirac_bind (Kernel.measurable (μ t)) x]

/-- The exponential law with mean `1` gives no mass to `(-∞, 0]`. -/
private lemma expMeasure_one_Iic_zero : expMeasure 1 (Set.Iic (0 : ℝ)) = 0 := by
  have h := ofReal_cdf (expMeasure 1) (0 : ℝ)
  rw [cdf_expMeasure_eq one_pos (0 : ℝ)] at h
  simpa using h.symm

/-- A real random variable with law `expMeasure 1` is almost surely positive. -/
private lemma ae_pos_of_hasLaw_expMeasure_one {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : HasLaw X (expMeasure 1) P) : ∀ᵐ ω ∂P, 0 < X ω := by
  have hbad : P {ω | X ω ≤ 0} = 0 := by
    rw [hX.measure_eq measurableSet_Iic]
    exact expMeasure_one_Iic_zero
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hbad] with ω hω
  exact not_le.1 hω

/-- The law of an exponential variable with positive rate gives positive mass to `(t, ∞)`. -/
private lemma expMeasure_Ioi_pos {r : ℝ} (hr : 0 < r) (t : ℝ) :
    0 < expMeasure r (Set.Ioi t) := by
  have hprob : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hcompl : expMeasure r (Set.Ioi t) = 1 - expMeasure r (Set.Iic t) := by
    have h := measure_compl (μ := expMeasure r) (s := Set.Iic t) (measurableSet_Iic (a := t))
      (measure_ne_top _ _)
    simp only [measure_univ] at h
    rw [← Set.compl_Iic, h]
  rw [hcompl, ← ofReal_cdf (expMeasure r) t, cdf_expMeasure_eq hr t]
  split_ifs with ht
  · rw [ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ENNReal.ofReal_one]
    have hle : ENNReal.ofReal (Real.exp (-(r * t))) ≤ 1 :=
      ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by nlinarith))
    rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hle]
    exact ENNReal.ofReal_pos.2 (Real.exp_pos _)
  · rw [ENNReal.ofReal_zero, tsub_zero]
    exact zero_lt_one

/-- [kallenberg2021], Lemma 13.11, last assertion: `p^t_{ii} > 0` for all `t ≥ 0` and `i`. -/
theorem transition_self_pos {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hQ : IsPureJumpFamily μ Q) (t : ℝ≥0) (i : S) : 0 < μ t i {i} := by
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have hmap := map_eval_eq_mu hQ i t
  rw [← hmap, Measure.map_apply (measurable_pureJumpPath_apply t) (measurableSet_singleton i)]
  change 0 < (Q i) {y : PureJumpPath S | y.1 t = i}
  by_cases ht : t = 0
  · subst ht
    rw [show {y : PureJumpPath S | y.1 0 = i} =
        (fun y : PureJumpPath S ↦ y.1 0) ⁻¹' {i} from rfl,
      ← Measure.map_apply (measurable_pureJumpPath_apply 0) (measurableSet_singleton i),
      map_apply_zero_of_isPureJumpFamily hQ i]
    simp
  have h0 : ∀ᵐ y ∂Q i, y.1 0 = i := by
    have hbad : (Q i) {y : PureJumpPath S | y.1 0 ≠ i} = 0 := by
      have hset : {y : PureJumpPath S | y.1 0 ≠ i} =
          (fun y : PureJumpPath S ↦ y.1 0) ⁻¹' {i}ᶜ := rfl
      rw [hset, ← Measure.map_apply (measurable_pureJumpPath_apply 0)
        (measurableSet_singleton i).compl, map_apply_zero_of_isPureJumpFamily hQ i]
      simp
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hbad] with y hy
    exact not_not.1 hy
  by_cases habs : IsAbsorbing (Q i) i
  · have hfull : (Q i) {y : PureJumpPath S | y.1 t = i} = 1 := by
      rw [← measure_univ (μ := Q i)]
      apply measure_congr
      filter_upwards [habs] with y hy
      exact propext ⟨fun _ => trivial, fun _ => hy t⟩
    rw [hfull]
    exact zero_lt_one
  · obtain ⟨hcpos, hclt, hτne, hlaw⟩ := hasLaw_jumpTime_one hQ habs
    set r : ℝ := (holdingRate (Q i)).toReal with hr_def
    have hr : 0 < r := ENNReal.toReal_pos hcpos.ne' hclt.ne
    let X : PureJumpPath S → ℝ := fun y ↦ ((jumpTime y.1 1).untopD 0 : ℝ≥0)
    have hXm : Measurable X := by
      dsimp [X]
      exact measurable_subtype_coe.comp ((measurable_jumpTime (S := S) 1).untopD 0)
    have hXlaw : HasLaw X (expMeasure r) (Q i) := hlaw
    have hE1pos : 0 < (Q i) {y | (t : ℝ) < X y} := by
      have hEq : (Q i) {y | (t : ℝ) < X y} = expMeasure r (Set.Ioi (t : ℝ)) :=
        hXlaw.measure_eq measurableSet_Ioi
      rw [hEq]
      exact expMeasure_Ioi_pos hr (t : ℝ)
    let E1 : Set (PureJumpPath S) := {y | (t : ℝ) < X y}
    let T : Set (PureJumpPath S) := {y | jumpTime y.1 1 ≠ ⊤}
    let H : Set (PureJumpPath S) := {y | y.1 0 = i}
    let E2 : Set (PureJumpPath S) := H ∩ (T ∩ E1)
    have hE2eq : (Q i) E2 = (Q i) E1 := by
      have h2 : (Q i) (H ∩ (T ∩ E1)) = (Q i) (T ∩ E1) :=
        Measure.measure_inter_eq_of_ae h0
      have h1 : (Q i) (T ∩ E1) = (Q i) E1 :=
        Measure.measure_inter_eq_of_ae hτne
      exact h2.trans h1
    have hE2pos : 0 < (Q i) E2 := by rwa [hE2eq]
    have hsub : E2 ⊆ {y : PureJumpPath S | y.1 t = i} := by
      rintro y ⟨hy0, hyT, hylt⟩
      change y.1 t = i
      dsimp [H] at hy0
      dsimp [T] at hyT
      dsimp [E1] at hylt
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hyT
      have hgt : (t : ℝ) < (s : ℝ) := by
        have h' : (t : ℝ) < X y := hylt
        dsimp [X] at h'
        rwa [← hs, WithTop.untopD_coe] at h'
      have hts : t < s := NNReal.coe_lt_coe.1 hgt
      have hlt : (t : WithTop ℝ≥0) < jumpTime y.1 1 := by
        rw [← hs]
        exact WithTop.coe_lt_coe.2 hts
      have heq : y.1 t = y.1 0 :=
        eq_of_jumpTime_eq_coe (n := 0) (s := 0) (r := t) (by simp) zero_le hlt
      rw [heq, hy0]
    exact lt_of_lt_of_le hE2pos (measure_mono hsub)

/-! ### Transition systems on the canonical path space and finite prefixes -/

/-- The natural filtration of the coordinate process on the space of paths of pure jump type. -/
private noncomputable def pathFiltrChains (S : Type*) [MeasurableSpace S] :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (PureJumpPath S)) :=
  Filtration.induced (fun (t : ℝ≥0) (y : PureJumpPath S) ↦ y.1 t)
    measurable_pureJumpPath_apply

/-- The coordinate process on the canonical path space has the transition kernels `μ` under `P_x`.
-/
private theorem hasTransitionKernels_pureJumpPath_chains
    {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hQ : IsPureJumpFamily μ Q) (x : S) :
    HasTransitionKernels (fun (t : ℝ≥0) (y : PureJumpPath S) ↦ y.1 t) (pathFiltrChains S)
      (fun s t ↦ μ (t - s)) (Q x) := by
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  refine Kallenberg.Internal.Markov.hasTransitionKernels_induced_of_map
    (X := fun (t : ℝ≥0) (y : PureJumpPath S) ↦ y.1 t)
    (μ := fun s t ↦ μ (t - s))
    (fun t ↦ measurable_pureJumpPath_apply (S := S) t) ?_
  have h := (hQ.isPathLaw x).hasTransitionKernels
  simpa [pathFiltrChains] using h

/-- A finite prefix condition on a sequence is measurable. -/
private lemma measurableSet_prefix {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    {m : ℕ} (s : Fin (m + 1) → S) :
    MeasurableSet {w : ℕ → S | ∀ k : Fin (m + 1), w k = s k} := by
  have h : {w : ℕ → S | ∀ k : Fin (m + 1), w k = s k} =
      ⋂ k : Fin (m + 1), (fun w : ℕ → S ↦ w (k : ℕ)) ⁻¹' {s k} := by
    ext w; simp
  rw [h]
  exact MeasurableSet.iInter fun k ↦
    (measurable_pi_apply (k : ℕ)) (measurableSet_singleton (s k))

/-- A finite prefix of a Markov chain with positive transition probabilities has positive
probability. -/
private lemma pathKernel_prefix_pos {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    {κ : Kernel S S} [IsMarkovKernel κ] :
    ∀ (x : S) (m : ℕ) (s : Fin (m + 1) → S), s 0 = x →
      (∀ k : Fin m, 0 < κ (s k.castSucc) {s k.succ}) →
      0 < κ.pathKernel x {w : ℕ → S | ∀ k : Fin (m + 1), w k = s k} := by
  intro x m
  induction m generalizing x with
  | zero =>
      intro s hs0 _
      have hset : {w : ℕ → S | ∀ k : Fin 1, w k = s k} =
          (fun w : ℕ → S ↦ w 0) ⁻¹' {x} := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro hw
          simpa [hs0] using hw 0
        · intro hw k
          have hk : k = 0 := Fin.eq_zero k
          subst hk
          simpa [hs0] using hw
      rw [hset, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton x),
        Kallenberg.Internal.Markov.map_eval_pathKernel κ 0 x]
      have hpow0 : (κ ^ 0) x = Measure.dirac x := Kernel.id_apply x
      rw [hpow0, Measure.dirac_apply_of_mem (Set.mem_singleton x)]
      simp
  | succ m ih =>
      intro s hs0 htrans
      let t' : Fin (m + 1) → S := fun k ↦ s k.succ
      have htrans' : ∀ k : Fin m, 0 < κ (t' k.castSucc) {t' k.succ} := by
        intro k
        simpa only [t', Fin.succ_castSucc] using htrans (Fin.succ k)
      have hIH : 0 < κ.pathKernel (t' 0) {w : ℕ → S | ∀ k : Fin (m + 1), w k = t' k} :=
        ih (t' 0) t' rfl htrans'
      let B : Set (ℕ → S) := {w : ℕ → S | ∀ k : Fin (m + 1), w k = t' k}
      have hBmeas : MeasurableSet B := measurableSet_prefix t'
      have hAeq : {w : ℕ → S | ∀ k : Fin (m + 2), w k = s k} =
          {w : ℕ → S | w 0 = x} ∩ shiftPath 1 ⁻¹' B := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, B]
        constructor
        · intro hw
          refine ⟨by simpa [hs0] using hw 0, fun k ↦ ?_⟩
          simpa [t', shiftPath] using hw (Fin.succ k)
        · rintro ⟨hw0, hwB⟩ l
          refine Fin.cases ?_ ?_ l
          · simpa [hs0] using hw0
          · intro k
            have hk := hwB k
            simpa [t', shiftPath, Fin.succ] using hk
      have hfull : ∀ᵐ w ∂κ.pathKernel x, w 0 = x := by
        have hmap0 := Kallenberg.Internal.Markov.map_eval_pathKernel κ 0 x
        have hzero : (κ.pathKernel x) {w : ℕ → S | w 0 ≠ x} = 0 := by
          have hset : {w : ℕ → S | w 0 ≠ x} = (fun w : ℕ → S ↦ w 0) ⁻¹' {x}ᶜ := rfl
          rw [hset, ← Measure.map_apply (measurable_pi_apply 0)
            (measurableSet_singleton x).compl, hmap0]
          have hpow0 : (κ ^ 0) x = Measure.dirac x := Kernel.id_apply x
          rw [hpow0]
          simp
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero] with w hw
        exact not_not.1 hw
      have hshift_pos : 0 < κ.pathKernel x (shiftPath 1 ⁻¹' B) := by
        have hpre := Kallenberg.Internal.Markov.pathKernel_shiftPath_preimage (κ := κ) x 1 hBmeas
        rw [pow_one] at hpre
        rw [hpre]
        have hsingle : (κ x) {t' 0} * κ.pathKernel (t' 0) B ≤
            ∫⁻ y, κ.pathKernel y B ∂(κ x) := by
          calc
            (κ x) {t' 0} * κ.pathKernel (t' 0) B
                = ∫⁻ y in {t' 0}, κ.pathKernel y B ∂(κ x) := by
                  rw [lintegral_singleton]
                  simp [mul_comm]
            _ ≤ ∫⁻ y, κ.pathKernel y B ∂(κ x) := setLIntegral_le_lintegral _ _
        have ht'0 : t' 0 = s 1 := rfl
        have hκpos : 0 < (κ x) {t' 0} := by
          rw [ht'0, ← hs0]
          simpa using htrans 0
        have hprod : 0 < (κ x) {t' 0} * κ.pathKernel (t' 0) B :=
          ENNReal.mul_pos hκpos.ne' hIH.ne'
        exact lt_of_lt_of_le hprod hsingle
      have hAmeas : MeasurableSet {w : ℕ → S | ∀ k : Fin (m + 2), w k = s k} :=
        measurableSet_prefix s
      rw [hAeq]
      have hAbounded : (κ.pathKernel x)
          ({w : ℕ → S | w 0 = x} ∩ shiftPath 1 ⁻¹' B) =
          (κ.pathKernel x) (shiftPath 1 ⁻¹' B) :=
        Measure.measure_inter_eq_of_ae hfull
      rw [hAbounded]
      exact hshift_pos

/-- A path of states with positive transition probabilities obtained from a positive `n`-step
transition. -/
private lemma exists_step_path {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    [Countable S] {κ : Kernel S S} [IsMarkovKernel κ] {i j : S} {n : ℕ}
    (hpos : 0 < (κ ^ n) i {j}) :
    ∃ s : Fin (n + 1) → S, s 0 = i ∧ s ⟨n, Nat.lt_succ_self n⟩ = j ∧
      ∀ k : Fin n, 0 < κ (s k.castSucc) {s k.succ} := by
  induction n generalizing i j with
  | zero =>
      have h0 : (κ ^ 0) i = Measure.dirac i := Kernel.id_apply i
      rw [h0] at hpos
      have hij : j = i := by
        by_contra hji
        have hne : i ≠ j := fun h ↦ hji h.symm
        have hzero : Measure.dirac i {j} = 0 := by
          simp [Set.indicator, hne]
        rw [hzero] at hpos
        exact lt_irrefl 0 hpos
      subst j
      refine ⟨fun _ ↦ i, rfl, rfl, ?_⟩
      intro k
      exact Fin.elim0 k
  | succ n ih =>
      have hrew : (κ ^ (n + 1)) i {j} = ∫⁻ b, κ b {j} ∂((κ ^ n) i) :=
        Kernel.pow_succ_apply_eq_lintegral κ n i (measurableSet_singleton j)
      rw [hrew, lintegral_countable'] at hpos
      have hne : (∑' b : S, κ b {j} * (κ ^ n) i {b}) ≠ 0 := ne_of_gt hpos
      have hex : ∃ b, 0 < κ b {j} * (κ ^ n) i {b} := by
        by_contra h
        have hallzero : ∀ b, κ b {j} * (κ ^ n) i {b} = 0 := by
          intro b
          by_contra hb
          exact h ⟨b, pos_iff_ne_zero.2 hb⟩
        exact hne (ENNReal.tsum_eq_zero.2 hallzero)
      obtain ⟨b, hb⟩ := hex
      have hbκ : 0 < κ b {j} := (ENNReal.mul_pos_iff.1 hb).1
      have hbpow : 0 < (κ ^ n) i {b} := (ENNReal.mul_pos_iff.1 hb).2
      obtain ⟨s', hs'0, hs'last, htrans'⟩ := ih (i := i) (j := b) hbpow
      let s : Fin (n + 2) → S := Fin.snoc s' j
      refine ⟨s, ?_, ?_, ?_⟩
      · simpa [s] using hs'0
      · dsimp [s]
        change (Fin.snoc (α := fun _ => S) s' j (Fin.last (n + 1))) = j
        rw [Fin.snoc_last]
      · intro k
        refine Fin.lastCases ?_ ?_ k
        · have hleft : s (Fin.castSucc (Fin.last n)) = b := by
            dsimp [s]
            rw [Fin.snoc_castSucc]
            rw [show Fin.last n = ⟨n, Nat.lt_succ_self n⟩ from rfl]
            exact hs'last
          have hright : s ((Fin.last n).succ) = j := by
            dsimp [s]
            rw [Fin.snoc_last]
          rw [hleft, hright]
          exact hbκ
        · intro k0
          have hleft : s (Fin.castSucc (Fin.castSucc k0)) = s' (Fin.castSucc k0) := by
            dsimp [s]
            rw [Fin.snoc_castSucc]
          have hright : s ((Fin.castSucc k0).succ) = s' (k0.succ) := by
            dsimp [s]
            rw [Fin.succ_castSucc, Fin.snoc_castSucc]
          rw [hleft, hright]
          exact htrans' k0

/-- A positive state path with positive transition probabilities gives a positive `n`-step
transition. -/
private lemma pow_pos_of_step_path {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    {κ : Kernel S S} [IsMarkovKernel κ] {i j : S} {n : ℕ} (s : Fin (n + 1) → S)
    (hs0 : s 0 = i) (hsn : s ⟨n, Nat.lt_succ_self n⟩ = j)
    (htrans : ∀ k : Fin n, 0 < κ (s k.castSucc) {s k.succ}) :
    0 < (κ ^ n) i {j} := by
  have hpre := pathKernel_prefix_pos i n s hs0 htrans
  have hsub : {w : ℕ → S | ∀ k : Fin (n + 1), w k = s k} ⊆
      (fun w : ℕ → S ↦ w n) ⁻¹' {j} := by
    intro w hw
    have h := hw ⟨n, Nat.lt_succ_self n⟩
    simpa [hsn] using h
  have hpos : 0 < κ.pathKernel i ((fun w : ℕ → S ↦ w n) ⁻¹' {j}) :=
    lt_of_lt_of_le hpre (measure_mono hsub)
  rw [← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton j),
    Kallenberg.Internal.Markov.map_eval_pathKernel κ n i] at hpos
  exact hpos

/-- A positive `n`-step transition with `n` minimal yields a state path whose non-terminal states
have positive finite rate. -/
private lemma exists_rate_path {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    [Countable S] {α : Kernel S S} (hfin : α.IsPointwiseFinite)
    {i j : S} {n : ℕ} (hij : i ≠ j)
    (hpos : 0 < (α.jumpKernel ^ n) i {j})
    (hmin : ∀ m, 1 ≤ m → m < n → (α.jumpKernel ^ m) i {j} = 0) :
    ∃ s : Fin (n + 1) → S, s 0 = i ∧ s ⟨n, Nat.lt_succ_self n⟩ = j ∧
      ∀ k : Fin n, 0 < α (s k.castSucc) Set.univ ∧
        α (s k.castSucc) Set.univ < ∞ ∧
        0 < α.jumpKernel (s k.castSucc) {s k.succ} := by
  obtain ⟨s, hs0, hsn, htrans⟩ := exists_step_path (κ := α.jumpKernel) hpos
  -- No non-terminal state is `j`.
  have hnotj : ∀ k : Fin n, s k.castSucc ≠ j := by
    intro k hkj
    rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
    · have hk : k.castSucc = 0 := by
        apply Fin.ext
        exact hk0
      rw [hk, hs0] at hkj
      exact hij hkj
    · let s' : Fin (k.val + 1) → S := fun r ↦ s ⟨r.val, by omega⟩
      have hs'0 : s' 0 = i := by simpa [s'] using hs0
      have hs'last : s' ⟨k.val, Nat.lt_succ_self k.val⟩ = j := by
        dsimp [s']
        have hklt : k.val < n := k.isLt
        have hidx : (⟨k.val, by omega⟩ : Fin (n + 1)) = k.castSucc := by
          apply Fin.ext
          rfl
        rw [hidx]
        exact hkj
      have htrans' : ∀ r : Fin k.val, 0 < α.jumpKernel (s' r.castSucc) {s' r.succ} := by
        intro r
        have hr : r.val < n := by omega
        simpa [s', Fin.castSucc, Fin.succ] using htrans ⟨r.val, hr⟩
      have hpow := pow_pos_of_step_path (κ := α.jumpKernel) s' hs'0 hs'last htrans'
      have hzero := hmin k.val hkpos (by omega)
      rw [hzero] at hpow
      exact lt_irrefl 0 hpow
  refine ⟨s, hs0, hsn, fun k ↦ ?_⟩
  have hκpos : 0 < α.jumpKernel (s k.castSucc) {s k.succ} := htrans k
  have hrate_pos : 0 < α (s k.castSucc) Set.univ := by
    by_contra hnot
    have hc0 : α (s k.castSucc) Set.univ = 0 := le_antisymm (not_lt.1 hnot) bot_le
    have hdirac : α.jumpKernel (s k.castSucc) = Measure.dirac (s k.castSucc) := by
      unfold Kernel.jumpKernel
      simp [hc0]
    -- From the absorbing state, all later states are constant equal to `s k`.
    have hconst : ∀ r, k.val ≤ r → ∀ (hr : r ≤ n),
        s ⟨r, Nat.lt_succ_of_le hr⟩ = s k.castSucc := by
      intro r hrk
      induction r, hrk using Nat.le_induction with
      | base =>
          intro _
          rfl
      | succ r hr ih =>
          intro hrn
          have hprev : s ⟨r, Nat.lt_succ_of_le (by omega)⟩ = s k.castSucc := ih (by omega)
          have hcr : α (s ⟨r, Nat.lt_succ_of_le (by omega)⟩) Set.univ = 0 := by
            rw [hprev, hc0]
          have hdirac_r : α.jumpKernel (s ⟨r, Nat.lt_succ_of_le (by omega)⟩) =
              Measure.dirac (s ⟨r, Nat.lt_succ_of_le (by omega)⟩) := by
            unfold Kernel.jumpKernel
            simp [hcr]
          have htr : 0 < α.jumpKernel (s ⟨r, Nat.lt_succ_of_le (by omega)⟩)
              {s ⟨r + 1, Nat.lt_succ_of_le hrn⟩} := by
            have hrn' : r < n := by omega
            simpa [Fin.castSucc, Fin.succ] using htrans ⟨r, hrn'⟩
          have heq : s ⟨r + 1, Nat.lt_succ_of_le hrn⟩ = s ⟨r, Nat.lt_succ_of_le (by omega)⟩ := by
            rw [hdirac_r] at htr
            by_contra hne
            have hne' : s ⟨r, Nat.lt_succ_of_le (by omega)⟩ ≠
                s ⟨r + 1, Nat.lt_succ_of_le hrn⟩ := fun h ↦ hne h.symm
            have hzero : Measure.dirac (s ⟨r, Nat.lt_succ_of_le (by omega)⟩)
                {s ⟨r + 1, Nat.lt_succ_of_le hrn⟩} = 0 := by
              simp [Set.indicator, Set.mem_singleton_iff, hne']
            rw [hzero] at htr
            exact lt_irrefl 0 htr
          rw [heq, hprev]
    have hkn : s ⟨n, Nat.lt_succ_self n⟩ = s k.castSucc :=
      hconst n (by omega) le_rfl
    have hsj : s k.castSucc = j := by
      rw [← hkn, hsn]
    exact hnotj k hsj
  have hrate_lt : α (s k.castSucc) Set.univ < ∞ := by
    have hk := hfin (s k.castSucc)
    simpa using hk
  exact ⟨hrate_pos, hrate_lt, hκpos⟩

/-- The exponential law with mean `1` gives positive mass to `(0, b]` for `b > 0`. -/
private lemma expMeasure_one_Ioc_pos {b : ℝ} (hb : 0 < b) :
    0 < expMeasure 1 (Set.Ioc (0 : ℝ) b) := by
  have hmeasure : expMeasure 1 (Set.Ioc (0 : ℝ) b) =
      ENNReal.ofReal (cdf (expMeasure 1) b - cdf (expMeasure 1) 0) := by
    have h := (cdf (expMeasure 1)).measure_Ioc 0 b
    rwa [measure_cdf] at h
  have hcdf_b : cdf (expMeasure 1) b = 1 - Real.exp (-b) := by
    simpa [hb.le] using cdf_expMeasure_eq one_pos b
  have hcdf_0 : cdf (expMeasure 1) 0 = 0 := by
    simpa using cdf_expMeasure_eq one_pos 0
  rw [hmeasure, hcdf_b, hcdf_0]
  refine ENNReal.ofReal_pos.2 ?_
  have hlt : Real.exp (-b) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  linarith

/-- Under the extension of `P_i` by an embedded chain, the chain starts at `i`. -/
private lemma map_Y_zero_of_isEmbeddedChain {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hQ : IsPureJumpFamily μ Q) {i : S} {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {π : Ω' → PureJumpPath S}
    (hπ : MeasurePreserving π P' (Q i)) {Y : ℕ → Ω' → S} {γ : ℕ → Ω' → ℝ}
    (hY : IsEmbeddedChain (fun t ω' ↦ (π ω').1 t) α Y γ P') :
    P'.map (Y 0) = Measure.dirac i := by
  have hX0_ae : ∀ᵐ ω' ∂P', (π ω').1 0 = i := by
    have hmapcomp : P'.map (fun ω' ↦ (π ω').1 0) = Measure.dirac i := by
      calc
        P'.map (fun ω' ↦ (π ω').1 0)
            = (P'.map π).map (fun y : PureJumpPath S ↦ y.1 0) := by
              exact (Measure.map_map (measurable_pureJumpPath_apply 0) hπ.measurable).symm
        _ = (Q i).map (fun y : PureJumpPath S ↦ y.1 0) := by rw [hπ.map_eq]
        _ = Measure.dirac i := map_apply_zero_of_isPureJumpFamily hQ i
    have hzero : P' {ω' | (π ω').1 0 ≠ i} = 0 := by
      have hset : {ω' | (π ω').1 0 ≠ i} =
          (fun ω' ↦ (π ω').1 0) ⁻¹' {i}ᶜ := rfl
      have hmeas : Measurable fun ω' ↦ (π ω').1 0 :=
        (measurable_pureJumpPath_apply 0).comp hπ.measurable
      rw [hset, ← Measure.map_apply hmeas (measurableSet_singleton i).compl, hmapcomp]
      simp
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero] with ω' hω'
    exact not_not.1 hω'
  have hY0_ae : ∀ᵐ ω' ∂P', Y 0 ω' = (π ω').1 0 := by
    filter_upwards [hY.eq_chain] with ω' hω'
    have hlt : (0 : WithTop ℝ≥0) < jumpTime (fun t ↦ (π ω').1 t) 1 := by
      simpa [jumpTime_one] using lt_nextJump (π ω').2 0
    exact (hω' 0 0 (by simp) hlt).symm
  have hconst : (fun ω' ↦ Y 0 ω') =ᵐ[P'] fun _ ↦ i := by
    filter_upwards [hY0_ae, hX0_ae] with ω' h1 h2
    rw [h1, h2]
  calc
    P'.map (Y 0) = P'.map (fun _ ↦ i) := Measure.map_congr hconst
    _ = Measure.dirac i := by simp

/-- Under the extension of `P_i` by an embedded chain, the law of the whole embedded chain is
`κ.pathKernel i`. -/
private lemma map_Y_seq_of_isEmbeddedChain {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hQ : IsPureJumpFamily μ Q) {i : S} {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {π : Ω' → PureJumpPath S}
    (hπ : MeasurePreserving π P' (Q i)) {Y : ℕ → Ω' → S} {γ : ℕ → Ω' → ℝ}
    (hY : IsEmbeddedChain (fun t ω' ↦ (π ω').1 t) α Y γ P') :
    P'.map (fun ω' n ↦ Y n ω') = α.jumpKernel.pathKernel i := by
  have hY0 := map_Y_zero_of_isEmbeddedChain hQ hπ hY
  have h := Kallenberg.Internal.Markov.map_path_eq_bind_pathKernel hY.isChainWithClocks.chain
  calc
    P'.map (fun ω' n ↦ Y n ω') = (P'.map (Y 0)).bind α.jumpKernel.pathKernel := h
    _ = (Measure.dirac i).bind α.jumpKernel.pathKernel := by rw [hY0]
    _ = α.jumpKernel.pathKernel i := by rw [Measure.dirac_bind (Kernel.measurable _)]

/-- Comparison of a finite time with a jump time through `timeToENNReal`. -/
private lemma lt_of_lt_timeToENNReal {t : ℝ≥0} {τ : WithTop ℝ≥0}
    (h : (t : ℝ≥0∞) < timeToENNReal τ) : (t : WithTop ℝ≥0) < τ := by
  cases τ with
  | top => exact WithTop.coe_lt_top t
  | coe s => exact WithTop.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 h)

/-- A jump time whose image in `[0, ∞]` is strictly below a finite time is finite and below it. -/
private lemma exists_coe_of_timeToENNReal_lt {t : ℝ≥0} {τ : WithTop ℝ≥0}
    (h : timeToENNReal τ < (t : ℝ≥0∞)) : ∃ s : ℝ≥0, τ = s ∧ s < t := by
  cases τ with
  | top => simp [timeToENNReal] at h
  | coe s => exact ⟨s, rfl, ENNReal.coe_lt_coe.1 h⟩

/-- A finite product of positive extended nonnegative reals is positive. -/
private lemma prod_pos_of_pos {ι : Type*} [DecidableEq ι] (F : Finset ι) (f : ι → ℝ≥0∞) :
    (∀ k ∈ F, 0 < f k) → 0 < ∏ k ∈ F, f k := by
  induction F using Finset.induction_on with
  | empty =>
      intro _
      simp
  | insert a s ha ih =>
      intro hf
      rw [Finset.prod_insert ha]
      exact ENNReal.mul_pos (hf a (Finset.mem_insert_self a s)).ne'
        (ih (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))).ne'

/-- A finite box of independent exponential variables has positive probability. -/
private lemma iIndepFun_clock_box_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : ℕ → Ω → ℝ}
    (hγlaw : ∀ n, HasLaw (γ n) (expMeasure 1) P) (hind : iIndepFun γ P)
    (F : Finset ℕ) (I : ℕ → Set ℝ) (hIm : ∀ k, MeasurableSet (I k))
    (hIpos : ∀ k ∈ F, 0 < expMeasure 1 (I k)) :
    0 < P {ω | ∀ k ∈ F, γ k ω ∈ I k} := by
  have hset : {ω | ∀ k ∈ F, γ k ω ∈ I k} = ⋂ k ∈ F, γ k ⁻¹' I k := by
    ext ω
    simp
  rw [hset, hind.measure_inter_preimage_eq_mul F (sets := I) (fun k _ ↦ hIm k)]
  refine prod_pos_of_pos F _ fun k hk ↦ ?_
  change 0 < P {ω | I k (γ k ω)}
  rw [(hγlaw k).measure_eq (hIm k)]
  exact hIpos k hk

/-- A positive embedded-chain path from `i` to `j` gives positive transition probabilities at every
positive time. -/
private lemma transition_pos_of_pow_pos {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    {α : Kernel S S} (hQ : IsPureJumpFamily μ Q) (hα : HasRateKernel μ α)
    {i j : S} {n : ℕ} (hn : 1 ≤ n) (hpos : 0 < (α.jumpKernel ^ n) i {j})
    {t : ℝ≥0} (ht : 0 < t) : 0 < μ t i {j} := by
  classical
  by_cases hij : i = j
  · subst j
    exact transition_self_pos hQ t i
  have hpropsα := HasRateKernel_properties hα
  have hfin : α.IsPointwiseFinite := hpropsα.1
  have hex : ∃ m, 1 ≤ m ∧ 0 < (α.jumpKernel ^ m) i {j} := ⟨n, hn, hpos⟩
  let m0 := Nat.find hex
  have hm0 : 1 ≤ m0 ∧ 0 < (α.jumpKernel ^ m0) i {j} := Nat.find_spec hex
  have hmin : ∀ k, 1 ≤ k → k < m0 → (α.jumpKernel ^ k) i {j} = 0 := by
    intro k hk1 hklt
    have hnot := Nat.find_min hex hklt
    exact le_antisymm (not_lt.1 fun hkpos ↦ hnot ⟨hk1, hkpos⟩) bot_le
  obtain ⟨s, hs0, hslast, hsprops⟩ := exists_rate_path hfin hij hm0.2 hmin
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have hXk := hasTransitionKernels_pureJumpPath_chains hQ i
  have hj : ∀ᵐ y ∂Q i, IsPureJumpPath fun τ ↦ y.1 τ :=
    Filter.Eventually.of_forall fun y ↦ y.2
  obtain ⟨Ω', mΩ', P', π, Y, γ, hP'prob, hπ, _hπsurj, hY⟩ :=
    exists_isEmbeddedChain hα hXk hj
  have : IsProbabilityMeasure P' := hP'prob
  have hY0 := map_Y_zero_of_isEmbeddedChain hQ hπ hY
  have hκlaw := map_Y_seq_of_isEmbeddedChain hQ hπ hY
  have hpref_pos : 0 < P' {ω' | ∀ k : Fin (m0 + 1), Y k ω' = s k} := by
    have hseteq : {ω' | ∀ k : Fin (m0 + 1), Y k ω' = s k} =
        (fun ω' n ↦ Y n ω') ⁻¹' {w : ℕ → S | ∀ k : Fin (m0 + 1), w k = s k} := rfl
    rw [hseteq, ← Measure.map_apply
      (measurable_pi_iff.2 hY.isChainWithClocks.measurable_chain) (measurableSet_prefix s), hκlaw]
    exact pathKernel_prefix_pos i m0 s hs0 (fun k ↦ (hsprops k).2.2)
  -- Clock boxes
  let c : S → ℝ≥0∞ := fun x ↦ α x Set.univ
  let thresh : ℝ :=
    if c (s ⟨m0, Nat.lt_succ_self m0⟩) = 0 then 0
    else (c (s ⟨m0, Nat.lt_succ_self m0⟩)).toReal * ((t : ℝ) + 1)
  let I : ℕ → Set ℝ := fun k ↦
    if hk : k < m0 then
      Set.Ioc (0 : ℝ) ((t : ℝ) * (c (s ⟨k, Nat.lt_succ_of_lt hk⟩)).toReal / (2 * (m0 : ℝ)))
    else
      Set.Ioi thresh
  let F : Finset ℕ := Finset.range (m0 + 1)
  have hIm : ∀ k, MeasurableSet (I k) := by
    intro k
    dsimp [I]
    split_ifs
    · exact measurableSet_Ioc
    · exact measurableSet_Ioi
  have hIpos : ∀ k ∈ F, 0 < expMeasure 1 (I k) := by
    intro k hkF
    dsimp [I]
    split_ifs with hk
    · have hcpos0 : 0 < c (s ⟨k, Nat.lt_succ_of_lt hk⟩) := (hsprops ⟨k, hk⟩).1
      have hclt0 : c (s ⟨k, Nat.lt_succ_of_lt hk⟩) < ∞ := (hsprops ⟨k, hk⟩).2.1
      have hcpos : 0 < (c (s ⟨k, Nat.lt_succ_of_lt hk⟩)).toReal :=
        ENNReal.toReal_pos hcpos0.ne' hclt0.ne
      have htpos : 0 < (t : ℝ) := by exact_mod_cast ht
      have hm0pos : 0 < (m0 : ℝ) := by exact_mod_cast hm0.1
      have hbound : 0 < (t : ℝ) * (c (s ⟨k, Nat.lt_succ_of_lt hk⟩)).toReal / (2 * (m0 : ℝ)) := by
        positivity
      exact expMeasure_one_Ioc_pos hbound
    · exact expMeasure_Ioi_pos one_pos thresh
  have hBγ_pos0 : 0 < P' {ω' | ∀ k ∈ F, γ k ω' ∈ I k} :=
    iIndepFun_clock_box_pos hY.isChainWithClocks.hasLaw_clock hY.isChainWithClocks.iIndepFun_clock
      F I hIm hIpos
  let Cγ : Set (ℕ → ℝ) := {g | ∀ k ∈ F, g k ∈ I k}
  let CY : Set (ℕ → S) := {w | ∀ k : Fin (m0 + 1), w k = s k}
  have hCγmeas : MeasurableSet Cγ := by
    have hset : Cγ = ⋂ k ∈ F, (fun g : ℕ → ℝ ↦ g k) ⁻¹' I k := by
      ext g; simp [Cγ]
    rw [hset]
    exact Finset.measurableSet_biInter F fun k _ ↦ (measurable_pi_apply k) (hIm k)
  have hCYmeas : MeasurableSet CY := measurableSet_prefix s
  let G : Set Ω' := (fun ω' n ↦ γ n ω') ⁻¹' Cγ ∩ (fun ω' n ↦ Y n ω') ⁻¹' CY
  have hG_pos : 0 < P' G := by
    have hind := hY.isChainWithClocks.indepFun.measure_inter_preimage_eq_mul
      Cγ CY hCγmeas hCYmeas
    have hG : G = (fun ω' n ↦ γ n ω') ⁻¹' Cγ ∩ (fun ω' n ↦ Y n ω') ⁻¹' CY := rfl
    rw [hG, hind]
    have h1 : 0 < P' ((fun ω' n ↦ γ n ω') ⁻¹' Cγ) := by
      convert hBγ_pos0 using 2
      ext ω'; simp [Cγ]
    have h2 : 0 < P' ((fun ω' n ↦ Y n ω') ⁻¹' CY) := by
      convert hpref_pos using 2
      ext ω'; simp [CY]
    exact ENNReal.mul_pos h1.ne' h2.ne'
  -- The good event on which the clock bounds hold.
  let E : Set Ω' :=
    {ω' | (∀ (m : ℕ) (τ : ℝ≥0), jumpTime (fun u ↦ (π ω').1 u) m ≤ τ →
        τ < jumpTime (fun u ↦ (π ω').1 u) (m + 1) → (π ω').1 τ = Y m ω') ∧
      (∀ m, timeToENNReal (jumpTime (fun u ↦ (π ω').1 u) m) =
        holdingSum α (fun k ↦ Y k ω') (fun k ↦ γ k ω') m)}
  have hEae : ∀ᵐ ω' ∂P', ω' ∈ E := by
    filter_upwards [hY.eq_chain, hY.jumpTime_eq] with ω' h1 h2
    exact ⟨h1, h2⟩
  have hterm_le : ∀ (ω' : Ω') (hω' : ω' ∈ G) (k : ℕ) (hk : k < m0),
      ENNReal.ofReal (γ k ω') / c (Y k ω') ≤
        ENNReal.ofReal ((t : ℝ) / (2 * (m0 : ℝ))) := by
    intro ω' hω' k hk
    have hγbox : ∀ r ∈ F, γ r ω' ∈ I r := hω'.1
    have hYprefix : ∀ r : Fin (m0 + 1), Y r ω' = s r := by
      intro r
      exact hω'.2 r
    have hmem : γ k ω' ∈ I k := hγbox k (Finset.mem_range.2 (Nat.lt_succ_of_lt hk))
    have hIeq : I k = Set.Ioc (0 : ℝ)
        ((t : ℝ) * (c (s ⟨k, Nat.lt_succ_of_lt hk⟩)).toReal / (2 * (m0 : ℝ))) := by
      dsimp [I]; exact dite_eq_left hk
    rw [hIeq] at hmem
    have hcpos0 : 0 < c (s ⟨k, Nat.lt_succ_of_lt hk⟩) := (hsprops ⟨k, hk⟩).1
    have hclt0 : c (s ⟨k, Nat.lt_succ_of_lt hk⟩) < ∞ := (hsprops ⟨k, hk⟩).2.1
    have hcpos : 0 < (c (s ⟨k, Nat.lt_succ_of_lt hk⟩)).toReal :=
      ENNReal.toReal_pos hcpos0.ne' hclt0.ne
    have hYk : Y k ω' = s ⟨k, Nat.lt_succ_of_lt hk⟩ :=
      hYprefix ⟨k, Nat.lt_succ_of_lt hk⟩
    have hc_eq : c (Y k ω') = ENNReal.ofReal (c (s ⟨k, Nat.lt_succ_of_lt hk⟩)).toReal := by
      rw [hYk]
      exact (ENNReal.ofReal_toReal hclt0.ne).symm
    rw [hc_eq, ← ENNReal.ofReal_div_of_pos hcpos]
    apply ENNReal.ofReal_le_ofReal
    have hdiv_le : γ k ω' / (c (s ⟨k, Nat.lt_succ_of_lt hk⟩)).toReal ≤
        (t : ℝ) / (2 * (m0 : ℝ)) := by
      calc
        γ k ω' / (c (s ⟨k, Nat.lt_succ_of_lt hk⟩)).toReal
            ≤ ((t : ℝ) * (c (s ⟨k, Nat.lt_succ_of_lt hk⟩)).toReal / (2 * (m0 : ℝ))) /
                (c (s ⟨k, Nat.lt_succ_of_lt hk⟩)).toReal :=
              div_le_div_of_nonneg_right hmem.2 hcpos.le
        _ = (t : ℝ) / (2 * (m0 : ℝ)) := by field_simp [hcpos.ne']
    exact hdiv_le
  have hsum_lt : ∀ (ω' : Ω') (hω' : ω' ∈ G),
      holdingSum α (fun k ↦ Y k ω') (fun k ↦ γ k ω') m0 < (t : ℝ≥0∞) := by
    intro ω' hω'
    have hsum_le : holdingSum α (fun k ↦ Y k ω') (fun k ↦ γ k ω') m0 ≤
        ∑ k ∈ Finset.range m0, ENNReal.ofReal ((t : ℝ) / (2 * (m0 : ℝ))) := by
      unfold holdingSum
      refine Finset.sum_le_sum fun k hk ↦ ?_
      exact hterm_le ω' hω' k (Finset.mem_range.1 hk)
    have hsum_eq : ∑ k ∈ Finset.range m0, ENNReal.ofReal ((t : ℝ) / (2 * (m0 : ℝ))) =
        ENNReal.ofReal ((t : ℝ) / 2) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hm0r : (m0 : ℝ) ≠ 0 := by exact_mod_cast (show m0 ≠ 0 by omega)
      field_simp [hm0r]
    have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    calc
      holdingSum α (fun k ↦ Y k ω') (fun k ↦ γ k ω') m0
          ≤ ENNReal.ofReal ((t : ℝ) / 2) := hsum_le.trans_eq hsum_eq
      _ < ENNReal.ofReal (t : ℝ) := by
            rw [ENNReal.ofReal_lt_ofReal_iff htpos]
            linarith
      _ = (t : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  have hterm_gt : ∀ (ω' : Ω') (hω' : ω' ∈ G),
      (t : ℝ≥0∞) < ENNReal.ofReal (γ m0 ω') / c (Y m0 ω') := by
    intro ω' hω'
    have hγbox : ∀ r ∈ F, γ r ω' ∈ I r := hω'.1
    have hYprefix : ∀ r : Fin (m0 + 1), Y r ω' = s r := fun r ↦ hω'.2 r
    have hmem : γ m0 ω' ∈ I m0 := hγbox m0 (Finset.mem_range.2 (Nat.lt_succ_self m0))
    have hIeq : I m0 = Set.Ioi thresh := by
      dsimp [I]; exact dite_eq_right (lt_irrefl m0)
    rw [hIeq] at hmem
    have hYm0 : Y m0 ω' = s ⟨m0, Nat.lt_succ_self m0⟩ :=
      hYprefix ⟨m0, Nat.lt_succ_self m0⟩
    rw [hYm0]
    by_cases hc0 : c (s ⟨m0, Nat.lt_succ_self m0⟩) = 0
    · have hthresh : thresh = 0 := by dsimp [thresh]; exact ite_eq_left hc0
      rw [hthresh] at hmem
      have hγpos : 0 < γ m0 ω' := by
        have h := hmem
        exact h
      have hofpos : 0 < ENNReal.ofReal (γ m0 ω') := ENNReal.ofReal_pos.2 hγpos
      rw [hc0, ENNReal.div_zero hofpos.ne']
      exact ENNReal.coe_lt_top
    · have hclt : c (s ⟨m0, Nat.lt_succ_self m0⟩) < ∞ := by
        have h := hfin (s ⟨m0, Nat.lt_succ_self m0⟩)
        simpa using h
      have hcpos0 : 0 < c (s ⟨m0, Nat.lt_succ_self m0⟩) :=
        lt_of_le_of_ne bot_le (Ne.symm hc0)
      have hcpos : 0 < (c (s ⟨m0, Nat.lt_succ_self m0⟩)).toReal :=
        ENNReal.toReal_pos hcpos0.ne' hclt.ne
      have hthresh : thresh =
          (c (s ⟨m0, Nat.lt_succ_self m0⟩)).toReal * ((t : ℝ) + 1) := by
        dsimp [thresh]; exact ite_eq_right hc0
      rw [hthresh] at hmem
      have hγbig : (c (s ⟨m0, Nat.lt_succ_self m0⟩)).toReal * ((t : ℝ) + 1) < γ m0 ω' :=
        hmem
      have hγpos : 0 < γ m0 ω' := by nlinarith [show (0:ℝ) < (t:ℝ) by exact_mod_cast ht, hcpos]
      rw [← ENNReal.ofReal_toReal hclt.ne, ← ENNReal.ofReal_div_of_pos hcpos]
      have hdiv : (t : ℝ) < γ m0 ω' / (c (s ⟨m0, Nat.lt_succ_self m0⟩)).toReal := by
        rw [lt_div_iff₀ hcpos]
        nlinarith
      have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
      rw [← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_lt_ofReal_iff (div_pos hγpos hcpos)]
      exact hdiv
  have hsub : G ∩ E ⊆ {ω' | (π ω').1 t = j} := by
    rintro ω' ⟨hG, hEq, hjump⟩
    have hsum_m_lt := hsum_lt ω' hG
    have hsum_succ_gt : (t : ℝ≥0∞) <
        holdingSum α (fun k ↦ Y k ω') (fun k ↦ γ k ω') (m0 + 1) := by
      rw [holdingSum, Finset.sum_range_succ]
      have hterm := hterm_gt ω' hG
      exact lt_of_lt_of_le hterm
        (le_add_left (a := ENNReal.ofReal (γ m0 ω') / c (Y m0 ω'))
          (b := holdingSum α (fun k ↦ Y k ω') (fun k ↦ γ k ω') m0)
          (c := ENNReal.ofReal (γ m0 ω') / c (Y m0 ω')) le_rfl)
    have hτm := exists_coe_of_timeToENNReal_lt (t := t)
      (τ := jumpTime (fun u ↦ (π ω').1 u) m0) (by rw [hjump m0]; exact hsum_m_lt)
    obtain ⟨tm, htm, htm_lt⟩ := hτm
    have hτsucc_gt : (t : WithTop ℝ≥0) < jumpTime (fun u ↦ (π ω').1 u) (m0 + 1) := by
      apply lt_of_lt_timeToENNReal
      rw [hjump (m0 + 1)]
      exact hsum_succ_gt
    have hτm_le : jumpTime (fun u ↦ (π ω').1 u) m0 ≤ (t : WithTop ℝ≥0) := by
      rw [htm]
      exact WithTop.coe_le_coe.2 htm_lt.le
    have hXt := hEq m0 t hτm_le hτsucc_gt
    have hYm0 : Y m0 ω' = s ⟨m0, Nat.lt_succ_self m0⟩ := hG.2 ⟨m0, Nat.lt_succ_self m0⟩
    change (π ω').1 t = j
    rw [hXt, hYm0, hslast]
  have hXpos : 0 < P' {ω' | (π ω').1 t = j} := by
    have hGeq : P' (G ∩ E) = P' G := by
      have := Measure.measure_inter_eq_of_ae (μ := P') (s := G) hEae
      rwa [Set.inter_comm]
    exact lt_of_lt_of_le (by rwa [hGeq]) (measure_mono hsub)
  have hμmeas : μ t i {j} = (Q i) {y : PureJumpPath S | y.1 t = j} := by
    conv_lhs => rw [← map_eval_eq_mu hQ i t]
    rw [Measure.map_apply (measurable_pureJumpPath_apply t) (measurableSet_singleton j)]
    rfl
  rw [hμmeas]
  have hsetmeas : MeasurableSet {y : PureJumpPath S | y.1 t = j} :=
    (measurable_pureJumpPath_apply t) (measurableSet_singleton j)
  have hpre_eq := hπ.measure_preimage hsetmeas.nullMeasurableSet
  rw [← hpre_eq]
  exact hXpos

/-- A positive transition probability at a positive time implies that the embedded chain can reach
the target state (or the starting state is the target). -/
private lemma exists_pow_pos_of_transition_pos {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    {α : Kernel S S} (hQ : IsPureJumpFamily μ Q) (hα : HasRateKernel μ α)
    {i j : S} {t : ℝ≥0} (hpos : 0 < μ t i {j}) :
    i = j ∨ ∃ n, 1 ≤ n ∧ 0 < (α.jumpKernel ^ n) i {j} := by
  classical
  by_cases hij : i = j
  · exact Or.inl hij
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have hXk := hasTransitionKernels_pureJumpPath_chains hQ i
  have hj : ∀ᵐ y ∂Q i, IsPureJumpPath fun τ ↦ y.1 τ :=
    Filter.Eventually.of_forall fun y ↦ y.2
  obtain ⟨Ω', mΩ', P', π, Y, γ, hP'prob, hπ, _hπsurj, hY⟩ :=
    exists_isEmbeddedChain hα hXk hj
  have : IsProbabilityMeasure P' := hP'prob
  have hκlaw := map_Y_seq_of_isEmbeddedChain hQ hπ hY
  have hμmeas : μ t i {j} = (Q i) {y : PureJumpPath S | y.1 t = j} := by
    conv_lhs => rw [← map_eval_eq_mu hQ i t]
    rw [Measure.map_apply (measurable_pureJumpPath_apply t) (measurableSet_singleton j)]
    rfl
  have hsetmeas : MeasurableSet {y : PureJumpPath S | y.1 t = j} :=
    (measurable_pureJumpPath_apply t) (measurableSet_singleton j)
  have hQpos : 0 < (Q i) {y : PureJumpPath S | y.1 t = j} := by
    rw [← hμmeas]
    exact hpos
  have hXpos : 0 < P' {ω' | (π ω').1 t = j} := by
    have hpre := hπ.measure_preimage hsetmeas.nullMeasurableSet
    change 0 < P' (π ⁻¹' {y : PureJumpPath S | y.1 t = j})
    rw [hpre]
    exact hQpos
  let E : Set Ω' :=
    {ω' | (π ω').1 t = j ∧
      ∀ (m : ℕ) (τ : ℝ≥0), jumpTime (fun u ↦ (π ω').1 u) m ≤ τ →
        τ < jumpTime (fun u ↦ (π ω').1 u) (m + 1) → (π ω').1 τ = Y m ω'}
  have hEeq : P' E = P' {ω' | (π ω').1 t = j} := by
    have hEqae : ∀ᵐ ω' ∂P', ∀ (m : ℕ) (τ : ℝ≥0),
        jumpTime (fun u ↦ (π ω').1 u) m ≤ τ →
        τ < jumpTime (fun u ↦ (π ω').1 u) (m + 1) → (π ω').1 τ = Y m ω' := hY.eq_chain
    have h := Measure.measure_inter_eq_of_ae (μ := P') (s := {ω' | (π ω').1 t = j}) hEqae
    -- h : P' ({eq_chain} ∩ {Xt=j}) = P' {Xt=j}
    have hseteq : E = ({ω' | (π ω').1 t = j} ∩
        {ω' | ∀ (m : ℕ) (τ : ℝ≥0), jumpTime (fun u ↦ (π ω').1 u) m ≤ τ →
          τ < jumpTime (fun u ↦ (π ω').1 u) (m + 1) → (π ω').1 τ = Y m ω'}) := by
      ext ω'; simp [E, and_comm]
    rw [hseteq, Set.inter_comm]
    exact h
  have hEpos : 0 < P' E := by rwa [hEeq]
  have hEsub : E ⊆ ⋃ n : ℕ, {ω' | Y n ω' = j} := by
    intro ω' ⟨hXt, heq⟩
    obtain ⟨n, hle, hlt⟩ := (isPureJumpPath_iff_exists_jumpTime).1 (π ω').2 t
    have hY : Y n ω' = j := by
      have := heq n t hle hlt
      rw [← this, hXt]
    exact Set.mem_iUnion.2 ⟨n, hY⟩
  have hunion_pos : 0 < P' (⋃ n : ℕ, {ω' | Y n ω' = j}) :=
    lt_of_lt_of_le hEpos (measure_mono hEsub)
  have hexn : ∃ n : ℕ, 0 < P' {ω' | Y n ω' = j} := by
    by_contra h
    have hall : ∀ n : ℕ, P' {ω' | Y n ω' = j} = 0 := by
      intro n
      by_contra hne
      exact h ⟨n, pos_iff_ne_zero.2 hne⟩
    have hmeas : ∀ n : ℕ, MeasurableSet {ω' | Y n ω' = j} := fun n ↦
      (hY.isChainWithClocks.measurable_chain n) (measurableSet_singleton j)
    have hzero : P' (⋃ n : ℕ, {ω' | Y n ω' = j}) = 0 :=
      measure_iUnion_null hall
    exact lt_irrefl 0 (hzero ▸ hunion_pos)
  obtain ⟨n, hnpos⟩ := hexn
  have hpowpos : 0 < (α.jumpKernel ^ n) i {j} := by
    have hmap : P'.map (fun ω' m ↦ Y m ω') = α.jumpKernel.pathKernel i := hκlaw
    have hmeas_seq : Measurable fun ω' m ↦ Y m ω' :=
      measurable_pi_iff.2 hY.isChainWithClocks.measurable_chain
    have hset : {ω' | Y n ω' = j} =
        (fun ω' m ↦ Y m ω') ⁻¹' ((fun w : ℕ → S ↦ w n) ⁻¹' {j}) := rfl
    rw [hset, ← Measure.map_apply hmeas_seq
      (measurable_pi_apply n (measurableSet_singleton j)), hmap] at hnpos
    have hpow_eq : (α.jumpKernel.pathKernel i) ((fun w : ℕ → S ↦ w n) ⁻¹' {j}) =
        (α.jumpKernel ^ n) i {j} := by
      rw [← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton j),
        Kallenberg.Internal.Markov.map_eval_pathKernel]
    rwa [hpow_eq] at hnpos
  have hn1 : 1 ≤ n := by
    by_contra hn
    have h0 : n = 0 := by omega
    subst h0
    have hpow0 : (α.jumpKernel ^ 0) i = Measure.dirac i := Kernel.id_apply i
    rw [hpow0] at hpowpos
    have hzero : Measure.dirac i {j} = 0 := by
      simp [Set.indicator, hij]
    rw [hzero] at hpowpos
    exact lt_irrefl 0 hpowpos
  exact Or.inr ⟨n, hn1, hpowpos⟩

/-- [kallenberg2021], Lemma 13.11: for a continuous-time Markov chain with transition functions
`p^t_{ij} = μ_t(i, {j})`, and fixed `i`, `j`, exactly one of two cases occurs: `p^t_{ij} > 0` for
all `t > 0`, or `p^t_{ij} = 0` for all `t ≥ 0`. -/
theorem transition_pos_xor_eq_zero {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    (hQ : IsPureJumpFamily μ Q) (i j : S) :
    Xor (∀ t, 0 < t → 0 < μ t i {j}) (∀ t, μ t i {j} = 0) := by
  obtain ⟨α, ⟨hα, _⟩, _⟩ := existsUnique_hasRateKernel hQ
  by_cases hP : ∀ t, 0 < t → 0 < μ t i {j}
  · refine Or.inl ⟨hP, fun hZ ↦ ?_⟩
    have h := hP 1 zero_lt_one
    rw [hZ 1] at h
    exact lt_irrefl 0 h
  · refine Or.inr ⟨?_, hP⟩
    by_contra hnot
    have hex : ∃ t, 0 < t ∧ ¬ 0 < μ t i {j} := by
      by_contra h
      exact hP (fun t ht ↦ by
        by_contra hpos
        exact h ⟨t, ht, hpos⟩)
    obtain ⟨t0, ht0, ht0npos⟩ := hex
    have ht0zero : μ t0 i {j} = 0 := le_antisymm (not_lt.1 ht0npos) bot_le
    apply hnot
    intro s
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with rfl | hs
    · by_cases hij : i = j
      · exfalso
        exact hP (fun t ht ↦ by
          rw [← hij]
          exact transition_self_pos hQ t i)
      · rw [← map_eval_eq_mu hQ i 0, map_apply_zero_of_isPureJumpFamily hQ i]
        have hzero : Measure.dirac i {j} = 0 := by
          simp [Set.indicator, hij]
        rw [hzero]
    · by_contra hspos_ne
      have hspos : 0 < μ s i {j} := pos_iff_ne_zero.2 hspos_ne
      rcases exists_pow_pos_of_transition_pos hQ hα hspos with hij | ⟨n, hn1, hpow⟩
      · exact hP (fun τ hτ ↦ by
          rw [← hij]
          exact transition_self_pos hQ τ i)
      · have := transition_pos_of_pow_pos hQ hα hn1 hpow ht0
        rw [ht0zero] at this
        exact lt_irrefl 0 this

/-- [kallenberg2021], after Lemma 13.11: a continuous-time chain is irreducible iff its embedded
chain is. -/
theorem isIrreducibleSemigroup_iff {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {α : Kernel S S}
    (hα : HasRateKernel μ α) :
    IsIrreducibleSemigroup μ ↔ α.jumpKernel.IsIrreducibleChain := by
  classical
  obtain ⟨Q, hQ, hαeq⟩ := hα
  have hα : HasRateKernel μ α := ⟨Q, hQ, hαeq⟩
  have hprops := HasRateKernel_properties hα
  have hfin : α.IsPointwiseFinite := hprops.1
  have hself : ∀ x, α x {x} = 0 := hprops.2.1
  constructor
  · intro hμ i j
    by_cases hij : i = j
    · subst j
      rw [Kallenberg.Internal.Markov.hitProb_pos_iff (κ := α.jumpKernel) i
        (measurableSet_singleton i)]
      by_cases hc0 : α i Set.univ = 0
      · refine ⟨1, le_rfl, ?_⟩
        have hdirac : α.jumpKernel i = Measure.dirac i := by
          change (if α i Set.univ = 0 ∨ α i Set.univ = ∞ then Measure.dirac i
            else (α i Set.univ)⁻¹ • α i) = Measure.dirac i
          exact ite_eq_left (Or.inl hc0)
        rw [pow_one, hdirac]
        simp
      · have hcu : α i Set.univ ≠ 0 := hc0
        have hctop : α i Set.univ ≠ ∞ := (hfin i).ne
        have htsum : α i Set.univ = ∑' k : S, α i {k} := by
          have h := lintegral_countable' (μ := α i) (f := fun _ : S ↦ (1 : ℝ≥0∞))
          simpa [one_mul] using h
        have htsum_ne : (∑' k : S, α i {k}) ≠ 0 := by
          rw [← htsum]
          exact hcu
        have hexk : ∃ k : S, α i {k} ≠ 0 := by
          by_contra h
          have hall : ∀ k : S, α i {k} = 0 := by
            intro k
            by_contra hk
            exact h ⟨k, hk⟩
          exact htsum_ne (ENNReal.tsum_eq_zero.2 hall)
        obtain ⟨k, hkne⟩ := hexk
        have hkpos : 0 < α i {k} := pos_iff_ne_zero.2 hkne
        have hki_ne : k ≠ i := by
          intro hki
          rw [hki, hself i] at hkpos
          exact lt_irrefl 0 hkpos
        have hκik : 0 < α.jumpKernel i {k} := by
          change 0 < (if α i Set.univ = 0 ∨ α i Set.univ = ∞ then Measure.dirac i
            else (α i Set.univ)⁻¹ • α i) {k}
          have hcond : ¬ (α i Set.univ = 0 ∨ α i Set.univ = ∞) := by
            rintro (h | h)
            · exact hcu h
            · exact hctop h
          rw [ite_eq_right hcond, Measure.smul_apply, smul_eq_mul]
          exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 hctop)
            (by simpa using hkne)
        have hμki : 0 < μ 1 k {i} := hμ k i 1 zero_lt_one
        have hpowki : ∃ m, 1 ≤ m ∧ 0 < (α.jumpKernel ^ m) k {i} := by
          rcases exists_pow_pos_of_transition_pos hQ hα hμki with hki | hm
          · exact (hki_ne hki).elim
          · exact hm
        obtain ⟨m, hm1, hmpow⟩ := hpowki
        refine ⟨1 + m, by omega, ?_⟩
        rw [Kernel.pow_add_apply_eq_lintegral (α.jumpKernel) 1 m i
          (measurableSet_singleton i), pow_one, lintegral_countable']
        have hterm : 0 < (α.jumpKernel ^ m) k {i} * α.jumpKernel i {k} :=
          ENNReal.mul_pos hmpow.ne' hκik.ne'
        have hle : (α.jumpKernel ^ m) k {i} * α.jumpKernel i {k} ≤
            ∑' b : S, (α.jumpKernel ^ m) b {i} * α.jumpKernel i {b} :=
          (ENNReal.le_tsum (f := fun b : S ↦ (α.jumpKernel ^ m) b {i} * α.jumpKernel i {b}) k)
        exact lt_of_lt_of_le hterm hle
    · rw [Kallenberg.Internal.Markov.hitProb_pos_iff (κ := α.jumpKernel) i
        (y := j) (measurableSet_singleton j)]
      have hμij : 0 < μ 1 i {j} := hμ i j 1 zero_lt_one
      rcases exists_pow_pos_of_transition_pos hQ hα hμij with h_eq | hpow
      · exact absurd h_eq hij
      · exact hpow
  · intro hκ i j t ht
    by_cases hij : i = j
    · subst j
      exact transition_self_pos hQ t i
    · have hhit : 0 < α.jumpKernel.hitProb i j := hκ i j
      have hpow := (Kallenberg.Internal.Markov.hitProb_pos_iff (κ := α.jumpKernel) i
        (y := j) (measurableSet_singleton j)).1 hhit
      obtain ⟨n, hn1, hnpos⟩ := hpow
      exact transition_pos_of_pow_pos hQ hα hn1 hnpos ht

/-- After an absorbing state, the embedded chain remains in that state almost surely. -/
private lemma absorbing_next_ae {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    [Countable S] {α : Kernel S S} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → S} {Y : ℕ → Ω → S} {γ : ℕ → Ω → ℝ}
    (hY : IsEmbeddedChain X α Y γ P) :
    ∀ᵐ ω ∂P, ∀ n, α (Y n ω) Set.univ = 0 → Y (n + 1) ω = Y n ω := by
  classical
  let κ : Kernel S S := α.jumpKernel
  let 𝓕 : Filtration ℕ m := Filtration.induced Y hY.isChainWithClocks.measurable_chain
  have hchain : HasTransitionKernels Y 𝓕 (fun k n ↦ κ ^ (n - k)) P := hY.isChainWithClocks.chain
  have hstep_y : ∀ (n : ℕ) (y : S), α y Set.univ = 0 →
      P {ω | Y n ω = y ∧ Y (n + 1) ω ≠ y} = 0 := by
    intro n y hc0
    let E : Set Ω := {ω | Y n ω = y}
    let B : Set S := {y}ᶜ
    have hEYmeas : MeasurableSet[𝓕 n] E :=
      hchain.adapted n (measurableSet_singleton y)
    have hEm : MeasurableSet E := (𝓕.le n) E hEYmeas
    have hBmeas : MeasurableSet B := (measurableSet_singleton y).compl
    have hBpre : MeasurableSet (Y (n + 1) ⁻¹' B) :=
      hY.isChainWithClocks.measurable_chain (n + 1) hBmeas
    have hdirac : κ y = Measure.dirac y := by
      dsimp [κ]
      change (if α y Set.univ = 0 ∨ α y Set.univ = ∞ then Measure.dirac y
        else (α y Set.univ)⁻¹ • α y) = Measure.dirac y
      exact ite_eq_left (Or.inl hc0)
    let f : Ω → ℝ := Set.indicator (Y (n + 1) ⁻¹' B) (fun _ ↦ (1 : ℝ))
    let g : Ω → ℝ := condExp (𝓕 n) P f
    have hcond : g =ᵐ[P] fun ω ↦ ((κ ^ (n + 1 - n)) (Y n ω)).real B :=
      hchain.condProb (s := n) (t := n + 1) (by omega) (B := B) hBmeas
    have hdiracreal : (κ y).real B = 0 := by
      rw [hdirac, Measure.real_def]
      have h0 : Measure.dirac y B = 0 := by
        simp [B, Set.indicator]
      rw [h0, ENNReal.toReal_zero]
    have hcond_zero : ∀ᵐ ω ∂P, ω ∈ E → g ω = 0 := by
      filter_upwards [hcond] with ω hω hE
      rw [hω]
      have hpow1 : n + 1 - n = 1 := by omega
      rw [hpow1, pow_one]
      have hEy : Y n ω = y := hE
      rw [hEy, hdiracreal]
    have hf : Integrable f P :=
      (integrable_const (1 : ℝ)).indicator hBpre
    have hInt := setIntegral_condExp (μ := P) (m := 𝓕 n) (𝓕.le n) hf hEYmeas
    have hLeftZero : ∫ ω in E, g ω ∂P = 0 := by
      have hEqRestrict : g =ᵐ[P.restrict E] 0 := by
        rw [Filter.EventuallyEq, ae_restrict_iff' hEm]
        filter_upwards [hcond_zero] with ω hω hE
        exact hω hE
      calc
        ∫ ω in E, g ω ∂P = ∫ ω in E, (0 : ℝ) ∂P := integral_congr_ae hEqRestrict
        _ = 0 := by simp
    have hRight : ∫ ω in E, f ω ∂P = P.real (E ∩ Y (n + 1) ⁻¹' B) := by
      dsimp [f]
      rw [setIntegral_indicator hBpre, setIntegral_const, smul_eq_mul, mul_one]
    have hRealZero : P.real (E ∩ Y (n + 1) ⁻¹' B) = 0 := by
      rw [← hRight, ← hInt, hLeftZero]
    have hMeasInter : MeasurableSet (E ∩ Y (n + 1) ⁻¹' B) := hEm.inter hBpre
    have hPzero : P (E ∩ Y (n + 1) ⁻¹' B) = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top P _)).1 hRealZero
    have hseteq : E ∩ Y (n + 1) ⁻¹' B = {ω | Y n ω = y ∧ Y (n + 1) ω ≠ y} := by
      ext ω; simp [E, B]
    rw [hseteq] at hPzero
    exact hPzero
  have hsingle : ∀ n : ℕ, P {ω | α (Y n ω) Set.univ = 0 ∧ Y (n + 1) ω ≠ Y n ω} = 0 := by
    intro n
    let bad : S → Set Ω := fun y ↦
      if α y Set.univ = 0 then {ω | Y n ω = y ∧ Y (n + 1) ω ≠ y} else ∅
    have hbad : ∀ y : S, P (bad y) = 0 := by
      intro y
      dsimp [bad]
      split_ifs with hc0
      · exact hstep_y n y hc0
      · simp
    have hsubset : {ω | α (Y n ω) Set.univ = 0 ∧ Y (n + 1) ω ≠ Y n ω} ⊆
        ⋃ y : S, bad y := by
      intro ω hω
      refine Set.mem_iUnion.2 ⟨Y n ω, ?_⟩
      dsimp [bad]
      rw [ite_eq_left hω.1]
      exact ⟨rfl, hω.2⟩
    have hnull : P (⋃ y : S, bad y) = 0 := measure_iUnion_null hbad
    exact le_antisymm (le_trans (measure_mono hsubset) (le_of_eq hnull)) bot_le
  have hae_all : ∀ᵐ ω ∂P, ∀ n, α (Y n ω) Set.univ = 0 → Y (n + 1) ω = Y n ω := by
    rw [ae_all_iff]
    intro n
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hsingle n)] with ω hω hc0
    by_contra hne
    exact hω ⟨hc0, hne⟩
  exact hae_all

/-- `timeToENNReal` sends only `⊤` to `∞`. -/
private lemma timeToENNReal_eq_top_iff {τ : WithTop ℝ≥0} :
    timeToENNReal τ = ∞ ↔ τ = ⊤ := by
  cases τ with
  | top => simp [timeToENNReal]
  | coe a =>
      change ((a : ℝ≥0∞) = ∞ ↔ (a : WithTop ℝ≥0) = ⊤)
      constructor
      · intro h
        exact absurd h ENNReal.coe_ne_top
      · intro h
        exact absurd h WithTop.coe_ne_top

/-- Pointwise form of `bddAbove_visits_iff`: the visits to `j` are bounded in continuous time iff
they are bounded in the embedded chain. -/
private lemma bddAbove_visits_pointwise {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {α : Kernel S S} {x : ℝ≥0 → S} {y : ℕ → S} {g : ℕ → ℝ} (j : S)
    (hx : IsPureJumpPath x)
    (heq : ∀ (n : ℕ) (t : ℝ≥0), jumpTime x n ≤ t → t < jumpTime x (n + 1) → x t = y n)
    (hjump : ∀ n, timeToENNReal (jumpTime x n) = holdingSum α y g n)
    (hgpos : ∀ n, 0 < g n)
    (habs : ∀ n, α (y n) Set.univ = 0 → y (n + 1) = y n) :
    BddAbove {t : ℝ≥0 | 0 < t ∧ x t = j} ↔ BddAbove {n : ℕ | 0 < n ∧ y n = j} := by
  classical
  let A : Set ℝ≥0 := {t : ℝ≥0 | 0 < t ∧ x t = j}
  let B : Set ℕ := {n : ℕ | 0 < n ∧ y n = j}
  have hnotA : ¬ BddAbove A ↔ ∀ R : ℝ≥0, ∃ t ∈ A, R < t := by
    constructor
    · intro h R
      by_contra hno
      apply h
      refine ⟨R, ?_⟩
      intro t ht
      by_contra hlt
      exact hno ⟨t, ht, not_le.1 hlt⟩
    · intro h hb
      obtain ⟨R, hR⟩ := hb
      obtain ⟨t, ht, hlt⟩ := h R
      exact not_le.2 hlt (hR ht)
  have hnotB : ¬ BddAbove B ↔ ∀ M : ℕ, ∃ n ∈ B, M < n := by
    constructor
    · intro h M
      by_contra hno
      apply h
      refine ⟨M, ?_⟩
      intro n hn
      by_contra hlt
      exact hno ⟨n, hn, not_le.1 hlt⟩
    · intro h hb
      obtain ⟨M, hM⟩ := hb
      obtain ⟨n, hn, hlt⟩ := h M
      exact not_le.2 hlt (hM hn)
  by_cases hfin : ∀ n, jumpTime x n ≠ ⊤
  · -- Infinitely many jumps: the jump times tend to infinity.
    have hsucc : ∀ n, (jumpTime x n : WithTop ℝ≥0) < jumpTime x (n + 1) := by
      intro n
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (hfin n)
      rw [← hs]
      exact lt_jumpTime_succ hx hs.symm
    have hτ_large : ∀ R : ℝ≥0, ∃ (n : ℕ) (s : ℝ≥0), 1 ≤ n ∧ jumpTime x n = s ∧ R < s := by
      intro R
      obtain ⟨n, _, _, _, hlt, _⟩ := exists_jumpTime_eq_coe hx (R + 1)
      obtain ⟨s2, hs2⟩ := WithTop.ne_top_iff_exists.1 (hfin (n + 1))
      have hs2_gt : R + 1 < s2 := by
        rw [← hs2] at hlt
        exact WithTop.coe_lt_coe.1 hlt
      refine ⟨n + 1, s2, by omega, ?_, ?_⟩
      · exact hs2.symm
      · exact lt_trans (lt_add_one R) hs2_gt
    have hτ1_posW : (0 : WithTop ℝ≥0) < jumpTime x 1 := by
      rw [jumpTime_one]
      exact lt_nextJump hx 0
    have hB_unbdd_A_unbdd : ¬ BddAbove B → ¬ BddAbove A := by
      intro hBnot
      rw [hnotA]
      intro R
      rw [hnotB] at hBnot
      obtain ⟨n1, s1, hn1, hτn1, hs1gt⟩ := hτ_large R
      obtain ⟨n2, hn2B, hn2gt⟩ := hBnot n1
      have hn2ge1 : 1 ≤ n2 := by omega
      obtain ⟨s2, hs2⟩ := WithTop.ne_top_iff_exists.1 (hfin n2)
      have hs2_gt : R < s2 := by
        have hmono := jumpTime_mono x (show n1 ≤ n2 by omega)
        have hle : s1 ≤ s2 := by
          have hleW : (s1 : WithTop ℝ≥0) ≤ (s2 : WithTop ℝ≥0) := by
            rw [← hτn1, hs2]
            exact hmono
          exact WithTop.coe_le_coe.1 hleW
        exact lt_of_lt_of_le hs1gt hle
      have h0s2 : (0 : ℝ≥0) < s2 := by
        have hmono := jumpTime_mono x hn2ge1
        have hlt : (0 : WithTop ℝ≥0) < (s2 : WithTop ℝ≥0) := by
          rw [hs2]
          exact lt_of_lt_of_le hτ1_posW hmono
        exact WithTop.coe_lt_coe.1 hlt
      have hs2A : s2 ∈ A := by
        refine ⟨h0s2, ?_⟩
        have hle : jumpTime x n2 ≤ (s2 : WithTop ℝ≥0) := by rw [← hs2]
        have hlt : (s2 : WithTop ℝ≥0) < jumpTime x (n2 + 1) := by
          rw [hs2]
          exact hsucc n2
        rw [heq n2 s2 hle hlt, hn2B.2]
      exact ⟨s2, hs2A, hs2_gt⟩
    have hA_unbdd_B_unbdd : ¬ BddAbove A → ¬ BddAbove B := by
      intro hAnot
      rw [hnotB]
      intro M
      rw [hnotA] at hAnot
      obtain ⟨sM, hsM⟩ := WithTop.ne_top_iff_exists.1 (hfin (M + 1))
      obtain ⟨t, htA, hts⟩ := hAnot sM
      obtain ⟨n, s, hs, hst, hlt, _⟩ := exists_jumpTime_eq_coe hx t
      have hle : jumpTime x n ≤ (t : WithTop ℝ≥0) := by
        rw [hs]
        exact WithTop.coe_le_coe.2 hst
      have hyn : y n = j := by
        have := heq n t hle hlt
        rw [← this, htA.2]
      have hMlt : M < n := by
        by_contra hnot
        have hnle : n ≤ M := not_lt.1 hnot
        have hmono := jumpTime_mono x (show n + 1 ≤ M + 1 by omega)
        have hle' : jumpTime x (n + 1) ≤ (sM : WithTop ℝ≥0) := by
          rw [hsM]
          exact hmono
        have hts' : (sM : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := WithTop.coe_lt_coe.2 hts
        exact (lt_irrefl (t : WithTop ℝ≥0)) (lt_of_lt_of_le hlt (le_trans hle' hts'.le))
      have hn0 : 0 < n := by omega
      exact ⟨n, ⟨hn0, hyn⟩, hMlt⟩
    constructor
    · intro hA
      by_contra hBnot
      exact hB_unbdd_A_unbdd hBnot hA
    · intro hB
      by_contra hAnot
      exact hA_unbdd_B_unbdd hAnot hB
  · -- Finitely many jumps: there is a last finite jump time.
    have hex_top : ∃ n, jumpTime x n = ⊤ := by
      by_contra h
      exact hfin (fun n ↦ by
        by_contra hn
        exact h ⟨n, hn⟩)
    let k0 := Nat.find hex_top
    have hk0top : jumpTime x k0 = ⊤ := Nat.find_spec hex_top
    have hk0ne : k0 ≠ 0 := by
      intro h0
      rw [h0] at hk0top
      simp [jumpTime] at hk0top
    let m0 := k0 - 1
    have hm0succ : m0 + 1 = k0 := by omega
    have htop_succ : jumpTime x (m0 + 1) = ⊤ := by
      rw [hm0succ]
      exact hk0top
    have hfin_m0 : jumpTime x m0 ≠ ⊤ := by
      rcases Nat.eq_zero_or_pos m0 with h0 | hpos
      · rw [h0]
        simp [jumpTime]
      · have hlt : m0 < k0 := by omega
        exact Nat.find_min hex_top hlt
    let c : ℕ → ℝ≥0∞ := fun k ↦ α (y k) Set.univ
    have hjump_top : holdingSum α y g (m0 + 1) = ∞ := by
      have h := hjump (m0 + 1)
      rw [htop_succ, timeToENNReal] at h
      exact h.symm
    have hterm_fin : ∀ k, c k ≠ 0 → ENNReal.ofReal (g k) / c k < ∞ := by
      intro k hk
      by_cases hctop : c k = ∞
      · rw [hctop, ENNReal.div_top]
        exact ENNReal.zero_lt_top
      · rw [div_eq_mul_inv]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hk))
    have hsome_zero : ∃ k ∈ Finset.range (m0 + 1), c k = 0 := by
      by_contra h
      have hall_ne : ∀ k ∈ Finset.range (m0 + 1), c k ≠ 0 := by
        intro k hk
        by_contra hzero
        exact h ⟨k, hk, hzero⟩
      have hsum_lt : holdingSum α y g (m0 + 1) < ∞ := by
        unfold holdingSum
        rw [ENNReal.sum_lt_top]
        exact fun k hk ↦ hterm_fin k (hall_ne k hk)
      rw [hjump_top] at hsum_lt
      exact lt_irrefl _ hsum_lt
    obtain ⟨kz, hkzrange, hkzzero⟩ := hsome_zero
    have hkzle : kz ≤ m0 := by simpa using Finset.mem_range.1 hkzrange
    have hterm_inf_of_zero : ∀ k, c k = 0 → ENNReal.ofReal (g k) / c k = ∞ := by
      intro k hzero
      rw [hzero]
      have hgne : ENNReal.ofReal (g k) ≠ 0 :=
        (ENNReal.ofReal_pos.2 (hgpos k)).ne'
      exact ENNReal.div_zero hgne
    have hc_m0 : c m0 = 0 := by
      have hkzeq : kz = m0 := by
        by_contra hne
        have hkzlt : kz < m0 := lt_of_le_of_ne hkzle hne
        have hsum_zero : holdingSum α y g (kz + 1) = ∞ := by
          unfold holdingSum
          rw [Finset.sum_range_succ, hterm_inf_of_zero kz hkzzero, add_top]
        have hτtop : jumpTime x (kz + 1) = ⊤ := by
          have h := hjump (kz + 1)
          rw [hsum_zero, timeToENNReal_eq_top_iff] at h
          exact h
        have hle : jumpTime x (kz + 1) ≤ jumpTime x m0 := jumpTime_mono x (by omega)
        rw [hτtop] at hle
        exact hfin_m0 (top_le_iff.1 hle)
      rwa [← hkzeq]
    have hc_ne : ∀ k < m0, c k ≠ 0 := by
      intro k hk hzero
      have hsum_zero : holdingSum α y g (k + 1) = ∞ := by
        unfold holdingSum
        rw [Finset.sum_range_succ, hterm_inf_of_zero k hzero, add_top]
      have hτtop : jumpTime x (k + 1) = ⊤ := by
        have h := hjump (k + 1)
        rw [hsum_zero, timeToENNReal_eq_top_iff] at h
        exact h
      have hle : jumpTime x (k + 1) ≤ jumpTime x m0 := jumpTime_mono x (by omega)
      rw [hτtop] at hle
      exact hfin_m0 (top_le_iff.1 hle)
    have hyconst : ∀ d : ℕ, y (m0 + d) = y m0 := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
          have hcd : c (m0 + d) = 0 := by
            change α (y (m0 + d)) Set.univ = 0
            rw [ih]
            exact hc_m0
          have hnext := habs (m0 + d) hcd
          rw [Nat.add_succ, hnext, ih]
    obtain ⟨tm0, htm0⟩ := WithTop.ne_top_iff_exists.1 hfin_m0
    have hx_const_after : ∀ t : ℝ≥0, tm0 ≤ t → x t = y m0 := by
      intro t ht
      have hle : jumpTime x m0 ≤ (t : WithTop ℝ≥0) := by
        rw [← htm0]
        exact WithTop.coe_le_coe.2 ht
      have hlt : (t : WithTop ℝ≥0) < jumpTime x (m0 + 1) := by
        rw [htop_succ]
        exact WithTop.coe_lt_top t
      exact heq m0 t hle hlt
    by_cases hyj : y m0 = j
    · have hAnot : ¬ BddAbove A := by
        rw [hnotA]
        intro R
        let t : ℝ≥0 := max tm0 R + 1
        have htm0_le : tm0 ≤ t := le_trans (le_max_left tm0 R) (le_add_right le_rfl)
        have hR_lt : R < t := lt_of_le_of_lt (le_max_right tm0 R) (lt_add_one _)
        have h0t : 0 < t := lt_of_le_of_lt (show (0 : ℝ≥0) ≤ R from zero_le) hR_lt
        exact ⟨t, ⟨h0t, by rw [hx_const_after t htm0_le, hyj]⟩, hR_lt⟩
      have hBnot : ¬ BddAbove B := by
        rw [hnotB]
        intro M
        refine ⟨m0 + M + 1, ?_, by omega⟩
        refine ⟨by omega, ?_⟩
        have := hyconst (M + 1)
        simpa [Nat.add_assoc] using this.trans hyj
      constructor
      · intro h; exact (hAnot h).elim
      · intro h; exact (hBnot h).elim
    · have hAbdd : BddAbove A := by
        refine ⟨tm0, ?_⟩
        intro t ht
        by_contra hle
        have hgt : tm0 < t := not_le.1 hle
        have hxt : x t = y m0 := hx_const_after t hgt.le
        exact hyj (hxt.symm.trans ht.2)
      have hBbdd : BddAbove B := by
        refine ⟨m0, ?_⟩
        intro n hn
        by_contra hle
        have hgt : m0 < n := not_le.1 hle
        have hyn : y n = y m0 := by
          rw [show n = m0 + (n - m0) by omega]
          exact hyconst (n - m0)
        exact hyj (hyn.symm.trans hn.2)
      constructor
      · intro _; exact hBbdd
      · intro _; exact hAbdd

/-- [kallenberg2021], after Lemma 13.11: almost surely, the set of times `t > 0` with `X_t = j` is
bounded iff the set of `n > 0` with `Y_n = j` is, where `Y` is the embedded chain of `X`. The book
says it for irreducible chains; this is not needed. The initial distribution is arbitrary. -/
theorem bddAbove_visits_iff {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → S}
    {Y : ℕ → Ω → S} {γ : ℕ → Ω → ℝ} (hα : HasRateKernel μ α)
    (hj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω) (hY : IsEmbeddedChain X α Y γ P) (j : S) :
    ∀ᵐ ω ∂P, BddAbove {t : ℝ≥0 | 0 < t ∧ X t ω = j} ↔
      BddAbove {n : ℕ | 0 < n ∧ Y n ω = j} := by
  have _ : HasRateKernel μ α := hα
  have hgpos : ∀ᵐ ω ∂P, ∀ n, 0 < γ n ω := by
    rw [ae_all_iff]
    intro n
    exact ae_pos_of_hasLaw_expMeasure_one (hY.isChainWithClocks.hasLaw_clock n)
  have habs : ∀ᵐ ω ∂P, ∀ n, α (Y n ω) Set.univ = 0 → Y (n + 1) ω = Y n ω :=
    absorbing_next_ae hY
  filter_upwards [hj, hY.eq_chain, hY.jumpTime_eq, hgpos, habs] with ω hx heq hjump hg hab
  exact bddAbove_visits_pointwise j hx heq hjump hg hab

/-- Boundedness of the visits to `j` on the path space is measurable. -/
private lemma measurableSet_bddAbove_visits {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (j : S) :
    MeasurableSet {y : PureJumpPath S | BddAbove {t : ℝ≥0 | y.1 t = j}} := by
  classical
  let U : ℕ → Set (PureJumpPath S) := fun N ↦
    ⋂ q : ℚ, {y : PureJumpPath S | (0 ≤ q ∧ (N : ℝ≥0) < (q : ℝ).toNNReal) → y.1 (q : ℝ).toNNReal ≠ j}
  have hUmeas : ∀ N, MeasurableSet (U N) := by
    intro N
    refine MeasurableSet.iInter fun q ↦ ?_
    by_cases hq : 0 ≤ q ∧ (N : ℝ≥0) < (q : ℝ).toNNReal
    · have hset : {y : PureJumpPath S | (0 ≤ q ∧ (N : ℝ≥0) < (q : ℝ).toNNReal) → y.1 (q : ℝ).toNNReal ≠ j} =
          ((fun y : PureJumpPath S ↦ y.1 (q : ℝ).toNNReal) ⁻¹' {j})ᶜ := by
        ext y
        simp [hq]
      rw [hset]
      exact ((measurable_pureJumpPath_apply (q : ℝ).toNNReal) (measurableSet_singleton j)).compl
    · have hset : {y : PureJumpPath S | (0 ≤ q ∧ (N : ℝ≥0) < (q : ℝ).toNNReal) → y.1 (q : ℝ).toNNReal ≠ j} =
          Set.univ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro h
        exact absurd h hq
      rw [hset]
      exact MeasurableSet.univ
  have hEq : {y : PureJumpPath S | BddAbove {t : ℝ≥0 | y.1 t = j}} = ⋃ N : ℕ, U N := by
    ext y
    constructor
    · rintro ⟨R, hR⟩
      obtain ⟨N, hN⟩ := exists_nat_gt (R : ℝ)
      refine Set.mem_iUnion.2 ⟨N, ?_⟩
      refine Set.mem_iInter.2 fun q => ?_
      show (0 ≤ q ∧ (N : ℝ≥0) < (q : ℝ).toNNReal) → y.1 (q : ℝ).toNNReal ≠ j
      rintro ⟨hq0, hqN⟩ hxj
      have hNqR : (R : ℝ) < ((q : ℝ).toNNReal : ℝ) := by
        have h1 : (N : ℝ) < ((q : ℝ).toNNReal : ℝ) := NNReal.coe_lt_coe.2 hqN
        linarith
      have hRq : R < (q : ℝ).toNNReal := NNReal.coe_lt_coe.1 hNqR
      exact (not_le_of_gt hRq) (hR hxj)
    · intro hy
      rcases Set.mem_iUnion.1 hy with ⟨N, hN⟩
      refine ⟨N, fun t ht ↦ ?_⟩
      by_contra hlt
      have hNt : (N : ℝ≥0) < t := not_le.1 hlt
      obtain ⟨u, htu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (y.2.eventually_right t)
      obtain ⟨q, hqt, hqu⟩ := exists_rat_btwn (show (t : ℝ) < (u : ℝ) by exact_mod_cast htu)
      let qn : ℝ≥0 := (q : ℝ).toNNReal
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := by positivity
      have hq0real : (0 : ℝ) ≤ (q : ℝ) := le_trans ht0 hqt.le
      have hq0rat : (0 : ℚ) ≤ q := by exact_mod_cast hq0real
      have hqn_coe : (qn : ℝ) = (q : ℝ) := Real.coe_toNNReal (q : ℝ) hq0real
      have ht_qn : t < qn := NNReal.coe_lt_coe.1 (by rw [hqn_coe]; exact hqt)
      have hqn_u : qn < u := NNReal.coe_lt_coe.1 (by rw [hqn_coe]; exact hqu)
      have hNq : (N : ℝ≥0) < qn := lt_of_lt_of_le hNt ht_qn.le
      have hyq : y.1 qn = j := by
        rw [hsub ⟨ht_qn, hqn_u⟩]
        exact ht
      exact ((Set.mem_iInter.1 hN q) ⟨hq0rat, hNq⟩) hyq
  rw [hEq]
  exact MeasurableSet.iUnion hUmeas

/-- Boundedness of the visits to `j` on sequence space is measurable. -/
private lemma measurableSet_bddAbove_nat {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (j : S) :
    MeasurableSet {w : ℕ → S | BddAbove {n : ℕ | 0 < n ∧ w n = j}} := by
  classical
  have hset : {w : ℕ → S | BddAbove {n : ℕ | 0 < n ∧ w n = j}} =
      ⋃ M : ℕ, ⋂ n : ℕ, {w : ℕ → S | M < n → w n ≠ j} := by
    ext w
    constructor
    · intro hb
      obtain ⟨M, hM⟩ := hb
      refine Set.mem_iUnion.2 ⟨M, ?_⟩
      refine Set.mem_iInter.2 fun n => ?_
      show M < n → w n ≠ j
      intro hMn hwn
      have hle : n ≤ M := hM ⟨by omega, hwn⟩
      omega
    · intro hw
      rcases Set.mem_iUnion.1 hw with ⟨M, hM⟩
      refine ⟨M, ?_⟩
      intro n hn
      by_contra hle
      have hMn : M < n := not_le.1 hle
      have hneq : w n ≠ j := (Set.mem_iInter.1 hM n) hMn
      exact hneq hn.2
  rw [hset]
  exact MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun n ↦ by
    by_cases hMn : M < n
    · have hsetn : {w : ℕ → S | M < n → w n ≠ j} =
          (fun w : ℕ → S ↦ w n) ⁻¹' {j}ᶜ := by
        ext w
        simp [hMn]
      rw [hsetn]
      exact (measurable_pi_apply n) (measurableSet_singleton j).compl
    · have hsetn : {w : ℕ → S | M < n → w n ≠ j} = Set.univ := by
        ext w
        simp [hMn]
      rw [hsetn]
      exact MeasurableSet.univ

/-- An optional time on sequence space is finite on a measurable event. -/
private lemma measurableSet_stoppingTime_lt_top {S : Type*} [MeasurableSpace S]
    {τ : (ℕ → S) → ℕ∞}
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) τ) :
    MeasurableSet {w : ℕ → S | τ w < ⊤} := by
  have h : {w : ℕ → S | τ w < ⊤} = ⋃ n : ℕ, {w : ℕ → S | τ w ≤ (n : ℕ∞)} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hw
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hw.ne
      exact ⟨n, hn.ge⟩
    · rintro ⟨n, hn⟩
      exact hn.trans_lt (ENat.natCast_lt_top n)
  rw [h]
  exact MeasurableSet.iUnion fun n ↦ (Filtration.piLE.le n) _ (hτ.measurableSet_le n)

/-- If `i` can reach a recurrent state `j` with probability one, then `j` is visited infinitely
often almost surely under `pathKernel i`. -/
private lemma ae_occupation_top_of_hitProb_eq_one {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ] {i j : S}
    (hij : κ.hitProb i j = 1) (hjj : κ.hitProb j j = 1) :
    ∀ᵐ w ∂κ.pathKernel i, occupation j w = ⊤ := by
  have hk : ∀ k : ℕ, 1 ≤ k → ∀ᵐ w ∂κ.pathKernel i, (k : ℕ∞) ≤ occupation j w := by
    intro k hk1
    have hm : MeasurableSet {w : ℕ → S | (k : ℕ∞) ≤ occupation j w} := by
      have hset : {w : ℕ → S | (k : ℕ∞) ≤ occupation j w} =
          {w : ℕ → S | hitTimeIter j k w < ⊤} := by
        ext w
        exact Kallenberg.Internal.Markov.le_occupation_iff j k w
      rw [hset]
      exact measurableSet_stoppingTime_lt_top
        ((Kallenberg.Internal.Markov.isStoppingTime_hitTimeIter (measurableSet_singleton j)).2 k)
    obtain ⟨h1, h2⟩ := Kallenberg.Internal.Markov.measure_le_occupation (κ := κ) i
      (measurableSet_singleton j) hk1
    have hprob : κ.pathKernel i {w : ℕ → S | (k : ℕ∞) ≤ occupation j w} = 1 := by
      rw [h1, h2, hij, hjj]
      simp
    exact (mem_ae_iff_prob_eq_one hm).2 hprob
  have hall : ∀ᵐ w ∂κ.pathKernel i, ∀ k : ℕ, ((k + 1 : ℕ) : ℕ∞) ≤ occupation j w := by
    rw [ae_all_iff]
    intro k
    exact hk (k + 1) (by omega)
  filter_upwards [hall] with w hw
  refine ENat.eq_top_iff_forall_ge.2 fun k ↦ ?_
  exact le_trans (Nat.cast_le.2 (Nat.le_succ k)) (hw k)

/-- Boundedness of visits to `j` in a sequence is equivalent to finite occupation. -/
private lemma bddAbove_visits_iff_occupation_ne_top {S : Type*} [MeasurableSpace S]
    {w : ℕ → S} {j : S} :
    BddAbove {n : ℕ | 0 < n ∧ w n = j} ↔ occupation j w ≠ ⊤ := by
  have hset : {n : ℕ | 0 < n ∧ w n = j} = {n : ℕ | 1 ≤ n ∧ w n = j} := by
    ext n
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  constructor
  · intro hb htop
    obtain ⟨M, hM⟩ := hb
    have hsub : {n : ℕ | 1 ≤ n ∧ w n = j} ⊆ Finset.range (M + 1) := by
      intro n hn
      have hn' : n ∈ {n : ℕ | 0 < n ∧ w n = j} := by
        rw [hset]
        exact hn
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (hM hn'))
    have hfin : {n : ℕ | 1 ≤ n ∧ w n = j}.Finite :=
      (Finset.range (M + 1)).finite_toSet.subset hsub
    exact (Set.encard_ne_top_iff.2 hfin) htop
  · intro hne
    have hfin : {n : ℕ | 1 ≤ n ∧ w n = j}.Finite := by
      exact Set.encard_ne_top_iff.1 hne
    rw [hset]
    exact hfin.bddAbove

/-- For a transient state `j`, the occupation time of `j` is finite almost surely under any
`pathKernel i`. -/
private lemma ae_occupation_ne_top_of_transient {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ] {i j : S}
    (hj : κ.IsTransientState j) :
    ∀ᵐ w ∂κ.pathKernel i, occupation j w ≠ ⊤ := by
  have hint : ∫⁻ w, (occupation j w : ℝ≥0∞) ∂κ.pathKernel i ≠ ∞ := by
    have h := (Kallenberg.Internal.Markov.lintegral_occupation_eq (κ := κ) i
      (measurableSet_singleton j)).2.2
    rw [h]
    have hlt : κ.hitProb j j < 1 := hj
    have hpos : 0 < 1 - κ.hitProb j j := tsub_pos_of_lt hlt
    have hnum : κ.hitProb i j ≠ ∞ :=
      (lt_of_le_of_lt (Kallenberg.Internal.Markov.hitProb_le_one i j) ENNReal.one_lt_top).ne
    exact (ENNReal.div_lt_top hnum hpos.ne').ne
  filter_upwards [ae_lt_top (Kallenberg.Internal.Markov.measurable_coe_occupation
    (measurableSet_singleton j)) hint] with w hw htop
  rw [htop, ENat.toENNReal_top] at hw
  exact lt_irrefl _ hw

/-- On a path, boundedness of the visits to `j` is unchanged by adding the time `0`. -/
private lemma bddAbove_visits_zero_iff {S : Type*} [MeasurableSpace S]
    {x : ℝ≥0 → S} (j : S) :
    BddAbove {t : ℝ≥0 | x t = j} ↔ BddAbove {t : ℝ≥0 | 0 < t ∧ x t = j} := by
  constructor
  · rintro ⟨R, hR⟩
    exact ⟨R, fun t ht ↦ hR ht.2⟩
  · rintro ⟨R, hR⟩
    by_cases hx0 : x 0 = j
    · refine ⟨R, fun t ht ↦ ?_⟩
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | hpos
      · exact zero_le
      · exact hR ⟨hpos, ht⟩
    · refine ⟨R, fun t ht ↦ ?_⟩
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | hpos
      · exact absurd ht hx0
      · exact hR ⟨hpos, ht⟩

/-- The measure of the event of bounded visits to `j` is the same in continuous time (under `P_i`)
and in the embedded chain. -/
private lemma measure_bddAbove_visits_eq_pathKernel {S : Type*} [MeasurableSpace S]
    [Countable S] [DiscreteMeasurableSpace S] {μ : ℝ≥0 → Kernel S S}
    {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}
    (hQ : IsPureJumpFamily μ Q) (hα : HasRateKernel μ α) (i j : S) :
    (Q i) {y : PureJumpPath S | BddAbove {t : ℝ≥0 | y.1 t = j}} =
      (α.jumpKernel.pathKernel i) {w : ℕ → S | BddAbove {n : ℕ | 0 < n ∧ w n = j}} := by
  classical
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have hXk := hasTransitionKernels_pureJumpPath_chains hQ i
  have hj : ∀ᵐ y ∂Q i, IsPureJumpPath fun t ↦ y.1 t :=
    Filter.Eventually.of_forall fun y ↦ y.2
  obtain ⟨Ω', mΩ', P', π, Y, γ, hP'prob, hπ, _hπsurj, hY⟩ :=
    exists_isEmbeddedChain hα hXk hj
  have : IsProbabilityMeasure P' := hP'prob
  have hYseq := map_Y_seq_of_isEmbeddedChain hQ hπ hY
  have hAmeas : MeasurableSet {y : PureJumpPath S | BddAbove {t : ℝ≥0 | y.1 t = j}} :=
    measurableSet_bddAbove_visits j
  have hBmeas : MeasurableSet {w : ℕ → S | BddAbove {n : ℕ | 0 < n ∧ w n = j}} :=
    measurableSet_bddAbove_nat j
  let A : Set (PureJumpPath S) := {y : PureJumpPath S | BddAbove {t : ℝ≥0 | y.1 t = j}}
  let B : Set (ℕ → S) := {w : ℕ → S | BddAbove {n : ℕ | 0 < n ∧ w n = j}}
  have hUpper : ∀ᵐ ω' ∂P', BddAbove {t : ℝ≥0 | (π ω').1 t = j} ↔
      BddAbove {n : ℕ | 0 < n ∧ Y n ω' = j} := by
    have h1 := bddAbove_visits_iff hα (Filter.Eventually.of_forall fun ω' ↦ (π ω').2) hY j
    have h2 : ∀ᵐ ω' ∂P', BddAbove {t : ℝ≥0 | (π ω').1 t = j} ↔
        BddAbove {t : ℝ≥0 | 0 < t ∧ (π ω').1 t = j} :=
      Filter.Eventually.of_forall fun ω' ↦ bddAbove_visits_zero_iff (x := fun t ↦ (π ω').1 t) j
    filter_upwards [h1, h2] with ω' h1 h2
    exact h2.trans h1
  have hcongr : π ⁻¹' A =ᵐ[P'] (fun ω' n ↦ Y n ω') ⁻¹' B := by
    rw [ae_eq_set]
    constructor
    · rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hUpper] with ω' h hmem
      rw [Set.mem_sdiff] at hmem
      exact hmem.2 (h.mp hmem.1)
    · rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hUpper] with ω' h hmem
      rw [Set.mem_sdiff] at hmem
      exact hmem.2 (h.mpr hmem.1)
  have hYmeas : Measurable fun ω' n ↦ Y n ω' :=
    measurable_pi_iff.2 hY.isChainWithClocks.measurable_chain
  calc
    (Q i) {y : PureJumpPath S | BddAbove {t : ℝ≥0 | y.1 t = j}}
        = P' (π ⁻¹' {y : PureJumpPath S | BddAbove {t : ℝ≥0 | y.1 t = j}}) := by
          rw [hπ.measure_preimage hAmeas.nullMeasurableSet]
    _ = P' ((fun ω' n ↦ Y n ω') ⁻¹' {w : ℕ → S | BddAbove {n : ℕ | 0 < n ∧ w n = j}}) :=
          measure_congr hcongr
    _ = (P'.map (fun ω' n ↦ Y n ω')) {w : ℕ → S | BddAbove {n : ℕ | 0 < n ∧ w n = j}} := by
          rw [Measure.map_apply hYmeas hBmeas]
    _ = (α.jumpKernel.pathKernel i) {w : ℕ → S | BddAbove {n : ℕ | 0 < n ∧ w n = j}} := by
          rw [hYseq]

/-- Almost sure boundedness of visits transfers between the continuous-time path and the embedded
chain. -/
private lemma ae_bddAbove_visits_iff_pathKernel {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    {α : Kernel S S} (hQ : IsPureJumpFamily μ Q) (hα : HasRateKernel μ α) (i j : S) :
    (∀ᵐ y ∂Q i, BddAbove {t : ℝ≥0 | y.1 t = j}) ↔
      ∀ᵐ w ∂(α.jumpKernel.pathKernel i), BddAbove {n : ℕ | 0 < n ∧ w n = j} := by
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have hAmeas : MeasurableSet {y : PureJumpPath S | BddAbove {t : ℝ≥0 | y.1 t = j}} :=
    measurableSet_bddAbove_visits j
  have hBmeas : MeasurableSet {w : ℕ → S | BddAbove {n : ℕ | 0 < n ∧ w n = j}} :=
    measurableSet_bddAbove_nat j
  change ({y : PureJumpPath S | BddAbove {t : ℝ≥0 | y.1 t = j}} ∈ ae (Q i)) ↔
    ({w : ℕ → S | BddAbove {n : ℕ | 0 < n ∧ w n = j}} ∈ ae (α.jumpKernel.pathKernel i))
  rw [mem_ae_iff_prob_eq_one hAmeas, mem_ae_iff_prob_eq_one hBmeas,
    measure_bddAbove_visits_eq_pathKernel hQ hα i j]

/-- Almost sure unboundedness of visits transfers between the continuous-time path and the embedded
chain. -/
private lemma ae_not_bddAbove_visits_iff_pathKernel {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    {α : Kernel S S} (hQ : IsPureJumpFamily μ Q) (hα : HasRateKernel μ α) (i j : S) :
    (∀ᵐ y ∂Q i, ¬ BddAbove {t : ℝ≥0 | y.1 t = j}) ↔
      ∀ᵐ w ∂(α.jumpKernel.pathKernel i), ¬ BddAbove {n : ℕ | 0 < n ∧ w n = j} := by
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have hAmeas : MeasurableSet {y : PureJumpPath S | BddAbove {t : ℝ≥0 | y.1 t = j}} :=
    measurableSet_bddAbove_visits j
  have hBmeas : MeasurableSet {w : ℕ → S | BddAbove {n : ℕ | 0 < n ∧ w n = j}} :=
    measurableSet_bddAbove_nat j
  change ({y : PureJumpPath S | BddAbove {t : ℝ≥0 | y.1 t = j}}ᶜ ∈ ae (Q i)) ↔
    ({w : ℕ → S | BddAbove {n : ℕ | 0 < n ∧ w n = j}}ᶜ ∈ ae (α.jumpKernel.pathKernel i))
  rw [mem_ae_iff_prob_eq_one hAmeas.compl, mem_ae_iff_prob_eq_one hBmeas.compl,
    prob_compl_eq_one_iff hAmeas, prob_compl_eq_one_iff hBmeas,
    measure_bddAbove_visits_eq_pathKernel hQ hα i j]

/-- [kallenberg2021], after Lemma 13.11, recurrence and transience of an irreducible chain in
continuous time: if the embedded chain has a recurrent state, then the sets `{t ; X_t = j}` are
almost surely unbounded under `P_i`, for all `i`, `j`; if it has a transient state, they are almost
surely bounded. -/
theorem visits_unbounded_or_bounded {S : Type*} [MeasurableSpace S] [Countable S]
    [DiscreteMeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)}
    {α : Kernel S S} (hQ : IsPureJumpFamily μ Q) (hα : HasRateKernel μ α)
    (hirr : IsIrreducibleSemigroup μ) :
    ((∃ k, α.jumpKernel.IsRecurrentState k) →
      ∀ i j, ∀ᵐ y ∂Q i, ¬ BddAbove {t : ℝ≥0 | y.1 t = j}) ∧
    ((∃ k, α.jumpKernel.IsTransientState k) →
      ∀ i j, ∀ᵐ y ∂Q i, BddAbove {t : ℝ≥0 | y.1 t = j}) := by
  classical
  have hκirr : α.jumpKernel.IsIrreducibleChain := (isIrreducibleSemigroup_iff hα).1 hirr
  have hdich : (∀ k, α.jumpKernel.IsRecurrentState k) ∨
      ∀ k, α.jumpKernel.IsTransientState k :=
    Kallenberg.Internal.Markov.forall_isRecurrentState_or_forall_isTransientState
      (κ := α.jumpKernel) hκirr
  constructor
  · intro _hrec_ex i j
    rcases hdich with hrec_all | htrans_all
    · rw [ae_not_bddAbove_visits_iff_pathKernel hQ hα i j]
      have hhitij : α.jumpKernel.hitProb i j = 1 := by
        have hi : α.jumpKernel.IsRecurrentState i := hrec_all i
        have hii : 0 < α.jumpKernel.hitProb i i := by
          rw [hi]
          exact zero_lt_one
        exact Kallenberg.Internal.Markov.hitProb_eq_one_of_isRecurrentState
          (κ := α.jumpKernel) hi hii (hκirr i j)
      have hjj : α.jumpKernel.hitProb j j = 1 := hrec_all j
      have hocc := ae_occupation_top_of_hitProb_eq_one (κ := α.jumpKernel) hhitij hjj
      filter_upwards [hocc] with w hoccw hb
      exact ((bddAbove_visits_iff_occupation_ne_top (w := w) (j := j)).1 hb) hoccw
    · exfalso
      obtain ⟨k, hk⟩ := _hrec_ex
      have hlt : α.jumpKernel.hitProb k k < 1 := htrans_all k
      have heq : α.jumpKernel.hitProb k k = 1 := hk
      exact absurd heq (ne_of_lt hlt)
  · intro htrans_ex i j
    rcases hdich with hrec_all | htrans_all
    · exfalso
      obtain ⟨k, htk⟩ := htrans_ex
      exact absurd (hrec_all k)
        ((Kallenberg.Internal.Markov.not_isRecurrentState_iff α.jumpKernel k).2 htk)
    · rw [ae_bddAbove_visits_iff_pathKernel hQ hα i j]
      have hocc := ae_occupation_ne_top_of_transient (κ := α.jumpKernel) (i := i) (j := j)
        (htrans_all j)
      filter_upwards [hocc] with w hoccw
      exact (bddAbove_visits_iff_occupation_ne_top (w := w) (j := j)).2 hoccw
