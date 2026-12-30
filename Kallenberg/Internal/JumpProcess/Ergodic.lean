/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.Internal.JumpProcess.Paths
public import Kallenberg.Internal.JumpProcess.ContinuousTimeChains
public import Kallenberg.Markov.Basic
public import Kallenberg.Markov.ProcessLaws
public import Kallenberg.Markov.Recurrence
public import Kallenberg.Internal.Markov.Ergodic

/-! # Auxiliary results ([kallenberg2021], 13.12)

Lemmas for the proofs of the statements of `Kallenberg.JumpProcess.ContinuousTimeChains`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.JumpProcess

/-! ### Total-variation contraction -/

section Generic

/-- The mass of a measurable set under `P` exceeds its mass under `Q` by at most `etvDist P Q`. -/
private lemma etvDist_apply_le_add {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {s : Set X} (hs : MeasurableSet s) : P s ≤ Q s + etvDist P Q := by
  have h1 : etvDist (P.restrict s) (Q.restrict s) ≤ etvDist P Q := by
    rw [← etvDist_restrict_add_compl (μ := P) (ν := Q) hs]
    exact le_self_add
  have h2 := etvDist_triangle (P.restrict s) (Q.restrict s) 0
  rw [etvDist_zero_right, etvDist_zero_right, Measure.restrict_apply_univ,
    Measure.restrict_apply_univ] at h2
  calc P s ≤ etvDist (P.restrict s) (Q.restrict s) + Q s := h2
    _ ≤ etvDist P Q + Q s := by gcongr
    _ = Q s + etvDist P Q := add_comm _ _

/-- Pushing two probability measures forward along a measurable map at most doubles their total
variation distance. -/
private lemma etvDist_map_le_two_mul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : X → Y} (hf : Measurable f) :
    etvDist (P.map f) (Q.map f) ≤ 2 * etvDist P Q := by
  refine Kallenberg.Internal.Markov.etvDist_le_two_mul (P := P.map f) (Q := Q.map f) fun A hA => ?_
  rw [Measure.map_apply hf hA, Measure.map_apply hf hA]
  exact etvDist_apply_le_add (hf hA)

/-- Gluing two probability measures by the same Markov kernel at most doubles their total
variation distance. -/
private lemma etvDist_bind_le_two_mul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    etvDist (κ ∘ₘ P) (κ ∘ₘ Q) ≤ 2 * etvDist P Q := by
  obtain ⟨S, hS⟩ := MeasureTheory.exists_isHahnDecomposition P Q
  set D : Measure X := Q.restrict S - P.restrict S
  set E : Measure X := P.restrict Sᶜ - Q.restrict Sᶜ
  have hQrest : P.restrict S + D = Q.restrict S := by
    rw [add_comm]
    exact MeasureTheory.Measure.sub_add_cancel_of_le hS.le_on
  have hPrest : Q.restrict Sᶜ + E = P.restrict Sᶜ := by
    rw [add_comm]
    exact MeasureTheory.Measure.sub_add_cancel_of_le hS.ge_on_compl
  have hPbind : κ ∘ₘ P = κ ∘ₘ (P.restrict S) + κ ∘ₘ (Q.restrict Sᶜ) + κ ∘ₘ E := by
    conv_lhs => rw [← MeasureTheory.Measure.restrict_add_restrict_compl (μ := P) hS.measurableSet]
    conv_lhs => rw [← hPrest]
    rw [MeasureTheory.Measure.comp_add, MeasureTheory.Measure.comp_add]
    rw [← add_assoc]
  have hQbind : κ ∘ₘ Q = κ ∘ₘ (P.restrict S) + κ ∘ₘ D + κ ∘ₘ (Q.restrict Sᶜ) := by
    conv_lhs => rw [← MeasureTheory.Measure.restrict_add_restrict_compl (μ := Q) hS.measurableSet]
    conv_lhs => rw [← hQrest]
    rw [MeasureTheory.Measure.comp_add, MeasureTheory.Measure.comp_add]
  have hprobP : IsProbabilityMeasure (κ ∘ₘ P) := inferInstance
  have hprobQ : IsProbabilityMeasure (κ ∘ₘ Q) := inferInstance
  refine Kallenberg.Internal.Markov.etvDist_le_two_mul (P := κ ∘ₘ P) (Q := κ ∘ₘ Q)
    (δ := etvDist P Q) fun A hA => ?_
  have hEA : (κ ∘ₘ E) A ≤ E Set.univ := by
    rw [MeasureTheory.Measure.bind_apply hA κ.aemeasurable]
    calc ∫⁻ x, κ x A ∂E ≤ ∫⁻ x, (1 : X → ℝ≥0∞) x ∂E := by
          refine lintegral_mono fun x => ?_
          simpa using measure_mono (Set.subset_univ A : A ⊆ Set.univ) (μ := κ x)
      _ = E Set.univ := by simp
  have hEuniv : E Set.univ = P Sᶜ - Q Sᶜ := by
    change (P.restrict Sᶜ - Q.restrict Sᶜ) Set.univ = P Sᶜ - Q Sᶜ
    rw [MeasureTheory.Measure.sub_apply MeasurableSet.univ hS.ge_on_compl]
    simp
  have hEetv : E Set.univ ≤ etvDist P Q := by
    rw [hEuniv, hS.etvDist_eq]
    exact le_add_left le_rfl
  calc (κ ∘ₘ P) A
      = (κ ∘ₘ (P.restrict S)) A + (κ ∘ₘ (Q.restrict Sᶜ)) A + (κ ∘ₘ E) A := by
          rw [hPbind, MeasureTheory.Measure.add_apply, MeasureTheory.Measure.add_apply]
    _ ≤ (κ ∘ₘ (P.restrict S)) A + (κ ∘ₘ D) A + (κ ∘ₘ (Q.restrict Sᶜ)) A + (κ ∘ₘ E) A := by
          gcongr
          exact le_add_right le_rfl
    _ = (κ ∘ₘ Q) A + (κ ∘ₘ E) A := by
          rw [hQbind, MeasureTheory.Measure.add_apply, MeasureTheory.Measure.add_apply]
    _ ≤ (κ ∘ₘ Q) A + E Set.univ := by gcongr
    _ ≤ (κ ∘ₘ Q) A + etvDist P Q := by gcongr

private lemma tvDist_map_le_two_mul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : X → Y} (hf : Measurable f) :
    tvDist (P.map f) (Q.map f) ≤ 2 * tvDist P Q := by
  have h := etvDist_map_le_two_mul (P := P) (Q := Q) hf
  have hne : (2 : ℝ≥0∞) * etvDist P Q ≠ ∞ :=
    ENNReal.mul_ne_top (by norm_num) (etvDist_ne_top P Q)
  have h' := ENNReal.toReal_mono hne h
  simpa [tvDist, ENNReal.toReal_mul] using h'

private lemma tvDist_bind_le_two_mul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    tvDist (κ ∘ₘ P) (κ ∘ₘ Q) ≤ 2 * tvDist P Q := by
  have h := etvDist_bind_le_two_mul (P := P) (Q := Q) κ
  have hne : (2 : ℝ≥0∞) * etvDist P Q ≠ ∞ :=
    ENNReal.mul_ne_top (by norm_num) (etvDist_ne_top P Q)
  have h' := ENNReal.toReal_mono hne h
  simpa [tvDist, ENNReal.toReal_mul] using h'

/-- If `f` stays below `2 g` at the floor multiple of a fixed positive step and `g → 0`, then
`f → 0`. -/
private lemma tendsto_atTop_of_step_bound_real {f : ℝ≥0 → ℝ} {g : ℕ → ℝ} {h : ℝ≥0}
    (hh : 0 < h) (hf : ∀ t, 0 ≤ f t) (hg : Tendsto g atTop (𝓝 0))
    (hbound : ∀ t : ℝ≥0, ∃ n : ℕ, (n : ℝ≥0) * h ≤ t ∧ t < ((n : ℝ≥0) + 1) * h ∧
      f t ≤ 2 * g n) :
    Tendsto f atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    exact Eventually.of_forall fun t => lt_of_lt_of_le ha (hf t)
  · intro a ha
    have hhalf : 0 < a / 2 := half_pos ha
    have hgevent : ∀ᶠ n in atTop, g n < a / 2 := (tendsto_order.1 hg).2 (a / 2) hhalf
    rw [Filter.eventually_atTop] at hgevent
    obtain ⟨N, hN⟩ := hgevent
    rw [Filter.eventually_atTop]
    refine ⟨(N : ℝ≥0) * h, fun t ht => ?_⟩
    obtain ⟨n, hn1, hn2, hle⟩ := hbound t
    have hnN : N ≤ n := by
      have hNle : (N : ℝ≥0) ≤ t / h := by
        rw [le_div_iff₀ hh]
        exact ht
      have hNfloor : N ≤ ⌊t / h⌋₊ :=
        (Nat.le_floor_iff (a := t / h) (by positivity)).2 hNle
      have hdiv : t / h < (n : ℝ≥0) + 1 := by
        rw [div_lt_iff₀ hh]
        simpa [add_mul, one_mul] using hn2
      have hdiv' : t / h < ((n + 1 : ℕ) : ℝ≥0) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact hdiv
      have hnfloor : ⌊t / h⌋₊ < n + 1 :=
        (Nat.floor_lt (a := t / h) (by positivity)).2 hdiv'
      exact le_trans hNfloor (Nat.lt_succ_iff.mp hnfloor)
    have hgn : g n < a / 2 := hN n hnN
    linarith

end Generic

variable {S : Type*} [MeasurableSpace S] [Countable S] [DiscreteMeasurableSpace S]
  {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}

/-! ### Elementary facts about skeletons -/

/-- A skeleton is irreducible when all one-step transition probabilities are positive. -/
private lemma isIrreducibleChain_of_pos (κ : Kernel S S) [IsMarkovKernel κ]
    (hpos : ∀ i j, 0 < κ i {j}) : κ.IsIrreducibleChain := by
  intro i j
  rw [ProbabilityTheory.Kernel.hitProb_pos_iff κ i (measurableSet_singleton j)]
  exact ⟨1, le_rfl, by simpa using hpos i j⟩

omit [Countable S] [DiscreteMeasurableSpace S] in
/-- A skeleton is aperiodic when all diagonal one-step transition probabilities are positive. -/
private lemma isAperiodicState_of_pos (κ : Kernel S S) [IsMarkovKernel κ]
    (hpos : ∀ i, 0 < κ i {i}) (i : S) : κ.IsAperiodicState i := by
  unfold ProbabilityTheory.Kernel.IsAperiodicState
  have hmem : (1 : ℕ) ∈ {n : ℕ | 1 ≤ n ∧ 0 < (κ ^ n) i {i}} := by
    refine ⟨le_rfl, ?_⟩
    simpa using hpos i
  have hg : Nat.setGcd {n : ℕ | 1 ≤ n ∧ 0 < (κ ^ n) i {i}} = 1 :=
    Nat.dvd_one.mp (Nat.setGcd_dvd_of_mem hmem)
  have hex : ∃ n, 1 ≤ n ∧ 0 < (κ ^ n) i {i} := ⟨1, hmem⟩
  rw [ProbabilityTheory.Kernel.period]
  simp [hex, hg]

omit [Countable S] [DiscreteMeasurableSpace S] in
/-- The `n`-th power of a skeleton is the semigroup at time `n h`. -/
private lemma pow_mu_eq (hQ : IsPureJumpFamily μ Q) (h : ℝ≥0) (n : ℕ) :
    (μ h) ^ n = μ ((n : ℝ≥0) * h) := by
  induction n with
  | zero =>
    rw [pow_zero]
    simp only [Nat.cast_zero, zero_mul]
    rw [hQ.isTransitionSemigroup.zero]
    rfl
  | succ n ih =>
    rw [pow_succ', ih]
    change (μ h) ∘ₖ μ ((n : ℝ≥0) * h) = μ ((↑(n + 1) : ℝ≥0) * h)
    rw [← hQ.isTransitionSemigroup.add ((n : ℝ≥0) * h) h]
    congr 1
    push_cast
    ring

/-! ### Path laws and shifts -/

omit [Countable S] [DiscreteMeasurableSpace S] in
/-- Under `P_x`, the law of the path at time `t` is the transition kernel `μ t x`. -/
private lemma map_eval_eq_mu_erg (hQ : IsPureJumpFamily μ Q) (x : S) (t : ℝ≥0) :
    (Q x).map (fun y : PureJumpPath S => y.1 t) = μ t x := by
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have hP : IsPathLaw (fun s u : ℝ≥0 => μ (u - s)) (Measure.dirac x)
      ((Q x).map Subtype.val) := hQ.isPathLaw x
  have hbot : ((Q x).map Subtype.val).map (fun z : ℝ≥0 → S => z 0) = Measure.dirac x := by
    simpa using hP.map_bot
  have hmap : ((Q x).map Subtype.val).map (fun z : ℝ≥0 → S => z t) = μ t x := by
    rw [Kallenberg.Internal.Markov.map_eq_bind_initial hP.hasTransitionKernels t, hbot,
      Measure.dirac_bind (Kernel.measurable (μ t))]
  calc (Q x).map (fun y : PureJumpPath S => y.1 t)
      = (Q x).map ((fun z : ℝ≥0 → S => z t) ∘ Subtype.val) := rfl
    _ = ((Q x).map Subtype.val).map (fun z : ℝ≥0 → S => z t) := by
          rw [Measure.map_map (measurable_pi_apply t) measurable_subtype_coe]
    _ = μ t x := hmap

/-- The mixture of the path laws over an initial distribution is a path law. -/
private lemma isPathLaw_bind_mix (hQ : IsPureJumpFamily μ Q) (ρ : Measure S)
    [IsProbabilityMeasure ρ] :
    IsPathLaw (fun s u : ℝ≥0 => μ (u - s)) ρ ((ρ.bind Q).map Subtype.val) := by
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have hsys : ProbabilityTheory.Kernel.IsTransitionSystem (fun s u : ℝ≥0 => μ (u - s)) :=
    Kallenberg.Internal.Markov.isTransitionSystem_sub_iff.mpr hQ.isTransitionSemigroup
  have hmix := Kallenberg.Internal.Markov.pathLaw_mixture (μ := fun s u : ℝ≥0 => μ (u - s))
    (Q := fun x => (Q x).map Subtype.val) hQ.isPathLaw
  obtain ⟨Qν, hQν, _⟩ := Kallenberg.Internal.Markov.existsUnique_isPathLaw hsys ρ
  have hEq : (ρ.bind Q).map Subtype.val = Qν := by
    refine Measure.ext fun A hA => ?_
    rw [hmix.2 ρ Qν hQν A hA]
    rw [Measure.map_apply measurable_subtype_coe hA,
      Measure.bind_apply (measurable_subtype_coe hA) Q.aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [Measure.map_apply measurable_subtype_coe hA]
  rw [hEq]
  exact hQν

/-- The shifted path law at time `t` is the mixture of the path laws started from the law at
time `t`. -/
private lemma shift_law_eq (hQ : IsPureJumpFamily μ Q) (ρ : Measure S)
    [IsProbabilityMeasure ρ] (t : ℝ≥0) :
    ((ρ.bind Q).map fun y : PureJumpPath S => shiftPath t y.1) =
      ((ρ.bind (μ t)).bind Q).map Subtype.val := by
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have hmarkov : ∀ u, IsMarkovKernel (μ u) := hQ.isTransitionSemigroup.isMarkovKernel
  have : IsMarkovKernel (μ t) := hmarkov t
  have hsys : ProbabilityTheory.Kernel.IsTransitionSystem (fun s u : ℝ≥0 => μ (u - s)) :=
    Kallenberg.Internal.Markov.isTransitionSystem_sub_iff.mpr hQ.isTransitionSemigroup
  let P : Measure (ℝ≥0 → S) := (ρ.bind Q).map Subtype.val
  have hP : IsPathLaw (fun s u : ℝ≥0 => μ (u - s)) ρ P := isPathLaw_bind_mix hQ ρ
  have hX : HasTransitionKernels (fun s (x : ℝ≥0 → S) => x s) Filtration.piLE
      (fun s u : ℝ≥0 => μ (u - s)) P := hP.hasTransitionKernels
  let 𝓕' : Filtration ℝ≥0 (MeasurableSpace.pi (X := fun _ : ℝ≥0 => S)) :=
    { seq := fun s => Filtration.piLE (X := fun _ : ℝ≥0 => S) (s + t)
      mono' := fun r s hrs => Filtration.piLE.mono (add_le_add_left hrs t)
      le' := fun s => Filtration.piLE.le (s + t) }
  let Y : ℝ≥0 → (ℝ≥0 → S) → S := fun s x => x (s + t)
  have hY : HasTransitionKernels Y 𝓕' (fun s u : ℝ≥0 => μ (u - s)) P := by
    refine ⟨fun s => hX.adapted (s + t), fun r u hru => hX.isMarkovKernel hru,
      fun r u hru B hB => ?_⟩
    have h := hX.condProb (s := r + t) (t := u + t) (add_le_add_left hru t) (B := B) hB
    simpa [Y, 𝓕', add_tsub_add_eq_tsub_right] using h
  have hshift_law : IsPathLaw (fun s u : ℝ≥0 => μ (u - s)) (ρ.bind (μ t))
      (P.map (shiftPath t)) := by
    have h := Kallenberg.Internal.Markov.isPathLaw_map hY
    have hbot : P.map (Y ⊥) = ρ.bind (μ t) := by
      have hbotP : P.map (fun x : ℝ≥0 → S => x 0) = ρ := by
        simpa using hP.map_bot
      have h0 : P.map (fun x : ℝ≥0 → S => x t) = ρ.bind (μ t) := by
        rw [Kallenberg.Internal.Markov.map_eq_bind_initial hX t, hbotP]
      simpa [Y, bot_eq_zero, zero_add] using h0
    have hpath : P.map (fun x s => Y s x) = P.map (shiftPath t) := by
      rfl
    rw [hbot, hpath] at h
    exact h
  have htarget_law : IsPathLaw (fun s u : ℝ≥0 => μ (u - s)) (ρ.bind (μ t))
      (((ρ.bind (μ t)).bind Q).map Subtype.val) := isPathLaw_bind_mix hQ (ρ.bind (μ t))
  obtain ⟨Q0, _, huniq⟩ := Kallenberg.Internal.Markov.existsUnique_isPathLaw hsys (ρ.bind (μ t))
  have h1 : P.map (shiftPath t) = Q0 := huniq _ hshift_law
  have h2 : ((ρ.bind (μ t)).bind Q).map Subtype.val = Q0 := huniq _ htarget_law
  have hlhs : ((ρ.bind Q).map fun y : PureJumpPath S => shiftPath t y.1) = P.map (shiftPath t) := by
    unfold P
    rw [Measure.map_map]
    · rfl
    · exact Measurable.of_eval fun s => measurable_pi_apply (s + t)
    · exact measurable_subtype_coe
  exact hlhs.trans (h1.trans h2.symm)

/-! ### Continuity at time zero -/

/-- For `t ↓ 0`, the transition kernel keeps the initial state with probability tending to `1`. -/
private lemma tendsto_measure_self_nhdsGT_zero (hQ : IsPureJumpFamily μ Q) (i : S) :
    Tendsto (fun t : ℝ≥0 => μ t i {i}) (𝓝[>] 0) (𝓝 1) := by
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  let A : Set (PureJumpPath S) := {y | y.1 0 = i}
  let As : ℝ≥0 → Set (PureJumpPath S) := fun t => {y | y.1 t = i}
  have hAmeas : MeasurableSet A := (measurable_pureJumpPath_apply 0) (measurableSet_singleton i)
  have hAsmeas : ∀ t, MeasurableSet (As t) := fun t =>
    (measurable_pureJumpPath_apply t) (measurableSet_singleton i)
  have hlim : ∀ᵐ y ∂(Q i), ∀ᶠ t in 𝓝[>] (0 : ℝ≥0), y ∈ As t ↔ y ∈ A := by
    refine ae_of_all _ fun y => ?_
    filter_upwards [y.2.eventually_right 0] with t ht
    simp [As, A, ht]
  have hconvQ : Tendsto (fun t : ℝ≥0 => (Q i) (As t)) (𝓝[>] 0) (𝓝 ((Q i) A)) :=
    tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := Q i) (L := 𝓝[>] (0 : ℝ≥0))
      hAmeas hAsmeas hlim
  have hQA : (Q i) A = 1 := by
    have hP : IsPathLaw (fun s u : ℝ≥0 => μ (u - s)) (Measure.dirac i)
        ((Q i).map Subtype.val) := hQ.isPathLaw i
    calc (Q i) A = ((Q i).map Subtype.val) ((fun x : ℝ≥0 → S => x 0) ⁻¹' {i}) := by
          rw [show A = Subtype.val ⁻¹' ((fun x : ℝ≥0 → S => x 0) ⁻¹' {i}) from rfl,
            Measure.map_apply measurable_subtype_coe
              (measurable_pi_apply 0 (measurableSet_singleton i))]
      _ = (((Q i).map Subtype.val).map (fun x : ℝ≥0 → S => x 0)) {i} := by
          rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton i)]
      _ = (Measure.dirac i) {i} := by
          have hbot : ((Q i).map Subtype.val).map (fun x : ℝ≥0 → S => x 0) = Measure.dirac i := by
            simpa using hP.map_bot
          rw [hbot]
      _ = 1 := by simp
  have heq : (fun t : ℝ≥0 => (Q i) (As t)) = fun t : ℝ≥0 => μ t i {i} := by
    funext t
    rw [← map_eval_eq_mu_erg hQ i t]
    exact (Measure.map_apply (measurable_pureJumpPath_apply t) (measurableSet_singleton i)).symm
  rw [hQA] at hconvQ
  rwa [heq] at hconvQ

/-! ### Skeleton invariant laws -/

omit [Countable S] [DiscreteMeasurableSpace S] in
/-- An invariant distribution of a skeleton, unique among those of that skeleton, is invariant for
the whole semigroup. -/
private lemma invariantLaw_of_skeleton_invariant (hQ : IsPureJumpFamily μ Q) {h : ℝ≥0}
    [IsMarkovKernel (μ h)] {ν : Measure S} [IsProbabilityMeasure ν]
    (hνinv : (μ h).Invariant ν)
    (huniq : ∀ ν' : Measure S, (μ h).IsInvariantDistribution ν' → ν' = ν) :
    IsInvariantLaw μ ν := by
  refine ⟨inferInstance, fun t => ?_⟩
  have : IsMarkovKernel (μ t) := hQ.isTransitionSemigroup.isMarkovKernel t
  have hνbind : (μ h) ∘ₘ ν = ν := hνinv
  have heta_inv : (μ h).Invariant (ν.bind (μ t)) := by
    rw [ProbabilityTheory.Kernel.Invariant]
    calc (ν.bind (μ t)).bind (μ h)
        = ((μ h) ∘ₖ (μ t)) ∘ₘ ν := by rw [MeasureTheory.Measure.comp_assoc]
      _ = (μ (t + h)) ∘ₘ ν := by rw [hQ.isTransitionSemigroup.add t h]
      _ = (μ (h + t)) ∘ₘ ν := by rw [add_comm t h]
      _ = ((μ t) ∘ₖ (μ h)) ∘ₘ ν := by rw [hQ.isTransitionSemigroup.add h t]
      _ = (μ t) ∘ₘ ((μ h) ∘ₘ ν) := by rw [MeasureTheory.Measure.comp_assoc]
      _ = (μ t) ∘ₘ ν := by rw [hνbind]
      _ = ν.bind (μ t) := rfl
  have heta_prob : IsProbabilityMeasure (ν.bind (μ t)) := inferInstance
  have hdist : (μ h).IsInvariantDistribution (ν.bind (μ t)) := ⟨heta_prob, heta_inv⟩
  exact huniq (ν.bind (μ t)) hdist

/-- If a skeleton has an invariant distribution, then the semigroup has an invariant law, and the
latter is the unique invariant distribution of that skeleton. -/
private lemma skeleton_invariant_gives_invariant_law (hQ : IsPureJumpFamily μ Q)
    (hirr : IsIrreducibleSemigroup μ) {h : ℝ≥0} (hh : 0 < h)
    {ν : Measure S} (hν : (μ h).IsInvariantDistribution ν) :
    IsInvariantLaw μ ν ∧
      ∀ ν' : Measure S, (μ h).IsInvariantDistribution ν' → ν' = ν := by
  have : IsMarkovKernel (μ h) := hQ.isTransitionSemigroup.isMarkovKernel h
  have hκirr : (μ h).IsIrreducibleChain :=
    isIrreducibleChain_of_pos (μ h) (fun i j => hirr i j h hh)
  have hκaper : ∀ i, (μ h).IsAperiodicState i :=
    fun i => isAperiodicState_of_pos (μ h) (fun i => hirr i i h hh) i
  have hdich := Kallenberg.Internal.Markov.convergence_dichotomy hκirr hκaper
  rw [Xor] at hdich
  rcases hdich with ⟨hA, _⟩ | ⟨hB, _⟩
  · obtain ⟨ν0, hν0dist, huniq, _, _⟩ := hA
    have hν0prob : IsProbabilityMeasure ν0 := hν0dist.isProbabilityMeasure
    have hν0inv : (μ h).Invariant ν0 := hν0dist.invariant
    have hν0law : IsInvariantLaw μ ν0 :=
      invariantLaw_of_skeleton_invariant hQ hν0inv huniq
    have hprobν : IsProbabilityMeasure ν := hν.isProbabilityMeasure
    have hνeq : ν = ν0 := huniq ν hν
    rw [hνeq]
    exact ⟨hν0law, huniq⟩
  · exact absurd hν (hB.1 ν)

/-! ### Time marginals of discrete and continuous path laws -/

omit [Countable S] [DiscreteMeasurableSpace S] in
/-- The law of the `n`-th coordinate under a mixture of path kernels is the `n`-th power of the
one-step kernel applied to the initial distribution. -/
private lemma map_eval_bind_pathKernel_erg (κ : Kernel S S) [IsMarkovKernel κ]
    (ρ : Measure S) (n : ℕ) :
    (ρ.bind κ.pathKernel).map (fun w : ℕ → S => w n) = ρ.bind (κ ^ n) := by
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply (measurable_pi_apply n) hA,
    Measure.bind_apply (measurable_pi_apply n hA) (Kernel.aemeasurable κ.pathKernel),
    Measure.bind_apply hA (Kernel.aemeasurable (κ ^ n))]
  refine lintegral_congr fun x => ?_
  rw [← Measure.map_apply (measurable_pi_apply n) hA]
  exact congrArg (fun η : Measure S => η A) (Kallenberg.Internal.Markov.map_eval_pathKernel κ n x)

/-! ### One-step bounds for transition probabilities -/

/-- Splitting a one-step transition at the initial state. -/
private lemma transition_add_le (hQ : IsPureJumpFamily μ Q) (r s : ℝ≥0) (i j : S) :
    μ (r + s) i {j} ≤ μ s i {j} + (1 - μ r i {i}) := by
  have hprob_r : IsProbabilityMeasure (μ r i) :=
    (hQ.isTransitionSemigroup.isMarkovKernel r).isProbabilityMeasure i
  have hprob_s : ∀ y : S, IsProbabilityMeasure (μ s y) := fun y =>
    (hQ.isTransitionSemigroup.isMarkovKernel s).isProbabilityMeasure y
  have hsem : μ (r + s) = μ s ∘ₖ μ r := hQ.isTransitionSemigroup.add r s
  rw [hsem, ProbabilityTheory.Kernel.comp_apply,
    MeasureTheory.Measure.bind_apply (measurableSet_singleton j) (μ s).aemeasurable]
  rw [← lintegral_add_compl (fun y : S => μ s y {j}) (measurableSet_singleton i)]
  apply add_le_add
  · have hcongr : ∫⁻ y in {i}, μ s y {j} ∂(μ r i) =
        ∫⁻ y in {i}, μ s i {j} ∂(μ r i) := by
      refine setLIntegral_congr_fun (measurableSet_singleton i) ?_
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
    rw [hcongr, setLIntegral_const]
    have hle_one : (μ r i) {i} ≤ 1 := by
      rw [← measure_univ (μ := μ r i)]
      exact measure_mono (Set.subset_univ _)
    calc μ s i {j} * (μ r i) {i} ≤ μ s i {j} * 1 := by gcongr
      _ = μ s i {j} := mul_one _
  · calc ∫⁻ y in {i}ᶜ, μ s y {j} ∂(μ r i)
        ≤ ∫⁻ y in {i}ᶜ, (1 : ℝ≥0∞) ∂(μ r i) := by
          refine lintegral_mono fun y => ?_
          have : IsProbabilityMeasure (μ s y) := hprob_s y
          rw [← measure_univ (μ := μ s y)]
          exact measure_mono (Set.subset_univ _)
      _ = 1 * (μ r i) {i}ᶜ := by rw [setLIntegral_const]
      _ = (μ r i) {i}ᶜ := by rw [one_mul]
      _ = 1 - μ r i {i} := prob_compl_eq_one_sub (measurableSet_singleton i)

/-- The real-valued version of `transition_add_le`. -/
private lemma transition_add_le_real (hQ : IsPureJumpFamily μ Q) (r s : ℝ≥0) (i j : S) :
    (μ (r + s) i {j}).toReal ≤ (μ s i {j}).toReal + (1 - (μ r i {i}).toReal) := by
  have h := transition_add_le hQ r s i j
  have hprob_r : IsProbabilityMeasure (μ r i) :=
    (hQ.isTransitionSemigroup.isMarkovKernel r).isProbabilityMeasure i
  have hprob_s : IsProbabilityMeasure (μ s i) :=
    (hQ.isTransitionSemigroup.isMarkovKernel s).isProbabilityMeasure i
  have h1 : μ s i {j} ≠ ∞ := measure_ne_top _ _
  have hself_le : μ r i {i} ≤ 1 := by
    rw [← measure_univ (μ := μ r i)]
    exact measure_mono (Set.subset_univ _)
  have h2 : 1 - μ r i {i} ≠ ∞ := by
    have hle : 1 - μ r i {i} ≤ 1 := tsub_le_self
    exact hle.trans_lt ENNReal.one_lt_top |>.ne
  have hsum : μ s i {j} + (1 - μ r i {i}) ≠ ∞ := ENNReal.add_ne_top.2 ⟨h1, h2⟩
  have hreal := ENNReal.toReal_mono hsum h
  rwa [ENNReal.toReal_add h1 h2, ENNReal.toReal_sub_of_le hself_le ENNReal.one_ne_top,
    ENNReal.toReal_one] at hreal

/-- Uniformly close to time zero, the chain stays at its starting point with probability close
to `1`. -/
private lemma exists_pos_forall_sub_self_lt (hQ : IsPureJumpFamily μ Q) (i : S) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ h : ℝ≥0, 0 < h ∧ ∀ r : ℝ≥0, r < h → 1 - (μ r i {i}).toReal < ε := by
  have hprob_r : IsProbabilityMeasure (μ 0 i) :=
    (hQ.isTransitionSemigroup.isMarkovKernel 0).isProbabilityMeasure i
  have hcont := tendsto_measure_self_nhdsGT_zero hQ i
  have hcont_real : Tendsto (fun r : ℝ≥0 => (μ r i {i}).toReal) (𝓝[>] 0) (𝓝 1) := by
    have h := (ENNReal.tendsto_toReal (by simp : (1 : ℝ≥0∞) ≠ ∞)).comp hcont
    simpa [Function.comp_def] using h
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ≥0), 1 - ε < (μ r i {i}).toReal :=
    (tendsto_order.1 hcont_real).1 (1 - ε) (by linarith)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨u, hu, fun r hr => ?_⟩
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ r from zero_le) with h0 | hrpos
  · rw [← h0]
    have hmu0 : μ 0 i {i} = 1 := by
      rw [← map_eval_eq_mu_erg hQ i 0]
      have h0 : (Q i).map (fun y : PureJumpPath S => y.1 0) = Measure.dirac i := by
        have hbot := (hQ.isPathLaw i).map_bot
        simp only [bot_eq_zero] at hbot
        rw [Measure.map_map (measurable_pi_apply 0) measurable_subtype_coe] at hbot
        simpa [Function.comp_def] using hbot
      rw [h0]
      simp
    rw [hmu0]
    simp [hε]
  · have hgt : 1 - ε < (μ r i {i}).toReal := hsub ⟨hrpos, hr⟩
    have hprob_r' : IsProbabilityMeasure (μ r i) :=
      (hQ.isTransitionSemigroup.isMarkovKernel r).isProbabilityMeasure i
    have hle1 : (μ r i {i}).toReal ≤ 1 := by
      have hle : μ r i {i} ≤ 1 := by
        rw [← measure_univ (μ := μ r i)]
        exact measure_mono (Set.subset_univ _)
      have h' := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hle
      simpa using h'
    linarith

/-! ### Convergence from discrete skeletons -/

/-- There is a multiple of `h` just below any nonnegative time. -/
private lemma exists_nat_mul_le_lt (t : ℝ≥0) {h : ℝ≥0} (hh : 0 < h) :
    ∃ n : ℕ, (n : ℝ≥0) * h ≤ t ∧ t < ((n : ℝ≥0) + 1) * h := by
  refine ⟨⌊t / h⌋₊, ?_, ?_⟩
  · have hle : ((⌊t / h⌋₊ : ℕ) : ℝ≥0) ≤ t / h := Nat.floor_le (a := t / h) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hle hh.le
    rwa [div_mul_cancel₀ _ hh.ne'] at hmul
  · have hlt : t / h < ((⌊t / h⌋₊ : ℕ) : ℝ≥0) + 1 := Nat.lt_floor_add_one (t / h)
    have hmul := mul_lt_mul_of_pos_right hlt hh
    rw [div_mul_cancel₀ _ hh.ne'] at hmul
    simpa [add_mul, one_mul] using hmul

omit [Countable S] [DiscreteMeasurableSpace S] in
/-- Discrete total-variation convergence at time steps `h` gives time-marginal convergence for
the continuous-time chain. -/
private lemma tendsto_tvDist_marginal_of_discrete (hQ : IsPureJumpFamily μ Q) {h : ℝ≥0}
    [IsMarkovKernel (μ h)] (hh : 0 < h) {ν : Measure S} (hν : IsInvariantLaw μ ν)
    (hconv : ∀ ρ : Measure S, IsProbabilityMeasure ρ →
      Tendsto (fun n : ℕ => etvDist ((ρ.bind (μ h).pathKernel).map (shiftPath n))
        (ν.bind (μ h).pathKernel)) atTop (𝓝 0)) :
    ∀ ρ : Measure S, IsProbabilityMeasure ρ →
      Tendsto (fun t : ℝ≥0 => tvDist (ρ.bind (μ t)) ν) atTop (𝓝 0) := by
  have hνprob : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  intro ρ hρ
  have hconv_etv := hconv ρ hρ
  have hconv_tv : Tendsto (fun n : ℕ =>
      tvDist ((ρ.bind (μ h).pathKernel).map (shiftPath n)) (ν.bind (μ h).pathKernel))
      atTop (𝓝 0) := by
    have hto := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp hconv_etv
    simpa [tvDist, Function.comp_def] using hto
  have hstep_pow : Tendsto (fun n : ℕ => tvDist (ρ.bind ((μ h) ^ n)) ν) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ =>
        (2 : ℝ) * tvDist ((ρ.bind (μ h).pathKernel).map (shiftPath n))
          (ν.bind (μ h).pathKernel)) atTop (𝓝 0) := by
      have h2 := hconv_tv.const_mul (2 : ℝ)
      simpa using h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · exact Eventually.of_forall fun n => tvDist_nonneg
    · refine Eventually.of_forall fun n => ?_
      have hshift_meas : Measurable (shiftPath n : (ℕ → S) → (ℕ → S)) :=
        Measurable.of_eval (f := shiftPath n) fun k => by
          simpa [shiftPath] using (measurable_pi_apply (k + n) : Measurable fun c : ℕ → S => c (k + n))
      have hA : ((ρ.bind (μ h).pathKernel).map (shiftPath n)).map
            (fun w : ℕ → S => w 0) = ρ.bind ((μ h) ^ n) := by
        rw [Measure.map_map (measurable_pi_apply 0) hshift_meas]
        have hcomp : ((fun w : ℕ → S => w 0) ∘ shiftPath n) = fun w : ℕ → S => w n := by
          funext w
          simp [shiftPath]
        rw [hcomp]
        exact map_eval_bind_pathKernel_erg (μ h) ρ n
      have hB : (ν.bind (μ h).pathKernel).map (fun w : ℕ → S => w 0) = ν := by
        rw [map_eval_bind_pathKernel_erg (μ h) ν 0, pow_zero]
        exact Measure.id_comp
      conv_lhs =>
        rw [← hA, ← hB]
      exact tvDist_map_le_two_mul (P := (ρ.bind (μ h).pathKernel).map (shiftPath n))
        (Q := ν.bind (μ h).pathKernel) (f := fun w : ℕ → S => w 0)
        (show Measurable (fun w : ℕ → S => w 0) from measurable_pi_apply 0)
  have hstep_mu : Tendsto (fun n : ℕ => tvDist (ρ.bind (μ ((n : ℝ≥0) * h))) ν)
      atTop (𝓝 0) := by
    simpa only [pow_mu_eq hQ h] using hstep_pow
  refine tendsto_atTop_of_step_bound_real hh (fun t => tvDist_nonneg) hstep_mu ?_
  intro t
  obtain ⟨n, hn1, hn2⟩ := exists_nat_mul_le_lt t hh
  refine ⟨n, hn1, hn2, ?_⟩
  set r : ℝ≥0 := t - (n : ℝ≥0) * h
  have htr : t = ((n : ℝ≥0) * h) + r := by
    rw [show r = t - (n : ℝ≥0) * h from rfl]
    exact (add_tsub_cancel_of_le hn1).symm
  have hsem : μ t = μ r ∘ₖ μ ((n : ℝ≥0) * h) := by
    rw [htr]
    exact hQ.isTransitionSemigroup.add ((n : ℝ≥0) * h) r
  have hcomp : ρ.bind (μ t) =
      (ρ.bind (μ ((n : ℝ≥0) * h))).bind (μ r) := by
    rw [hsem, ← MeasureTheory.Measure.comp_assoc]
  have hνr : ν.bind (μ r) = ν := hν.invariant r
  have : IsMarkovKernel (μ ((n : ℝ≥0) * h)) :=
    hQ.isTransitionSemigroup.isMarkovKernel _
  have : IsMarkovKernel (μ r) := hQ.isTransitionSemigroup.isMarkovKernel r
  calc tvDist (ρ.bind (μ t)) ν
      = tvDist ((ρ.bind (μ ((n : ℝ≥0) * h))).bind (μ r)) (ν.bind (μ r)) := by
          rw [hcomp, hνr]
    _ ≤ 2 * tvDist (ρ.bind (μ ((n : ℝ≥0) * h))) ν :=
          tvDist_bind_le_two_mul (P := ρ.bind (μ ((n : ℝ≥0) * h))) (Q := ν) (μ r)

/-- Discrete total-variation convergence at time steps `h` gives convergence of the continuous-time
shifted path laws in total variation. -/
private lemma tendsto_path_etvDist_of_discrete (hQ : IsPureJumpFamily μ Q) {h : ℝ≥0}
    [IsMarkovKernel (μ h)] (hh : 0 < h) {ν : Measure S} (hν : IsInvariantLaw μ ν)
    (hconv : ∀ ρ : Measure S, IsProbabilityMeasure ρ →
      Tendsto (fun n : ℕ => etvDist ((ρ.bind (μ h).pathKernel).map (shiftPath n))
        (ν.bind (μ h).pathKernel)) atTop (𝓝 0)) :
    ∀ ρ : Measure S, IsProbabilityMeasure ρ →
      Tendsto (fun t : ℝ≥0 => etvDist ((ρ.bind Q).map fun y : PureJumpPath S => shiftPath t y.1)
        ((ν.bind Q).map Subtype.val)) atTop (𝓝 0) := by
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have hνprob : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hmarg := tendsto_tvDist_marginal_of_discrete hQ hh hν hconv
  intro ρ hρ
  have hm := hmarg ρ hρ
  have hpath_tv : Tendsto (fun t : ℝ≥0 =>
      tvDist ((ρ.bind Q).map fun y : PureJumpPath S => shiftPath t y.1)
        ((ν.bind Q).map Subtype.val)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun t : ℝ≥0 => (4 : ℝ) * tvDist (ρ.bind (μ t)) ν) atTop (𝓝 0) := by
      have h4 := hm.const_mul (4 : ℝ)
      simpa using h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · exact Eventually.of_forall fun t => tvDist_nonneg
    · refine Eventually.of_forall fun t => ?_
      have : IsMarkovKernel (μ t) := hQ.isTransitionSemigroup.isMarkovKernel t
      have hνt : ν.bind (μ t) = ν := hν.invariant t
      have h1 : ((ρ.bind Q).map fun y : PureJumpPath S => shiftPath t y.1) =
          ((ρ.bind (μ t)).bind Q).map Subtype.val := shift_law_eq hQ ρ t
      have h2 : ((ν.bind Q).map Subtype.val) =
          ((ν.bind (μ t)).bind Q).map Subtype.val := by rw [hνt]
      calc tvDist ((ρ.bind Q).map fun y : PureJumpPath S => shiftPath t y.1)
            ((ν.bind Q).map Subtype.val)
          = tvDist (((ρ.bind (μ t)).bind Q).map Subtype.val)
              (((ν.bind (μ t)).bind Q).map Subtype.val) := by rw [h1, h2]
        _ ≤ 2 * tvDist ((ρ.bind (μ t)).bind Q) ((ν.bind (μ t)).bind Q) :=
              tvDist_map_le_two_mul measurable_subtype_coe
        _ ≤ 2 * (2 * tvDist (ρ.bind (μ t)) (ν.bind (μ t))) := by
              have hb := tvDist_bind_le_two_mul (P := ρ.bind (μ t)) (Q := ν.bind (μ t)) Q
              linarith
        _ = 4 * tvDist (ρ.bind (μ t)) (ν.bind (μ t)) := by ring
        _ = 4 * tvDist (ρ.bind (μ t)) ν := by rw [hνt]
  have hpath_etv : Tendsto (fun t : ℝ≥0 =>
      etvDist ((ρ.bind Q).map fun y : PureJumpPath S => shiftPath t y.1)
        ((ν.bind Q).map Subtype.val)) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hpath_tv
    have h0 : ENNReal.ofReal (0 : ℝ) = 0 := by simp
    rw [h0] at h
    refine h.congr' (Eventually.of_forall fun t => ?_)
    have hprob1 : IsProbabilityMeasure ((ρ.bind Q).map fun y : PureJumpPath S => shiftPath t y.1) :=
      inferInstance
    have hprob2 : IsProbabilityMeasure ((ν.bind Q).map Subtype.val) := inferInstance
    exact MeasureTheory.ofReal_tvDist _ _
  exact hpath_etv

/-! ### Convergence to zero without invariant laws -/

/-- If the semigroup has no invariant law, then the transition probabilities along multiples of any
fixed positive time converge to zero. -/
private lemma tendsto_step_multiples_of_no_invariant (hQ : IsPureJumpFamily μ Q)
    (hirr : IsIrreducibleSemigroup μ) (hno : ∀ ν : Measure S, ¬ IsInvariantLaw μ ν)
    {h : ℝ≥0} (hh : 0 < h) (i j : S) :
    Tendsto (fun n : ℕ => μ ((n : ℝ≥0) * h) i {j}) atTop (𝓝 0) := by
  have : IsMarkovKernel (μ h) := hQ.isTransitionSemigroup.isMarkovKernel h
  have hκirr : (μ h).IsIrreducibleChain :=
    isIrreducibleChain_of_pos (μ h) (fun a b => hirr a b h hh)
  have hκaper : ∀ a, (μ h).IsAperiodicState a :=
    fun a => isAperiodicState_of_pos (μ h) (fun a => hirr a a h hh) a
  have hdich := Kallenberg.Internal.Markov.convergence_dichotomy hκirr hκaper
  rw [Xor] at hdich
  rcases hdich with ⟨hA, _⟩ | ⟨hB, _⟩
  · obtain ⟨ν, hνdist, _, _, _⟩ := hA
    exact absurd (skeleton_invariant_gives_invariant_law hQ hirr hh hνdist).1 (hno ν)
  · have hconv := hB.2 i j
    simpa only [pow_mu_eq hQ h] using hconv

/-- If transition probabilities along multiples of every positive time converge to zero, then all
transition probabilities converge to zero. -/
private lemma tendsto_transition_of_step_multiples (hQ : IsPureJumpFamily μ Q)
    (hstep : ∀ {h : ℝ≥0}, 0 < h → ∀ i j,
      Tendsto (fun n : ℕ => μ ((n : ℝ≥0) * h) i {j}) atTop (𝓝 0))
    (i j : S) : Tendsto (fun t : ℝ≥0 => μ t i {j}) atTop (𝓝 0) := by
  have hreal : Tendsto (fun t : ℝ≥0 => (μ t i {j}).toReal) atTop (𝓝 0) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      exact Eventually.of_forall fun t => lt_of_lt_of_le ha ENNReal.toReal_nonneg
    · intro ε hε
      obtain ⟨h, hh, hbound_r⟩ :=
        exists_pos_forall_sub_self_lt (hQ := hQ) (i := i) (ε := ε / 2) (half_pos hε)
      have hconv : Tendsto (fun n : ℕ => (μ ((n : ℝ≥0) * h) i {j}).toReal)
          atTop (𝓝 0) := by
        have h := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp (hstep hh i j)
        simpa [Function.comp_def] using h
      have hev : ∀ᶠ n : ℕ in atTop, (μ ((n : ℝ≥0) * h) i {j}).toReal < ε / 2 :=
        (tendsto_order.1 hconv).2 (ε / 2) (half_pos hε)
      rw [Filter.eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      rw [Filter.eventually_atTop]
      refine ⟨(N : ℝ≥0) * h, fun t ht => ?_⟩
      set n : ℕ := ⌊t / h⌋₊
      have hn1 : (n : ℝ≥0) * h ≤ t := by
        have hle : (n : ℝ≥0) ≤ t / h := Nat.floor_le (a := t / h) (by positivity)
        have hmul := mul_le_mul_of_nonneg_right hle hh.le
        rwa [div_mul_cancel₀ _ hh.ne'] at hmul
      have hn2 : t < ((n : ℝ≥0) + 1) * h := by
        have hlt : t / h < (n : ℝ≥0) + 1 := Nat.lt_floor_add_one (t / h)
        have hmul := mul_lt_mul_of_pos_right hlt hh
        rw [div_mul_cancel₀ _ hh.ne'] at hmul
        simpa [add_mul, one_mul] using hmul
      have hnN : N ≤ n := by
        have hNle : (N : ℝ≥0) ≤ t / h := by
          rw [le_div_iff₀ hh]
          exact ht
        have hNfloor : N ≤ n := (Nat.le_floor_iff (a := t / h) (by positivity)).2 hNle
        exact hNfloor
      have hrlt : t - (n : ℝ≥0) * h < h := by
        rw [tsub_lt_iff_left hn1]
        simpa [add_mul, one_mul, add_comm] using hn2
      have hrbound := hbound_r (t - (n : ℝ≥0) * h) hrlt
      have hstep_real := transition_add_le_real hQ (t - (n : ℝ≥0) * h) ((n : ℝ≥0) * h) i j
      rw [tsub_add_cancel_of_le hn1] at hstep_real
      have hgn := hN n hnN
      linarith
  have hon : Tendsto (fun t : ℝ≥0 => μ t i {j}) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    have h0 : ENNReal.ofReal (0 : ℝ) = 0 := by simp
    rw [h0] at h
    refine h.congr' (Eventually.of_forall fun t => ?_)
    have : IsMarkovKernel (μ t) := hQ.isTransitionSemigroup.isMarkovKernel t
    exact ENNReal.ofReal_toReal (measure_ne_top (μ t i) {j})
  exact hon

/-- If all transition probabilities tend to zero, there is no invariant law. -/
private lemma not_isInvariantLaw_of_tendsto_zero (hQ : IsPureJumpFamily μ Q)
    (htrans : ∀ i j, Tendsto (fun t : ℝ≥0 => μ t i {j}) atTop (𝓝 0)) :
    ∀ ν : Measure S, ¬ IsInvariantLaw μ ν := by
  intro ν hν
  have hνprob : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hzero : ∀ j, ν {j} = 0 := by
    intro j
    have hlim : Tendsto (fun t : ℝ≥0 => ∫⁻ i, μ t i {j} ∂ν) atTop (𝓝 0) := by
      have h := tendsto_lintegral_filter_of_dominated_convergence
        (μ := ν) (l := atTop) (F := fun t i => μ t i {j}) (f := fun _ => 0)
        (bound := fun _ => (1 : ℝ≥0∞))
        (Eventually.of_forall fun t => (μ t).measurable_coe (measurableSet_singleton j))
        (Eventually.of_forall fun t => ae_of_all _ fun i => by
          have : IsProbabilityMeasure (μ t i) :=
            (hQ.isTransitionSemigroup.isMarkovKernel t).isProbabilityMeasure i
          rw [← measure_univ (μ := μ t i)]
          exact measure_mono (Set.subset_univ _))
        (by simp) (ae_of_all _ fun i => htrans i j)
      simpa using h
    have hEq : (fun t : ℝ≥0 => ν {j}) = fun t : ℝ≥0 => ∫⁻ i, μ t i {j} ∂ν := by
      funext t
      calc ν {j} = (ν.bind (μ t)) {j} := by
            rw [show ν.bind (μ t) = ν from ProbabilityTheory.Kernel.Invariant.def (hν.invariant t)]
        _ = ∫⁻ i, μ t i {j} ∂ν :=
            Measure.bind_apply (measurableSet_singleton j) (μ t).aemeasurable
    have hconst : Tendsto (fun t : ℝ≥0 => ν {j}) atTop (𝓝 (ν {j})) := tendsto_const_nhds
    rw [hEq] at hconst
    exact tendsto_nhds_unique hconst hlim
  have huniv : ν (Set.univ : Set S) = 0 := by
    have hsum : (∑' b : (Set.univ : Set S), ν {b.1}) = 0 := by
      rw [ENNReal.tsum_eq_zero]
      exact fun b => hzero b.1
    have h := tsum_measure_preimage_singleton (μ := ν) (s := (Set.univ : Set S))
      Set.countable_univ (f := id) (by intro y _; simp)
    simp only [Set.preimage_id] at h
    rw [hsum] at h
    simpa using h.symm
  have huniv1 : ν Set.univ = 1 := measure_univ
  rw [huniv] at huniv1
  exact zero_ne_one huniv1

/-! ### The two theorems -/

/-- [kallenberg2021], Theorem 13.12 (Kolmogorov): for an irreducible continuous-time Markov chain,
exactly one of two cases occurs: a unique invariant distribution with convergence in total variation
of all shifted path laws, or no invariant distribution and convergence of all transition
probabilities to zero. -/
theorem convergence_dichotomy (hQ : IsPureJumpFamily μ Q) (hirr : IsIrreducibleSemigroup μ) :
    Xor
      (∃ ν : Measure S, IsInvariantLaw μ ν ∧ (∀ ν', IsInvariantLaw μ ν' → ν' = ν) ∧
        (∀ i, 0 < ν {i}) ∧
        ∀ ρ : Measure S, IsProbabilityMeasure ρ →
          Tendsto (fun t : ℝ≥0 ↦ etvDist ((ρ.bind Q).map fun y ↦ shiftPath t y.1)
            ((ν.bind Q).map Subtype.val)) atTop (𝓝 0))
      ((∀ ν : Measure S, ¬ IsInvariantLaw μ ν) ∧
        ∀ i j, Tendsto (fun t ↦ μ t i {j}) atTop (𝓝 0)) := by
  have : IsMarkovKernel (μ 1) := hQ.isTransitionSemigroup.isMarkovKernel 1
  have hκirr : (μ 1).IsIrreducibleChain :=
    isIrreducibleChain_of_pos (μ 1) (fun i j => hirr i j 1 zero_lt_one)
  have hκaper : ∀ i, (μ 1).IsAperiodicState i :=
    fun i => isAperiodicState_of_pos (μ 1) (fun i => hirr i i 1 zero_lt_one) i
  have hdich := Kallenberg.Internal.Markov.convergence_dichotomy hκirr hκaper
  rw [Xor] at hdich
  rcases hdich with ⟨hA, _⟩ | ⟨hB, _⟩
  · obtain ⟨ν, hνdist, hνuniq, hνpos, hνconv⟩ := hA
    have hνprob : IsProbabilityMeasure ν := hνdist.isProbabilityMeasure
    have hνlaw : IsInvariantLaw μ ν :=
      invariantLaw_of_skeleton_invariant hQ hνdist.invariant hνuniq
    refine Or.inl ⟨⟨ν, hνlaw, ?_, hνpos, ?_⟩, ?_⟩
    · intro ν' hν'
      exact hνuniq ν' ⟨hν'.isProbabilityMeasure, hν'.invariant 1⟩
    · intro ρ hρ
      exact tendsto_path_etvDist_of_discrete hQ zero_lt_one hνlaw hνconv ρ hρ
    · intro hBglobal
      exact hBglobal.1 ν hνlaw
  · have hno : ∀ ν : Measure S, ¬ IsInvariantLaw μ ν := by
      intro ν hνlaw
      exact hB.1 ν ⟨hνlaw.isProbabilityMeasure, hνlaw.invariant 1⟩
    have hstep : ∀ {h : ℝ≥0}, 0 < h → ∀ i j,
        Tendsto (fun n : ℕ => μ ((n : ℝ≥0) * h) i {j}) atTop (𝓝 0) :=
      fun {h} hh i j => tendsto_step_multiples_of_no_invariant hQ hirr hno hh i j
    have htrans : ∀ i j, Tendsto (fun t : ℝ≥0 => μ t i {j}) atTop (𝓝 0) :=
      fun i j => tendsto_transition_of_step_multiples hQ hstep i j
    refine Or.inr ⟨⟨hno, htrans⟩, ?_⟩
    intro hAglobal
    obtain ⟨ν, hνlaw, _⟩ := hAglobal
    exact hno ν hνlaw

/-- [kallenberg2021], after Theorem 13.12: an irreducible chain which is transient, that is, whose
embedded chain has a transient state, satisfies condition (ii) of the theorem. -/
theorem tendsto_zero_of_isTransientState (hα : HasRateKernel μ α) (hirr : IsIrreducibleSemigroup μ)
    {k : S} (hk : α.jumpKernel.IsTransientState k) :
    (∀ ν : Measure S, ¬ IsInvariantLaw μ ν) ∧
      ∀ i j, Tendsto (fun t ↦ μ t i {j}) atTop (𝓝 0) := by
  have hα' : HasRateKernel μ α := hα
  obtain ⟨Q, hQ, _⟩ := hα'
  have : IsMarkovKernel Q := isMarkovKernel_of_isPureJumpFamily hQ
  have hbound := (visits_unbounded_or_bounded hQ hα hirr).2 ⟨k, hk⟩
  have htrans : ∀ i j, Tendsto (fun t : ℝ≥0 => μ t i {j}) atTop (𝓝 0) := by
    intro i j
    have hconv : Tendsto (fun t : ℝ≥0 => (Q i) {y : PureJumpPath S | y.1 t = j})
        atTop (𝓝 0) := by
      have hlim : ∀ᵐ y ∂(Q i), ∀ᶠ t in atTop,
          y ∈ {z : PureJumpPath S | z.1 t = j} ↔ y ∈ (∅ : Set (PureJumpPath S)) := by
        filter_upwards [hbound i j] with y hy
        obtain ⟨M, hM⟩ := hy
        filter_upwards [Filter.eventually_ge_atTop (M + 1)] with t ht
        constructor
        · intro hyt
          have htle : t ≤ M := hM hyt
          exact (lt_add_one M).not_ge (le_trans ht htle)
        · intro h
          exact h.elim
      have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
        (μ := Q i) (L := atTop) (A := (∅ : Set (PureJumpPath S)))
        (As := fun t : ℝ≥0 => {z : PureJumpPath S | z.1 t = j})
        MeasurableSet.empty (fun t => (measurable_pureJumpPath_apply t) (measurableSet_singleton j))
        hlim
      simpa using h
    have heq : (fun t : ℝ≥0 => (Q i) {y : PureJumpPath S | y.1 t = j}) =
        fun t : ℝ≥0 => μ t i {j} := by
      funext t
      rw [← map_eval_eq_mu_erg hQ i t]
      exact (Measure.map_apply (measurable_pureJumpPath_apply t) (measurableSet_singleton j)).symm
    rwa [heq] at hconv
  exact ⟨not_isInvariantLaw_of_tendsto_zero hQ htrans, htrans⟩

end Kallenberg.Internal.JumpProcess
