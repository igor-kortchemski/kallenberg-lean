/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.Definitions
public import Kallenberg.Brownian.IncrementDefinitions
public import Kallenberg.Internal.Brownian.FutureIncrements
import Kallenberg.Internal.Martingale.OptionalTimes
import Kallenberg.Internal.Markov.MarkovProperty
import Kallenberg.Internal.Markov.PathLaws
import Kallenberg.Internal.Markov.StrongMarkov
import Kallenberg.Internal.Brownian.BrownianMotion
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # Auxiliary results ([kallenberg2021], 14.11, 14.12)

Results of Chapter 14 that proofs of Chapters 11 to 13 use.

* `map_path_eq_of_isBrownianVec`: all Brownian motions in `ℝᵈ` have the same law on the path space.
* `map_restrict_increments_eq`: the increments after an `𝓕⁺`-optional time `τ`, on an event of
  `𝓕⁺_τ` where `τ` is finite. This is the main step of [kallenberg2021], Theorem 14.11. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Kallenberg.Internal.Brownian

-- `𝓖` comes before `m`, so that `m` is the instance found on `Ω`.
variable {Ω : Type*} {𝓖 : MeasurableSpace Ω} {m : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Approximation of an `𝓕⁺`-optional time -/

section Approximation

variable {𝓕 : Filtration ℝ≥0 m}

/-- The value of an adapted process at an optional time `ρ` with countably many values is
`𝓕_ρ`-measurable, whatever time is used where `ρ = ∞`. -/
private theorem measurable_eval_of_countable_range {S : Type*} [MeasurableSpace S] {X : ℝ≥0 → Ω → S}
    (hX : Adapted 𝓕 X) {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ)
    (hcount : (Set.range ρ).Countable) :
    Measurable[hρ.ambientSpace] fun ω ↦ X ((ρ ω).untopD 0) ω := by
  intro B hB
  have hm (t : ℝ≥0) : Measurable (X t) := (hX t).mono (𝓕.le t) le_rfl
  refine ⟨?_, fun t ↦ ?_⟩
  · have h : (fun ω ↦ X ((ρ ω).untopD 0) ω) ⁻¹' B =
        ⋃ r ∈ Set.range ρ, ρ ⁻¹' {r} ∩ X (r.untopD 0) ⁻¹' B := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff, exists_prop]
      refine ⟨fun h ↦ ⟨_, ⟨ω, rfl⟩, rfl, h⟩, ?_⟩
      rintro ⟨r, -, rfl, h⟩
      exact h
    rw [h]
    exact MeasurableSet.biUnion hcount fun r _ ↦
      (hρ.measurable' (measurableSet_singleton r)).inter (hm _ hB)
  · have h : (fun ω ↦ X ((ρ ω).untopD 0) ω) ⁻¹' B ∩ {ω | ρ ω ≤ t} =
        ⋃ r ∈ {r : ℝ≥0 | (r : WithTop ℝ≥0) ∈ Set.range ρ ∧ r ≤ t}, {ω | ρ ω = r} ∩ X r ⁻¹' B := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h2)
        rw [← hr] at h1 h2
        exact ⟨r, ⟨⟨ω, hr.symm⟩, WithTop.coe_le_coe.1 h2⟩, hr.symm, h1⟩
      · rintro ⟨r, ⟨-, h1⟩, h2, h3⟩
        rw [h2]
        exact ⟨h3, WithTop.coe_le_coe.2 h1⟩
    rw [h]
    refine MeasurableSet.biUnion
      ((hcount.preimage WithTop.coe_injective).mono fun r hr ↦ hr.1) fun r hr ↦ ?_
    exact (𝓕.mono hr.2 _ (hρ.measurableSet_eq_of_countable_range hcount r)).inter
      (𝓕.mono hr.2 _ (hX r hB))

/-- [kallenberg2021], Lemma 9.4, with strict inequalities: an `𝓕⁺`-optional time `τ` is the limit of
optional times `ρ n` with countably many values, such that `𝓕⁺_τ` is the intersection of the
σ-fields at the times `ρ n`, which decrease with `n`. -/
private theorem exists_approx {τ : Ω → WithTop ℝ≥0} (hτ : IsWeaklyOptional 𝓕 τ) :
    ∃ (ρ : ℕ → Ω → WithTop ℝ≥0) (hρ : ∀ n, IsStoppingTime 𝓕 (ρ n)),
      (∀ n, (Set.range (ρ n)).Countable) ∧ (∀ n, hτ.rightSpace ≤ (hρ n).ambientSpace) ∧
      (∀ n k, n ≤ k → (hρ k).ambientSpace ≤ (hρ n).ambientSpace) ∧
      ⨅ n, (hρ n).ambientSpace ≤ hτ.rightSpace ∧ (∀ ω, τ ω = ⊤ → ∀ n, ρ n ω = ⊤) ∧
      ∀ ω, τ ω ≠ ⊤ → (∀ᶠ n in atTop, ρ n ω ≠ ⊤) ∧
        Tendsto (fun n ↦ (ρ n ω).untopD 0) atTop (𝓝 ((τ ω).untopD 0)) := by
  obtain ⟨σ, hσ, hcount, h⟩ := Kallenberg.Internal.Martingale.exists_isStoppingTime_antitone hτ
  let u : ℕ → ℝ≥0 := fun n ↦ 1 / ((n : ℝ≥0) + 1)
  have hu (n : ℕ) : 0 < u n := by positivity
  have hu0 : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hua : Antitone u := fun n k hnk ↦ by
    dsimp only [u]
    gcongr
  have hσw (n : ℕ) : IsWeaklyOptional 𝓕 (σ n) := fun t _ ↦ (hσ n).measurableSet_lt t
  have hρ (n : ℕ) : IsStoppingTime 𝓕 fun ω ↦ σ n ω + u n := (hσw n).isStoppingTime_add (hu n)
  have hle (n : ℕ) (ω : Ω) : τ ω ≤ σ n ω := (h ω).1.le_of_tendsto (h ω).2 n
  have hev (ω : Ω) (hω : τ ω ≠ ⊤) : ∀ᶠ n in atTop, σ n ω ≠ ⊤ :=
    (h ω).2.eventually_ne hω
  have hlim (ω : Ω) (hω : τ ω ≠ ⊤) :
      Tendsto (fun n ↦ (σ n ω + (u n : WithTop ℝ≥0)).untopD 0) atTop (𝓝 ((τ ω).untopD 0)) := by
    have h1 : Tendsto (fun n ↦ (σ n ω).untopD 0 + u n) atTop (𝓝 ((τ ω).untopD 0 + 0)) :=
      ((WithTop.tendsto_untopD 0 hω).comp (h ω).2).add hu0
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hev ω hω] with n hn
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hn
    rw [← hr]
    rfl
  refine ⟨fun n ω ↦ σ n ω + u n, hρ, fun n ↦ ?_, fun n ↦ ?_, fun n k hnk ↦ ?_, fun A hA ↦ ?_,
    fun ω hω n ↦ ?_, fun ω hω ↦ ⟨?_, hlim ω hω⟩⟩
  · refine ((hcount n).image fun r ↦ r + (u n : WithTop ℝ≥0)).mono ?_
    rintro _ ⟨ω, rfl⟩
    exact ⟨_, ⟨ω, rfl⟩, rfl⟩
  · exact (iInf₂_le (u n) (hu n)).trans (Kallenberg.Internal.Martingale.ambientSpace_mono _ (hρ n) fun ω ↦
      add_le_add_left (hle n ω) _)
  · exact Kallenberg.Internal.Martingale.ambientSpace_mono _ _ fun ω ↦
      add_le_add ((h ω).1 hnk) (WithTop.coe_le_coe.2 (hua hnk))
  · have hA' := MeasurableSpace.measurableSet_iInf.1 hA
    rw [(Kallenberg.Internal.Martingale.rightSpace_eq hτ).1, (Kallenberg.Internal.Martingale.rightSpace_eq hτ).2]
    refine ⟨(hA' 0).1, fun t ht ↦ ?_⟩
    have e : A ∩ {ω | τ ω < t} = ⋃ n, A ∩ {ω | σ n ω + (u n : WithTop ℝ≥0) ≤ t} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨h1, h2⟩
        have hω : τ ω ≠ ⊤ := h2.ne_top
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hω
        have h3 : (τ ω).untopD 0 < t := by
          rw [← hr] at h2 ⊢
          exact WithTop.coe_lt_coe.1 h2
        obtain ⟨n, hn1, hn2⟩ := ((hev ω hω).and ((hlim ω hω).eventually_lt_const h3)).exists
        obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hn1
        refine ⟨n, h1, ?_⟩
        rw [← hs] at hn2 ⊢
        exact WithTop.coe_le_coe.2 hn2.le
      · rintro ⟨n, h1, h2⟩
        refine ⟨h1, ?_⟩
        have h3 : σ n ω ≠ ⊤ := by
          intro h3
          rw [h3, WithTop.top_add] at h2
          exact WithTop.not_top_le_coe _ h2
        obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 h3
        refine (hle n ω).trans_lt ?_
        rw [← hs] at h2 ⊢
        exact WithTop.coe_lt_coe.2 ((lt_add_of_pos_right s (hu n)).trans_le (WithTop.coe_le_coe.1 h2))
    rw [e]
    exact MeasurableSet.iUnion fun n ↦ (hA' n).2 t
  · have h1 : σ n ω = ⊤ := top_le_iff.1 (hω ▸ hle n ω)
    simp only [h1, WithTop.top_add]
  · filter_upwards [hev ω hω] with n hn
    exact WithTop.add_ne_top.2 ⟨hn, WithTop.coe_ne_top⟩

/-- The limit of a sequence of measurable maps, with an arbitrary value where there is none, is
measurable. -/
private theorem measurable_limUnder_atTop {α E : Type*} {mα : MeasurableSpace α}
    [NormedAddCommGroup E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {f : ℕ → α → E} (hf : ∀ n, Measurable (f n)) :
    Measurable fun x ↦ limUnder atTop fun n ↦ f n x :=
  (StronglyMeasurable.limUnder fun n ↦ (hf n).stronglyMeasurable).measurable

/-- An adapted process with almost surely continuous paths has at an `𝓕⁺`-optional time `τ` a value
almost surely equal to an `𝓕⁺_τ`-measurable variable. The time `0` is used where `τ = ∞`. -/
private theorem exists_measurable_rightSpace_eval {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {X : ℝ≥0 → Ω → E}
    (hX : Adapted 𝓕 X) (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsWeaklyOptional 𝓕 τ) :
    ∃ V : Ω → E, Measurable[hτ.rightSpace] V ∧ ∀ᵐ ω ∂P, V ω = X ((τ ω).untopD 0) ω := by
  obtain ⟨ρ, hρ, hcount, -, hanti, hinf, htop, hlim⟩ := exists_approx hτ
  have hmeas (n : ℕ) := measurable_eval_of_countable_range hX (hρ n) (hcount n)
  let V : Ω → E := fun ω ↦ limUnder atTop fun n ↦ X ((ρ n ω).untopD 0) ω
  refine ⟨V, ?_, ?_⟩
  · refine Measurable.mono (?_ : Measurable[⨅ n, (hρ n).ambientSpace] V) hinf le_rfl
    refine fun B hB ↦ MeasurableSpace.measurableSet_iInf.2 fun n ↦ ?_
    have h1 : V = fun ω ↦ limUnder atTop fun k ↦ X ((ρ (k + n) ω).untopD 0) ω := by
      funext ω
      have h2 : map (fun k ↦ X ((ρ (k + n) ω).untopD 0) ω) atTop =
          map (fun k ↦ X ((ρ k ω).untopD 0) ω) atTop := by
        conv_rhs => rw [← map_add_atTop_eq_nat n, map_map]
        rfl
      change lim (map _ _) = lim (map _ _)
      rw [h2]
    have h3 : Measurable[(hρ n).ambientSpace] V := by
      rw [h1]
      exact measurable_limUnder_atTop fun k ↦
        (hmeas (k + n)).mono (hanti n (k + n) (Nat.le_add_left n k)) le_rfl
    exact h3 hB
  · filter_upwards [hcont] with ω hω
    refine Tendsto.limUnder_eq ?_
    by_cases h : τ ω = ⊤
    · simp only [htop ω h, h]
      exact tendsto_const_nhds
    · exact (hω.tendsto _).comp (hlim ω h).2

end Approximation

/-! ### The increments of a Brownian motion after an `𝓕⁺`-optional time -/

section Increments

variable [IsProbabilityMeasure P] {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- [kallenberg2021], after Theorem 14.5: all Brownian motions in `ℝᵈ` have the same law on the path
space. -/
theorem map_path_eq_of_isBrownianVec {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {B' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)} (hBm : ∀ t, Measurable (B t))
    (hB : IsBrownianVec B P) (hBm' : ∀ t, Measurable (B' t)) (hB' : IsBrownianVec B' P') :
    P'.map (fun ω t ↦ B' t ω) = P.map fun ω t ↦ B t ω := by
  have hk : (fun s t : ℝ≥0 ↦ (translateKernel B' P').map fun y ↦ y (t - s)) =
      fun s t ↦ (translateKernel B P).map fun y ↦ y (t - s) := by
    funext s t
    refine Kernel.ext fun x ↦ ?_
    rw [(isPathLaw_translateKernel hBm hB x).1, (isPathLaw_translateKernel hBm' hB' x).1]
  have hQ' := (isPathLaw_translateKernel hBm' hB' 0).2
  rw [hk] at hQ'
  have h : translateKernel B' P' 0 = translateKernel B P 0 := by
    refine Measure.ext fun A hA ↦ ?_
    rw [(Kallenberg.Internal.Markov.pathLaw_mixture fun x ↦ (isPathLaw_translateKernel hBm hB x).2).2 _ _
      hQ' A hA, lintegral_dirac' _ ((translateKernel B P).measurable_coe hA)]
  simpa only [translateKernel_apply hBm, translateKernel_apply hBm', zero_add] using h

omit [IsProbabilityMeasure P] in
/-- The increments of a Brownian motion in `ℝᵈ` after a fixed time form a Brownian motion. -/
theorem isBrownianVec_shift (hB : IsBrownianVec B P) (r : ℝ≥0) :
    IsBrownianVec (fun t ω ↦ B (r + t) ω - B r ω) P :=
  ⟨fun i ↦ (hB.isBrownianReal i).shift r,
    hB.iIndepFun.comp (fun _ (f : ℝ≥0 → ℝ) t ↦ f (r + t) - f r) fun _ ↦ by fun_prop⟩

/-- The variables of a process adapted to a filtration are measurable. -/
private theorem measurable_of_adapted {𝓕 : Filtration ℝ≥0 m} (h : Adapted 𝓕 B) (t : ℝ≥0) :
    Measurable (B t) :=
  (h t).mono (𝓕.le t) le_rfl

/-- The process of the increments after a random time is almost everywhere equal to a measurable map
into the path space. -/
private theorem aemeasurable_increments (hBm : ∀ t, Measurable (B t)) (hB : IsBrownianVec B P)
    {σ : Ω → ℝ≥0} (hσ : Measurable σ) :
    AEMeasurable (fun ω (t : ℝ≥0) ↦ B (σ ω + t) ω - B (σ ω) ω) P := by
  have h := aemeasurable_shiftPath_of_ae_continuous hBm (isBrownianVec_iff.1 hB).2.2 hσ
  have h1 : Measurable fun (y : ℝ≥0 → EuclideanSpace ℝ (Fin d)) t ↦ y t - y 0 :=
    measurable_pi_iff.2 fun t ↦ (measurable_pi_apply t).sub (measurable_pi_apply 0)
  convert h1.comp_aemeasurable h using 1
  funext ω t
  simp only [Function.comp_apply, shiftPath, zero_add, add_comm t]

/-- [kallenberg2021], Theorem 14.11 (ii), for an optional time `ρ` with countably many values, on an
event `H` of `𝓕_ρ` where `ρ` is finite. -/
private theorem map_restrict_increments_of_countable_range {𝓕 : Filtration ℝ≥0 m}
    (hB : IsBrownianVec B P) (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) {ρ : Ω → WithTop ℝ≥0}
    (hρ : IsStoppingTime 𝓕 ρ) (hcount : (Set.range ρ).Countable) {H : Set Ω}
    (hH : MeasurableSet[hρ.ambientSpace] H) (hHt : ∀ ω ∈ H, ρ ω ≠ ⊤) :
    (P.restrict H).map (fun ω (t : ℝ≥0) ↦ B ((ρ ω).untopD 0 + t) ω - B ((ρ ω).untopD 0) ω) =
      P H • P.map fun ω t ↦ B t ω := by
  have hBm := measurable_of_adapted hB𝓕.adapted
  have hΔ := aemeasurable_increments hBm hB (hρ.measurable'.untopD 0)
  have hΔr (r : ℝ≥0) : Measurable fun ω (t : ℝ≥0) ↦ B (r + t) ω - B r ω :=
    measurable_pi_iff.2 fun t ↦ (hBm _).sub (hBm _)
  let D : Set ℝ≥0 := {r | (r : WithTop ℝ≥0) ∈ Set.range ρ}
  have hD : D.Countable := hcount.preimage WithTop.coe_injective
  have hHr (r : ℝ≥0) : MeasurableSet[𝓕 r] (H ∩ {ω | ρ ω = r}) := by
    have h : H ∩ {ω | ρ ω = r} = H ∩ {ω | ρ ω ≤ r} ∩ {ω | ρ ω = r} := by
      ext ω
      exact ⟨fun h ↦ ⟨⟨h.1, le_of_eq h.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    rw [h]
    exact (hH.2 r).inter (hρ.measurableSet_eq_of_countable_range hcount r)
  have hdisj : D.PairwiseDisjoint fun r : ℝ≥0 ↦ H ∩ {ω | ρ ω = r} := by
    intro r _ s _ hrs
    refine Set.disjoint_left.2 fun ω h1 h2 ↦ hrs (WithTop.coe_injective ?_)
    exact (h1.2 : ρ ω = r).symm.trans h2.2
  have hun : H = ⋃ r ∈ D, H ∩ {ω | ρ ω = r} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
    refine ⟨fun h ↦ ?_, fun ⟨_, _, h, _⟩ ↦ h⟩
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (hHt ω h)
    exact ⟨r, ⟨ω, hr.symm⟩, h, hr.symm⟩
  refine Measure.ext fun G hG ↦ ?_
  have hun' : (fun ω (t : ℝ≥0) ↦ B ((ρ ω).untopD 0 + t) ω - B ((ρ ω).untopD 0) ω) ⁻¹' G ∩ H =
      ⋃ r ∈ D, (fun ω (t : ℝ≥0) ↦ B (r + t) ω - B r ω) ⁻¹' G ∩ (H ∩ {ω | ρ ω = r}) := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (hHt ω h2)
      rw [← hr] at h1
      exact ⟨r, ⟨ω, hr.symm⟩, h1, h2, hr.symm⟩
    · rintro ⟨r, -, h1, h2, h3⟩
      rw [h3]
      exact ⟨h1, h2⟩
  have hlaw (r : ℝ≥0) : P ((fun ω (t : ℝ≥0) ↦ B (r + t) ω - B r ω) ⁻¹' G ∩ (H ∩ {ω | ρ ω = r})) =
      P (H ∩ {ω | ρ ω = r}) * P.map (fun ω t ↦ B t ω) G := by
    rw [(Indep_iff _ _ _).1 (hB𝓕.indep r) _ _ ⟨G, hG, rfl⟩ (hHr r), mul_comm,
      ← map_path_eq_of_isBrownianVec (B' := fun t ω ↦ B (r + t) ω - B r ω) hBm hB
        (fun t ↦ (hBm _).sub (hBm _)) (isBrownianVec_shift hB r),
      Measure.map_apply (hΔr r) hG]
  rw [Measure.map_apply_of_aemeasurable hΔ.restrict hG, Measure.restrict_apply₀' hH.1.nullMeasurableSet,
    hun', Measure.smul_apply, smul_eq_mul,
    measure_biUnion hD (fun r hr s hs hrs ↦ (hdisj hr hs hrs).mono Set.inter_subset_right
      Set.inter_subset_right) fun r _ ↦ (hΔr r hG).inter (𝓕.le r _ (hHr r))]
  conv_rhs => rw [hun, measure_biUnion hD hdisj fun r _ ↦ 𝓕.le r _ (hHr r), ← ENNReal.tsum_mul_right]
  exact tsum_congr fun r ↦ hlaw r

omit [IsProbabilityMeasure P] in
/-- The integral form of the conclusion of `map_restrict_increments_eq`. -/
private theorem setIntegral_eq_of_map_restrict_eq {T : Type*} [MeasurableSpace T] {Δ : Ω → T}
    (hΔ : AEMeasurable Δ P) {μ : Measure T} {H : Set Ω} (h : (P.restrict H).map Δ = P H • μ)
    {g : T → ℝ} (hg : Measurable g) :
    ∫ ω in H, g (Δ ω) ∂P = P.real H * ∫ y, g y ∂μ := by
  rw [← integral_map (f := g) hΔ.restrict hg.aestronglyMeasurable, h, integral_smul_measure, smul_eq_mul]
  rfl

/-- [kallenberg2021], Theorem 14.11 (ii), on an event `F` of `𝓕⁺_τ` where `τ` is finite: the law on
`F` of the increments `B (τ + t) - B τ` is `P(F)` times the law of `B`. The time `0` is used where
`τ = ∞`. -/
theorem map_restrict_increments_eq {𝓕 : Filtration ℝ≥0 m} (hB : IsBrownianVec B P)
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) {τ : Ω → WithTop ℝ≥0} (hτ : IsWeaklyOptional 𝓕 τ)
    {F : Set Ω} (hF : MeasurableSet[hτ.rightSpace] F) (hFt : ∀ ω ∈ F, τ ω ≠ ⊤) :
    (P.restrict F).map (fun ω (t : ℝ≥0) ↦ B ((τ ω).untopD 0 + t) ω - B ((τ ω).untopD 0) ω) =
      P F • P.map fun ω t ↦ B t ω := by
  have hBm := measurable_of_adapted hB𝓕.adapted
  obtain ⟨ρ, hρ, hcount, hle, -, -, -, hlim⟩ := exists_approx hτ
  have hτm : Measurable τ := (Kallenberg.Internal.Martingale.isWeaklyOptional_iff.1 hτ).measurable'
  have hΔ := aemeasurable_increments hBm hB (hτm.untopD 0)
  have hΔn (n : ℕ) := aemeasurable_increments hBm hB ((hρ n).measurable'.untopD 0)
  let H : ℕ → Set Ω := fun n ↦ F ∩ {ω | ρ n ω ≠ ⊤}
  have hH (n : ℕ) : MeasurableSet[(hρ n).ambientSpace] (H n) :=
    MeasurableSet.inter (hle n F hF) (Kallenberg.Internal.Martingale.measurable_ambientSpace (hρ n)
      (measurableSet_singleton ⊤).compl)
  have hHm (n : ℕ) : MeasurableSet (H n) := (hH n).1
  have hFm : MeasurableSet F := (hle 0 F hF).1
  have hmap (n : ℕ) := map_restrict_increments_of_countable_range hB hB𝓕 (hρ n) (hcount n) (hH n)
    fun ω hω ↦ hω.2
  have : IsFiniteMeasure (P F • P.map fun ω t ↦ B t ω) := Measure.smul_finite _ (measure_ne_top P F)
  refine IsProjectiveLimit.unique (P := fun J : Finset ℝ≥0 ↦
    (P F • P.map fun ω t ↦ B t ω).map J.restrict) (fun J ↦ ?_) fun J ↦ rfl
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  have hJ : Measurable (J.restrict (π := fun _ ↦ EuclideanSpace ℝ (Fin d))) :=
    Finset.measurable_restrict J
  have hconv (g : (J → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ) :
      Tendsto (fun n ↦ ∫ ω in H n, g (J.restrict fun t : ℝ≥0 ↦
          B ((ρ n ω).untopD 0 + t) ω - B ((ρ n ω).untopD 0) ω) ∂P) atTop
        (𝓝 (∫ ω in F, g (J.restrict fun t : ℝ≥0 ↦
          B ((τ ω).untopD 0 + t) ω - B ((τ ω).untopD 0) ω) ∂P)) := by
    simp only [← integral_indicator hFm, ← integral_indicator (hHm _)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖) (fun n ↦ ?_)
      (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ ?_) ?_
    · exact ((g.continuous.measurable.comp hJ).comp_aemeasurable
        (hΔn n)).aestronglyMeasurable.indicator (hHm n)
    · exact (norm_indicator_le_norm_self _ _).trans (g.norm_coe_le_norm _)
    · filter_upwards [(isBrownianVec_iff.1 hB).2.2] with ω hω
      by_cases hωF : ω ∈ F
      · obtain ⟨h1, h2⟩ := hlim ω (hFt ω hωF)
        rw [Set.indicator_of_mem hωF]
        have h3 : Tendsto (fun n ↦ g (J.restrict fun t : ℝ≥0 ↦
            B ((ρ n ω).untopD 0 + t) ω - B ((ρ n ω).untopD 0) ω)) atTop
            (𝓝 (g (J.restrict fun t : ℝ≥0 ↦
              B ((τ ω).untopD 0 + t) ω - B ((τ ω).untopD 0) ω))) := by
          refine (g.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun t ↦ ?_)
          exact ((hω.tendsto _).comp (h2.add_const (t : ℝ≥0))).sub ((hω.tendsto _).comp h2)
        refine h3.congr' ?_
        filter_upwards [h1] with n hn
        have h4 : ω ∈ H n := ⟨hωF, hn⟩
        rw [Set.indicator_of_mem h4]
      · have h1 (n : ℕ) : ω ∉ H n := fun h ↦ hωF h.1
        simp only [Set.indicator_of_notMem hωF, Set.indicator_of_notMem (h1 _)]
        exact tendsto_const_nhds
  have hreal : Tendsto (fun n ↦ P.real (H n)) atTop (𝓝 (P.real F)) := by
    simpa using hconv 1
  have hg : Measurable fun y : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ f (J.restrict y) :=
    f.continuous.measurable.comp hJ
  have hn (n : ℕ) := setIntegral_eq_of_map_restrict_eq (hΔn n) (hmap n) hg
  have h1 := hconv f
  simp only [hn] at h1
  have h2 := tendsto_nhds_unique h1 (hreal.mul_const _)
  rw [integral_map hJ.aemeasurable f.continuous.measurable.aestronglyMeasurable,
    integral_map hJ.aemeasurable f.continuous.measurable.aestronglyMeasurable,
    integral_map (f := fun y ↦ f (J.restrict y)) hΔ.restrict hg.aestronglyMeasurable, h2,
    integral_smul_measure, smul_eq_mul]
  rfl

end Increments

/-! ### From the increments to the strong Markov property and back -/

/-- Almost surely equal events have the same conditional probabilities. -/
private theorem condProb_congr_ae {A A' : Set Ω} (h : A =ᵐ[P] A') : P⟦A | 𝓖⟧ =ᵐ[P] P⟦A' | 𝓖⟧ :=
  condExp_congr_ae (indicator_ae_eq_of_ae_eq_set h)

section Translate

variable [IsProbabilityMeasure P] {E : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
  [MeasurableNeg E] {X : ℝ≥0 → Ω → E}

omit [MeasurableNeg E] in
/-- The laws of the processes `x + X` form a probability kernel. -/
private theorem isMarkovKernel_translateKernel (hX : ∀ t, Measurable (X t)) :
    IsMarkovKernel (translateKernel X P) := by
  refine ⟨fun x ↦ ?_⟩
  rw [translateKernel_apply hX]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_pi_iff.2 fun t ↦ (hX t).const_add x).aemeasurable).2 ‹_›

omit [MeasurableNeg E] in
/-- The law of `x + X` in terms of the law of `X`. -/
private theorem translateKernel_apply_eq (hX : ∀ t, Measurable (X t)) (x : E) {A : Set (ℝ≥0 → E)}
    (hA : MeasurableSet A) :
    translateKernel X P x A = P.map (fun ω t ↦ X t ω) {y | (fun t ↦ x + y t) ∈ A} := by
  have h : Measurable fun (y : ℝ≥0 → E) t ↦ x + y t :=
    measurable_pi_iff.2 fun t ↦ measurable_const.add (measurable_pi_apply t)
  rw [translateKernel_apply hX, Measure.map_apply
    (measurable_pi_iff.2 fun t ↦ (hX t).const_add x) hA]
  exact (Measure.map_apply (f := fun ω t ↦ X t ω) (measurable_pi_iff.2 hX) (h hA)).symm

/-- If `θ - V` has the law of `X` and is independent of `𝓖`, on an event `T` of `𝓖`, and `V` is
`𝓖`-measurable, then the laws of the processes `x + X` give the conditional probabilities of `θ` on
`T`. -/
private theorem condProb_ae_eq_of_increments (hX : ∀ t, Measurable (X t)) (h𝓖 : 𝓖 ≤ m) {T : Set Ω}
    (hT : MeasurableSet[𝓖] T) {V : Ω → E} (hV : Measurable[𝓖] V) {θ : Ω → ℝ≥0 → E} (hθ : Measurable θ)
    (h : ∀ F, MeasurableSet[𝓖] F → F ⊆ T →
      (P.restrict F).map (fun ω t ↦ θ ω t - V ω) = P F • P.map fun ω t ↦ X t ω)
    {A : Set (ℝ≥0 → E)} (hA : MeasurableSet A) :
    P⟦θ ⁻¹' A ∩ T | 𝓖⟧ =ᵐ[P] T.indicator fun ω ↦ (translateKernel X P (V ω)).real A := by
  have := isMarkovKernel_translateKernel (P := P) hX
  have : IsProbabilityMeasure (P.map fun ω t ↦ X t ω) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_iff.2 hX).aemeasurable).2 ‹_›
  have hVm : Measurable V := hV.mono h𝓖 le_rfl
  have hE : MeasurableSet (θ ⁻¹' A ∩ T) := (hθ hA).inter (h𝓖 T hT)
  have hΔ : Measurable fun ω t ↦ θ ω t - V ω :=
    measurable_pi_iff.2 fun t ↦ ((measurable_pi_apply t).comp hθ).sub hVm
  have hadd : Measurable fun (p : E × (ℝ≥0 → E)) t ↦ p.1 + p.2 t :=
    measurable_pi_iff.2 fun t ↦ measurable_fst.add ((measurable_pi_apply t).comp measurable_snd)
  have key (F : Set Ω) (hF : MeasurableSet[𝓖] F) (hFT : F ⊆ T) :
      P (θ ⁻¹' A ∩ F) = ∫⁻ ω in F, translateKernel X P (V ω) A ∂P := by
    have hj : ((P.restrict F).map V).prod (P.map fun ω t ↦ X t ω) =
        (P.restrict F).map fun ω ↦ (V ω, fun t ↦ θ ω t - V ω) := by
      refine Measure.prod_eq fun a b ha hb ↦ ?_
      have h1 := congrArg (fun ν : Measure (ℝ≥0 → E) ↦ ν b)
        (h (V ⁻¹' a ∩ F) (MeasurableSet.inter (hV ha) hF) (Set.inter_subset_right.trans hFT))
      simp only [Measure.map_apply hΔ hb, Measure.restrict_apply (hΔ hb), Measure.smul_apply,
        smul_eq_mul] at h1
      rw [Measure.map_apply (hVm.prodMk hΔ) (ha.prod hb), Measure.map_apply hVm ha,
        Measure.restrict_apply (hVm ha), ← h1,
        Measure.restrict_apply ((hVm.prodMk hΔ) (ha.prod hb))]
      congr 1
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
      tauto
    have h2 := congrArg (fun ν : Measure (E × (ℝ≥0 → E)) ↦
      ν ((fun (p : E × (ℝ≥0 → E)) t ↦ p.1 + p.2 t) ⁻¹' A)) hj
    simp only [Measure.prod_apply (hadd hA), Measure.map_apply (hVm.prodMk hΔ) (hadd hA),
      Measure.restrict_apply ((hVm.prodMk hΔ) (hadd hA))] at h2
    have h3 : (fun ω ↦ (V ω, fun t ↦ θ ω t - V ω)) ⁻¹'
        ((fun (p : E × (ℝ≥0 → E)) t ↦ p.1 + p.2 t) ⁻¹' A) = θ ⁻¹' A := by
      ext ω
      simp only [Set.mem_preimage, add_sub_cancel]
    rw [h3] at h2
    rw [← h2, ← lintegral_map ((translateKernel X P).measurable_coe hA) hVm]
    exact lintegral_congr fun x ↦ (translateKernel_apply_eq hX x hA).symm
  have hmeas : Measurable[𝓖] fun ω ↦ (translateKernel X P (V ω)).real A :=
    (((translateKernel X P).measurable_coe hA).ennreal_toReal).comp hV
  have hint : Integrable (T.indicator fun ω ↦ (translateKernel X P (V ω)).real A) P := by
    refine Integrable.indicator (Integrable.of_bound (hmeas.mono h𝓖 le_rfl).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)) (h𝓖 T hT)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  refine (ae_eq_condExp_of_forall_setIntegral_eq h𝓖 ((integrable_const (1 : ℝ)).indicator hE)
    (fun _ _ _ ↦ hint.integrableOn) (fun F hF _ ↦ ?_)
    (hmeas.indicator hT).stronglyMeasurable.aestronglyMeasurable).symm
  rw [setIntegral_indicator (h𝓖 T hT), integral_indicator_const _ hE, smul_eq_mul, mul_one,
    measureReal_restrict_apply hE, Measure.real, Set.inter_assoc, Set.inter_comm T F,
    key (F ∩ T) (MeasurableSet.inter hF hT) Set.inter_subset_right]
  exact integral_toReal (((translateKernel X P).measurable_coe hA).comp hVm).aemeasurable
    (ae_of_all _ fun ω ↦ measure_lt_top _ _)

/-- The strong Markov property at `τ` for `𝓖`, from the law and the independence of the increments
after `τ`, when `X τ` is almost surely equal to a `𝓖`-measurable variable `V`. The time `0` is used
where `τ = ∞`. -/
private theorem hasStrongMarkovAt_of_increments (hX : ∀ t, Measurable (X t)) (h𝓖 : 𝓖 ≤ m)
    {τ : Ω → WithTop ℝ≥0} (hT : MeasurableSet[𝓖] {ω | τ ω ≠ ⊤}) {V : Ω → E} (hV : Measurable[𝓖] V)
    (hVX : ∀ᵐ ω ∂P, V ω = X ((τ ω).untopD 0) ω)
    (hθ : AEMeasurable (fun ω ↦ shiftPath ((τ ω).untopD 0) fun t ↦ X t ω) P)
    (h : ∀ F, MeasurableSet[𝓖] F → (∀ ω ∈ F, τ ω ≠ ⊤) →
      (P.restrict F).map (fun ω (t : ℝ≥0) ↦ X ((τ ω).untopD 0 + t) ω - X ((τ ω).untopD 0) ω) =
        P F • P.map fun ω t ↦ X t ω) :
    HasStrongMarkovAt X (translateKernel X P) τ 𝓖 P := by
  intro σ A hA hσ
  have h1 := condProb_ae_eq_of_increments hX h𝓖 hT hV hθ.measurable_mk (fun F hF hFT ↦ by
    rw [← h F hF hFT]
    refine Measure.map_congr (ae_restrict_of_ae ?_)
    filter_upwards [hθ.ae_eq_mk, hVX] with ω h1 h2
    funext t
    rw [← h1, h2, shiftPath, add_comm t]) hA
  have h2 : P⟦{ω | shiftPath (σ ω) (fun t ↦ X t ω) ∈ A ∧ τ ω ≠ ⊤} | 𝓖⟧ =ᵐ[P]
      P⟦hθ.mk _ ⁻¹' A ∩ {ω | τ ω ≠ ⊤} | 𝓖⟧ := by
    refine condProb_congr_ae ?_
    filter_upwards [hθ.ae_eq_mk] with ω h3
    refine propext (and_congr_left fun h4 ↦ ?_)
    change shiftPath (σ ω) (fun t ↦ X t ω) ∈ A ↔ hθ.mk _ ω ∈ A
    rw [← h3, hσ ω h4, WithTop.untopD_coe]
  filter_upwards [h1, h2, hVX] with ω h1 h2 h3 hω
  have h4 : ω ∈ {ω | τ ω ≠ ⊤} := hω
  rw [h2, h1, Set.indicator_of_mem h4, h3, hσ ω hω, WithTop.untopD_coe]

/-- Converse of `condProb_ae_eq_of_increments`, for `T = Ω`. -/
private theorem map_restrict_increments_of_condProb (hX : ∀ t, Measurable (X t)) (h𝓖 : 𝓖 ≤ m)
    {V : Ω → E} (hV : Measurable[𝓖] V) {θ : Ω → ℝ≥0 → E} (hθ : Measurable θ)
    (h : ∀ ⦃A⦄, MeasurableSet A →
      P⟦θ ⁻¹' A | 𝓖⟧ =ᵐ[P] fun ω ↦ (translateKernel X P (V ω)).real A)
    {F : Set Ω} (hF : MeasurableSet[𝓖] F) :
    (P.restrict F).map (fun ω t ↦ θ ω t - V ω) = P F • P.map fun ω t ↦ X t ω := by
  have := isMarkovKernel_translateKernel (P := P) hX
  have hVm : Measurable V := hV.mono h𝓖 le_rfl
  have hΔ : Measurable fun ω t ↦ θ ω t - V ω :=
    measurable_pi_iff.2 fun t ↦ ((measurable_pi_apply t).comp hθ).sub hVm
  have hsub : Measurable fun (p : E × (ℝ≥0 → E)) t ↦ p.2 t - p.1 :=
    measurable_pi_iff.2 fun t ↦ ((measurable_pi_apply t).comp measurable_snd).sub measurable_fst
  have hj := Kallenberg.Internal.Markov.map_prodMk_restrict_eq_compProd h𝓖 hV hθ (translateKernel X P)
    ((Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict h𝓖 hV hθ _).1 h) hF
  refine Measure.ext fun G hG ↦ ?_
  have h1 := congrArg (fun ν : Measure (E × (ℝ≥0 → E)) ↦
    ν ((fun (p : E × (ℝ≥0 → E)) t ↦ p.2 t - p.1) ⁻¹' G)) hj
  have h2 (x : E) : translateKernel X P x
      (Prod.mk x ⁻¹' ((fun (p : E × (ℝ≥0 → E)) t ↦ p.2 t - p.1) ⁻¹' G)) =
        P.map (fun ω t ↦ X t ω) G := by
    rw [translateKernel_apply_eq hX x (measurable_prodMk_left (hsub hG))]
    simp only [Set.mem_preimage, add_sub_cancel_left]
    rfl
  simp only [Measure.map_apply (hVm.prodMk hθ) (hsub hG), Measure.compProd_apply (hsub hG), h2,
    lintegral_const, Measure.map_apply hVm MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ] at h1
  rw [Measure.map_apply hΔ hG, Measure.smul_apply, smul_eq_mul, mul_comm, ← h1]
  rfl

omit [MeasurableAdd₂ E] [MeasurableNeg E] [AddCommGroup E] in
/-- A process `Δ` has the law of `X` and is independent of `𝓖` iff on each event `F` of `𝓖` its law
is `P(F)` times that of `X`. -/
private theorem map_restrict_eq_iff (hX : ∀ t, Measurable (X t)) (h𝓖 : 𝓖 ≤ m) {Δ : Ω → ℝ≥0 → E}
    (hΔ : AEMeasurable Δ P) :
    (∀ F, MeasurableSet[𝓖] F → (P.restrict F).map Δ = P F • P.map fun ω t ↦ X t ω) ↔
      @IdentDistrib _ _ _ m m _ (fun ω (t : ℝ≥0) ↦ X t ω) Δ P P ∧
        Indep (MeasurableSpace.comap Δ inferInstance) 𝓖 P := by
  have hXm : AEMeasurable (fun ω t ↦ X t ω) P := (measurable_pi_iff.2 hX).aemeasurable
  constructor
  · intro h
    have h1 := h Set.univ MeasurableSet.univ
    rw [Measure.restrict_univ, measure_univ, one_smul] at h1
    refine ⟨⟨hXm, hΔ, h1.symm⟩, (Indep_iff _ _ _).2 ?_⟩
    rintro _ F ⟨G, hG, rfl⟩ hF
    have h2 := congrArg (fun ν : Measure (ℝ≥0 → E) ↦ ν G) (h F hF)
    simp only [Measure.map_apply_of_aemeasurable hΔ.restrict hG, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply₀' (h𝓖 F hF).nullMeasurableSet] at h2
    rw [h2, ← h1, Measure.map_apply_of_aemeasurable hΔ hG, mul_comm]
  · rintro ⟨h1, h2⟩ F hF
    refine Measure.ext fun G hG ↦ ?_
    rw [Measure.map_apply_of_aemeasurable hΔ.restrict hG,
      Measure.restrict_apply₀' (h𝓖 F hF).nullMeasurableSet, (Indep_iff _ _ _).1 h2 _ F ⟨G, hG, rfl⟩ hF,
      h1.map_eq, Measure.smul_apply, Measure.map_apply_of_aemeasurable hΔ hG, smul_eq_mul, mul_comm]

end Translate

/-! ### 14.11 -/

section StrongMarkov

variable [IsProbabilityMeasure P] {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- The σ-field `𝓕⁺_τ` is contained in the ambient σ-field, and contains the event `{τ < ∞}`. -/
private theorem rightSpace_le_and_measurableSet_ne_top {𝓕 : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsWeaklyOptional 𝓕 τ) :
    hτ.rightSpace ≤ m ∧ MeasurableSet[hτ.rightSpace] {ω | τ ω ≠ ⊤} := by
  rw [(Kallenberg.Internal.Martingale.rightSpace_eq hτ).1]
  exact ⟨fun _ h ↦ h.1,
    Kallenberg.Internal.Martingale.measurable_ambientSpace _ (measurableSet_singleton ⊤).compl⟩

/-- [kallenberg2021], Theorem 14.11 (i), for an `𝓕⁺`-optional time that may be infinite: the strong
Markov property holds on `{τ < ∞}`. The book states it for `τ < ∞`. -/
theorem hasStrongMarkovAt_of_isWeaklyOptional {𝓕 : Filtration ℝ≥0 m} (hB : IsBrownianVec B P)
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) {τ : Ω → WithTop ℝ≥0} (hτ : IsWeaklyOptional 𝓕 τ) :
    HasStrongMarkovAt B (translateKernel B P) τ hτ.rightSpace P := by
  have hBm := measurable_of_adapted hB𝓕.adapted
  have hcont := (isBrownianVec_iff.1 hB).2.2
  obtain ⟨hle, hT⟩ := rightSpace_le_and_measurableSet_ne_top hτ
  obtain ⟨V, hV, hVB⟩ := exists_measurable_rightSpace_eval hB𝓕.adapted hcont hτ
  have hτm : Measurable τ := (Kallenberg.Internal.Martingale.isWeaklyOptional_iff.1 hτ).measurable'
  exact hasStrongMarkovAt_of_increments hBm hle hT hV hVB
    (aemeasurable_shiftPath_of_ae_continuous hBm hcont (hτm.untopD 0)) fun F hF hFt ↦
      map_restrict_increments_eq hB hB𝓕 hτ hF hFt

/-- [kallenberg2021], Theorem 14.11 (Hunt): let `B` be an `𝓕`-Brownian motion in `ℝᵈ` and `τ` a
finite `𝓕⁺`-optional time, with σ-field `𝓕⁺_τ`. Then (i) `B` has the strong Markov property at `τ`
for `𝓕⁺_τ`, where `P_x` is the law of `x + B`, and (ii) the process `B (τ + t) - B τ`, `t ≥ 0`, has
the law of `B` and is independent of `𝓕⁺_τ`. The equivalence of (i) and (ii) is
`hasStrongMarkovAt_iff_identDistrib_and_indep`. -/
theorem hasStrongMarkovAt_and_identDistrib_and_indep {𝓕 : Filtration ℝ≥0 m} (hB : IsBrownianVec B P)
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) {τ : Ω → ℝ≥0}
    (hτ : IsWeaklyOptional 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0)) :
    HasStrongMarkovAt B (translateKernel B P) (fun ω ↦ (τ ω : WithTop ℝ≥0)) hτ.rightSpace P ∧
      IdentDistrib (fun ω (t : ℝ≥0) ↦ B t ω) (fun ω (t : ℝ≥0) ↦ B (τ ω + t) ω - B (τ ω) ω) P P ∧
      Indep (MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ B (τ ω + t) ω - B (τ ω) ω) inferInstance)
        hτ.rightSpace P := by
  have hBm := measurable_of_adapted hB𝓕.adapted
  have hτm : Measurable τ :=
    ((Kallenberg.Internal.Martingale.isWeaklyOptional_iff.1 hτ).measurable').untopD 0
  exact ⟨hasStrongMarkovAt_of_isWeaklyOptional hB hB𝓕 hτ,
    (map_restrict_eq_iff hBm (rightSpace_le_and_measurableSet_ne_top hτ).1
      (aemeasurable_increments hBm hB hτm)).1 fun F hF ↦
        map_restrict_increments_eq hB hB𝓕 hτ hF fun _ _ ↦ WithTop.coe_ne_top⟩

/-- [kallenberg2021], Theorem 14.11, the equivalence of (i) and (ii), for any finite random time `τ`
and any σ-field `𝓖` such that `B τ` is almost surely equal to a `𝓖`-measurable variable. Neither
property is assumed, and nothing is assumed about the independence of `B` and `𝓖`. -/
theorem hasStrongMarkovAt_iff_identDistrib_and_indep (hBm : ∀ t, Measurable (B t))
    (hB : IsBrownianVec B P) {τ : Ω → ℝ≥0} (hτ : Measurable τ) {𝓖 : MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ m)
    (hBτ : AEStronglyMeasurable[𝓖] (fun ω ↦ B (τ ω) ω) P) :
    HasStrongMarkovAt B (translateKernel B P) (fun ω ↦ (τ ω : WithTop ℝ≥0)) 𝓖 P ↔
      @IdentDistrib _ _ _ m m _ (fun ω (t : ℝ≥0) ↦ B t ω)
          (fun ω (t : ℝ≥0) ↦ B (τ ω + t) ω - B (τ ω) ω) P P ∧
        Indep (MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ B (τ ω + t) ω - B (τ ω) ω) inferInstance)
          𝓖 P := by
  rw [← map_restrict_eq_iff hBm h𝓖 (aemeasurable_increments hBm hB hτ)]
  obtain ⟨V, hV, hVB⟩ := hBτ
  have hθ := aemeasurable_shiftPath_of_ae_continuous hBm (isBrownianVec_iff.1 hB).2.2 hτ
  constructor
  · intro h F hF
    have h1 := map_restrict_increments_of_condProb (P := P) hBm h𝓖 hV.measurable hθ.measurable_mk
      (fun A hA ↦ ?_) hF
    · rw [← h1]
      refine Measure.map_congr (ae_restrict_of_ae ?_)
      filter_upwards [hθ.ae_eq_mk, hVB] with ω h2 h3
      funext t
      rw [← h2, ← h3, shiftPath, add_comm t]
    · have h2 : P⟦hθ.mk _ ⁻¹' A | 𝓖⟧ =ᵐ[P] P⟦{ω | shiftPath (τ ω) (fun t ↦ B t ω) ∈ A ∧
          (τ ω : WithTop ℝ≥0) ≠ ⊤} | 𝓖⟧ := by
        refine condProb_congr_ae ?_
        filter_upwards [hθ.ae_eq_mk] with ω h3
        refine propext ?_
        change hθ.mk _ ω ∈ A ↔ shiftPath (τ ω) (fun t ↦ B t ω) ∈ A ∧ (τ ω : WithTop ℝ≥0) ≠ ⊤
        rw [← h3]
        exact ⟨fun h ↦ ⟨h, WithTop.coe_ne_top⟩, fun h ↦ h.1⟩
      filter_upwards [h2, h τ hA fun _ _ ↦ rfl, hVB] with ω h3 h4 h5
      rw [h3, h4 WithTop.coe_ne_top, h5]
  · intro h
    refine hasStrongMarkovAt_of_increments hBm h𝓖 ?_ hV.measurable
      (hVB.mono fun ω hω ↦ hω.symm) hθ fun F hF _ ↦ h F hF
    simp only [ne_eq, WithTop.coe_ne_top, not_false_eq_true, Set.ofPred_true, MeasurableSet.univ]

/-- The equivalence `hasStrongMarkovAt_iff_identDistrib_and_indep` applies in the situation of
Theorem 14.11: there `B τ` is almost surely equal to an `𝓕⁺_τ`-measurable variable. The paths are
continuous only almost surely, so `B τ` itself need not be measurable. -/
theorem aestronglyMeasurable_rightSpace_eval {𝓕 : Filtration ℝ≥0 m} (hB : IsBrownianVec B P)
    (hB𝓕 : Adapted 𝓕 B) {τ : Ω → ℝ≥0} (hτ : IsWeaklyOptional 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0)) :
    AEStronglyMeasurable[hτ.rightSpace] (fun ω ↦ B (τ ω) ω) P := by
  obtain ⟨V, hV, hVB⟩ := exists_measurable_rightSpace_eval hB𝓕 (isBrownianVec_iff.1 hB).2.2 hτ
  exact ⟨V, hV.stronglyMeasurable, hVB.mono fun ω hω ↦ hω.symm⟩

end StrongMarkov

/-! ### 14.12 -/

section Bessel

variable [IsProbabilityMeasure P] {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- [kallenberg2021], Corollary 14.12: for a Brownian motion `B` in `ℝᵈ`, the law of the process
`|x + B|` depends only on `|x|`, since the law of `B` is invariant under the linear isometries. -/
theorem map_nnnorm_add_eq_of_norm_eq (hBm : ∀ t, Measurable (B t)) (hB : IsBrownianVec B P)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : ‖x‖ = ‖y‖) :
    P.map (fun ω t ↦ ‖x + B t ω‖₊) = P.map fun ω t ↦ ‖y + B t ω‖₊ := by
  obtain ⟨f, hf⟩ : ∃ f : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), f x = y :=
    ⟨_, Submodule.reflection_sub hxy⟩
  have hg : Measurable fun (z : ℝ≥0 → EuclideanSpace ℝ (Fin d)) t ↦ ‖y + z t‖₊ :=
    measurable_pi_iff.2 fun t ↦ (measurable_const.add (measurable_pi_apply t)).nnnorm
  have hfm (t : ℝ≥0) : Measurable fun ω ↦ f (B t ω) := f.continuous.measurable.comp (hBm t)
  have h1 := congrArg (Measure.map fun (z : ℝ≥0 → EuclideanSpace ℝ (Fin d)) t ↦ ‖y + z t‖₊)
    (map_path_eq_of_isBrownianVec hBm hB hfm (isBrownianVec_linearIsometryEquiv hB f))
  rw [Measure.map_map hg (measurable_pi_iff.2 hfm), Measure.map_map hg (measurable_pi_iff.2 hBm)] at h1
  have h2 : (fun ω (t : ℝ≥0) ↦ ‖x + B t ω‖₊) = fun ω t ↦ ‖y + f (B t ω)‖₊ := by
    funext ω t
    rw [← hf, ← map_add, f.nnnorm_map]
  rw [h2]
  exact h1

/-- [kallenberg2021], Corollary 14.12: if `Q_{|x|}` is the law of `|x + B|` for every `x`, then
`Q_{|x|}` is the path law started from `|x|` for the transition kernels given by `Q`. -/
private theorem isPathLaw_nnnorm {𝓕 : Filtration ℝ≥0 m} (hB : IsBrownianVec B P)
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) {Q : Kernel ℝ≥0 (ℝ≥0 → ℝ≥0)} [IsMarkovKernel Q]
    (hQ : ∀ x : EuclideanSpace ℝ (Fin d), Q ‖x‖₊ = P.map fun ω t ↦ ‖x + B t ω‖₊)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsPathLaw (fun s t ↦ Q.map fun y ↦ y (t - s)) (Measure.dirac ‖x‖₊) (Q ‖x‖₊) := by
  have hBm := measurable_of_adapted hB𝓕.adapted
  have h := hasTransitionKernels_const_add hB𝓕 (fun s t hst ↦ by
    rw [(hasLaw_sub_of_isBrownianVec hB hst).map_eq, (hasLaw_of_isBrownianVec hB _).map_eq]) x
  have hn : HasTransitionKernels (fun t ω ↦ ‖x + B t ω‖₊) 𝓕 (fun s t ↦ Q.map fun y ↦ y (t - s)) P := by
    refine ⟨fun t ↦ measurable_nnnorm.comp (h.adapted t),
      fun s t _ ↦ Kernel.IsMarkovKernel.map Q (measurable_pi_apply (t - s)), fun s t hst S hS ↦ ?_⟩
    refine (h.condProb hst (measurable_nnnorm hS)).trans (ae_of_all _ fun ω ↦ ?_)
    have hm (z : EuclideanSpace ℝ (Fin d)) : Measurable fun ω (u : ℝ≥0) ↦ z + B u ω :=
      measurable_pi_iff.2 fun u ↦ (hBm u).const_add z
    simp only [Measure.real]
    rw [Kernel.map_apply _ (measurable_pi_apply _), Kernel.map_apply _ (measurable_pi_apply _), hQ,
      translateKernel_apply hBm, Measure.map_map (measurable_pi_apply _) (hm _),
      Measure.map_map (measurable_pi_apply _) (measurable_pi_iff.2 fun u ↦
        ((hBm u).const_add _).nnnorm),
      Measure.map_apply ((measurable_pi_apply _).comp (hm _)) (measurable_nnnorm hS),
      Measure.map_apply ((measurable_pi_apply _).comp (measurable_pi_iff.2 fun u ↦
        ((hBm u).const_add _).nnnorm)) hS]
    rfl
  have h0 : P.map (fun ω ↦ ‖x + B ⊥ ω‖₊) = Measure.dirac ‖x‖₊ := by
    have h1 : (fun ω ↦ ‖x + B ⊥ ω‖₊) =ᵐ[P] fun _ ↦ ‖x‖₊ := by
      filter_upwards [ae_all_iff.2 fun i ↦ (hB.isBrownianReal i).eval_zero_ae_eq_zero] with ω hω
      have h2 : B ⊥ ω = 0 := by
        ext i
        exact hω i
      rw [h2, add_zero]
    rw [Measure.map_congr h1, Measure.map_const, measure_univ, one_smul]
  have h1 := Kallenberg.Internal.Markov.isPathLaw_map hn
  rwa [h0, ← hQ x] at h1

/-- [kallenberg2021], Corollary 14.12: if `Q_{|x|}` is the law of `|x + B|` for every `x`, then
`|B|` has the strong Markov property for `Q`, by Theorem 14.11. -/
private theorem hasStrongMarkovAt_nnnorm {𝓕 : Filtration ℝ≥0 m} (hB : IsBrownianVec B P)
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) {Q : Kernel ℝ≥0 (ℝ≥0 → ℝ≥0)}
    (hQ : ∀ x : EuclideanSpace ℝ (Fin d), Q ‖x‖₊ = P.map fun ω t ↦ ‖x + B t ω‖₊)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsWeaklyOptional 𝓕 τ) :
    HasStrongMarkovAt (fun t ω ↦ ‖B t ω‖₊) Q τ hτ.rightSpace P := by
  have hBm := measurable_of_adapted hB𝓕.adapted
  intro σ A hA hσ
  have hn : Measurable fun (y : ℝ≥0 → EuclideanSpace ℝ (Fin d)) t ↦ ‖y t‖₊ :=
    measurable_pi_iff.2 fun t ↦ (measurable_pi_apply t).nnnorm
  filter_upwards [hasStrongMarkovAt_of_isWeaklyOptional hB hB𝓕 hτ σ (hn hA) hσ] with ω hω hne
  refine (hω hne).trans ?_
  simp only [Measure.real]
  rw [hQ, translateKernel_apply hBm,
    Measure.map_apply (measurable_pi_iff.2 fun u ↦ (hBm u).const_add _) (hn hA),
    Measure.map_apply (measurable_pi_iff.2 fun u ↦ ((hBm u).const_add _).nnnorm) hA]
  rfl

/-- [kallenberg2021], Corollary 14.12: for an `𝓕`-Brownian motion `B` in `ℝᵈ`, the process `|B|` is
a strong `𝓕⁺`-Markov process, with state space `[0, ∞)`. There is a kernel `r ↦ Q_r` on the path
space such that `Q_{|x|}` is the law of `|x + B|` for every `x`; the `Q_r` are the path laws, in the
sense of Chapter 11, of one family of transition kernels; and `|B|` has the strong Markov property
for them at every `𝓕⁺`-optional time, on the event where it is finite. For `d ≥ 1` the first
property determines `Q`. For `d = 0` it only determines `Q_0`. -/
theorem exists_kernel_isPathLaw_and_hasStrongMarkovAt_nnnorm {𝓕 : Filtration ℝ≥0 m}
    (hB : IsBrownianVec B P) (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) :
    ∃ Q : Kernel ℝ≥0 (ℝ≥0 → ℝ≥0),
      (∀ x : EuclideanSpace ℝ (Fin d), Q ‖x‖₊ = P.map fun ω t ↦ ‖x + B t ω‖₊) ∧
      (∀ r, IsPathLaw (fun s t ↦ Q.map fun y ↦ y (t - s)) (Measure.dirac r) (Q r)) ∧
      ∀ (τ : Ω → WithTop ℝ≥0) (hτ : IsWeaklyOptional 𝓕 τ),
        HasStrongMarkovAt (fun t ω ↦ ‖B t ω‖₊) Q τ hτ.rightSpace P := by
  have hBm := measurable_of_adapted hB𝓕.adapted
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hc : Measurable fun (r : ℝ≥0) (_ : ℝ≥0) ↦ r := measurable_pi_iff.2 fun _ ↦ measurable_id
    let Q : Kernel ℝ≥0 (ℝ≥0 → ℝ≥0) := Kernel.deterministic _ hc
    have hQr (r : ℝ≥0) : Q r = Measure.dirac fun _ ↦ r := Kernel.deterministic_apply hc r
    have hQ (x : EuclideanSpace ℝ (Fin 0)) : Q ‖x‖₊ = P.map fun ω t ↦ ‖x + B t ω‖₊ := by
      have h : (fun ω t ↦ ‖x + B t ω‖₊) = fun (_ : Ω) (_ : ℝ≥0) ↦ ‖x‖₊ := by
        funext ω t
        rw [Subsingleton.elim (x + B t ω) x]
      rw [h, Measure.map_const, measure_univ, one_smul, hQr]
    refine ⟨Q, hQ, fun r ↦ ?_, fun τ hτ ↦ hasStrongMarkovAt_nnnorm hB hB𝓕 hQ hτ⟩
    have h : HasTransitionKernels (fun (_ : ℝ≥0) (_ : Ω) ↦ r) 𝓕
        (fun s t ↦ Q.map fun y ↦ y (t - s)) P := by
      refine ⟨fun _ ↦ measurable_const,
        fun s t _ ↦ Kernel.IsMarkovKernel.map Q (measurable_pi_apply (t - s)), fun s t _ S hS ↦ ?_⟩
      have h1 : (Q.map (fun y ↦ y (t - s)) r).real S = S.indicator (fun _ ↦ 1) r := by
        rw [Measure.real, Kernel.map_apply _ (measurable_pi_apply _), hQr,
          Measure.map_dirac' (measurable_pi_apply _), Measure.dirac_apply' _ hS]
        by_cases hr : r ∈ S <;> simp [hr]
      have h2 : ((fun _ : Ω ↦ r) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) =
          fun _ ↦ S.indicator (fun _ ↦ 1) r := rfl
      simp only [h1, h2, condExp_const (𝓕.le s)]
      exact EventuallyEq.rfl
    have h1 := Kallenberg.Internal.Markov.isPathLaw_map h
    rwa [Measure.map_const, measure_univ, one_smul, Measure.map_const, measure_univ, one_smul,
      ← hQr] at h1
  · let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have he : ‖e‖ = 1 := by simp [e]
    have hre (r : ℝ≥0) : ‖(r : ℝ) • e‖₊ = r := by
      ext
      rw [coe_nnnorm, norm_smul, he, mul_one, Real.norm_of_nonneg r.coe_nonneg]
    have hn : Measurable fun (y : ℝ≥0 → EuclideanSpace ℝ (Fin d)) t ↦ ‖y t‖₊ :=
      measurable_pi_iff.2 fun t ↦ (measurable_pi_apply t).nnnorm
    have hem : Measurable fun r : ℝ≥0 ↦ (r : ℝ) • e := measurable_coe_nnreal_real.smul_const e
    have hmk := isMarkovKernel_translateKernel (P := P) hBm
    let Q : Kernel ℝ≥0 (ℝ≥0 → ℝ≥0) := ((translateKernel B P).map fun y t ↦ ‖y t‖₊).comap _ hem
    have hQm : IsMarkovKernel Q := by
      have := Kernel.IsMarkovKernel.map (translateKernel B P) hn
      exact Kernel.IsMarkovKernel.comap _ hem
    have hQ (x : EuclideanSpace ℝ (Fin d)) : Q ‖x‖₊ = P.map fun ω t ↦ ‖x + B t ω‖₊ := by
      rw [← map_nnnorm_add_eq_of_norm_eq hBm hB (x := ((‖x‖₊ : ℝ≥0) : ℝ) • e) (y := x)
        (congrArg NNReal.toReal (hre ‖x‖₊)), Kernel.comap_apply, Kernel.map_apply _ hn,
        translateKernel_apply hBm,
        Measure.map_map hn (measurable_pi_iff.2 fun u ↦ (hBm u).const_add _)]
      rfl
    refine ⟨Q, hQ, fun r ↦ ?_, fun τ hτ ↦ hasStrongMarkovAt_nnnorm hB hB𝓕 hQ hτ⟩
    have h := isPathLaw_nnnorm hB hB𝓕 hQ ((r : ℝ) • e)
    rwa [hre r] at h

end Bessel

end Kallenberg.Internal.Brownian
