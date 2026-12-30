/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.JumpProcess.Definitions
import Kallenberg.Internal.Martingale.OptionalTimes
import Kallenberg.Internal.Markov.StrongMarkov
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Auxiliary results ([kallenberg2021], 13.1)

Lemmas for the proofs of the statements of `Kallenberg.JumpProcess.Basic`. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.JumpProcess

/-! ### Paths that are constant just after each time -/

section Paths

variable {S : Type*}

/-- A path which keeps its value just after `t` has eventually this value along a sequence that
tends to `t` from the right. -/
private theorem eventually_eq_of_tendsto {x : ℝ≥0 → S} {t : ℝ≥0} (hx : ∀ᶠ s in 𝓝[>] t, x s = x t)
    {u : ℕ → ℝ≥0} (hu : Tendsto u atTop (𝓝 t)) (hle : ∀ᶠ n in atTop, t ≤ u n) :
    ∀ᶠ n in atTop, x (u n) = x t := by
  filter_upwards [hu.eventually (eventually_nhdsWithin_iff.1 hx), hle] with n hn hle
  rcases hle.eq_or_lt with h | h
  · rw [← h]
  · exact hn h

/-- The shifted path keeps its value just after each time. -/
private theorem eventually_shift {x : ℝ≥0 → S} (hx : ∀ t, ∀ᶠ s in 𝓝[>] t, x s = x t) (r t : ℝ≥0) :
    ∀ᶠ s in 𝓝[>] t, x (r + s) = x (r + t) := by
  have h : Tendsto (fun s ↦ r + s) (𝓝 t) (𝓝 (r + t)) := (continuous_const_add r).tendsto t
  filter_upwards [(h.eventually (eventually_nhdsWithin_iff.1 (hx (r + t)))).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s hs hts
  exact hs (add_lt_add_right hts r)

/-- The path stopped at a fixed time keeps its value just after each time. -/
private theorem eventually_stop {x : ℝ≥0 → S} (hx : ∀ t, ∀ᶠ s in 𝓝[>] t, x s = x t) (r t : ℝ≥0) :
    ∀ᶠ s in 𝓝[>] t, x (min s r) = x (min t r) := by
  rcases lt_or_ge t r with h | h
  · filter_upwards [hx t, (Iio_mem_nhds h |> mem_nhdsWithin_of_mem_nhds : Set.Iio r ∈ 𝓝[>] t)] with s hs hsr
    rw [min_eq_left h.le, min_eq_left (show s ≤ r from le_of_lt hsr), hs]
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [min_eq_right h, min_eq_right (h.trans (le_of_lt hs))]

end Paths

/-! ### Measurability of the value at a random time -/

section Measurability

variable {Ω S : Type*} [MeasurableSpace S]

/-- A map which is at each point the eventual value of a sequence of measurable maps is measurable.
-/
private theorem measurable_of_eventually_eq {mΩ : MeasurableSpace Ω} {f : ℕ → Ω → S} {g : Ω → S}
    (hf : ∀ n, Measurable (f n)) (h : ∀ ω, ∀ᶠ n in atTop, f n ω = g ω) : Measurable g := by
  intro B hB
  have e : g ⁻¹' B = ⋃ N, ⋂ n ≥ N, f n ⁻¹' B := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro hω
      obtain ⟨N, hN⟩ := eventually_atTop.1 (h ω)
      exact ⟨N, fun n hn ↦ by rwa [hN n hn]⟩
    · rintro ⟨N, hN⟩
      obtain ⟨n, h1, h2⟩ := ((h ω).and (eventually_ge_atTop N)).exists
      exact h1 ▸ hN n h2
  rw [e]
  exact MeasurableSet.iUnion fun N ↦ MeasurableSet.biInter (Set.to_countable _) fun n _ ↦ hf n hB

/-- The times `r + 1 / (n + 1)` tend to `r`. -/
private theorem tendsto_add_one_div (r : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ r + 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 r) := by
  have h := (tendsto_const_nhds (x := r)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  rwa [add_zero] at h

/-- Rounding of a time from above: a measurable approximation from the right by times in a countable
set. -/
private theorem exists_rounding : ∃ (k : ℕ → ℝ≥0 → ℕ) (c : ℕ → ℕ → ℝ≥0), (∀ n, Measurable (k n)) ∧
    (∀ n r, r ≤ c n (k n r)) ∧ ∀ r, Tendsto (fun n ↦ c n (k n r)) atTop (𝓝 r) := by
  have h0 (n : ℕ) : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
  have h1 (n : ℕ) (r : ℝ≥0) :
      r ≤ ((⌊((n : ℝ≥0) + 1) * r⌋₊ : ℝ≥0) + 1) / ((n : ℝ≥0) + 1) := by
    rw [le_div_iff₀ (h0 n), mul_comm]
    exact (Nat.lt_floor_add_one _).le
  have h2 (n : ℕ) (r : ℝ≥0) :
      ((⌊((n : ℝ≥0) + 1) * r⌋₊ : ℝ≥0) + 1) / ((n : ℝ≥0) + 1) ≤ r + 1 / ((n : ℝ≥0) + 1) := by
    rw [div_le_iff₀ (h0 n), add_mul r, one_div, inv_mul_cancel₀ (h0 n).ne', mul_comm r]
    exact add_le_add_left (Nat.floor_le zero_le) 1
  exact ⟨fun n r ↦ ⌊((n : ℝ≥0) + 1) * r⌋₊, fun n k ↦ ((k : ℝ≥0) + 1) / ((n : ℝ≥0) + 1),
    fun n ↦ (measurable_id.const_mul _).nat_floor, h1, fun r ↦
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_add_one_div r)
        (fun n ↦ h1 n r) fun n ↦ h2 n r⟩

/-- The value at a random time of a process whose paths keep their value just after each time. -/
private theorem measurable_eval {mΩ : MeasurableSpace Ω} {Y : ℝ≥0 → Ω → S} (hY : ∀ t, Measurable (Y t))
    (hYr : ∀ ω t, ∀ᶠ s in 𝓝[>] t, Y s ω = Y t ω) {σ : Ω → ℝ≥0} (hσ : Measurable σ) :
    Measurable fun ω ↦ Y (σ ω) ω := by
  obtain ⟨k, c, hk, hle, hlim⟩ := exists_rounding
  refine measurable_of_eventually_eq (f := fun n ω ↦ Y (c n (k n (σ ω))) ω) (fun n ↦ ?_) fun ω ↦
    eventually_eq_of_tendsto (x := fun t ↦ Y t ω) (hYr ω (σ ω)) (hlim _) (.of_forall fun n ↦ hle n _)
  have h1 : Measurable fun p : ℕ × Ω ↦ Y (c n p.1) p.2 :=
    measurable_from_prod_countable_right fun j ↦ hY (c n j)
  exact h1.comp (((hk n).comp hσ).prodMk measurable_id)

/-- For a process whose paths are almost surely of pure jump type, the shifted process at a random
time is almost everywhere equal to a measurable map into the path space. -/
private theorem aemeasurable_shiftPath {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → S} (hX : ∀ t, Measurable (X t)) (hj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω)
    {σ : Ω → ℝ≥0} (hσ : Measurable σ) : AEMeasurable (fun ω ↦ shiftPath (σ ω) fun t ↦ X t ω) P := by
  classical
  obtain ⟨N, hN, hNm, hPN⟩ := exists_measurable_superset_of_null (ae_iff.1 hj)
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  let x₀ : S := X 0 (Classical.arbitrary Ω)
  let Y : ℝ≥0 → Ω → S := fun t ω ↦ if ω ∈ N then x₀ else X t ω
  have hY (t : ℝ≥0) : Measurable (Y t) := Measurable.ite hNm measurable_const (hX t)
  have hYr (ω : Ω) (t : ℝ≥0) : ∀ᶠ s in 𝓝[>] t, Y s ω = Y t ω := by
    by_cases hω : ω ∈ N
    · simp only [Y, ite_eq_left hω, eventually_true]
    · simpa only [Y, ite_eq_right hω] using (not_not.1 fun h ↦ hω (hN h)).eventually_right t
  refine ⟨fun ω s ↦ Y (s + σ ω) ω, measurable_pi_iff.2 fun s ↦ ?_, ?_⟩
  · exact measurable_eval (Y := fun t ω ↦ Y (s + t) ω) (fun t ↦ hY _)
      (fun ω t ↦ eventually_shift (x := fun t ↦ Y t ω) (hYr ω) s t) hσ
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hPN] with ω hω
    funext s
    simp only [shiftPath, Y, ite_eq_right hω]

end Measurability

/-! ### Conditional probabilities and integrals over events -/

section CondProb

variable {Ω S : Type*} {𝓖 : MeasurableSpace Ω} {m : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] [MeasurableSpace S]

/-- The integral form of a formula for a conditional probability, on an event where it holds. -/
private theorem measure_inter_eq_lintegral (h𝓖 : 𝓖 ≤ m) {E H : Set Ω} (hE : NullMeasurableSet E P)
    (hH : MeasurableSet[𝓖] H) {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) (hf1 : ∀ ω, f ω ≤ 1)
    (h : ∀ᵐ ω ∂P, ω ∈ H → (P⟦E | 𝓖⟧) ω = (f ω).toReal) : P (E ∩ H) = ∫⁻ ω in H, f ω ∂P := by
  have hint : Integrable (E.indicator fun _ ↦ (1 : ℝ)) P := (integrable_const (1 : ℝ)).indicator₀ hE
  have h1 := setIntegral_condExp h𝓖 hint hH
  rw [setIntegral_congr_ae (h𝓖 H hH) h, integral_toReal hf.restrict
    (ae_of_all _ fun ω ↦ (hf1 ω).trans_lt ENNReal.one_lt_top),
    integral_indicator₀ (hE.mono_ac Measure.restrict_le_self.absolutelyContinuous),
    setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    Measure.restrict_apply₀' (h𝓖 H hH).nullMeasurableSet] at h1
  refine ((ENNReal.toReal_eq_toReal_iff' ?_ (measure_ne_top _ _)).1 h1).symm
  refine ne_top_of_le_ne_top (measure_ne_top P H) ?_
  calc ∫⁻ ω in H, f ω ∂P ≤ ∫⁻ _ in H, 1 ∂P := lintegral_mono fun ω ↦ hf1 ω
    _ = P H := by simp

/-- A formula for a conditional probability on an event `T`, from its integral form. -/
private theorem condProb_ae_eq_of_lintegral (h𝓖 : 𝓖 ≤ m) {E T : Set Ω} (hE : NullMeasurableSet E P)
    (hT : MeasurableSet[𝓖] T) (hET : E ⊆ T) {f g : Ω → ℝ≥0∞} (hg : Measurable[𝓖] g) (hgf : g =ᵐ[P] f)
    (hf1 : ∀ ω, f ω ≤ 1)
    (h : ∀ F, MeasurableSet[𝓖] F → F ⊆ T → P (E ∩ F) = ∫⁻ ω in F, f ω ∂P) :
    ∀ᵐ ω ∂P, ω ∈ T → (P⟦E | 𝓖⟧) ω = (f ω).toReal := by
  have hint : Integrable (E.indicator fun _ ↦ (1 : ℝ)) P := (integrable_const (1 : ℝ)).indicator₀ hE
  have hgm : Measurable g := hg.mono h𝓖 le_rfl
  have hg1 : ∀ᵐ ω ∂P, g ω ≤ 1 := hgf.mono fun ω hω ↦ hω ▸ hf1 ω
  have hgint : Integrable (T.indicator fun ω ↦ (g ω).toReal) P := by
    refine Integrable.indicator (Integrable.of_bound hgm.ennreal_toReal.aestronglyMeasurable 1 ?_) (h𝓖 T hT)
    filter_upwards [hg1] with ω hω
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hω)
  have key : (T.indicator fun ω ↦ (g ω).toReal) =ᵐ[P] P⟦E | 𝓖⟧ := by
    refine ae_eq_condExp_of_forall_setIntegral_eq h𝓖 hint (fun _ _ _ ↦ hgint.integrableOn)
      (fun F hF _ ↦ ?_) (hg.ennreal_toReal.indicator hT).stronglyMeasurable.aestronglyMeasurable
    have h1 := h (F ∩ T) (MeasurableSet.inter hF hT) Set.inter_subset_right
    rw [setIntegral_indicator (h𝓖 T hT), integral_toReal hgm.aemeasurable.restrict
      (ae_restrict_of_ae (hg1.mono fun ω hω ↦ hω.trans_lt ENNReal.one_lt_top)),
      lintegral_congr_ae (ae_restrict_of_ae hgf), ← h1,
      integral_indicator₀ (hE.mono_ac Measure.restrict_le_self.absolutelyContinuous),
      setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      Measure.restrict_apply₀' (h𝓖 F hF).nullMeasurableSet, Set.inter_comm F T, ← Set.inter_assoc,
      Set.inter_eq_left.2 hET]
  filter_upwards [key, hgf] with ω h1 h2 hω
  rw [← h1, Set.indicator_of_mem hω, h2]

/-- Passage to the limit in an identity `P(Eₙ) = E[f(Vₙ); Hₙ]`, when almost surely the events and
the variables are eventually constant. No topology is used. -/
private theorem measure_eq_lintegral_of_eventually {E F : Set Ω} {En H : ℕ → Set Ω} {V : Ω → S}
    {Vn : ℕ → Ω → S} {f : S → ℝ≥0∞} (hf : Measurable f) (hf1 : ∀ x, f x ≤ 1)
    (hEn : ∀ n, NullMeasurableSet (En n) P) (hE : NullMeasurableSet E P) (hH : ∀ n, MeasurableSet (H n))
    (hF : MeasurableSet F) (hVn : ∀ n, Measurable (Vn n))
    (hlim : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (ω ∈ En n ↔ ω ∈ E) ∧ (ω ∈ H n ↔ ω ∈ F) ∧ Vn n ω = V ω)
    (h : ∀ n, P (En n) = ∫⁻ ω in H n, f (Vn n ω) ∂P) : P E = ∫⁻ ω in F, f (V ω) ∂P := by
  have h1 : Tendsto (fun n ↦ P (En n)) atTop (𝓝 (P E)) := by
    simp only [← lintegral_indicator_one₀ hE, ← lintegral_indicator_one₀ (hEn _)]
    refine tendsto_lintegral_of_dominated_convergence' (fun _ ↦ 1)
      (fun n ↦ aemeasurable_const.indicator₀ (hEn n))
      (fun n ↦ ae_of_all _ fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le) ω) (by simp) ?_
    filter_upwards [hlim] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω] with n hn
    by_cases h : ω ∈ E
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hn.1.2 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hn.1.1 h)]
  have h2 : Tendsto (fun n ↦ ∫⁻ ω in H n, f (Vn n ω) ∂P) atTop (𝓝 (∫⁻ ω in F, f (V ω) ∂P)) := by
    simp only [← lintegral_indicator hF, ← lintegral_indicator (hH _)]
    refine tendsto_lintegral_of_dominated_convergence' (fun _ ↦ 1)
      (fun n ↦ ((hf.comp (hVn n)).indicator (hH n)).aemeasurable)
      (fun n ↦ ae_of_all _ fun ω ↦ (Set.indicator_le_self' (fun _ _ ↦ zero_le) ω).trans (hf1 _))
      (by simp) ?_
    filter_upwards [hlim] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω] with n hn
    by_cases h : ω ∈ F
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hn.2.1.2 h), hn.2.2]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hn.2.1.1 h)]
  simp only [h] at h1
  exact tendsto_nhds_unique h1 h2

end CondProb

/-! ### Approximation of a weakly optional time from the right -/

section Approximation

variable {Ω S : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S]

/-- The value of an adapted process at an optional time `ρ` with countably many values is
`𝓕_ρ`-measurable. The time `0` is used where `ρ = ∞`. -/
private theorem measurable_eval_of_countable_range {X : ℝ≥0 → Ω → S}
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

/-- [kallenberg2021], Lemma 9.4, with strict inequalities: a weakly optional time `τ` is the limit
from the right of optional times `ρ n` with countably many values, such that `𝓕_{τ+}` is the
intersection of the σ-fields at the times `ρ n`, which decrease with `n`. -/
private theorem exists_approx {τ : Ω → WithTop ℝ≥0} (hτ : IsWeaklyOptional 𝓕 τ) :
    ∃ (ρ : ℕ → Ω → WithTop ℝ≥0) (hρ : ∀ n, IsStoppingTime 𝓕 (ρ n)),
      (∀ n, (Set.range (ρ n)).Countable) ∧ (∀ n, hτ.rightSpace ≤ (hρ n).ambientSpace) ∧
      (∀ n k, n ≤ k → (hρ k).ambientSpace ≤ (hρ n).ambientSpace) ∧
      ⨅ n, (hρ n).ambientSpace ≤ hτ.rightSpace ∧
      ∀ ω, (∀ᶠ n in atTop, (ρ n ω = ⊤ ↔ τ ω = ⊤)) ∧
        (∀ᶠ n in atTop, (τ ω).untopD 0 ≤ (ρ n ω).untopD 0) ∧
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
  have htop (ω : Ω) (hω : τ ω = ⊤) (n : ℕ) : σ n ω + (u n : WithTop ℝ≥0) = ⊤ := by
    have h1 : σ n ω = ⊤ := top_le_iff.1 (hω ▸ hle n ω)
    rw [h1, WithTop.top_add]
  refine ⟨fun n ω ↦ σ n ω + u n, hρ, fun n ↦ ?_, fun n ↦ ?_, fun n k hnk ↦ ?_, fun A hA ↦ ?_,
    fun ω ↦ ?_⟩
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
  · by_cases hω : τ ω = ⊤
    · simp only [htop ω hω, hω, le_refl, eventually_true, true_and]
      exact tendsto_const_nhds
    · refine ⟨?_, ?_, hlim ω hω⟩
      · filter_upwards [hev ω hω] with n hn
        exact iff_of_false (WithTop.add_ne_top.2 ⟨hn, WithTop.coe_ne_top⟩) hω
      · filter_upwards [hev ω hω] with n hn
        have h1 := hle n ω
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hω
        obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hn
        rw [← hr, ← hs] at h1
        rw [← hr, ← hs]
        exact (WithTop.coe_le_coe.1 h1).trans (le_add_of_nonneg_right zero_le)

/-- The σ-field `𝓕_{τ+}` is contained in the ambient σ-field, and contains the event `{τ < ∞}`. -/
private theorem rightSpace_le_and_measurableSet_ne_top {τ : Ω → WithTop ℝ≥0} (hτ : IsWeaklyOptional 𝓕 τ) :
    hτ.rightSpace ≤ m ∧ MeasurableSet[hτ.rightSpace] {ω | τ ω ≠ ⊤} := by
  rw [(Kallenberg.Internal.Martingale.rightSpace_eq hτ).1]
  exact ⟨fun _ h ↦ h.1,
    Kallenberg.Internal.Martingale.measurable_ambientSpace _ (measurableSet_singleton ⊤).compl⟩

/-- If all paths of an adapted process keep their value just after each time, its value at an
optional time `τ` is `𝓕_τ`-measurable. The time `0` is used where `τ = ∞`. -/
private theorem measurable_eval_ambientSpace {X : ℝ≥0 → Ω → S} (hX : Adapted 𝓕 X)
    (hr : ∀ ω t, ∀ᶠ s in 𝓝[>] t, X s ω = X t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    Measurable[hτ.ambientSpace] fun ω ↦ X ((τ ω).untopD 0) ω := by
  intro B hB
  refine ⟨measurable_eval (fun t ↦ (hX t).mono (𝓕.le t) le_rfl) hr (hτ.measurable'.untopD 0) hB,
    fun t ↦ ?_⟩
  have h1 : Measurable[𝓕 t] fun ω ↦ min (τ ω) t :=
    (hτ.min_const t).measurable_of_le fun ω ↦ min_le_right _ _
  have h2 : Measurable[𝓕 t] fun ω ↦ X (min ((min (τ ω) t).untopD 0) t) ω :=
    measurable_eval (mΩ := 𝓕 t) (Y := fun r ω ↦ X (min r t) ω)
      (fun r ↦ (hX _).mono (𝓕.mono (min_le_right r t)) le_rfl)
      (fun ω r ↦ eventually_stop (x := fun s ↦ X s ω) (hr ω) t r) (h1.untopD 0)
  have e : (fun ω ↦ X ((τ ω).untopD 0) ω) ⁻¹' B ∩ {ω | τ ω ≤ t} =
      (fun ω ↦ X (min ((min (τ ω) t).untopD 0) t) ω) ⁻¹' B ∩ {ω | τ ω ≤ t} := by
    ext ω
    refine and_congr_left fun h ↦ ?_
    have h : τ ω ≤ t := h
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h)
    rw [← hr] at h
    simp only [Set.mem_preimage, ← hr, min_eq_left h, WithTop.untopD_coe,
      min_eq_left (WithTop.coe_le_coe.1 h)]
  rw [e]
  exact MeasurableSet.inter (h2 hB) (hτ t)

end Approximation

/-! ### 13.1 -/

section StrongMarkov

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
  {X : ℝ≥0 → Ω → S} {𝓕 : Filtration ℝ≥0 m} {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (ℝ≥0 → S)}

/-- The integral form of the strong Markov property at a weakly optional time `τ`, on an event `F`
of `𝓕_{τ+}` where `τ` is finite, for an event that depends on finitely many times. -/
private theorem measure_shiftPath_restrict (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    (hj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω)
    (hQ : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) (Q x)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsWeaklyOptional 𝓕 τ) {F : Set Ω} (hF : MeasurableSet[hτ.rightSpace] F)
    (hFt : F ⊆ {ω | τ ω ≠ ⊤}) (J : Finset ℝ≥0) {B : Set (J → S)} (hB : MeasurableSet B) :
    P ((fun ω ↦ shiftPath ((τ ω).untopD 0) fun t ↦ X t ω) ⁻¹' (J.restrict ⁻¹' B) ∩ F) =
      ∫⁻ ω in F, Q (X ((τ ω).untopD 0) ω) (J.restrict ⁻¹' B) ∂P := by
  have hQm : IsMarkovKernel Q := ⟨fun x ↦ (hQ x).isProbabilityMeasure⟩
  have hXm (t : ℝ≥0) : Measurable (X t) := (hX.adapted t).mono (𝓕.le t) le_rfl
  obtain ⟨ρ, hρ, hcount, hle, -, -, hlim⟩ := exists_approx hτ
  have hτm : Measurable τ := (Kallenberg.Internal.Martingale.isWeaklyOptional_iff.1 hτ).measurable'
  have hθ := aemeasurable_shiftPath hXm hj (hτm.untopD 0)
  have hθn (n : ℕ) := aemeasurable_shiftPath hXm hj ((hρ n).measurable'.untopD 0)
  have hA : MeasurableSet ((J.restrict : (ℝ≥0 → S) → J → S) ⁻¹' B) := Finset.measurable_restrict J hB
  have hFm : MeasurableSet F := (hle 0 F hF).1
  have hTn (n : ℕ) : MeasurableSet[(hρ n).ambientSpace] {ω | ρ n ω ≠ ⊤} :=
    Kallenberg.Internal.Martingale.measurable_ambientSpace (hρ n) (measurableSet_singleton ⊤).compl
  have hH (n : ℕ) : MeasurableSet[(hρ n).ambientSpace] (F ∩ {ω | ρ n ω ≠ ⊤}) :=
    MeasurableSet.inter (hle n F hF) (hTn n)
  have hVn (n : ℕ) : Measurable fun ω ↦ X ((ρ n ω).untopD 0) ω :=
    (measurable_eval_of_countable_range hX.adapted (hρ n) (hcount n)).mono (fun _ h ↦ h.1) le_rfl
  refine measure_eq_lintegral_of_eventually (Q.measurable_coe hA) (fun _ ↦ prob_le_one)
    (En := fun n ↦ (fun ω ↦ shiftPath ((ρ n ω).untopD 0) fun t ↦ X t ω) ⁻¹' (J.restrict ⁻¹' B) ∩
      (F ∩ {ω | ρ n ω ≠ ⊤}))
    (H := fun n ↦ F ∩ {ω | ρ n ω ≠ ⊤})
    (fun n ↦ ((hθn n).nullMeasurableSet_preimage hA).inter (hH n).1.nullMeasurableSet)
    ((hθ.nullMeasurableSet_preimage hA).inter hFm.nullMeasurableSet) (fun n ↦ (hH n).1) hFm hVn ?_
    fun n ↦ ?_
  · filter_upwards [hj] with ω hω
    obtain ⟨h1, h2, h3⟩ := hlim ω
    have h4 : ∀ᶠ n in atTop, ∀ j ∈ J, X (j + (ρ n ω).untopD 0) ω = X (j + (τ ω).untopD 0) ω :=
      (eventually_all_finset J).2 fun j _ ↦ eventually_eq_of_tendsto (x := fun t ↦ X (j + t) ω)
        (eventually_shift (x := fun t ↦ X t ω) hω.eventually_right j _) h3 h2
    filter_upwards [h1, h4, eventually_eq_of_tendsto (hω.eventually_right _) h3 h2] with n h1 h4 h5
    have h6 : ω ∈ F ∩ {ω | ρ n ω ≠ ⊤} ↔ ω ∈ F :=
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun h' ↦ hFt h (h1.1 h')⟩⟩
    refine ⟨and_congr ?_ h6, h6, h5⟩
    have h7 : J.restrict (shiftPath ((ρ n ω).untopD 0) fun t ↦ X t ω) =
        J.restrict (shiftPath ((τ ω).untopD 0) fun t ↦ X t ω) := funext fun j ↦ h4 j j.2
    simp only [Set.mem_preimage, h7]
  · have h1 := Kallenberg.Internal.Markov.hasStrongMarkovAt_of_countable_range hX hQ (hρ n) (hcount n)
      (fun ω ↦ (ρ n ω).untopD 0) hA fun ω hω ↦ by
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hω
        simp only [← hr, WithTop.untopD_coe]
    have h2 := measure_inter_eq_lintegral (P := P) (𝓖 := (hρ n).ambientSpace) (fun _ h ↦ h.1)
      (((hθn n).nullMeasurableSet_preimage hA).inter (hTn n).1.nullMeasurableSet) (hH n)
      ((Q.measurable_coe hA).comp (hVn n)).aemeasurable (fun _ ↦ prob_le_one)
      (h1.mono fun ω hω h ↦ hω h.2)
    refine Eq.trans ?_ h2
    congr 1
    ext ω
    simp only [Set.mem_inter_iff]
    tauto

/-- [kallenberg2021], Theorem 13.1, in integral form: at a weakly optional time `τ`, on an event `F`
of `𝓕_{τ+}` where `τ` is finite, `P(θ_τ X ∈ A, F) = E[P_{X_τ}(A); F]`. The time `0` is used where
`τ = ∞`. -/
theorem measure_shiftPath_inter_eq_lintegral (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    (hj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω)
    (hQ : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) (Q x)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsWeaklyOptional 𝓕 τ) {F : Set Ω} (hF : MeasurableSet[hτ.rightSpace] F)
    (hFt : F ⊆ {ω | τ ω ≠ ⊤}) {A : Set (ℝ≥0 → S)} (hA : MeasurableSet A) :
    P ((fun ω ↦ shiftPath ((τ ω).untopD 0) fun t ↦ X t ω) ⁻¹' A ∩ F) =
      ∫⁻ ω in F, Q (X ((τ ω).untopD 0) ω) A ∂P := by
  have hQm : IsMarkovKernel Q := ⟨fun x ↦ (hQ x).isProbabilityMeasure⟩
  have hXm (t : ℝ≥0) : Measurable (X t) := (hX.adapted t).mono (𝓕.le t) le_rfl
  have hτm : Measurable τ := (Kallenberg.Internal.Martingale.isWeaklyOptional_iff.1 hτ).measurable'
  have hθ := aemeasurable_shiftPath hXm hj (hτm.untopD 0)
  have hFm : MeasurableSet F := (rightSpace_le_and_measurableSet_ne_top hτ).1 F hF
  have hV : AEMeasurable (fun ω ↦ X ((τ ω).untopD 0) ω) P := by
    simpa only [Function.comp_def, shiftPath, zero_add] using
      (measurable_pi_apply (0 : ℝ≥0)).comp_aemeasurable hθ
  let ν₁ := (P.restrict F).map fun ω ↦ shiftPath ((τ ω).untopD 0) fun t ↦ X t ω
  let ν₂ := Q ∘ₘ (P.restrict F).map fun ω ↦ X ((τ ω).untopD 0) ω
  have h1 {C : Set (ℝ≥0 → S)} (hC : MeasurableSet C) :
      ν₁ C = P ((fun ω ↦ shiftPath ((τ ω).untopD 0) fun t ↦ X t ω) ⁻¹' C ∩ F) := by
    rw [Measure.map_apply_of_aemeasurable hθ.restrict hC, Measure.restrict_apply₀' hFm.nullMeasurableSet]
  have h2 {C : Set (ℝ≥0 → S)} (hC : MeasurableSet C) :
      ν₂ C = ∫⁻ ω in F, Q (X ((τ ω).untopD 0) ω) C ∂P := by
    rw [Measure.bind_apply hC Q.aemeasurable,
      lintegral_map' (Q.measurable_coe hC).aemeasurable hV.restrict]
  have h3 : ν₁ = ν₂ := by
    refine IsProjectiveLimit.unique (P := fun J : Finset ℝ≥0 ↦ ν₂.map J.restrict) (fun J ↦ ?_) fun J ↦ rfl
    refine Measure.ext fun B hB ↦ ?_
    rw [Measure.map_apply (Finset.measurable_restrict J) hB,
      Measure.map_apply (Finset.measurable_restrict J) hB, h1 (Finset.measurable_restrict J hB),
      h2 (Finset.measurable_restrict J hB)]
    exact measure_shiftPath_restrict hX hj hQ hτ hF hFt J hB
  rw [← h1 hA, h3, h2 hA]

/-- The strong Markov property from its integral form, for a σ-field `𝓖` such that the variables
`P_{X_τ}(A)` are almost surely equal to `𝓖`-measurable ones. -/
private theorem hasStrongMarkovAt_of_lintegral [IsMarkovKernel Q] {𝓖 : MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ m)
    {τ : Ω → WithTop ℝ≥0} (hT : MeasurableSet[𝓖] {ω | τ ω ≠ ⊤})
    (hθ : AEMeasurable (fun ω ↦ shiftPath ((τ ω).untopD 0) fun t ↦ X t ω) P)
    (hV : ∀ A, MeasurableSet A → ∃ g : Ω → ℝ≥0∞, Measurable[𝓖] g ∧
      ∀ᵐ ω ∂P, g ω = Q (X ((τ ω).untopD 0) ω) A)
    (h : ∀ F, MeasurableSet[𝓖] F → F ⊆ {ω | τ ω ≠ ⊤} → ∀ A, MeasurableSet A →
      P ((fun ω ↦ shiftPath ((τ ω).untopD 0) fun t ↦ X t ω) ⁻¹' A ∩ F) =
        ∫⁻ ω in F, Q (X ((τ ω).untopD 0) ω) A ∂P) : HasStrongMarkovAt X Q τ 𝓖 P := by
  intro σ A hA hσ
  have e : {ω | shiftPath (σ ω) (fun t ↦ X t ω) ∈ A ∧ τ ω ≠ ⊤} =
      (fun ω ↦ shiftPath ((τ ω).untopD 0) fun t ↦ X t ω) ⁻¹' A ∩ {ω | τ ω ≠ ⊤} := by
    ext ω
    refine and_congr_left fun hω ↦ ?_
    rw [Set.mem_preimage, hσ ω hω, WithTop.untopD_coe]
  obtain ⟨g, hg, hgV⟩ := hV A hA
  rw [e]
  filter_upwards [condProb_ae_eq_of_lintegral h𝓖
    ((hθ.nullMeasurableSet_preimage hA).inter (h𝓖 _ hT).nullMeasurableSet) hT Set.inter_subset_right hg hgV
    (fun _ ↦ prob_le_one) fun F hF hFt ↦ by
      rw [Set.inter_assoc, Set.inter_eq_right.2 hFt]
      exact h F hF hFt A hA] with ω h1 hω
  rw [h1 hω, hσ ω hω, WithTop.untopD_coe]
  rfl

/-- [kallenberg2021], Theorem 13.1 (Doob), for weakly optional times: let `X` be a Markov process
for `𝓕`, with transition kernels `μ (t - s)` and almost surely paths of pure jump type, and let
`Q x` be the path law `P_x`. For a weakly `𝓕`-optional time `τ`,
`P(θ_τ X ∈ A | 𝓕_{τ+}) = P_{X_τ}(A)` a.s. on `{τ < ∞}`. The space `S` is any measurable space. -/
theorem hasStrongMarkovAt_of_isWeaklyOptional (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    (hj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω)
    (hQ : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) (Q x)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsWeaklyOptional 𝓕 τ) : HasStrongMarkovAt X Q τ hτ.rightSpace P := by
  have hQm : IsMarkovKernel Q := ⟨fun x ↦ (hQ x).isProbabilityMeasure⟩
  have hXm (t : ℝ≥0) : Measurable (X t) := (hX.adapted t).mono (𝓕.le t) le_rfl
  obtain ⟨hle, hT⟩ := rightSpace_le_and_measurableSet_ne_top hτ
  have hτm : Measurable τ := (Kallenberg.Internal.Martingale.isWeaklyOptional_iff.1 hτ).measurable'
  refine hasStrongMarkovAt_of_lintegral hle hT (aemeasurable_shiftPath hXm hj (hτm.untopD 0))
    (fun A hA ↦ ?_) fun F hF hFt A hA ↦ measure_shiftPath_inter_eq_lintegral hX hj hQ hτ hF hFt hA
  obtain ⟨ρ, hρ, hcount, -, hanti, hinf, hlim⟩ := exists_approx hτ
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ Q (X ((ρ n ω).untopD 0) ω) A
  have hf (n : ℕ) : Measurable[(hρ n).ambientSpace] (f n) :=
    (Q.measurable_coe hA).comp (measurable_eval_of_countable_range hX.adapted (hρ n) (hcount n))
  refine ⟨fun ω ↦ limsup (fun n ↦ f n ω) atTop, ?_, ?_⟩
  · refine Measurable.mono (?_ : Measurable[⨅ n, (hρ n).ambientSpace] _) hinf le_rfl
    refine fun B hB ↦ MeasurableSpace.measurableSet_iInf.2 fun n ↦ ?_
    have h1 : Measurable[(hρ n).ambientSpace] fun ω ↦ limsup (fun k ↦ f (k + n) ω) atTop :=
      Measurable.limsup fun k ↦ (hf (k + n)).mono (hanti n (k + n) (Nat.le_add_left n k)) le_rfl
    simp only [fun ω ↦ limsup_nat_add (fun k ↦ f k ω) n] at h1
    exact h1 hB
  · filter_upwards [hj] with ω hω
    obtain ⟨-, h2, h3⟩ := hlim ω
    refine Tendsto.limsup_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_eq_of_tendsto (hω.eventually_right _) h3 h2] with n hn
    simp only [f, hn]

/-- [kallenberg2021], Theorem 13.1 (Doob), for a right-continuous filtration, the book's convention
in this chapter: the strong Markov property holds at every optional time `τ`, for the σ-field `𝓕_τ`.
The paths are almost surely of pure jump type. -/
theorem hasStrongMarkovAt_of_isRightContinuous [𝓕.IsRightContinuous]
    (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    (hj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω)
    (hQ : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) (Q x)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) : HasStrongMarkovAt X Q τ hτ.ambientSpace P := by
  have hw : IsWeaklyOptional 𝓕 τ := fun t _ ↦ hτ.measurableSet_lt t
  have e : hw.rightSpace = hτ.ambientSpace := by
    rw [(Kallenberg.Internal.Martingale.rightSpace_eq hw).1]
    refine MeasurableSpace.ext fun A ↦ and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_
    rw [Filtration.IsRightContinuous.eq (𝓕 := 𝓕)]
  rw [← e]
  exact hasStrongMarkovAt_of_isWeaklyOptional hX hj hQ hw

/-- [kallenberg2021], Theorem 13.1 (Doob), for any filtration for which `X` is Markov: the strong
Markov property holds at every optional time `τ`, for the σ-field `𝓕_τ`. Here all paths are of pure
jump type, as on the canonical path space: without a right-continuous filtration, an exceptional
null set could prevent `X_τ` from being `𝓕_τ`-measurable. -/
theorem hasStrongMarkovAt_of_isStoppingTime (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    (hj : ∀ ω, IsPureJumpPath fun t ↦ X t ω)
    (hQ : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) (Q x)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) : HasStrongMarkovAt X Q τ hτ.ambientSpace P := by
  have hQm : IsMarkovKernel Q := ⟨fun x ↦ (hQ x).isProbabilityMeasure⟩
  have hXm (t : ℝ≥0) : Measurable (X t) := (hX.adapted t).mono (𝓕.le t) le_rfl
  have hw : IsWeaklyOptional 𝓕 τ := fun t _ ↦ hτ.measurableSet_lt t
  have hle : hτ.ambientSpace ≤ hw.rightSpace := le_iInf₂ fun h hh ↦
    Kallenberg.Internal.Martingale.ambientSpace_mono hτ (hw.isStoppingTime_add hh) fun ω ↦ le_self_add
  have hle' : hτ.ambientSpace ≤ m := fun _ h ↦ h.1
  exact hasStrongMarkovAt_of_lintegral hle'
    (Kallenberg.Internal.Martingale.measurable_ambientSpace hτ (measurableSet_singleton ⊤).compl)
    (aemeasurable_shiftPath hXm (ae_of_all _ hj) (hτ.measurable'.untopD 0))
    (fun A hA ↦ ⟨_, (Q.measurable_coe hA).comp
      (measurable_eval_ambientSpace hX.adapted (fun ω ↦ (hj ω).eventually_right) hτ), ae_of_all _ fun _ ↦ rfl⟩)
    fun F hF hFt A hA ↦
      measure_shiftPath_inter_eq_lintegral hX (ae_of_all _ hj) hQ hw (hle F hF) hFt hA

/-- [kallenberg2021], start of Chapter 13: a pure jump-type process which is Markov for `𝓕` is
Markov for the right-continuous filtration `𝓕⁺`, with the same kernels. -/
theorem hasTransitionKernels_rightCont (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    (hj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω) :
    HasTransitionKernels X 𝓕.rightCont (fun s t ↦ μ (t - s)) P := by
  have hXm (t : ℝ≥0) : Measurable (X t) := (hX.adapted t).mono (𝓕.le t) le_rfl
  have hadapted : Adapted 𝓕.rightCont X := fun t ↦ (hX.adapted t).mono (𝓕.le_rightCont t) le_rfl
  refine ⟨hadapted, hX.isMarkovKernel, fun s t hst B hB ↦ ?_⟩
  have hM : IsMarkovKernel (μ (t - s)) := hX.isMarkovKernel hst
  let u : ℕ → ℝ≥0 := fun n ↦ 1 / ((n : ℝ≥0) + 1)
  have hu (n : ℕ) : 0 < u n := by positivity
  have hlim (r : ℝ≥0) : Tendsto (fun n ↦ r + u n) atTop (𝓝 r) := tendsto_add_one_div r
  have hf := (μ (t - s)).measurable_coe hB
  have key := condProb_ae_eq_of_lintegral (P := P) (𝓕.rightCont.le s) (E := X t ⁻¹' B) (T := Set.univ)
    (f := fun ω ↦ μ (t - s) (X s ω) B) (hXm t hB).nullMeasurableSet MeasurableSet.univ (Set.subset_univ _)
    (hf.comp (hadapted s)) EventuallyEq.rfl (fun _ ↦ prob_le_one) fun F hF _ ↦ by
      have hFm : MeasurableSet F := 𝓕.rightCont.le s F hF
      refine measure_eq_lintegral_of_eventually hf (fun _ ↦ prob_le_one)
        (En := fun n ↦ X (t + u n) ⁻¹' B ∩ F) (H := fun _ ↦ F) (Vn := fun n ↦ X (s + u n))
        (fun n ↦ ((hXm _ hB).inter hFm).nullMeasurableSet) ((hXm t hB).inter hFm).nullMeasurableSet
        (fun _ ↦ hFm) hFm (fun n ↦ hXm _) ?_ fun n ↦ ?_
      · filter_upwards [hj] with ω hω
        filter_upwards [eventually_eq_of_tendsto (hω.eventually_right t) (hlim t)
            (.of_forall fun n ↦ le_self_add),
          eventually_eq_of_tendsto (hω.eventually_right s) (hlim s) (.of_forall fun n ↦ le_self_add)]
          with n h1 h2
        exact ⟨by simp only [Set.mem_inter_iff, Set.mem_preimage, h1], Iff.rfl, h2⟩
      · have hF' : MeasurableSet[𝓕 (s + u n)] F := by
          rw [Filtration.rightCont_eq] at hF
          exact (iInf₂_le (s + u n) (lt_add_of_pos_right s (hu n)) :
            ⨅ j > s, 𝓕 j ≤ 𝓕 (s + u n)) F hF
        have h1 := hX.condProb (add_le_add_left hst (u n)) hB
        simp only [add_tsub_add_eq_tsub_right] at h1
        exact measure_inter_eq_lintegral (𝓕.le (s + u n)) (hXm _ hB).nullMeasurableSet hF'
          (hf.comp (hXm _)).aemeasurable (fun _ ↦ prob_le_one) (h1.mono fun ω hω _ ↦ hω)
  exact key.mono fun ω hω ↦ hω (Set.mem_univ ω)

end StrongMarkov

end Kallenberg.Internal.JumpProcess
