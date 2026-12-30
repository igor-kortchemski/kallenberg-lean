/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.PathTightness
public import Kallenberg.Internal.FunctionalConvergence.TimeRounding
-- `import all` for the private `measurable_eval`
import all Kallenberg.Internal.FunctionalConvergence.DelayAverage
import Kallenberg.Internal.FunctionalConvergence.CadlagPathStandardBorel
import Mathlib.Order.LiminfLimsup
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Auxiliary results: Uniform bound on modified short gaps

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.OptionalTimeCriteria`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence.ShortSpacings

/-- For a sequence of càdlàg processes `X n` satisfying the equicontinuity-at-optional-times
condition, at a fixed `t > 0`, every `e > 0` with `e ≤ 1`, and every `b > 0`, there is `d > 0`
such that eventually in `n`, every pair `σ ≤ τ ≤ t` of weakly optional times with
`e ≤ ρ(X n σ, X n τ)` on `{τ < t}` has `P n {τ < t, τ < σ + d} ≤ b`. -/
theorem exists_short_gap_bound {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {S : Type*}
    [PseudoMetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Ω n → CadlagMap ℝ≥0 S} (hx : ∀ n, Measurable (X n))
    (hc : IsEquicontinuousAtTimes X P (fun n => {τ | IsWeaklyOptional (CadlagMap.inducedFiltration (X n) (hx n)) (fun ω => (τ ω : WithTop ℝ≥0))}))
    {t : ℝ≥0} (ht : 0 < t) {e b : ℝ≥0∞} (he : 0 < e) (he' : e ≤ 1) (hb : 0 < b) :
    ∃ d : ℝ≥0, 0 < d ∧ ∀ᶠ n in atTop, ∀ σ τ : Ω n → ℝ≥0,
      IsWeaklyOptional (CadlagMap.inducedFiltration (X n) (hx n)) (fun ω => (σ ω : WithTop ℝ≥0)) →
      IsWeaklyOptional (CadlagMap.inducedFiltration (X n) (hx n)) (fun ω => (τ ω : WithTop ℝ≥0)) →
      (∀ ω, σ ω ≤ τ ω ∧ τ ω ≤ t ∧ (τ ω < t → e ≤ edist (X n ω (σ ω)) (X n ω (τ ω)))) →
      P n {ω | τ ω < t ∧ τ ω < σ ω + d} ≤ b := by
  let 𝓣 : ∀ n, Set (Ω n → ℝ≥0) := fun n =>
    {τ | IsWeaklyOptional (CadlagMap.inducedFiltration (X n) (hx n)) (fun ω => (τ ω : WithTop ℝ≥0))}
  let Sfun : ℝ≥0 → ℕ → ℝ≥0∞ := fun h n =>
    ⨆ (σ ∈ 𝓣 n) (τ ∈ 𝓣 n) (_ : ∀ ω, σ ω ≤ τ ω ∧ τ ω ≤ σ ω + h ∧ τ ω ≤ t),
      ∫⁻ ω, min (edist (X n ω (σ ω)) (X n ω (τ ω))) 1 ∂P n
  have hlim : Tendsto (fun h : ℝ≥0 => limsup (fun n => Sfun h n) atTop) (𝓝[>] 0) (𝓝 0) := hc t ht
  have heb : (0 : ℝ≥0∞) < e * b := ENNReal.mul_pos he.ne' hb.ne'
  have hmem : ∀ᶠ d in 𝓝[>] (0 : ℝ≥0), limsup (fun n => Sfun d n) atTop < e * b :=
    (tendsto_order.1 hlim).2 (e * b) heb
  rw [Filter.eventually_iff, mem_nhdsGT_iff_exists_Ioo_subset] at hmem
  obtain ⟨u, hu, hsub⟩ := hmem
  have hu0 : 0 < u := hu
  let d : ℝ≥0 := u / 2
  have hd : 0 < d := by dsimp [d]; exact half_pos hu0
  have hdu : d < u := by dsimp [d]; exact half_lt_self hu0
  refine ⟨d, hd, ?_⟩
  have hbdd : atTop.IsBoundedUnder (fun x1 x2 => x2 ≥ x1) (fun n : ℕ => Sfun d n) :=
    ⟨⊤, Filter.Eventually.of_forall fun _ => le_top⟩
  have hevent : ∀ᶠ n in atTop, Sfun d n < e * b :=
    eventually_lt_of_limsup_lt (hsub ⟨hd, hdu⟩) hbdd
  filter_upwards [hevent] with n hSn σ τ hσ hτ hbound
  let ρ : Ω n → ℝ≥0 := fun ω => min (τ ω) (σ ω + d)
  have hρ : ρ ∈ 𝓣 n := by
    intro u' hu'
    have hset : {ω | (ρ ω : ℝ≥0∞) < (u' : ℝ≥0∞)} =
        {ω | (τ ω : ℝ≥0∞) < (u' : ℝ≥0∞)} ∪
        {ω | (σ ω : ℝ≥0∞) + (d : ℝ≥0∞) < (u' : ℝ≥0∞)} := by
      ext ω
      dsimp [ρ]
      rw [min_lt_iff]
      simp only [Set.mem_union, Set.mem_ofPred_eq]
    change MeasurableSet[CadlagMap.inducedFiltration (X n) (hx n) u']
      {ω | (ρ ω : ℝ≥0∞) < (u' : ℝ≥0∞)}
    rw [hset]
    exact (hτ u' hu').union ((hσ.isStoppingTime_add hd).measurableSet_lt u')
  have hσmeas : Measurable σ := TimeRounding.measurable_of_isWeaklyOptional hσ
  have hρmeas : Measurable ρ := TimeRounding.measurable_of_isWeaklyOptional hρ
  have hXσ : Measurable fun ω : Ω n => X n ω (σ ω) := DelayAverage.measurable_eval (hx n) hσmeas
  have hXρ : Measurable fun ω : Ω n => X n ω (ρ ω) := DelayAverage.measurable_eval (hx n) hρmeas
  let f : Ω n → ℝ≥0∞ := fun ω => min (edist (X n ω (σ ω)) (X n ω (ρ ω))) 1
  have hfmeas : Measurable f := (hXσ.edist hXρ).min measurable_const
  have hpair : ∀ ω, σ ω ≤ ρ ω ∧ ρ ω ≤ σ ω + d ∧ ρ ω ≤ t := by
    intro ω
    have h1 : σ ω ≤ τ ω := (hbound ω).1
    have h2 : τ ω ≤ t := (hbound ω).2.1
    exact ⟨le_min h1 (le_add_of_nonneg_right zero_le), min_le_right _ _, (min_le_left _ _).trans h2⟩
  have hinner_le : (∫⁻ ω, f ω ∂P n) ≤ Sfun d n := by
    dsimp only [Sfun, f]
    exact le_iSup_of_le σ (le_iSup_of_le hσ (le_iSup_of_le ρ (le_iSup_of_le hρ (le_iSup_of_le hpair le_rfl))))
  have hsubE : {ω | τ ω < t ∧ τ ω < σ ω + d} ⊆ {ω | e ≤ f ω} := by
    intro ω hω
    have hτt : τ ω < t := hω.1
    have hτd : τ ω < σ ω + d := hω.2
    have hρeq : ρ ω = τ ω := min_eq_left (le_of_lt hτd)
    have hge : e ≤ edist (X n ω (σ ω)) (X n ω (ρ ω)) := by
      rw [hρeq]
      exact (hbound ω).2.2 hτt
    exact le_min hge he'
  have hmarkov : e * P n {ω | e ≤ f ω} ≤ ∫⁻ ω, f ω ∂P n :=
    mul_meas_ge_le_lintegral₀ hfmeas.aemeasurable e
  have hlt : e * P n {ω | τ ω < t ∧ τ ω < σ ω + d} < e * b := by
    calc e * P n {ω | τ ω < t ∧ τ ω < σ ω + d}
        ≤ e * P n {ω | e ≤ f ω} := by gcongr
      _ ≤ ∫⁻ ω, f ω ∂P n := hmarkov
      _ ≤ Sfun d n := hinner_le
      _ < e * b := hSn
  have hetop : e ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top he'
  exact ((ENNReal.mul_lt_mul_iff_right he.ne' hetop).1 hlt).le

end Kallenberg.Internal.FunctionalConvergence.ShortSpacings
