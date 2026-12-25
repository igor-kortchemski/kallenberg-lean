/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne
public import Mathlib.Probability.Independence.ZeroOne

/-! # Auxiliary results: tail events of sums and averages (4.14)

Lemmas for the proofs of the statements of [kallenberg2021], Chapter 4. -/

@[expose] public section

open Filter MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped Topology

namespace Kallenberg.Internal.Process

/-- Deleting a finite prefix preserves convergence of real partial sums. -/
lemma exists_tendsto_sum_Ico_iff (u : ℕ → ℝ) (m : ℕ) :
    (∃ l, Tendsto (fun n ↦ ∑ k ∈ Finset.Ico m n, u k) atTop (𝓝 l)) ↔
      ∃ l, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, u k) atTop (𝓝 l) := by
  have heq : (fun n ↦ ∑ k ∈ Finset.Ico m n, u k) =ᶠ[atTop]
      (fun n ↦ (∑ k ∈ Finset.range n, u k) - ∑ k ∈ Finset.range m, u k) := by
    filter_upwards [eventually_ge_atTop m] with n hn
    exact Finset.sum_Ico_eq_sub _ hn
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨l + ∑ k ∈ Finset.range m, u k, ?_⟩
    simpa only [sub_add_cancel] using (hl.congr' heq).add_const
      (∑ k ∈ Finset.range m, u k)
  · rintro ⟨l, hl⟩
    exact ⟨l - ∑ k ∈ Finset.range m, u k,
      (hl.sub_const _).congr' heq.symm⟩

/-- Deleting a finite prefix does not change a limit of real averages. -/
lemma tendsto_avg_Ico_iff (u : ℕ → ℝ) (m : ℕ) (l : ℝ) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Ico m n, u k) / n) atTop (𝓝 l) ↔
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, u k) / n) atTop (𝓝 l) := by
  have heq : (fun n : ℕ ↦ (∑ k ∈ Finset.Ico m n, u k) / n) =ᶠ[atTop]
      (fun n : ℕ ↦ (∑ k ∈ Finset.range n, u k) / n -
        (∑ k ∈ Finset.range m, u k) / n) := by
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [Finset.sum_Ico_eq_sub _ hn, sub_div]
  have hz := tendsto_const_div_atTop_nhds_zero_nat (∑ k ∈ Finset.range m, u k)
  constructor
  · intro h
    simpa only [sub_add_cancel, add_zero] using (h.congr' heq).add hz
  · intro h
    have ht := h.sub hz
    rw [sub_zero] at ht
    exact ht.congr' heq.symm

/-- Tail partial sums are measurable using only the coordinates after the cutoff. -/
lemma measurable_sum_Ico {Ω : Type*} (ξ : ℕ → Ω → ℝ) (m n : ℕ) :
    Measurable[⨆ k ≥ m, MeasurableSpace.comap (ξ k) inferInstance]
      (fun ω ↦ ∑ k ∈ Finset.Ico m n, ξ k ω) := by
  apply Finset.measurable_sum
  intro k hk
  exact (comap_measurable (ξ k)).mono
    (le_iSup_of_le k (le_iSup_of_le (Finset.mem_Ico.mp hk).1 le_rfl)) le_rfl

/-- Convergence of real partial sums is a tail event. -/
lemma measurableSet_tail_sum {Ω : Type*} (ξ : ℕ → Ω → ℝ) :
    MeasurableSet[limsup (fun n ↦ MeasurableSpace.comap (ξ n) inferInstance) atTop]
      {ω | ∃ l, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ξ k ω) atTop (𝓝 l)} := by
  rw [limsup_eq_iInf_iSup_of_nat, measurableSet_iInf]
  intro m
  let : MeasurableSpace Ω := ⨆ k ≥ m, MeasurableSpace.comap (ξ k) inferInstance
  have h := measurableSet_exists_tendsto (l := atTop) (fun n ↦ measurable_sum_Ico ξ m n)
  simpa only [exists_tendsto_sum_Ico_iff] using h

/-- Convergence of real averages is a tail event. -/
lemma measurableSet_tail_avg {Ω : Type*} (ξ : ℕ → Ω → ℝ) :
    MeasurableSet[limsup (fun n ↦ MeasurableSpace.comap (ξ n) inferInstance) atTop]
      {ω | ∃ l, Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, ξ k ω) / n)
        atTop (𝓝 l)} := by
  rw [limsup_eq_iInf_iSup_of_nat, measurableSet_iInf]
  intro m
  let : MeasurableSpace Ω := ⨆ k ≥ m, MeasurableSpace.comap (ξ k) inferInstance
  have h := measurableSet_exists_tendsto (l := atTop)
    (fun n ↦ (measurable_sum_Ico ξ m n).div_const (n : ℝ))
  simpa only [tendsto_avg_Ico_iff] using h

end Kallenberg.Internal.Process

namespace MeasureTheory

/-- The canonical limit of a real measurable sequence is measurable, including its
constant default value on the set where the sequence does not converge. -/
lemma measurable_limUnder_real {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℝ}
    (hf : ∀ n, Measurable (f n)) :
    Measurable (fun ω ↦ limUnder atTop (fun n ↦ f n ω)) := by
  let s := {ω | ∃ l, Tendsto (fun n ↦ f n ω) atTop (𝓝 l)}
  refine measurable_of_restrict_of_restrict_compl
    (measurableSet_exists_tendsto (l := atTop) hf) ?_ ?_
  · exact measurable_of_tendsto_metrizable (fun n ↦ (hf n).comp measurable_subtype_coe)
      (tendsto_pi_nhds.mpr fun ω : s ↦ tendsto_nhds_limUnder ω.property)
  · have heq : (sᶜ.domRestrict fun ω ↦ limUnder atTop (fun n ↦ f n ω)) =
        fun _ ↦ (Classical.choice (inferInstance : Nonempty ℝ)) := by
      funext ω
      exact limUnder_of_not_tendsto ω.property
    change Measurable (sᶜ.domRestrict fun ω ↦ limUnder atTop (fun n ↦ f n ω))
    rw [heq]
    exact measurable_const

end MeasureTheory

namespace Filter

/-- Real sequences with the same limits have the same canonical limit, also when divergent. -/
lemma limUnder_eq_of_tendsto_iff_real {u v : ℕ → ℝ}
    (h : ∀ l, Tendsto u atTop (𝓝 l) ↔ Tendsto v atTop (𝓝 l)) :
    limUnder atTop u = limUnder atTop v := by
  by_cases hu : ∃ l, Tendsto u atTop (𝓝 l)
  · exact ((h _).mp (tendsto_nhds_limUnder hu)).limUnder_eq.symm
  · have hv : ¬ ∃ l, Tendsto v atTop (𝓝 l) := by
      rintro ⟨l, hl⟩
      exact hu ⟨l, (h l).mpr hl⟩
    rw [limUnder_of_not_tendsto hu, limUnder_of_not_tendsto hv]

end Filter

namespace Kallenberg.Internal.Process

/-- The canonical limit of real averages is measurable for the tail sigma algebra. -/
lemma measurable_tail_limUnder_avg {Ω : Type*} (ξ : ℕ → Ω → ℝ) :
    Measurable[limsup (fun n ↦ MeasurableSpace.comap (ξ n) inferInstance) atTop]
      (fun ω ↦ limUnder atTop (fun n : ℕ ↦ (∑ k ∈ Finset.range n, ξ k ω) / n)) := by
  intro s hs
  rw [limsup_eq_iInf_iSup_of_nat, measurableSet_iInf]
  intro m
  let : MeasurableSpace Ω := ⨆ k ≥ m, MeasurableSpace.comap (ξ k) inferInstance
  have hm := measurable_limUnder_real
    (fun n ↦ (measurable_sum_Ico ξ m n).div_const (n : ℝ))
  have heq : (fun ω ↦ limUnder atTop
      (fun n : ℕ ↦ (∑ k ∈ Finset.Ico m n, ξ k ω) / n)) =
      (fun ω ↦ limUnder atTop (fun n : ℕ ↦ (∑ k ∈ Finset.range n, ξ k ω) / n)) := by
    funext ω
    exact limUnder_eq_of_tendsto_iff_real (tendsto_avg_Ico_iff (fun k ↦ ξ k ω) m)
  rw [heq] at hm
  exact hm hs

end Kallenberg.Internal.Process

namespace MeasureTheory

/-- A real random variable measurable for a trivial sub-sigma algebra is almost surely constant. -/
lemma exists_ae_eq_const_of_trivial {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ m₀)
    (htriv : ∀ {s : Set Ω}, MeasurableSet[m] s → P s = 0 ∨ P s = 1)
    {f : Ω → ℝ} (hf : Measurable[m] f) : ∃ c : ℝ, f =ᵐ[P] fun _ ↦ c := by
  have hf₀ : Measurable f := hf.mono hm le_rfl
  let : IsZeroOneMeasure (P.map f) := ⟨fun s hs ↦ by
    rw [Measure.map_apply hf₀ hs]
    exact htriv (hf hs)⟩
  obtain ⟨c, hc⟩ := IsZeroOneMeasure.exists_eq_dirac (μ := P.map f)
  refine ⟨c, ae_of_ae_map (μ := P) (p := fun x : ℝ ↦ x = c) hf₀.aemeasurable ?_⟩
  rw [hc]
  simp

end MeasureTheory

