/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.LiveDifference
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws

/-! # Auxiliary results: Uniqueness through and after death

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.ExcessiveFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

namespace SameKilledClock

/-- If two continuous real functions on `[0, ∞)` agree before a time `z` (in `WithTop ℝ≥0`), are
constant from `z` on, and agree at `0`, then they agree everywhere. -/
theorem extend {a b : ℝ≥0 → ℝ} {z : WithTop ℝ≥0} (ha : Continuous a) (hb : Continuous b) (h0 : a 0 = b 0)
    (h : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < z → a t = b t)
    (hs : ∀ s t : ℝ≥0, z ≤ s → s ≤ t → a t = a s ∧ b t = b s) : a = b := by
  funext t
  cases z with
  | top => exact h t (WithTop.coe_lt_top t)
  | coe z₀ =>
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ z₀) with hz0 | hz0
    · subst z₀
      have hst := hs 0 t le_rfl (zero_le : (0 : ℝ≥0) ≤ t)
      rw [hst.1, hst.2, h0]
    · have hcont : Continuous fun s : ℝ≥0 ↦ a s - b s := ha.sub hb
      have hclosed : IsClosed {s : ℝ≥0 | a s - b s = 0} := isClosed_singleton.preimage hcont
      have hsub : Set.Iio z₀ ⊆ {s : ℝ≥0 | a s - b s = 0} := by
        intro s hslt
        exact sub_eq_zero.mpr (h s (WithTop.coe_lt_coe.2 hslt))
      have hmem : z₀ ∈ closure (Set.Iio z₀) := by
        rw [closure_Iio' (α := ℝ≥0) (a := z₀) ⟨0, hz0⟩]
        exact le_rfl
      have hz₀ : a z₀ = b z₀ :=
        sub_eq_zero.mp (hclosed.closure_subset (closure_mono hsub hmem))
      by_cases ht : t < z₀
      · exact h t (WithTop.coe_lt_coe.2 ht)
      · have hst := hs z₀ t le_rfl (le_of_not_gt ht)
        rw [hst.1, hst.2, hz₀]

end SameKilledClock

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Theorem 34.29 (Meyer), uniqueness: the processes `A` and `M` are almost surely
unique, under `P_x` for every `x ∈ D`: `A` at all times, since it is constant from `ζ_D` on, and `M`
on `[0, ζ_D)`. The function `f` need not be excessive, nor `D` open. -/
theorem indistinguishable_of_isContinuousLocalMartingaleBefore (hQ : IsBrownianFamily Q) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {A B M N : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ} (hA : IsKilledAdditiveFunctional Q D A) (hB : IsKilledAdditiveFunctional Q D B)
    (hM : ∀ x ∈ D, IsContinuousLocalMartingaleBefore (Filtration.pathRightCont Continuous) (Q x) (domainExitTime D) M)
    (hN : ∀ x ∈ D, IsContinuousLocalMartingaleBefore (Filtration.pathRightCont Continuous) (Q x) (domainExitTime D) N)
    (hMA : ∀ x ∈ D, ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < domainExitTime D ω → M t ω = valueInDomain D f t ω + A t ω)
    (hNB : ∀ x ∈ D, ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < domainExitTime D ω → N t ω = valueInDomain D f t ω + B t ω) :
    ∀ x ∈ D, Indistinguishable (Q x) A B ∧
      ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < domainExitTime D ω → M t ω = N t ω := by
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  intro x hx
  have hProb : IsProbabilityMeasure (Q x) := hT.isMarkovKernel.isProbabilityMeasure x
  have hRC : (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous).IsRightContinuous := by
    unfold Filtration.pathRightCont
    infer_instance
  have hA0 : ∀ᵐ ω ∂Q x, A 0 ω = 0 := hA.ae_zero ⟨x, hx⟩
  have hB0 : ∀ᵐ ω ∂Q x, B 0 ω = 0 := hB.ae_zero ⟨x, hx⟩
  have hAm : ∀ᵐ ω ∂Q x, Monotone fun t ↦ A t ω := hA.ae_monotone ⟨x, hx⟩
  have hBm : ∀ᵐ ω ∂Q x, Monotone fun t ↦ B t ω := hB.ae_monotone ⟨x, hx⟩
  have hAc : ∀ᵐ ω ∂Q x, Continuous fun t ↦ A t ω := hA.ae_continuous ⟨x, hx⟩
  have hBc : ∀ᵐ ω ∂Q x, Continuous fun t ↦ B t ω := hB.ae_continuous ⟨x, hx⟩
  have hAs : ∀ᵐ ω ∂Q x, ∀ s t : ℝ≥0, domainExitTime D ω ≤ s → s ≤ t → A t ω = A s ω :=
    hA.ae_eq_of_lifetime_le ⟨x, hx⟩
  have hBs : ∀ᵐ ω ∂Q x, ∀ s t : ℝ≥0, domainExitTime D ω ≤ s → s ≤ t → B t ω = B s ω :=
    hB.ae_eq_of_lifetime_le ⟨x, hx⟩
  have hMN : ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) < domainExitTime D ω → M t ω - N t ω = A t ω - B t ω := by
    filter_upwards [hMA x hx, hNB x hx] with ω hMω hNω t ht
    rw [hMω t ht, hNω t ht]
    ring
  have hABlive : ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) < domainExitTime D ω → A t ω = B t ω := by
    refine @LiveDifference.unique (ContinuousPath (EuclideanSpace ℝ (Fin d))) _
      (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous) (Q x) hProb hRC (domainExitTime D) A B M N
      (hM x hx) (hN x hx) hMN ?_
    filter_upwards [hA0, hB0, hAm, hBm] with ω hA0ω hB0ω hAmω hBmω
    exact ⟨hA0ω.trans hB0ω.symm, hAmω, hBmω⟩
  constructor
  · filter_upwards [hAc, hBc, hA0, hB0, hABlive, hAs, hBs] with ω hAcω hBcω hA0ω hB0ω hABω hAsω hBsω
    have hext : (fun t ↦ A t ω) = fun t ↦ B t ω :=
      SameKilledClock.extend hAcω hBcω (hA0ω.trans hB0ω.symm) hABω
        fun s t hzs hst ↦ ⟨hAsω s t hzs hst, hBsω s t hzs hst⟩
    exact fun t ↦ congrFun hext t
  · filter_upwards [hMA x hx, hNB x hx, hABlive] with ω hMω hNω hABω t ht
    rw [hMω t ht, hNω t ht, hABω t ht]

end Kallenberg.Internal.PotentialTheory
