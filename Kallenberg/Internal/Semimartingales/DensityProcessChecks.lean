/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.BrownianCalculus.DensityMartingales
public import Kallenberg.Internal.StochasticCalculus.BoundedLocalMartingales
public import Kallenberg.Internal.Semimartingales.LocalMartingales
public import Kallenberg.Internal.Semimartingales.StoppedPaths

/-! # Checks for density processes and completeness; gluing and regular versions without completeness

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.ChangeOfMeasure`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

section DensityProcess

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ≥0 m}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- For a density process `Z` of `Q` with respect to `P`, a `P`-null event of `𝓕 t` is a `Q`-null
event. -/
theorem ae_of_ae_of_mem {Z : ℝ≥0 → Ω → ℝ} (hZ : IsDensityProcess 𝓕 P Q Z)
    {t : ℝ≥0} {N : Set Ω} (hN : MeasurableSet[𝓕 t] N) (hPN : P N = 0) : Q N = 0 :=
  hZ.toIsLocalDensity.absolutelyContinuous_on hN hPN

/-- [kallenberg2021], Lemma 19.18 (i): a density process is a martingale for `P` with mean `1`. -/
theorem martingale_and_integral_eq_one_of_isDensityProcess {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsDensityProcess 𝓕 P Q Z) : Martingale Z 𝓕 P ∧ ∀ t, ∫ ω, Z t ω ∂P = 1 :=
  ⟨Kallenberg.Internal.BrownianCalculus.martingale_of_isLocalDensity hZ.toIsLocalDensity,
    fun t ↦ (IsLocalDensity.integrable hZ.toIsLocalDensity t).2⟩

end DensityProcess

section Completeness

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ≥0 m}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- If `𝓕` is complete for `P` and `Q ≪ P` on every `𝓕 t`, `t > 0`, then `Q ≪ P` on the whole
σ-field. -/
theorem absolutelyContinuous_of_isCompleteFor (h𝓕 : 𝓕.IsCompleteFor P)
    (hQP : ∀ t : ℝ≥0, 0 < t → ∀ A : Set Ω, MeasurableSet[𝓕 t] A → P A = 0 → Q A = 0) : Q ≪ P := by
  intro A hPA
  exact hQP 1 one_pos A (h𝓕.measurableSet_of_null 1 A hPA) hPA

omit [IsProbabilityMeasure P] in
/-- Completeness for `P` implies completeness on finite horizons. -/
theorem isCompleteOnFiniteHorizons_of_isCompleteFor (h𝓕 : 𝓕.IsCompleteFor P) :
    𝓕.IsCompleteOnFiniteHorizons P := by
  intro N hN A hA
  have hnull : P (⋃ n, N n) = 0 := measure_iUnion_null fun n ↦ (hN n).2
  exact h𝓕.measurableSet_of_null 0 A (measure_mono_null hA hnull)

end Completeness

/-! ### Gluing of local martingales without completeness -/

section Gluing

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {R : Measure Ω} [IsProbabilityMeasure R]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Gluing of local martingales stopped at a localizing sequence `τ`, without completeness of the
filtration: if `Y` is strongly adapted with `R`-almost surely right-continuous paths, each `Y^{τ n}`
is a local martingale, and `Y^{τ n}` stopped at any optional time is strongly adapted, then `Y` is a
local martingale. -/
theorem isLocalMartingale_of_stronglyAdapted_stoppedProcess {Y : ℝ≥0 → Ω → ℝ}
    (hYad : StronglyAdapted 𝓕 Y) (hYrc : ∀ᵐ ω ∂R, IsRightContinuous fun t ↦ Y t ω)
    {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : IsLocalizingSequence 𝓕 τ R)
    (hYτ : ∀ n, IsLocalMartingale 𝓕 R (stoppedProcess Y (τ n)))
    (hYτst : ∀ n (σ : Ω → WithTop ℝ≥0), IsStoppingTime 𝓕 σ →
      StronglyAdapted 𝓕 (stoppedProcess (stoppedProcess Y (τ n)) σ)) :
    IsLocalMartingale 𝓕 R Y := by
  choose σ hσ hmart using fun i ↦ (hYτ i).exists_localizing
  obtain ⟨nk, -, hpre⟩ := hτ.isPrelocalizingSequence_inf_extraction hσ
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun i ω ↦ ⨅ j ≥ i, (τ j ω ⊓ σ j (nk j) ω)
  have hρ : IsLocalizingSequence 𝓕 ρ R := hpre.isLocalizingSequence_biInf
  refine ⟨hYad, ρ, hρ, fun i ↦ ?_⟩
  let A : Ω → WithTop ℝ≥0 := τ i ⊓ σ i (nk i)
  have hmart_i : Martingale (fun t ω ↦ stoppedProcess Y A t ω - Y 0 ω) 𝓕 R := by
    have h := hmart i (nk i)
    simpa only [stoppedProcess_stoppedProcess, stoppedProcess_zero_time, inf_comm] using h
  have hrc_i : ∀ᵐ ω ∂R, IsRightContinuous fun t ↦ stoppedProcess Y A t ω - Y 0 ω := by
    filter_upwards [hYrc] with ω hω
    exact (isRightContinuous_stoppedProcess hω A).sub (IsRightContinuous.const (c := Y 0 ω))
  have hstoppedM : stoppedProcess (fun t ω ↦ stoppedProcess Y A t ω - Y 0 ω) (ρ i) =
      fun t ω ↦ stoppedProcess Y (ρ i) t ω - Y 0 ω := by
    rw [stoppedProcess_sub_const, stoppedProcess_stoppedProcess]
    have hmin : (ρ i ⊓ A : Ω → WithTop ℝ≥0) = ρ i := by
      funext ω
      exact inf_eq_left.2 (iInf₂_le i le_rfl)
    rw [hmin]
  have hρleτ : ∀ ω, ρ i ω ≤ τ i ω := fun ω ↦
    (iInf₂_le i le_rfl).trans inf_le_left
  have hprogρ : StronglyAdapted 𝓕 (stoppedProcess Y (ρ i)) := by
    have hEq : stoppedProcess (stoppedProcess Y (τ i)) (ρ i) = stoppedProcess Y (ρ i) := by
      rw [stoppedProcess_stoppedProcess]
      congr 1
      funext ω
      exact inf_eq_left.2 (hρleτ ω)
    have h := hYτst i (ρ i) (hρ.isStoppingTime i)
    rwa [hEq] at h
  have hMst : StronglyAdapted 𝓕 (stoppedProcess (fun t ω ↦ stoppedProcess Y A t ω - Y 0 ω) (ρ i)) := by
    rw [hstoppedM]
    exact hprogρ.sub (fun t ↦ (hYad 0).mono (𝓕.mono zero_le))
  have hres := martingale_stoppedProcess_of_isRightContinuous
    (M := fun t ω ↦ stoppedProcess Y A t ω - Y 0 ω) hmart_i hrc_i (hρ.isStoppingTime i) hMst
  rwa [hstoppedM] at hres

/-- Gluing of local martingales stopped at a localizing sequence, without completeness of the
filtration: if `Y` is strongly adapted with `R`-almost surely right-continuous paths, every stopped
process `Y^σ` at an optional time `σ` is strongly adapted, and `Y^{τ n}` is a local martingale for a
localizing sequence `τ`, then `Y` is a local martingale. -/
theorem isLocalMartingale_of_forall_stoppedProcess {Y : ℝ≥0 → Ω → ℝ}
    (hYad : StronglyAdapted 𝓕 Y)
    (hYrc : ∀ᵐ ω ∂R, IsRightContinuous fun t ↦ Y t ω)
    (hYst : ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 τ → StronglyAdapted 𝓕 (stoppedProcess Y τ))
    {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : IsLocalizingSequence 𝓕 τ R)
    (hYτ : ∀ n, IsLocalMartingale 𝓕 R (stoppedProcess Y (τ n))) :
    IsLocalMartingale 𝓕 R Y :=
  isLocalMartingale_of_stronglyAdapted_stoppedProcess hYad hYrc hτ hYτ fun n σ hσ ↦ by
    rw [stoppedProcess_stoppedProcess]
    exact hYst _ (hσ.min (hτ.isStoppingTime n))

/-- Gluing of local martingales stopped at a localizing sequence, without completeness of the
filtration: if `Y` is strongly adapted with right-continuous paths for every `ω`, and `Y^{τ n}` is a
local martingale for a localizing sequence `τ`, then `Y` is a local martingale. -/
theorem isLocalMartingale_of_forall_stoppedProcess_of_rc {Y : ℝ≥0 → Ω → ℝ}
    (hYad : StronglyAdapted 𝓕 Y) (hrc : ∀ ω, IsRightContinuous fun t ↦ Y t ω)
    {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : IsLocalizingSequence 𝓕 τ R)
    (hYτ : ∀ n, IsLocalMartingale 𝓕 R (stoppedProcess Y (τ n))) :
    IsLocalMartingale 𝓕 R Y :=
  isLocalMartingale_of_forall_stoppedProcess hYad (Eventually.of_forall hrc)
    (fun _ hσ ↦ (isStronglyProgressive_of_isRightContinuous hYad hrc).stronglyAdapted_stoppedProcess hσ)
    hτ hYτ

/-- Gluing of local martingales stopped at the constant times `n`, without completeness of the
filtration: if `Y` is strongly adapted with `R`-almost surely right-continuous paths, every stopped
process `Y^σ` at an optional time `σ` is strongly adapted, and each `Y^n` is a local martingale,
then `Y` is a local martingale. -/
theorem isLocalMartingale_of_isLocalMartingale_stoppedProcess_nat {Y : ℝ≥0 → Ω → ℝ}
    (hYad : StronglyAdapted 𝓕 Y)
    (hYrc : ∀ᵐ ω ∂R, IsRightContinuous fun t ↦ Y t ω)
    (hYst : ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 τ → StronglyAdapted 𝓕 (stoppedProcess Y τ))
    (hYnat : ∀ n : ℕ, IsLocalMartingale 𝓕 R (stoppedProcess Y (fun _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0)))) :
    IsLocalMartingale 𝓕 R Y :=
  isLocalMartingale_of_forall_stoppedProcess hYad hYrc hYst (isLocalizingSequence_natCast 𝓕 R) hYnat

end Gluing

/-! ### Right-continuous versions without completeness -/

section Version

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {R : Measure Ω} [IsProbabilityMeasure R]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- There are `n` successive upcrossings of `[a, b]` by a function on the rationals, up to time `r`.
-/
private def HasRationalUpcrossings (a b : ℝ) (f : ℚ≥0 → ℝ) (r : ℚ≥0) (n : ℕ) : Prop :=
  ∃ u v : Fin n → ℚ≥0, (∀ k, u k < v k) ∧ (∀ j k, j < k → v j < u k) ∧ (∀ k, v k ≤ r) ∧
    (∀ k, f (u k) ≤ a) ∧ ∀ k, b ≤ f (v k)

/-- The rational path of a process on `[0, s]` is bounded and has finitely many upcrossings of each
rational interval. -/
private def GoodPath (Y : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : Prop :=
  (∃ C : ℕ, ∀ q : ℚ≥0, (q : ℝ≥0) ≤ s → |Y (q : ℝ≥0) ω| ≤ (C : ℝ)) ∧
    ∀ a b : ℚ, (a : ℝ) < (b : ℝ) → ∀ r : ℚ≥0, (r : ℝ≥0) ≤ s → ∃ n : ℕ,
      ¬ HasRationalUpcrossings (a : ℝ) (b : ℝ) (fun q : ℚ≥0 ↦ Y (q : ℝ≥0) ω) r n

private lemma goodPath_mono {Y : ℝ≥0 → Ω → ℝ} {s s' : ℝ≥0} (hss : s' ≤ s) {ω : Ω}
    (h : GoodPath Y s ω) : GoodPath Y s' ω := by
  constructor
  · obtain ⟨C, hC⟩ := h.1
    exact ⟨C, fun q hq ↦ hC q (hq.trans hss)⟩
  · intro a b hab r hr
    exact h.2 a b hab r (hr.trans hss)

omit [𝓕.IsRightContinuous] in
private lemma measurableSet_hasRationalUpcrossings {Y : ℝ≥0 → Ω → ℝ} (hY : Adapted 𝓕 Y)
    {s : ℝ≥0} (a b : ℝ) (r : ℚ≥0) (hrs : (r : ℝ≥0) ≤ s) (n : ℕ) :
    MeasurableSet[𝓕 s] {ω | HasRationalUpcrossings a b (fun q : ℚ≥0 ↦ Y (q : ℝ≥0) ω) r n} := by
  have h : {ω | HasRationalUpcrossings a b (fun q : ℚ≥0 ↦ Y (q : ℝ≥0) ω) r n} =
      ⋃ (u : Fin n → ℚ≥0) (v : Fin n → ℚ≥0),
        {ω | (∀ k, u k < v k) ∧ (∀ j k, j < k → v j < u k) ∧ (∀ k, v k ≤ r) ∧
          (∀ k, Y (u k : ℝ≥0) ω ≤ a) ∧ ∀ k, b ≤ Y (v k : ℝ≥0) ω} := by
    ext ω
    simp only [HasRationalUpcrossings, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [h]
  refine MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun v ↦ ?_
  by_cases huv : (∀ k, u k < v k) ∧ (∀ j k, j < k → v j < u k) ∧ (∀ k, v k ≤ r)
  · have hset : {ω | (∀ k, u k < v k) ∧ (∀ j k, j < k → v j < u k) ∧ (∀ k, v k ≤ r) ∧
          (∀ k, Y (u k : ℝ≥0) ω ≤ a) ∧ ∀ k, b ≤ Y (v k : ℝ≥0) ω} =
        (⋂ k, {ω | Y (u k : ℝ≥0) ω ≤ a}) ∩ (⋂ k, {ω | b ≤ Y (v k : ℝ≥0) ω}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨-, -, -, h4, h5⟩
        exact ⟨h4, h5⟩
      · rintro ⟨h4, h5⟩
        exact ⟨huv.1, huv.2.1, huv.2.2, h4, h5⟩
    rw [hset]
    refine MeasurableSet.inter (MeasurableSet.iInter fun k ↦ ?_) (MeasurableSet.iInter fun k ↦ ?_)
    · have hu : (u k : ℝ≥0) ≤ s :=
        (by exact_mod_cast (huv.1 k).le : (u k : ℝ≥0) ≤ (v k : ℝ≥0)).trans
          ((by exact_mod_cast (huv.2.2 k) : (v k : ℝ≥0) ≤ (r : ℝ≥0)).trans hrs)
      exact ((hY (u k : ℝ≥0)).mono (𝓕.mono hu) le_rfl) measurableSet_Iic
    · have hv : (v k : ℝ≥0) ≤ s :=
        (by exact_mod_cast (huv.2.2 k) : (v k : ℝ≥0) ≤ (r : ℝ≥0)).trans hrs
      exact ((hY (v k : ℝ≥0)).mono (𝓕.mono hv) le_rfl) measurableSet_Ici
  · have hset : {ω | (∀ k, u k < v k) ∧ (∀ j k, j < k → v j < u k) ∧ (∀ k, v k ≤ r) ∧
          (∀ k, Y (u k : ℝ≥0) ω ≤ a) ∧ ∀ k, b ≤ Y (v k : ℝ≥0) ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, h3, -⟩
      exact huv ⟨h1, h2, h3⟩
    rw [hset]
    exact @MeasurableSet.empty Ω (𝓕 s)

/-- There are `n` successive upcrossings of `[a, b]` by a function on the rationals, inside
`[p, q]`. -/
private def HasRationalUpcrossingsIn (a b : ℝ) (f : ℚ≥0 → ℝ) (p q : ℚ≥0) (n : ℕ) : Prop :=
  ∃ u v : Fin n → ℚ≥0, (∀ k, u k < v k) ∧ (∀ j k, j < k → v j < u k) ∧
    (∀ k, p ≤ u k) ∧ (∀ k, v k ≤ q) ∧ (∀ k, f (u k) ≤ a) ∧ ∀ k, b ≤ f (v k)

private lemma hasRationalUpcrossings_iff_in (a b : ℝ) (f : ℚ≥0 → ℝ) (r : ℚ≥0) (n : ℕ) :
    HasRationalUpcrossings a b f r n ↔ HasRationalUpcrossingsIn a b f 0 r n := by
  constructor
  · rintro ⟨u, v, h1, h2, h3, h4, h5⟩
    exact ⟨u, v, h1, h2, fun k ↦ bot_le, h3, h4, h5⟩
  · rintro ⟨u, v, h1, h2, -, h3, h4, h5⟩
    exact ⟨u, v, h1, h2, h3, h4, h5⟩

private lemma hasRationalUpcrossingsIn_succ_next {f : ℚ≥0 → ℝ} {a b : ℝ}
    {p q c : ℚ≥0} {N1 N2 : ℕ}
    (h1 : ¬ HasRationalUpcrossingsIn a b f p c N1)
    (h2 : ¬ HasRationalUpcrossingsIn a b f c q N2) :
    ¬ HasRationalUpcrossingsIn a b f p q (N1 + N2 + 1) := by
  rintro ⟨u, v, huv, hord, hp, hq, hfa, hfb⟩
  let k0 : Fin (N1 + N2 + 1) := ⟨N1, by omega⟩
  by_cases hc : u k0 < c
  · apply h1
    refine ⟨fun i ↦ u ⟨i.1, by omega⟩, fun i ↦ v ⟨i.1, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; exact huv _
    · intro j k hjk
      exact hord _ _ (by show (j : ℕ) < (k : ℕ); exact hjk)
    · intro i; exact hp _
    · intro i
      have hlt : v ⟨i.1, by omega⟩ < u k0 := hord _ k0 (by show i.1 < N1; exact i.2)
      exact hlt.le.trans hc.le
    · intro i; exact hfa _
    · intro i; exact hfb _
  · have hc' : c ≤ u k0 := le_of_not_gt hc
    apply h2
    refine ⟨fun i ↦ u ⟨N1 + 1 + i.1, by omega⟩, fun i ↦ v ⟨N1 + 1 + i.1, by omega⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; exact huv _
    · intro j k hjk
      exact hord _ _ (by show N1 + 1 + j.1 < N1 + 1 + k.1; omega)
    · intro i
      have h0 : u k0 < v k0 := huv k0
      have hlt : v k0 < u ⟨N1 + 1 + i.1, by omega⟩ :=
        hord k0 _ (by show N1 < N1 + 1 + i.1; omega)
      exact hc'.trans (h0.le.trans hlt.le)
    · intro i; exact hq _
    · intro i; exact hfa _
    · intro i; exact hfb _

private lemma bounded_rationals_of_isCadlag {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (s : ℝ≥0) :
    ∃ C : ℕ, ∀ q : ℚ≥0, (q : ℝ≥0) ≤ s → |x (q : ℝ≥0)| ≤ (C : ℝ) := by
  have hbdd : Bornology.IsBounded (x '' Set.Icc (0 : ℝ≥0) s) :=
    isBounded_image_of_isCadlag_of_isCompact hx isCompact_Icc
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 hbdd
  refine ⟨Nat.ceil R, fun q hq ↦ ?_⟩
  have hmem : x (q : ℝ≥0) ∈ x '' Set.Icc (0 : ℝ≥0) s :=
    ⟨(q : ℝ≥0), ⟨bot_le, hq⟩, rfl⟩
  have hball : x (q : ℝ≥0) ∈ Metric.closedBall (0 : ℝ) R := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hball
  exact hball.trans (Nat.le_ceil R)

private def UnboundedCrossings (a b : ℝ) (f : ℚ≥0 → ℝ) (p q : ℚ≥0) : Prop :=
  ∀ n : ℕ, HasRationalUpcrossingsIn a b f p q n

private def mid (p q : ℚ≥0) : ℚ≥0 :=
  ⟨(p.1 + q.1) / 2, by
    have hp : (0 : ℚ) ≤ p.1 := p.2
    have hq : (0 : ℚ) ≤ q.1 := q.2
    positivity⟩

private lemma lt_mid {p q : ℚ≥0} (h : p < q) : p < mid p q := by
  change p.1 < (mid p q).1
  simp only [mid]
  have h' : p.1 < q.1 := h
  linarith

private lemma mid_lt {p q : ℚ≥0} (h : p < q) : mid p q < q := by
  change (mid p q).1 < q.1
  simp only [mid]
  have h' : p.1 < q.1 := h
  linarith

private lemma mid_cast (p q : ℚ≥0) :
    (((mid p q : ℚ≥0) : ℚ) : ℝ) = (((p : ℚ) : ℝ) + ((q : ℚ) : ℝ)) / 2 := by
  simp only [mid, NNRat.cast_mk, NNRat.val_eq_cast]
  push_cast
  ring

private def intervalLen (pq : ℚ≥0 × ℚ≥0) : ℝ := ((pq.2 : ℚ) : ℝ) - ((pq.1 : ℚ) : ℝ)

private lemma intervalLen_left_mid (p q : ℚ≥0) :
    intervalLen (p, mid p q) = intervalLen (p, q) / 2 := by
  simp only [intervalLen, mid_cast]
  ring

private lemma intervalLen_right_mid (p q : ℚ≥0) :
    intervalLen (mid p q, q) = intervalLen (p, q) / 2 := by
  simp only [intervalLen, mid_cast]
  ring

private lemma exists_nestedStep {f : ℚ≥0 → ℝ} {a b : ℝ}
    (s : {pq : ℚ≥0 × ℚ≥0 // pq.1 ≤ pq.2 ∧ UnboundedCrossings a b f pq.1 pq.2}) :
    ∃ t : {pq : ℚ≥0 × ℚ≥0 // pq.1 ≤ pq.2 ∧ UnboundedCrossings a b f pq.1 pq.2},
      s.1.1 ≤ t.1.1 ∧ t.1.2 ≤ s.1.2 ∧ intervalLen t.1 = intervalLen s.1 / 2 := by
  classical
  by_cases h : s.1.1 < s.1.2
  · let c : ℚ≥0 := mid s.1.1 s.1.2
    by_cases hl : UnboundedCrossings a b f s.1.1 c
    · refine ⟨⟨(s.1.1, c), ⟨(lt_mid h).le, hl⟩⟩, le_rfl, (mid_lt h).le, ?_⟩
      exact intervalLen_left_mid s.1.1 s.1.2
    · have hr : UnboundedCrossings a b f c s.1.2 := by
        by_contra hr
        dsimp [UnboundedCrossings] at hl hr
        obtain ⟨N1, hN1⟩ := not_forall.1 hl
        obtain ⟨N2, hN2⟩ := not_forall.1 hr
        exact hasRationalUpcrossingsIn_succ_next hN1 hN2 (s.2.2 (N1 + N2 + 1))
      refine ⟨⟨(c, s.1.2), ⟨(mid_lt h).le, hr⟩⟩, (lt_mid h).le, le_rfl, ?_⟩
      exact intervalLen_right_mid s.1.1 s.1.2
  · have heq : s.1.1 = s.1.2 := le_antisymm s.2.1 (le_of_not_gt h)
    refine ⟨s, le_rfl, le_rfl, ?_⟩
    simp only [intervalLen, heq, sub_self, zero_div]

private noncomputable def nestedStep {f : ℚ≥0 → ℝ} {a b : ℝ}
    (s : {pq : ℚ≥0 × ℚ≥0 // pq.1 ≤ pq.2 ∧ UnboundedCrossings a b f pq.1 pq.2}) :
    {pq : ℚ≥0 × ℚ≥0 // pq.1 ≤ pq.2 ∧ UnboundedCrossings a b f pq.1 pq.2} :=
  Classical.choose (exists_nestedStep s)

private lemma nestedStep_fst_le {f : ℚ≥0 → ℝ} {a b : ℝ}
    (s : {pq : ℚ≥0 × ℚ≥0 // pq.1 ≤ pq.2 ∧ UnboundedCrossings a b f pq.1 pq.2}) :
    s.1.1 ≤ (nestedStep s).1.1 :=
  (Classical.choose_spec (exists_nestedStep s)).1

private lemma nestedStep_snd_le {f : ℚ≥0 → ℝ} {a b : ℝ}
    (s : {pq : ℚ≥0 × ℚ≥0 // pq.1 ≤ pq.2 ∧ UnboundedCrossings a b f pq.1 pq.2}) :
    (nestedStep s).1.2 ≤ s.1.2 :=
  (Classical.choose_spec (exists_nestedStep s)).2.1

private lemma nestedStep_intervalLen {f : ℚ≥0 → ℝ} {a b : ℝ}
    (s : {pq : ℚ≥0 × ℚ≥0 // pq.1 ≤ pq.2 ∧ UnboundedCrossings a b f pq.1 pq.2}) :
    intervalLen (nestedStep s).1 = intervalLen s.1 / 2 :=
  (Classical.choose_spec (exists_nestedStep s)).2.2

private lemma exists_nested_unbounded {f : ℚ≥0 → ℝ} {a b : ℝ} {r : ℚ≥0}
    (h : UnboundedCrossings a b f 0 r) :
    ∃ p q : ℕ → ℚ≥0, (∀ n, p n ≤ q n) ∧ (∀ n, UnboundedCrossings a b f (p n) (q n)) ∧
      (∀ n, p n ≤ p (n+1)) ∧ (∀ n, q (n+1) ≤ q n) ∧
      (∀ n, intervalLen (p (n+1), q (n+1)) = intervalLen (p n, q n) / 2) ∧
      (p 0 = 0) ∧ (q 0 = r) := by
  classical
  let start : {pq : ℚ≥0 × ℚ≥0 // pq.1 ≤ pq.2 ∧ UnboundedCrossings a b f pq.1 pq.2} :=
    ⟨(0, r), ⟨bot_le, h⟩⟩
  let seq : ℕ → {pq : ℚ≥0 × ℚ≥0 // pq.1 ≤ pq.2 ∧ UnboundedCrossings a b f pq.1 pq.2} :=
    fun n ↦ Nat.rec start (fun _ prev ↦ nestedStep prev) n
  let p : ℕ → ℚ≥0 := fun n ↦ (seq n).1.1
  let q : ℕ → ℚ≥0 := fun n ↦ (seq n).1.2
  have hrec : ∀ n, seq (n+1) = nestedStep (seq n) := fun n ↦ rfl
  have hp0 : p 0 = 0 := rfl
  have hq0 : q 0 = r := rfl
  refine ⟨p, q, fun n ↦ (seq n).2.1, fun n ↦ (seq n).2.2, ?_, ?_, ?_, hp0, hq0⟩
  · intro n
    exact nestedStep_fst_le (seq n)
  · intro n
    exact nestedStep_snd_le (seq n)
  · intro n
    exact nestedStep_intervalLen (seq n)

private lemma intervalLen_eq_coe (pq : ℚ≥0 × ℚ≥0) :
    intervalLen pq = (pq.2 : ℝ) - (pq.1 : ℝ) := by
  simp only [intervalLen, Rat.cast_nnratCast]

private lemma hasFiniteUpcrossings_of_isCadlag {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
    {a b : ℚ} (hab : (a : ℝ) < (b : ℝ)) {r : ℚ≥0} :
    ∃ n : ℕ, ¬ HasRationalUpcrossings (a : ℝ) (b : ℝ) (fun q : ℚ≥0 ↦ x (q : ℝ≥0)) r n := by
  by_contra hcon
  push Not at hcon
  have hunb : UnboundedCrossings (a : ℝ) (b : ℝ) (fun q : ℚ≥0 ↦ x (q : ℝ≥0)) 0 r :=
    fun n ↦ (hasRationalUpcrossings_iff_in (a : ℝ) (b : ℝ) (fun q : ℚ≥0 ↦ x (q : ℝ≥0)) r n).1
      (hcon n)
  obtain ⟨p, q, hpq, hunb', hpmono, hqmono, hlen1, hp0, hq0⟩ := exists_nested_unbounded hunb
  let P : ℕ → ℝ≥0 := fun n ↦ (p n : ℝ≥0)
  let Q : ℕ → ℝ≥0 := fun n ↦ (q n : ℝ≥0)
  let L : ℝ≥0 := ⨆ n, P n
  have hPmono : Monotone P := monotone_nat_of_le_succ fun n ↦ by
    show (p n : ℝ≥0) ≤ (p (n + 1) : ℝ≥0)
    exact_mod_cast hpmono n
  have hQanti : Antitone Q := antitone_nat_of_succ_le fun n ↦ by
    show (q (n + 1) : ℝ≥0) ≤ (q n : ℝ≥0)
    exact_mod_cast hqmono n
  have hbdd : BddAbove (Set.range P) := by
    refine ⟨(r : ℝ≥0), ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 : (p n : ℝ≥0) ≤ (q n : ℝ≥0) := by exact_mod_cast hpq n
    have h2 : (q n : ℝ≥0) ≤ (r : ℝ≥0) := by
      have := hQanti (Nat.zero_le n)
      simpa [Q, hq0] using this
    exact h1.trans h2
  have hP_tendsto : Tendsto P atTop (𝓝 L) := tendsto_atTop_ciSup hPmono hbdd
  -- convergence of the interval lengths to 0
  have hlen_n : ∀ n, intervalLen (p n, q n) = (r : ℝ) / 2 ^ n := by
    intro n
    induction n with
    | zero =>
      simp [intervalLen, hp0, hq0, Rat.cast_nnratCast]
    | succ k ih =>
      rw [hlen1 k, ih]
      ring
  have hdiff_tendsto : Tendsto (fun n ↦ ((Q n : ℝ≥0) : ℝ) - ((P n : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    have hrew : (fun n ↦ ((Q n : ℝ≥0) : ℝ) - ((P n : ℝ≥0) : ℝ)) = fun n ↦ (r : ℝ) / 2 ^ n := by
      funext n
      have h := hlen_n n
      rw [intervalLen_eq_coe] at h
      change (q n : ℝ) - (p n : ℝ) = (r : ℝ) / 2 ^ n
      exact h
    rw [hrew]
    have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    simpa using (tendsto_const_nhds (x := (r : ℝ))).div_atTop hpow
  have hP_real : Tendsto (fun n ↦ ((P n : ℝ≥0) : ℝ)) atTop (𝓝 (L : ℝ)) :=
    (NNReal.tendsto_coe).2 hP_tendsto
  have hQ_real : Tendsto (fun n ↦ ((Q n : ℝ≥0) : ℝ)) atTop (𝓝 (L : ℝ)) := by
    have hsum : Tendsto (fun n ↦ ((P n : ℝ≥0) : ℝ) + (((Q n : ℝ≥0) : ℝ) - ((P n : ℝ≥0) : ℝ)))
        atTop (𝓝 ((L : ℝ) + 0)) := hP_real.add hdiff_tendsto
    have hfun : (fun n ↦ ((P n : ℝ≥0) : ℝ) + (((Q n : ℝ≥0) : ℝ) - ((P n : ℝ≥0) : ℝ))) =
        fun n ↦ ((Q n : ℝ≥0) : ℝ) := by
      funext n; ring
    rw [hfun, add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hP_real hsum (fun n ↦ ?_) (fun n ↦ ?_)
    · change ((p n : ℝ≥0) : ℝ) ≤ ((q n : ℝ≥0) : ℝ)
      exact_mod_cast hpq n
    · linarith
  have hQ_tendsto : Tendsto Q atTop (𝓝 L) := (NNReal.tendsto_coe).1 hQ_real
  have squeeze : ∀ w : ℕ → ℚ≥0, (∀ n, p n ≤ w n) → (∀ n, w n ≤ q n) →
      Tendsto (fun n ↦ (w n : ℝ≥0)) atTop (𝓝 L) := by
    intro w hpw hwq
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hP_tendsto hQ_tendsto
      (fun n ↦ by change (p n : ℝ≥0) ≤ (w n : ℝ≥0); exact_mod_cast hpw n)
      (fun n ↦ by change (w n : ℝ≥0) ≤ (q n : ℝ≥0); exact_mod_cast hwq n)
  -- choose two crossings in each interval [p n, q n]
  choose U V hUV using fun n ↦ hunb' n 2
  let u1 : ℕ → ℚ≥0 := fun n ↦ U n 0
  let v1 : ℕ → ℚ≥0 := fun n ↦ V n 0
  let u2 : ℕ → ℚ≥0 := fun n ↦ U n 1
  let v2 : ℕ → ℚ≥0 := fun n ↦ V n 1
  have hU1V1 : ∀ n, u1 n < v1 n := fun n ↦ (hUV n).1 0
  have hV1U2 : ∀ n, v1 n < u2 n := fun n ↦ (hUV n).2.1 0 1 (by decide)
  have hU2V2 : ∀ n, u2 n < v2 n := fun n ↦ (hUV n).1 1
  have hp_u1 : ∀ n, p n ≤ u1 n := fun n ↦ (hUV n).2.2.1 0
  have hp_u2 : ∀ n, p n ≤ u2 n := fun n ↦ (hUV n).2.2.1 1
  have hv1_q : ∀ n, v1 n ≤ q n := fun n ↦ (hUV n).2.2.2.1 0
  have hv2_q : ∀ n, v2 n ≤ q n := fun n ↦ (hUV n).2.2.2.1 1
  have hx_u1 : ∀ n, x (u1 n : ℝ≥0) ≤ (a : ℝ) := fun n ↦ (hUV n).2.2.2.2.1 0
  have hx_u2 : ∀ n, x (u2 n : ℝ≥0) ≤ (a : ℝ) := fun n ↦ (hUV n).2.2.2.2.1 1
  have hx_v1 : ∀ n, (b : ℝ) ≤ x (v1 n : ℝ≥0) := fun n ↦ (hUV n).2.2.2.2.2 0
  have hx_v2 : ∀ n, (b : ℝ) ≤ x (v2 n : ℝ≥0) := fun n ↦ (hUV n).2.2.2.2.2 1
  have hu1_tendsto : Tendsto (fun n ↦ (u1 n : ℝ≥0)) atTop (𝓝 L) :=
    squeeze u1 hp_u1 fun n ↦ (hU1V1 n).le.trans (hv1_q n)
  have hv1_tendsto : Tendsto (fun n ↦ (v1 n : ℝ≥0)) atTop (𝓝 L) :=
    squeeze v1 (fun n ↦ (hp_u1 n).trans (hU1V1 n).le) hv1_q
  have hu2_tendsto : Tendsto (fun n ↦ (u2 n : ℝ≥0)) atTop (𝓝 L) :=
    squeeze u2 hp_u2 fun n ↦ (hU2V2 n).le.trans (hv2_q n)
  have hv2_tendsto : Tendsto (fun n ↦ (v2 n : ℝ≥0)) atTop (𝓝 L) :=
    squeeze v2 (fun n ↦ (hp_u2 n).trans (hU2V2 n).le) hv2_q
  have hfreq_or : (∃ᶠ n in atTop, (v1 n : ℝ≥0) < L) ∨ (∃ᶠ n in atTop, L ≤ (v1 n : ℝ≥0)) := by
    by_contra h
    rw [not_or] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : ∀ᶠ n in atTop, ¬ ((v1 n : ℝ≥0) < L) := Filter.not_frequently.1 h1
    have e2 : ∀ᶠ n in atTop, ¬ (L ≤ (v1 n : ℝ≥0)) := Filter.not_frequently.1 h2
    obtain ⟨n, hn1, hn2⟩ := (e1.and e2).exists
    exact hn2 (le_of_not_gt hn1)
  rcases hfreq_or with hfreq | hfreq
  · obtain ⟨φ, hφmono, hφP⟩ := extraction_of_frequently_atTop hfreq
    have hφ_tendsto : Tendsto φ atTop atTop := hφmono.tendsto_atTop
    have hu1_left : Tendsto (fun k ↦ (u1 (φ k) : ℝ≥0)) atTop (𝓝[<] L) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hu1_tendsto.comp hφ_tendsto) ?_
      refine Filter.Eventually.of_forall fun k ↦ ?_
      have h1 : (u1 (φ k) : ℝ≥0) < (v1 (φ k) : ℝ≥0) := by exact_mod_cast hU1V1 (φ k)
      exact h1.trans (hφP k)
    have hv1_left : Tendsto (fun k ↦ (v1 (φ k) : ℝ≥0)) atTop (𝓝[<] L) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hv1_tendsto.comp hφ_tendsto) (Filter.Eventually.of_forall hφP)
    have hlim_u1 : Tendsto (fun k ↦ x (u1 (φ k) : ℝ≥0)) atTop (𝓝 (x.leftLim L)) :=
      (hx.tendsto_nhdsLT_leftLim L).comp hu1_left
    have hlim_v1 : Tendsto (fun k ↦ x (v1 (φ k) : ℝ≥0)) atTop (𝓝 (x.leftLim L)) :=
      (hx.tendsto_nhdsLT_leftLim L).comp hv1_left
    have hla : x.leftLim L ≤ (a : ℝ) :=
      le_of_tendsto hlim_u1 (Filter.Eventually.of_forall fun k ↦ hx_u1 (φ k))
    have hlb : (b : ℝ) ≤ x.leftLim L :=
      ge_of_tendsto hlim_v1 (Filter.Eventually.of_forall fun k ↦ hx_v1 (φ k))
    linarith
  · obtain ⟨φ, hφmono, hφP⟩ := extraction_of_frequently_atTop hfreq
    have hφ_tendsto : Tendsto φ atTop atTop := hφmono.tendsto_atTop
    have hu2_right : Tendsto (fun k ↦ (u2 (φ k) : ℝ≥0)) atTop (𝓝[>] L) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hu2_tendsto.comp hφ_tendsto) ?_
      refine Filter.Eventually.of_forall fun k ↦ ?_
      have h1 : (v1 (φ k) : ℝ≥0) < (u2 (φ k) : ℝ≥0) := by exact_mod_cast hV1U2 (φ k)
      exact (hφP k).trans_lt h1
    have hv2_right : Tendsto (fun k ↦ (v2 (φ k) : ℝ≥0)) atTop (𝓝[>] L) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hv2_tendsto.comp hφ_tendsto) ?_
      refine Filter.Eventually.of_forall fun k ↦ ?_
      have h1 : (v1 (φ k) : ℝ≥0) < (u2 (φ k) : ℝ≥0) := by exact_mod_cast hV1U2 (φ k)
      have h2 : (u2 (φ k) : ℝ≥0) < (v2 (φ k) : ℝ≥0) := by exact_mod_cast hU2V2 (φ k)
      exact (hφP k).trans_lt (h1.trans h2)
    have hlim_u2 : Tendsto (fun k ↦ x (u2 (φ k) : ℝ≥0)) atTop (𝓝 (x L)) :=
      (hx.isRightContinuous L).tendsto.comp hu2_right
    have hlim_v2 : Tendsto (fun k ↦ x (v2 (φ k) : ℝ≥0)) atTop (𝓝 (x L)) :=
      (hx.isRightContinuous L).tendsto.comp hv2_right
    have hLa : x L ≤ (a : ℝ) :=
      le_of_tendsto hlim_u2 (Filter.Eventually.of_forall fun k ↦ hx_u2 (φ k))
    have hLb : (b : ℝ) ≤ x L :=
      ge_of_tendsto hlim_v2 (Filter.Eventually.of_forall fun k ↦ hx_v2 (φ k))
    linarith

omit [𝓕.IsRightContinuous] in
private lemma measurableSet_goodPathTo {Y : ℝ≥0 → Ω → ℝ} (hY : Adapted 𝓕 Y) (s : ℝ≥0) :
    MeasurableSet[𝓕 s] {ω | GoodPath Y s ω} := by
  have h1 : MeasurableSet[𝓕 s] {ω | ∃ C : ℕ, ∀ q : ℚ≥0, (q : ℝ≥0) ≤ s → |Y (q : ℝ≥0) ω| ≤ (C : ℝ)} := by
    have hEq : {ω | ∃ C : ℕ, ∀ q : ℚ≥0, (q : ℝ≥0) ≤ s → |Y (q : ℝ≥0) ω| ≤ (C : ℝ)} =
        ⋃ C : ℕ, ⋂ q : ℚ≥0, {ω | (q : ℝ≥0) ≤ s → |Y (q : ℝ≥0) ω| ≤ (C : ℝ)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    rw [hEq]
    refine MeasurableSet.iUnion fun C ↦ MeasurableSet.iInter fun q ↦ ?_
    by_cases hq : (q : ℝ≥0) ≤ s
    · have h1' : MeasurableSet[𝓕 (q : ℝ≥0)] {ω | |Y (q : ℝ≥0) ω| ≤ (C : ℝ)} :=
        (continuous_abs.measurable.comp (hY (q : ℝ≥0))) measurableSet_Iic
      have h2' : MeasurableSet[𝓕 s] {ω | |Y (q : ℝ≥0) ω| ≤ (C : ℝ)} := 𝓕.mono hq _ h1'
      have hEq' : {ω | (q : ℝ≥0) ≤ s → |Y (q : ℝ≥0) ω| ≤ (C : ℝ)} =
          {ω | |Y (q : ℝ≥0) ω| ≤ (C : ℝ)} := by
        ext ω; simp [hq]
      rw [hEq']
      exact h2'
    · have hEq' : {ω | (q : ℝ≥0) ≤ s → |Y (q : ℝ≥0) ω| ≤ (C : ℝ)} = Set.univ := by
        ext ω; simp [hq]
      rw [hEq']
      exact MeasurableSet.univ
  have h2 : MeasurableSet[𝓕 s] {ω | ∀ a b : ℚ, (a : ℝ) < (b : ℝ) → ∀ r : ℚ≥0, (r : ℝ≥0) ≤ s → ∃ n : ℕ,
      ¬ HasRationalUpcrossings (a : ℝ) (b : ℝ) (fun q : ℚ≥0 ↦ Y (q : ℝ≥0) ω) r n} := by
    have hfixed : ∀ (a b : ℝ) (r : ℚ≥0), (r : ℝ≥0) ≤ s →
        MeasurableSet[𝓕 s] {ω | ∃ n : ℕ, ¬ HasRationalUpcrossings a b (fun q : ℚ≥0 ↦ Y (q : ℝ≥0) ω) r n} := by
      intro a b r hrs
      have hEq : {ω | ∃ n : ℕ, ¬ HasRationalUpcrossings a b (fun q : ℚ≥0 ↦ Y (q : ℝ≥0) ω) r n} =
          ⋃ n : ℕ, {ω | HasRationalUpcrossings a b (fun q : ℚ≥0 ↦ Y (q : ℝ≥0) ω) r n}ᶜ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_compl_iff]
      rw [hEq]
      exact MeasurableSet.iUnion fun n ↦
        (measurableSet_hasRationalUpcrossings hY a b r hrs n).compl
    have hEq : {ω | ∀ a b : ℚ, (a : ℝ) < (b : ℝ) → ∀ r : ℚ≥0, (r : ℝ≥0) ≤ s → ∃ n : ℕ,
        ¬ HasRationalUpcrossings (a : ℝ) (b : ℝ) (fun q : ℚ≥0 ↦ Y (q : ℝ≥0) ω) r n} =
        ⋂ (a : ℚ) (b : ℚ) (r : ℚ≥0), {ω | (a : ℝ) < (b : ℝ) → (r : ℝ≥0) ≤ s → ∃ n : ℕ,
          ¬ HasRationalUpcrossings (a : ℝ) (b : ℝ) (fun q : ℚ≥0 ↦ Y (q : ℝ≥0) ω) r n} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h a b r hab hrs ↦ h a b hab r hrs, fun h a b hab r hrs ↦ h a b r hab hrs⟩
    rw [hEq]
    refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun r ↦ ?_
    by_cases hab : (a : ℝ) < (b : ℝ)
    · by_cases hrs : (r : ℝ≥0) ≤ s
      · simpa [hab, hrs] using hfixed (a : ℝ) (b : ℝ) r hrs
      · simp [hrs]
    · simp [hab]
  rw [show {ω | GoodPath Y s ω} = {ω | ∃ C : ℕ, ∀ q : ℚ≥0, (q : ℝ≥0) ≤ s → |Y (q : ℝ≥0) ω| ≤ (C : ℝ)} ∩
      {ω | ∀ a b : ℚ, (a : ℝ) < (b : ℝ) → ∀ r : ℚ≥0, (r : ℝ≥0) ≤ s → ∃ n : ℕ,
        ¬ HasRationalUpcrossings (a : ℝ) (b : ℝ) (fun q : ℚ≥0 ↦ Y (q : ℝ≥0) ω) r n} from by
    ext ω; simp only [GoodPath, Set.mem_inter_iff, Set.mem_ofPred_eq]]
  exact h1.inter h2

private lemma exists_between_of_frequently {f : ℚ≥0 → ℝ} {t : ℝ≥0} {P : ℝ → Prop}
    (h : ∃ᶠ q in (𝓝[>] t).comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)), P (f q))
    {u : ℚ≥0} (htu : t < (u : ℝ≥0)) :
    ∃ q : ℚ≥0, t < (q : ℝ≥0) ∧ (q : ℝ≥0) < (u : ℝ≥0) ∧ P (f q) := by
  have hEv : ∀ᶠ x in 𝓝[>] t, t < x ∧ x < (u : ℝ≥0) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT htu) fun x hx ↦ ⟨hx.1, hx.2⟩
  have hEv' : ∀ᶠ (q : ℚ≥0) in (𝓝[>] t).comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)),
      t < (q : ℝ≥0) ∧ (q : ℝ≥0) < (u : ℝ≥0) := hEv.comap (fun q : ℚ≥0 ↦ (q : ℝ≥0))
  obtain ⟨q, hfq, hqt, hqu⟩ := (h.and_eventually hEv').exists
  exact ⟨q, hqt, hqu, hfq⟩

private lemma exists_decreasing_sequence_alternating {f : ℚ≥0 → ℝ} {t : ℝ≥0} {a b : ℝ}
    (h1 : ∃ᶠ q in (𝓝[>] t).comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)), f q < a)
    (h2 : ∃ᶠ q in (𝓝[>] t).comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)), b < f q)
    {r : ℚ≥0} (htr : t < (r : ℝ≥0)) :
    ∃ p : ℕ → ℚ≥0, t < (p 0 : ℝ≥0) ∧ (p 0 : ℝ≥0) < (r : ℝ≥0) ∧
      (∀ m, t < (p (m+1) : ℝ≥0) ∧ (p (m+1) : ℝ≥0) < (p m : ℝ≥0)) ∧
      (∀ m, Even m → f (p m) < a) ∧ (∀ m, Odd m → b < f (p m)) := by
  have hstep : ∀ (m : ℕ) (u : ℚ≥0), t < (u : ℝ≥0) →
      ∃ v : ℚ≥0, t < (v : ℝ≥0) ∧ (v : ℝ≥0) < (u : ℝ≥0) ∧
        (if Even m then b < f v else f v < a) := by
    intro m u hu
    split_ifs with hm
    · exact exists_between_of_frequently (P := fun x ↦ b < x) h2 hu
    · exact exists_between_of_frequently (P := fun x ↦ x < a) h1 hu
  obtain ⟨p0, hp0t, hp0r, hp0a⟩ := exists_between_of_frequently (P := fun x ↦ x < a) h1 htr
  let step : ℕ → {u : ℚ≥0 // t < (u : ℝ≥0)} → {u : ℚ≥0 // t < (u : ℝ≥0)} :=
    fun m u ↦ ⟨Classical.choose (hstep m u.1 u.2),
      (Classical.choose_spec (hstep m u.1 u.2)).1⟩
  let qα : ℕ → {u : ℚ≥0 // t < (u : ℝ≥0)} :=
    fun n ↦ Nat.rec ⟨p0, hp0t⟩ (fun m prev ↦ step m prev) n
  let p : ℕ → ℚ≥0 := fun n ↦ (qα n).1
  have hpt : ∀ n, t < (p n : ℝ≥0) := fun n ↦ (qα n).2
  have hpred : ∀ n, p (n+1) = Classical.choose (hstep n (p n) (hpt n)) := fun n ↦ rfl
  have hp0 : p 0 = p0 := rfl
  refine ⟨p, hpt 0, hp0r, fun m ↦ ⟨hpt (m+1), ?_⟩, ?_, ?_⟩
  · have hspec := Classical.choose_spec (hstep m (p m) (hpt m))
    exact hspec.2.1
  · intro m hm
    cases m with
    | zero => rw [hp0]; exact hp0a
    | succ k =>
      have hspec := Classical.choose_spec (hstep k (p k) (hpt k))
      rw [hpred k]
      have hk : ¬ Even k := by
        rw [Nat.even_iff] at hm ⊢
        omega
      simpa [hk] using hspec.2.2
  · intro m hm
    cases m with
    | zero => exact absurd hm (by decide)
    | succ k =>
      have hspec := Classical.choose_spec (hstep k (p k) (hpt k))
      rw [hpred k]
      have hk : Even k := by
        rw [Nat.odd_iff] at hm
        rw [Nat.even_iff]
        omega
      simpa [hk] using hspec.2.2

private lemma hasRationalUpcrossings_of_frequently {f : ℚ≥0 → ℝ} {t : ℝ≥0} {a b : ℝ}
    (h1 : ∃ᶠ q in (𝓝[>] t).comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)), f q < a)
    (h2 : ∃ᶠ q in (𝓝[>] t).comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)), b < f q)
    {r : ℚ≥0} (htr : t < (r : ℝ≥0)) (n : ℕ) :
    HasRationalUpcrossings a b f r n := by
  obtain ⟨p, hp0t, hp0r, hpdesc, hpeven, hpodd⟩ :=
    exists_decreasing_sequence_alternating (a := a) (b := b) h1 h2 htr
  have hpanti : StrictAnti p := strictAnti_nat_of_succ_lt fun m ↦ by
    exact_mod_cast (hpdesc m).2
  have hlen : ∀ k : Fin n, 1 ≤ n - (k : ℕ) := fun k ↦ by
    have := k.2; omega
  let u : Fin n → ℚ≥0 := fun k ↦ p (2 * (n - (k : ℕ)))
  let v : Fin n → ℚ≥0 := fun k ↦ p (2 * (n - (k : ℕ)) - 1)
  refine ⟨u, v, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have hk := hlen k
    have hlt : 2 * (n - (k : ℕ)) - 1 < 2 * (n - (k : ℕ)) := by omega
    exact hpanti hlt
  · intro j k hjk
    have hj : (j : ℕ) < (k : ℕ) := hjk
    have h1' : n - (k : ℕ) < n - (j : ℕ) := by omega
    have hlt : 2 * (n - (k : ℕ)) < 2 * (n - (j : ℕ)) - 1 := by omega
    exact hpanti hlt
  · intro k
    have hk := hlen k
    have hpos : 0 < 2 * (n - (k : ℕ)) - 1 := by omega
    have hle : p (2 * (n - (k : ℕ)) - 1) < p 0 := hpanti hpos
    have h0r : p 0 < r := by exact_mod_cast hp0r
    exact (hle.trans h0r).le
  · intro k
    have hev : Even (2 * (n - (k : ℕ))) := ⟨n - (k : ℕ), by omega⟩
    exact (hpeven _ hev).le
  · intro k
    have hk := hlen k
    have hodd : Odd (2 * (n - (k : ℕ)) - 1) := ⟨n - (k : ℕ) - 1, by omega⟩
    exact (hpodd _ hodd).le

private lemma tendsto_of_goodPath {f : ℚ≥0 → ℝ} {t s : ℝ≥0} (hts : t < s)
    (hbdd : ∃ C : ℕ, ∀ q : ℚ≥0, (q : ℝ≥0) ≤ s → |f q| ≤ (C : ℝ))
    (hup : ∀ a b : ℚ, (a : ℝ) < (b : ℝ) → ∀ r : ℚ≥0, (r : ℝ≥0) ≤ s → ∃ n : ℕ,
      ¬ HasRationalUpcrossings (a : ℝ) (b : ℝ) f r n) :
    ∃ c : ℝ, Tendsto f ((𝓝[>] t).comap (fun q : ℚ≥0 ↦ (q : ℝ≥0))) (𝓝 c) := by
  let F : Filter ℚ≥0 := (𝓝[>] t).comap (fun q : ℚ≥0 ↦ (q : ℝ≥0))
  obtain ⟨q0, htq0, hq0s⟩ := exists_rat_btwn (show (t : ℝ) < (s : ℝ) from by exact_mod_cast hts)
  have hq0_nonneg : (0 : ℚ) ≤ q0 := by
    have h0t : (0 : ℝ) ≤ (t : ℝ) := t.coe_nonneg
    have h0q : (0 : ℝ) ≤ (q0 : ℝ) := le_of_lt (lt_of_le_of_lt h0t htq0)
    exact_mod_cast h0q
  let r : ℚ≥0 := ⟨q0, hq0_nonneg⟩
  have hrc : (r : ℝ) = (q0 : ℝ) := rfl
  have hr_le : (r : ℝ≥0) ≤ s := by
    have h : (q0 : ℝ) ≤ (s : ℝ) := le_of_lt hq0s
    exact_mod_cast h
  have htr : t < (r : ℝ≥0) := by
    have h : (t : ℝ) < (q0 : ℝ) := htq0
    exact_mod_cast h
  have hev_s : ∀ᶠ (q : ℚ≥0) in F, (q : ℝ≥0) ≤ s := by
    have hIio : Set.Iio s ∈ 𝓝[>] t :=
      mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hts)
    have hpre : (fun q : ℚ≥0 ↦ (q : ℝ≥0)) ⁻¹' Set.Iio s ∈ F := preimage_mem_comap hIio
    exact Filter.eventually_of_mem hpre fun q hq ↦ le_of_lt hq
  obtain ⟨C, hC⟩ := hbdd
  have hbdd_le : F.IsBoundedUnder (· ≤ ·) f :=
    isBoundedUnder_of_eventually_le (a := (C : ℝ))
      (hev_s.mono fun q hq ↦ (le_abs_self (f q)).trans (hC q hq))
  have hbdd_ge : F.IsBoundedUnder (· ≥ ·) f :=
    isBoundedUnder_of_eventually_ge (a := -(C : ℝ))
      (hev_s.mono fun q hq ↦ by
        have h := (abs_le.1 (hC q hq)).1
        linarith)
  refine tendsto_of_no_upcrossings (f := F) (u := f) (s := Set.range ((↑) : ℚ → ℝ))
    Rat.denseRange_cast ?_ hbdd_le hbdd_ge
  intro a ha b hb hab hfreq
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨b', hb'⟩ := hb
  rw [← ha', ← hb'] at hab hfreq
  obtain ⟨n, hn⟩ := hup a' b' hab r hr_le
  exact hn (hasRationalUpcrossings_of_frequently hfreq.1 hfreq.2 htr n)

private lemma goodPath_of_isCadlag {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (s : ℝ≥0) (ω : Ω) :
    GoodPath (fun t (_ : Ω) ↦ x t) s ω := by
  constructor
  · exact bounded_rationals_of_isCadlag hx s
  · intro a b hab r hr
    exact hasFiniteUpcrossings_of_isCadlag hx hab (r := r)

private lemma exists_rat_between (t : ℝ≥0) (n : ℕ) :
    ∃ q : ℚ≥0, t < (q : ℝ≥0) ∧ (q : ℝ≥0) < t + 1 / ((n : ℝ≥0) + 1) := by
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ) + 1 / ((n : ℝ) + 1) from by linarith)
  have hq0 : (0 : ℚ) ≤ q := by
    have h0 : (0 : ℝ) ≤ (t : ℝ) := t.coe_nonneg
    have h1 : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt h0 hq1
    exact_mod_cast h1.le
  refine ⟨⟨q, hq0⟩, ?_, ?_⟩
  · exact_mod_cast hq1
  · have h2 : (q : ℝ) < ((t + 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_add, NNReal.coe_div, NNReal.coe_one]
      push_cast
      exact hq2
    exact_mod_cast h2

private noncomputable def ratStep (t : ℝ≥0) (n : ℕ) : ℚ≥0 :=
  Classical.choose (exists_rat_between t n)

private lemma ratStep_gt (t : ℝ≥0) (n : ℕ) : t < (ratStep t n : ℝ≥0) :=
  (Classical.choose_spec (exists_rat_between t n)).1

private lemma ratStep_lt (t : ℝ≥0) (n : ℕ) :
    (ratStep t n : ℝ≥0) < t + 1 / ((n : ℝ≥0) + 1) :=
  (Classical.choose_spec (exists_rat_between t n)).2

private lemma measurable_liminf_of_antitone {ι : ℕ → MeasurableSpace Ω} (hanti : Antitone ι)
    {Z : ℕ → Ω → ℝ} (hZ : ∀ n, Measurable[ι n] (Z n)) :
    Measurable[⨅ n, ι n] (fun ω ↦ liminf (fun n ↦ Z n ω) atTop) := by
  have hmeas_k : ∀ k, Measurable[ι k] (fun ω ↦ liminf (fun n ↦ Z n ω) atTop) := by
    intro k
    let Z' : ℕ → Ω → ℝ := fun n ↦ Z (n + k)
    have hZ' : ∀ n, Measurable[ι k] (Z' n) := fun n ↦
      (hZ (n + k)).mono (hanti (Nat.le_add_left k n)) le_rfl
    have hlim : (fun ω ↦ liminf (fun n ↦ Z' n ω) atTop) =
        fun ω ↦ liminf (fun n ↦ Z n ω) atTop := by
      funext ω
      exact Filter.liminf_nat_add (fun n ↦ Z n ω) k
    rw [← hlim]
    exact Measurable.liminf hZ'
  intro B hB
  rw [MeasurableSpace.measurableSet_iInf]
  intro k
  exact hmeas_k k hB

private lemma iInf_horizon_eq (t : ℝ≥0) :
    (⨅ N : ℕ, (𝓕 (t + 1 / ((N : ℝ≥0) + 1)) : MeasurableSpace Ω)) = 𝓕 t := by
  apply le_antisymm
  · have hEq : (𝓕 t : MeasurableSpace Ω) = ⨅ j > t, (𝓕 j : MeasurableSpace Ω) := by
      have h2 : (𝓕.rightCont t : MeasurableSpace Ω) = (𝓕 t : MeasurableSpace Ω) :=
        congrArg (fun F : Filtration ℝ≥0 m ↦ (F t : MeasurableSpace Ω))
          Filtration.IsRightContinuous.eq
      rw [← h2]
      exact Filtration.rightCont_eq 𝓕 t
    rw [hEq]
    refine le_iInf₂ fun j hj ↦ ?_
    have hpos : (0 : ℝ) < (j : ℝ) - (t : ℝ) := by
      have : (t : ℝ) < (j : ℝ) := by exact_mod_cast hj
      linarith
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
    have hle : t + 1 / ((N : ℝ≥0) + 1) ≤ j := by
      have h2 : (((1 : ℝ≥0) / ((N : ℝ≥0) + 1) : ℝ≥0) : ℝ) = 1 / ((N : ℝ) + 1) := by
        push_cast; ring
      have h3 : (((t + 1 / ((N : ℝ≥0) + 1)) : ℝ≥0) : ℝ) ≤ (j : ℝ) := by
        rw [NNReal.coe_add, h2]; linarith
      exact_mod_cast h3
    exact (iInf_le (fun N : ℕ ↦ (𝓕 (t + 1 / ((N : ℝ≥0) + 1)) : MeasurableSpace Ω)) N).trans
      (𝓕.mono hle)
  · exact le_iInf fun N ↦ 𝓕.mono (le_add_of_nonneg_right (by positivity))

private lemma measurableSet_goodSet {Y : ℝ≥0 → Ω → ℝ} (hY : Adapted 𝓕 Y) (t : ℝ≥0) :
    MeasurableSet[𝓕 t] {ω | ∃ k : ℕ, GoodPath Y (t + 1 / ((k : ℝ≥0) + 1)) ω} := by
  have hmeas_N : ∀ N : ℕ, MeasurableSet[𝓕 (t + 1 / ((N : ℝ≥0) + 1))]
      {ω | ∃ k : ℕ, GoodPath Y (t + 1 / ((k : ℝ≥0) + 1)) ω} := by
    intro N
    have hEq : {ω | ∃ k : ℕ, GoodPath Y (t + 1 / ((k : ℝ≥0) + 1)) ω} =
        ⋃ k ∈ Set.Ici N, {ω | GoodPath Y (t + 1 / ((k : ℝ≥0) + 1)) ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Ici]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨max k N, le_max_right _ _, goodPath_mono ?_ hk⟩
        gcongr
        exact_mod_cast le_max_left k N
      · rintro ⟨k, -, hk⟩
        exact ⟨k, hk⟩
    rw [hEq]
    refine MeasurableSet.biUnion (Set.to_countable _) fun k hk ↦ ?_
    have hle : t + 1 / ((k : ℝ≥0) + 1) ≤ t + 1 / ((N : ℝ≥0) + 1) := by
      gcongr
      exact_mod_cast hk
    exact 𝓕.mono hle _ (measurableSet_goodPathTo hY (t + 1 / ((k : ℝ≥0) + 1)))
  rw [← iInf_horizon_eq t, MeasurableSpace.measurableSet_iInf]
  exact hmeas_N

open Classical in
private noncomputable def rightContVersion (Y : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω ↦ if (∃ k : ℕ, GoodPath Y (t + 1 / ((k : ℝ≥0) + 1)) ω) then
    liminf (fun n : ℕ ↦ Y (ratStep t n : ℝ≥0) ω) atTop else 0

private lemma measurable_rightContVersion {Y : ℝ≥0 → Ω → ℝ} (hY : Adapted 𝓕 Y) (t : ℝ≥0) :
    Measurable[𝓕 t] (rightContVersion Y t) := by
  have hS := measurableSet_goodSet hY t
  have hlim_meas : Measurable[𝓕 t] (fun ω ↦ liminf (fun n : ℕ ↦ Y (ratStep t n : ℝ≥0) ω) atTop) := by
    have hZ : ∀ n : ℕ, Measurable[𝓕 (t + 1 / ((n : ℝ≥0) + 1))]
        (fun ω ↦ Y (ratStep t n : ℝ≥0) ω) := by
      intro n
      exact (hY (ratStep t n : ℝ≥0)).mono (𝓕.mono (ratStep_lt t n).le) le_rfl
    have hι : Antitone (fun n : ℕ ↦ (𝓕 (t + 1 / ((n : ℝ≥0) + 1)) : MeasurableSpace Ω)) := by
      intro m n hmn
      refine 𝓕.mono ?_
      have h1 : (1 : ℝ≥0) / ((n : ℝ≥0) + 1) ≤ 1 / ((m : ℝ≥0) + 1) := by
        apply one_div_le_one_div_of_le
        · positivity
        · exact_mod_cast Nat.add_le_add_right hmn 1
      simpa [add_comm] using add_le_add_left h1 t
    have h := measurable_liminf_of_antitone hι hZ
    -- h : Measurable[⨅ n, 𝓕 (t + 1/(n+1))] ...
    rwa [iInf_horizon_eq t] at h
  unfold rightContVersion
  exact Measurable.ite hS hlim_meas (measurable_const : Measurable[𝓕 t] fun _ : Ω ↦ (0 : ℝ))

private lemma rightContVersion_isRightContinuous (Y : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0) :
    Tendsto (fun s : ℝ≥0 ↦ rightContVersion Y s ω) (𝓝[>] t) (𝓝 (rightContVersion Y t ω)) := by
  classical
  by_cases hgood : ∃ k : ℕ, GoodPath Y (t + 1 / ((k : ℝ≥0) + 1)) ω
  · have hgood' := hgood
    obtain ⟨k, hk⟩ := hgood
    have hts : t < t + 1 / ((k : ℝ≥0) + 1) := by
      have hpos : (0 : ℝ≥0) < 1 / ((k : ℝ≥0) + 1) := by positivity
      exact lt_add_of_pos_right t hpos
    obtain ⟨c, hc⟩ := tendsto_of_goodPath (f := fun q : ℚ≥0 ↦ Y (q : ℝ≥0) ω) hts hk.1 hk.2
    have hstep_tendsto_t : Tendsto (fun n : ℕ ↦ (ratStep t n : ℝ≥0)) atTop (𝓝[>] t) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall fun n ↦ ratStep_gt t n)
      have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 0) := by
        have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).comp (tendsto_add_atTop_nat 1)
        simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
      have hsum : Tendsto (fun n : ℕ ↦ t + (1 : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 (t + 0)) :=
        tendsto_const_nhds.add hdiv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun n ↦ (ratStep_gt t n).le) (fun n ↦ (ratStep_lt t n).le)
      simpa using hsum
    have hratF : Tendsto (fun n : ℕ ↦ ratStep t n) atTop
        ((𝓝[>] t).comap (fun q : ℚ≥0 ↦ (q : ℝ≥0))) :=
      tendsto_comap_iff.mpr hstep_tendsto_t
    have hrat_lim : Tendsto (fun n : ℕ ↦ Y (ratStep t n : ℝ≥0) ω) atTop (𝓝 c) := hc.comp hratF
    have hYt : rightContVersion Y t ω = c := by
      simp only [rightContVersion, hgood', ite_true]
      exact Filter.Tendsto.liminf_eq hrat_lim
    rw [hYt]
    rw [(nhdsGT_basis t).tendsto_iff Metric.nhds_basis_ball]
    intro ε hε
    have hε2 : (0 : ℝ) < ε / 2 := by linarith
    have hbound : ∃ δ0 : ℝ≥0, 0 < δ0 ∧ ∀ q : ℚ≥0, t < (q : ℝ≥0) → (q : ℝ≥0) < t + δ0 →
        |Y (q : ℝ≥0) ω - c| < ε / 2 := by
      have hU : Metric.ball c (ε / 2) ∈ 𝓝 c := Metric.ball_mem_nhds c hε2
      have hpre : (fun q : ℚ≥0 ↦ Y (q : ℝ≥0) ω) ⁻¹' Metric.ball c (ε / 2) ∈
          (𝓝[>] t).comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) := hc hU
      rw [Filter.mem_comap] at hpre
      obtain ⟨V, hV, hVsub⟩ := hpre
      rw [mem_nhdsGT_iff_exists_Ioo_subset] at hV
      obtain ⟨u, htu, hVu⟩ := hV
      refine ⟨u - t, tsub_pos_of_lt htu, fun q hqt hqu ↦ ?_⟩
      have hqlt : (q : ℝ≥0) < u := by
        have h := hqu
        have hsum : t + (u - t) = u := add_tsub_cancel_of_le htu.le
        rwa [hsum] at h
      have hmemV : (q : ℝ≥0) ∈ V := hVu ⟨hqt, hqlt⟩
      have hdist : Y (q : ℝ≥0) ω ∈ Metric.ball c (ε / 2) := hVsub hmemV
      simpa [Metric.mem_ball, Real.dist_eq] using hdist
    obtain ⟨δ0, hδ0pos, hδ0⟩ := hbound
    let u : ℝ≥0 := t + min (1 / ((k : ℝ≥0) + 1)) δ0
    have hminpos : (0 : ℝ≥0) < min (1 / ((k : ℝ≥0) + 1)) δ0 :=
      lt_min (by positivity) hδ0pos
    refine ⟨u, ?_, fun s hs ↦ ?_⟩
    · dsimp [u]; exact lt_add_of_pos_right t hminpos
    have hst : t < s := hs.1
    have hsu : s < u := hs.2
    have hs1 : s < t + 1 / ((k : ℝ≥0) + 1) :=
      lt_of_lt_of_le hsu (by dsimp [u]; gcongr; exact min_le_left _ _)
    have hs2 : s < t + δ0 :=
      lt_of_lt_of_le hsu (by dsimp [u]; gcongr; exact min_le_right _ _)
    have hgood_s : ∃ k' : ℕ, GoodPath Y (s + 1 / ((k' : ℝ≥0) + 1)) ω := by
      have hpos : (0 : ℝ≥0) < t + 1 / ((k : ℝ≥0) + 1) - s := tsub_pos_of_lt hs1
      have hposR : (0 : ℝ) < ((t + 1 / ((k : ℝ≥0) + 1) - s : ℝ≥0) : ℝ) := by exact_mod_cast hpos
      obtain ⟨k', hk'⟩ := exists_nat_one_div_lt (K := ℝ) hposR
      have hle' : s + 1 / ((k' : ℝ≥0) + 1) ≤ t + 1 / ((k : ℝ≥0) + 1) := by
        have hsub : ((t + 1 / ((k : ℝ≥0) + 1) - s : ℝ≥0) : ℝ) = (t : ℝ) + 1 / ((k : ℝ) + 1) - (s : ℝ) := by
          rw [NNReal.coe_sub hs1.le]
          push_cast
          ring
        rw [hsub] at hk'
        have ht' : (s : ℝ) + 1 / ((k' : ℝ) + 1) ≤ (t : ℝ) + 1 / ((k : ℝ) + 1) := by linarith
        have hgoal : ((s + 1 / ((k' : ℝ≥0) + 1) : ℝ≥0) : ℝ) ≤ ((t + 1 / ((k : ℝ≥0) + 1) : ℝ≥0) : ℝ) := by
          have hL : ((s + 1 / ((k' : ℝ≥0) + 1) : ℝ≥0) : ℝ) = (s : ℝ) + 1 / ((k' : ℝ) + 1) := by
            push_cast; ring
          have hR : ((t + 1 / ((k : ℝ≥0) + 1) : ℝ≥0) : ℝ) = (t : ℝ) + 1 / ((k : ℝ) + 1) := by
            push_cast; ring
          rw [hL, hR]
          exact ht'
        exact_mod_cast hgoal
      exact ⟨k', goodPath_mono hle' hk⟩
    have hL_eq : rightContVersion Y s ω = liminf (fun n : ℕ ↦ Y (ratStep s n : ℝ≥0) ω) atTop := by
      simp only [rightContVersion, hgood_s, ite_true]
    rw [hL_eq]
    have hev_close : ∀ᶠ n : ℕ in atTop, |Y (ratStep s n : ℝ≥0) ω - c| < ε / 2 := by
      have hdiff : (0 : ℝ) < (t : ℝ) + (δ0 : ℝ) - (s : ℝ) := by
        have hcast : (s : ℝ) < (t : ℝ) + (δ0 : ℝ) := by exact_mod_cast hs2
        linarith
      have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
      have hev : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / ((n : ℝ) + 1) < (t : ℝ) + (δ0 : ℝ) - (s : ℝ) :=
        hdiv.eventually (Iio_mem_nhds hdiff)
      filter_upwards [hev] with n hn
      have hlt : (ratStep s n : ℝ≥0) < t + δ0 := by
        have hcast : (((ratStep s n : ℝ≥0) : ℝ) < ((s + 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ)) := by
          exact_mod_cast ratStep_lt s n
        rw [NNReal.coe_add, NNReal.coe_div, NNReal.coe_one] at hcast
        push_cast at hcast
        have h3 : ((ratStep s n : ℝ≥0) : ℝ) < ((t + δ0 : ℝ≥0) : ℝ) := by
          rw [NNReal.coe_add]; linarith
        exact_mod_cast h3
      exact hδ0 (ratStep s n) (lt_trans hst (ratStep_gt s n)) hlt
    have h_ge : ∀ᶠ n : ℕ in atTop, c - ε / 2 ≤ Y (ratStep s n : ℝ≥0) ω :=
      hev_close.mono fun n hn ↦ by linarith [(abs_lt.1 hn).1]
    have h_le : ∀ᶠ n : ℕ in atTop, Y (ratStep s n : ℝ≥0) ω ≤ c + ε / 2 :=
      hev_close.mono fun n hn ↦ by linarith [(abs_lt.1 hn).2]
    have hbdd_ge : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (fun n ↦ Y (ratStep s n : ℝ≥0) ω) :=
      isBoundedUnder_of_eventually_ge (a := c - ε / 2) h_ge
    have hbdd_le : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (fun n ↦ Y (ratStep s n : ℝ≥0) ω) :=
      isBoundedUnder_of_eventually_le (a := c + ε / 2) h_le
    have hlow : c - ε / 2 ≤ liminf (fun n : ℕ ↦ Y (ratStep s n : ℝ≥0) ω) atTop :=
      le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop h_le) h_ge
    have hhigh : liminf (fun n : ℕ ↦ Y (ratStep s n : ℝ≥0) ω) atTop ≤ c + ε / 2 :=
      liminf_le_of_frequently_le (a := c + ε / 2) h_le.frequently hbdd_ge
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · have hYt0 : rightContVersion Y t ω = 0 := by simp only [rightContVersion, hgood, ite_false]
    rw [hYt0, (nhdsGT_basis t).tendsto_iff Metric.nhds_basis_ball]
    intro ε hε
    refine ⟨t + 1, lt_add_of_pos_right t zero_lt_one, fun s hs ↦ ?_⟩
    have hno : ¬ ∃ k' : ℕ, GoodPath Y (s + 1 / ((k' : ℝ≥0) + 1)) ω := by
      rintro ⟨k', hk'⟩
      have hst : t < s := hs.1
      have hdiff : (0 : ℝ) < (s : ℝ) - (t : ℝ) := by
        have : (t : ℝ) < (s : ℝ) := by exact_mod_cast hst
        linarith
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (K := ℝ) hdiff
      have hle : t + 1 / ((k : ℝ≥0) + 1) ≤ s + 1 / ((k' : ℝ≥0) + 1) := by
        have hk'' : (1 : ℝ) / ((k : ℝ) + 1) < (s : ℝ) - (t : ℝ) := by
          simpa [NNReal.coe_div, NNReal.coe_one, NNReal.coe_add] using hk
        have ht' : (t : ℝ) + 1 / ((k : ℝ) + 1) ≤ (s : ℝ) + 1 / ((k' : ℝ) + 1) := by
          have hpos : (0 : ℝ) ≤ 1 / ((k' : ℝ) + 1) := by positivity
          linarith
        have hgoal : ((t + 1 / ((k : ℝ≥0) + 1) : ℝ≥0) : ℝ) ≤ ((s + 1 / ((k' : ℝ≥0) + 1) : ℝ≥0) : ℝ) := by
          have hL : ((t + 1 / ((k : ℝ≥0) + 1) : ℝ≥0) : ℝ) = (t : ℝ) + 1 / ((k : ℝ) + 1) := by
            push_cast; ring
          have hR : ((s + 1 / ((k' : ℝ≥0) + 1) : ℝ≥0) : ℝ) = (s : ℝ) + 1 / ((k' : ℝ) + 1) := by
            push_cast; ring
          rw [hL, hR]
          exact ht'
        exact_mod_cast hgoal
      exact hgood ⟨k, goodPath_mono hle hk'⟩
    have hs0 : rightContVersion Y s ω = 0 := by simp only [rightContVersion, hno, ite_false]
    rw [hs0]
    simpa [Metric.mem_ball] using hε

omit [IsProbabilityMeasure R] in
private lemma rightContVersion_indistinguishable {Y : ℝ≥0 → Ω → ℝ}
    (hcad : ∀ᵐ ω ∂R, IsCadlag fun t ↦ Y t ω) :
    Indistinguishable R Y (rightContVersion Y) := by
  filter_upwards [hcad] with ω hω t
  have hgood : ∃ k : ℕ, GoodPath Y (t + 1 / ((k : ℝ≥0) + 1)) ω := by
    refine ⟨0, ?_⟩
    have h0 : GoodPath Y (t + 1) ω := goodPath_of_isCadlag hω (t + 1) ω
    simpa using h0
  simp only [rightContVersion, hgood, ite_true]
  have hstep_tendsto : Tendsto (fun n : ℕ ↦ (ratStep t n : ℝ≥0)) atTop (𝓝[>] t) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Filter.Eventually.of_forall fun n ↦ ratStep_gt t n)
    have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
    have hsum : Tendsto (fun n : ℕ ↦ t + (1 : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 (t + 0)) :=
      tendsto_const_nhds.add hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ (ratStep_gt t n).le) (fun n ↦ (ratStep_lt t n).le)
    simpa using hsum
  have hlim : Tendsto (fun n : ℕ ↦ (fun s : ℝ≥0 ↦ Y s ω) (ratStep t n : ℝ≥0)) atTop
      (𝓝 ((fun s : ℝ≥0 ↦ Y s ω) t)) :=
    (hω.isRightContinuous t).tendsto.comp hstep_tendsto
  exact (Filter.Tendsto.liminf_eq hlim).symm

omit [IsProbabilityMeasure R] in
/-- For a right-continuous filtration `𝓕` that need not be complete, an adapted process `Y` whose
paths are `R`-almost surely càdlàg is `R`-indistinguishable from an adapted process with
right-continuous paths for every `ω`. -/
theorem exists_version_isRightContinuous {Y : ℝ≥0 → Ω → ℝ}
    (hY : Adapted 𝓕 Y) (hcad : ∀ᵐ ω ∂R, IsCadlag fun t ↦ Y t ω) :
    ∃ Y' : ℝ≥0 → Ω → ℝ, Adapted 𝓕 Y' ∧ (∀ ω, IsRightContinuous fun t ↦ Y' t ω) ∧
      Indistinguishable R Y Y' :=
  ⟨rightContVersion Y, fun t ↦ measurable_rightContVersion hY t,
    fun ω t ↦ rightContVersion_isRightContinuous Y ω t,
    rightContVersion_indistinguishable hcad⟩

end Version

end Kallenberg.Internal.Semimartingales
