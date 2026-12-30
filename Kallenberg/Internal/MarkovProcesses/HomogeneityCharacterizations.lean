/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Markov.StrongHomogeneityDefinitions
public import Kallenberg.Internal.Markov.MarkovProperty
public import Mathlib.Order.Filter.CountableSeparatingOn

/-! # Strong homogeneity, the strong Markov property and conditional distributions

Proofs of the checks of `IsStronglyHomogeneousAt` in `Kallenberg.Markov.HomogeneityChecks`: its
forms with the strong Markov property, a conditional distribution and a conditional independence,
and the starting points of the paths under the kernel. The form of the strong Markov property at a
finite random time, `hasStrongMarkovAt_coe_iff_forall`, is also used in the files on the space of
càdlàg paths. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.MarkovProcesses

variable {Ω ι S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace S]
  {X : ι → Ω → S} {Q : Kernel S (ι → S)} {τ : Ω → ι}

/-- At a finite random time `τ`, the strong Markov property says that `P(θ_τ X ∈ A | 𝓖) = Q(X_τ, A)`
a.s. for every measurable set `A` of paths. -/
theorem hasStrongMarkovAt_coe_iff_forall [Add ι] {𝓖 : MeasurableSpace Ω} :
    HasStrongMarkovAt X Q (fun ω ↦ (τ ω : WithTop ι)) 𝓖 P ↔
      ∀ A, MeasurableSet A →
        P⟦(fun ω ↦ shiftPath (τ ω) fun s ↦ X s ω) ⁻¹' A | 𝓖⟧ =ᵐ[P]
          fun ω ↦ (Q (X (τ ω) ω)).real A := by
  have hset (A : Set (ι → S)) :
      {ω | shiftPath (τ ω) (fun s ↦ X s ω) ∈ A ∧ (τ ω : WithTop ι) ≠ ⊤} =
        (fun ω ↦ shiftPath (τ ω) fun s ↦ X s ω) ⁻¹' A := by
    ext ω
    simp
  constructor
  · intro h A hA
    have h1 := h τ hA fun _ _ ↦ rfl
    rw [hset] at h1
    exact h1.mono fun ω hω ↦ hω WithTop.coe_ne_top
  · intro h σ A hA hσ
    obtain rfl : σ = τ := funext fun ω ↦ (WithTop.coe_injective (hσ ω WithTop.coe_ne_top)).symm
    rw [hset]
    exact (h A hA).mono fun ω hω _ ↦ hω

/-- Strong homogeneity at `τ` is the strong Markov property at `τ` relative to the σ-field generated
by `X_τ`. -/
theorem isStronglyHomogeneousAt_iff_hasStrongMarkovAt_comap [Add ι] :
    IsStronglyHomogeneousAt X Q τ P ↔
      HasStrongMarkovAt X Q (fun ω ↦ (τ ω : WithTop ι))
        (MeasurableSpace.comap (fun ω ↦ X (τ ω) ω) inferInstance) P := by
  rw [hasStrongMarkovAt_coe_iff_forall]
  rfl

/-- Strong homogeneity at `τ` is equivalent to `Q` being the conditional distribution of the shifted
path given `X_τ`. -/
theorem isStronglyHomogeneousAt_iff_hasCondDistrib [Add ι] [IsProbabilityMeasure P] [IsMarkovKernel Q]
    (hXτ : Measurable fun ω ↦ X (τ ω) ω)
    (hθ : Measurable fun ω ↦ shiftPath (τ ω) fun t ↦ X t ω) :
    IsStronglyHomogeneousAt X Q τ P ↔
      HasCondDistrib (fun ω ↦ shiftPath (τ ω) fun t ↦ X t ω) (fun ω ↦ X (τ ω) ω) Q P := by
  constructor
  · intro h
    exact Kallenberg.Internal.Markov.hasCondDistrib_of_condProb_ae_eq hXτ hθ Q h
  · intro h B hB
    exact Kallenberg.Internal.Conditioning.condExp_indicator_ae_eq_of_disintegration hXτ hθ h.map_eq hB

/-- The strong Markov property at a finite time is conditional independence of the past and shifted
future given `X_τ`, together with strong homogeneity. -/
theorem hasStrongMarkovAt_iff_condIndepField_and_isStronglyHomogeneousAt [Add ι]
    [IsProbabilityMeasure P] {𝓖 : MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ m)
    (hXτ : Measurable[𝓖] fun ω ↦ X (τ ω) ω)
    (hθ : Measurable[m] fun ω ↦ shiftPath (τ ω) fun t ↦ X t ω) :
    HasStrongMarkovAt X Q (fun ω ↦ (τ ω : WithTop ι)) 𝓖 P ↔
      CondIndepField (MeasurableSpace.comap (fun ω ↦ X (τ ω) ω) inferInstance) 𝓖
          (MeasurableSpace.comap (fun ω ↦ shiftPath (τ ω) fun t ↦ X t ω) inferInstance) P ∧
        IsStronglyHomogeneousAt X Q τ P := by
  constructor
  · intro h
    have hHom : IsStronglyHomogeneousAt X Q τ P := by
      intro B hB
      exact Kallenberg.Internal.Markov.condExp_ae_eq_of_le hXτ.comap_le h𝓖
        (((Kernel.measurable_coe Q hB).ennreal_toReal.comp
          (comap_measurable (fun ω ↦ X (τ ω) ω))).stronglyMeasurable)
        (hasStrongMarkovAt_coe_iff_forall.1 h B hB)
    refine ⟨?_, hHom⟩
    refine (Kallenberg.Internal.Markov.condIndepField_iff_of_le hXτ.comap_le h𝓖 hθ.comap_le).2 ?_
    intro H hH
    obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hH
    exact (hasStrongMarkovAt_coe_iff_forall.1 h B hB).trans (hHom hB).symm
  · rintro ⟨hIndep, hHom⟩
    refine hasStrongMarkovAt_coe_iff_forall.2 fun B hB ↦ ?_
    calc
      P⟦(fun ω ↦ shiftPath (τ ω) fun t ↦ X t ω) ⁻¹' B | 𝓖⟧ =ᵐ[P]
          P⟦(fun ω ↦ shiftPath (τ ω) fun t ↦ X t ω) ⁻¹' B |
            MeasurableSpace.comap (fun ω ↦ X (τ ω) ω) inferInstance⟧ :=
        (Kallenberg.Internal.Markov.condIndepField_iff_of_le hXτ.comap_le h𝓖 hθ.comap_le).1
          hIndep _ ⟨B, hB, rfl⟩
      _ =ᵐ[P] fun ω ↦ (Q (X (τ ω) ω)).real B := hHom hB

/-- Strong homogeneity at `τ` forces almost every path under the kernel at `X_τ` to start at `X_τ`.
-/
theorem IsStronglyHomogeneousAt_ae_ae_apply_zero_eq [AddMonoid ι]
    [IsProbabilityMeasure P] [IsMarkovKernel Q] [MeasurableSpace.CountablySeparated S]
    (h : IsStronglyHomogeneousAt X Q τ P) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂Q (X (τ ω) ω), x 0 = X (τ ω) ω := by
  have hXτ : Measurable fun ω ↦ X (τ ω) ω := by
    apply Measurable.of_comap_le
    by_contra hle
    have hu := h (MeasurableSet.univ : MeasurableSet (Set.univ : Set (ι → S)))
    have hset : {ω | shiftPath (τ ω) (fun t ↦ X t ω) ∈ Set.univ} = Set.univ := by
      ext ω
      simp
    rw [hset, condExp_of_not_le hle] at hu
    obtain ⟨ω, hω⟩ := hu.exists
    simp [measureReal_def] at hω
  obtain ⟨C, hC, hsep⟩ := exists_seq_separating S MeasurableSet.empty Set.univ
  let B : ℕ → Set (ι → S) := fun n ↦ {x | x 0 ∈ C n}
  have hB (n : ℕ) : MeasurableSet (B n) := measurable_pi_apply (0 : ι) (hC n)
  have hEvent (n : ℕ) :
      {ω | shiftPath (τ ω) (fun t ↦ X t ω) ∈ B n} =
        (fun ω ↦ X (τ ω) ω) ⁻¹' C n := by
    ext ω
    simp [B, shiftPath]
  have hn (n : ℕ) :
      (fun ω ↦ (Q (X (τ ω) ω)).real (B n)) =ᵐ[P]
        fun ω ↦ (C n).indicator (fun _ ↦ (1 : ℝ)) (X (τ ω) ω) := by
    have hE : MeasurableSet[MeasurableSpace.comap (fun ω ↦ X (τ ω) ω) inferInstance]
        {ω | shiftPath (τ ω) (fun t ↦ X t ω) ∈ B n} := by
      rw [hEvent n]
      exact ⟨C n, hC n, rfl⟩
    have hh := (h (hB n)).symm
    rw [condExp_of_stronglyMeasurable hXτ.comap_le
      ((stronglyMeasurable_const (b := (1 : ℝ))).indicator hE)
      (Kallenberg.Internal.Conditioning.integrable_indicator_one (hXτ.comap_le _ hE))] at hh
    filter_upwards [hh] with ω hω
    rw [hEvent n] at hω
    by_cases hmem : X (τ ω) ω ∈ C n
    · have hmem' : ω ∈ (fun ω ↦ X (τ ω) ω) ⁻¹' C n := hmem
      simpa [Set.indicator, hmem, hmem'] using hω
    · have hmem' : ω ∉ (fun ω ↦ X (τ ω) ω) ⁻¹' C n := hmem
      simpa [Set.indicator, hmem, hmem'] using hω
  filter_upwards [ae_all_iff.2 hn] with ω hω
  have hmem (n : ℕ) :
      ∀ᵐ x ∂Q (X (τ ω) ω), (x ∈ B n ↔ X (τ ω) ω ∈ C n) := by
    by_cases hmem : X (τ ω) ω ∈ C n
    · have hreal : (Q (X (τ ω) ω)).real (B n) = 1 := by
        rw [hω n]
        simp [hmem]
      have hmeasure : Q (X (τ ω) ω) (B n) = 1 :=
        (ENNReal.toReal_eq_one_iff _).1 hreal
      filter_upwards [(mem_ae_iff_prob_eq_one (hB n)).2 hmeasure] with x hx
      simp [hx, hmem]
    · have hreal : (Q (X (τ ω) ω)).real (B n) = 0 := by
        rw [hω n]
        simp [hmem]
      have hmeasure : Q (X (τ ω) ω) (B n) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hreal
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hmeasure] with x hx
      simp [hx, hmem]
  filter_upwards [ae_all_iff.2 hmem] with x hx
  apply hsep (x 0) (Set.mem_univ _) (X (τ ω) ω) (Set.mem_univ _)
  intro n
  simpa [B] using hx n

end Kallenberg.Internal.MarkovProcesses
