/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.MotionLaws
public import Kallenberg.Internal.ParticleSystems.SymmetricIncrement
public import Kallenberg.Internal.ParticleSystems.WeakPowers
import Kallenberg.Invariance.Asymptotic
import Kallenberg.Internal.Measure.AsymptoticInvariance
import Kallenberg.Internal.Measure.TotalVariation
import Kallenberg.Internal.Renewal.RenewalMeasure
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Connected.Clopen

/-! # Auxiliary results: Positive absolutely continuous component

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.InvariantScattering`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

namespace StrongPowers

variable {d : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin d)

/-- Convolution powers add under convolution. -/
private theorem convPower_add (μ : Measure D) [IsProbabilityMeasure μ] (i j : ℕ) :
    μ.convPower (i + j) = μ.convPower i ∗ μ.convPower j := by
  induction j with
  | zero =>
    have : IsProbabilityMeasure (μ.convPower i) :=
      Kallenberg.Internal.Renewal.isProbabilityMeasure_convPower μ i
    rw [Nat.add_zero, Measure.convPower, Measure.conv_dirac_zero]
  | succ j ih =>
    have : IsProbabilityMeasure (μ.convPower i) :=
      Kallenberg.Internal.Renewal.isProbabilityMeasure_convPower μ i
    have : IsProbabilityMeasure (μ.convPower j) :=
      Kallenberg.Internal.Renewal.isProbabilityMeasure_convPower μ j
    rw [Nat.add_succ, Measure.convPower, ih, Measure.conv_assoc]
    rfl

/-- Powers of a convolution power are convolution powers of the base law. -/
private theorem convPower_convPower (μ : Measure D) [IsProbabilityMeasure μ] (m q : ℕ) :
    (μ.convPower m).convPower q = μ.convPower (q * m) := by
  induction q with
  | zero => simp [Measure.convPower]
  | succ q ih =>
    rw [Measure.convPower, ih, Nat.succ_mul, convPower_add]

/-- The law conditioned on the complement of a Lebesgue-null carrier of the singular part is
absolutely continuous with respect to Lebesgue measure. -/
private theorem cond_compl_absolutelyContinuous {β : Measure D} [IsFiniteMeasure β]
    {N : Set D} (hNmeas : MeasurableSet N)
    (hNs : (β.singularPart volume) Nᶜ = 0) :
    ProbabilityTheory.cond β Nᶜ ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hAvol ↦ ?_
  rw [ProbabilityTheory.cond_apply hNmeas.compl β A]
  have hzero : β (Nᶜ ∩ A) = 0 := by
    have hβ := Measure.singularPart_add_rnDeriv β volume
    have hsing : (β.singularPart volume) (Nᶜ ∩ A) = 0 :=
      measure_mono_null Set.inter_subset_left hNs
    have hvolInter : volume (Nᶜ ∩ A) = 0 :=
      measure_mono_null Set.inter_subset_right hAvol
    have hac : (volume.withDensity (β.rnDeriv volume)) (Nᶜ ∩ A) = 0 := by
      rw [MeasureTheory.withDensity_apply _ (hNmeas.compl.inter hA),
        setLIntegral_measure_zero _ _ hvolInter]
    rw [← hβ, Measure.add_apply, hsing, hac, add_zero]
  rw [hzero, mul_zero]

/-- Conditioning on the complement of a Lebesgue-null carrier preserves a coset of full
measure. -/
private theorem cond_compl_apply_eq_one {β : Measure D} [IsProbabilityMeasure β]
    {N C : Set D} (hNmeas : MeasurableSet N) (hNpos : β Nᶜ ≠ 0)
    (hCmeas : MeasurableSet C) (hC : β C = 1) :
    ProbabilityTheory.cond β Nᶜ C = 1 := by
  rw [ProbabilityTheory.cond_apply hNmeas.compl β C]
  have hcompl : β Cᶜ = 0 := by
    have hsum := measure_add_measure_compl (μ := β) hCmeas
    rw [measure_univ, hC] at hsum
    have h' : (1 : ℝ≥0∞) + β Cᶜ = 1 + 0 := by simpa using hsum
    exact (ENNReal.add_right_inj (by simp)).mp h'
  have hdiff : β (Nᶜ \ C) = 0 :=
    measure_mono_null (show Nᶜ \ C ⊆ Cᶜ from fun x hx ↦ hx.2)
      hcompl
  have hsplit := measure_inter_add_sdiff (μ := β) (s := Nᶜ) hCmeas
  rw [hdiff, add_zero] at hsplit
  rw [hsplit]
  exact ENNReal.inv_mul_cancel hNpos (measure_ne_top β _)

/-- A non-mutually-singular probability measure on Euclidean space is non-lattice: no proper
closed coset carries it. -/
private theorem isNonLattice_of_not_mutuallySingular {β : Measure D} [IsProbabilityMeasure β]
    (hβ : ¬ β.MutuallySingular volume) : IsNonLattice β := by
  let hSing := Measure.mutuallySingular_singularPart β volume
  let N : Set D := hSing.nullSetᶜ
  have hNmeas : MeasurableSet N := hSing.measurableSet_nullSet.compl
  have hNs : (β.singularPart volume) Nᶜ = 0 := by
    simp [N]
  have hNpos : β Nᶜ ≠ 0 := by
    intro hzero
    refine hβ ⟨Nᶜ, hNmeas.compl, hzero, ?_⟩
    simp [N]
  let α := ProbabilityTheory.cond β Nᶜ
  have hαprob : IsProbabilityMeasure α := cond_isProbabilityMeasure hNpos
  have hαac : α ≪ volume := cond_compl_absolutelyContinuous hNmeas hNs
  intro H hHclosed hHne a
  refine lt_of_le_of_ne (prob_le_one (μ := β)) ?_
  intro hβC
  let C : Set D := {x | x - a ∈ H}
  have hCclosed : IsClosed C := hHclosed.preimage (continuous_id.sub continuous_const)
  have hCmeas : MeasurableSet C := hCclosed.measurableSet
  have hCα : α C = 1 := cond_compl_apply_eq_one hNmeas hNpos hCmeas hβC
  have hCαcompl : α Cᶜ = 0 := by
    have hsum := measure_add_measure_compl (μ := α) hCmeas
    rw [measure_univ, hCα] at hsum
    have h' : (1 : ℝ≥0∞) + α Cᶜ = 1 + 0 := by simpa using hsum
    exact (ENNReal.add_right_inj (by simp)).mp h'
  have hlim := Kallenberg.Internal.Measure.tendsto_etvDist_conv_dirac_nhds_zero α volume hαac
  have hev : ∀ᶠ y in 𝓝 (0 : D), y ∈ H := by
    filter_upwards [hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))] with y hy
    by_contra hyH
    have hshift : (α ∗ Measure.dirac y) C = 0 := by
      rw [Measure.conv_dirac, Measure.map_apply (measurable_add_const y) hCmeas]
      refine measure_mono_null ?_ hCαcompl
      intro x hx hxC
      exact hyH (by
        have hsub := H.sub_mem hx hxC
        have heq : (x + y - a) - (x - a) = y := by abel
        rwa [heq] at hsub)
    have hle := Kallenberg.Internal.Measure.apply_le_add_etvDist
      (μ := α) (ν := α ∗ Measure.dirac y) hCmeas
    rw [hCα, hshift, zero_add] at hle
    exact (not_lt_of_ge hle) hy
  have hHmem : (H : Set D) ∈ 𝓝 (0 : D) := hev
  have hHopen : IsOpen (H : Set D) := AddSubgroup.isOpen_of_mem_nhds H hHmem
  have hHuniv : (H : Set D) = Set.univ :=
    IsClopen.eq_univ ⟨hHclosed, hHopen⟩ ⟨0, H.zero_mem⟩
  have htop : (H : Set D) = ((⊤ : AddSubgroup D) : Set D) := by
    rw [hHuniv]
    simp
  exact hHne (SetLike.coe_injective htop)

/-- Convolution powers of a probability measure that is not mutually singular with Lebesgue
measure are asymptotically invariant under every shift. -/
private theorem tendsto_etvDist_convPower_self_of_not_mutuallySingular
    {β : Measure D} [IsProbabilityMeasure β] (hβ : ¬ β.MutuallySingular volume) (x : D) :
    Tendsto (fun n : ℕ ↦ etvDist (β.convPower n) ((β.convPower n) ∗ Measure.dirac x))
      atTop (𝓝 0) := by
  let hSing := Measure.mutuallySingular_singularPart β volume
  let N : Set D := hSing.nullSetᶜ
  have hNmeas : MeasurableSet N := hSing.measurableSet_nullSet.compl
  have hNs : (β.singularPart volume) Nᶜ = 0 := by simp [N]
  have hNpos : β Nᶜ ≠ 0 := by
    intro hzero
    refine hβ ⟨Nᶜ, hNmeas.compl, hzero, ?_⟩
    simp [N]
  let α := ProbabilityTheory.cond β Nᶜ
  have hαprob : IsProbabilityMeasure α := cond_isProbabilityMeasure hNpos
  have hαac : α ≪ volume := cond_compl_absolutelyContinuous hNmeas hNs
  have hαfin : IsFiniteMeasure α := inferInstance
  have hβnonlat : IsNonLattice β := isNonLattice_of_not_mutuallySingular hβ
  have hweak :=
    (Kallenberg.Internal.ParticleSystems.isWeaklyAsymptoticallyInvariant_convPower_iff_isNonLattice β).2 hβnonlat
  have hsm : Measure.IsAsymptoticallyInvariant (fun n : ℕ ↦ β.convPower n ∗ α) atTop :=
    hweak.2 α hαfin hαac
  have hlim1 : Tendsto
      (fun n : ℕ ↦ etvDist (β.convPower n ∗ α) ((β.convPower n ∗ α) ∗ Measure.dirac x))
      atTop (𝓝 0) := hsm.2 x
  have hlim2 : Tendsto
      (fun n : ℕ ↦ etvDist (β.convPower n ∗ α) (β.convPower (n + 1))) atTop (𝓝 0) :=
    SymmetricIncrement.conditioned β hNmeas.compl hNpos
  have hsum : Tendsto (fun n : ℕ ↦
      etvDist (β.convPower n ∗ α) ((β.convPower n ∗ α) ∗ Measure.dirac x) +
        3 * etvDist (β.convPower n ∗ α) (β.convPower (n + 1))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ ↦ 3 * etvDist (β.convPower n ∗ α) (β.convPower (n + 1)))
        atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul (a := 3) hlim2 (Or.inr ENNReal.ofNat_ne_top)
      simpa using h
    have h := hlim1.add h3
    simpa using h
  have hsucc : Tendsto (fun n : ℕ ↦ etvDist (β.convPower (n + 1))
      ((β.convPower (n + 1)) ∗ Measure.dirac x)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ zero_le) fun n ↦ ?_
    have hβn1 : IsProbabilityMeasure (β.convPower (n + 1)) :=
      Kallenberg.Internal.Renewal.isProbabilityMeasure_convPower β (n + 1)
    have hβn : IsProbabilityMeasure (β.convPower n) :=
      Kallenberg.Internal.Renewal.isProbabilityMeasure_convPower β n
    have hconv : IsProbabilityMeasure (β.convPower n ∗ α) := inferInstance
    refine (Kallenberg.Internal.Measure.etvDist_conv_dirac_le_add_three_mul
      (β.convPower (n + 1)) (β.convPower n ∗ α) x).trans_eq ?_
    rw [etvDist_comm (β.convPower (n + 1)) (β.convPower n ∗ α)]
  exact (tendsto_add_atTop_iff_nat 1).mp hsucc

/-- Along all indices, the convolution powers of a probability measure with a power not mutually
singular with Lebesgue measure are asymptotically invariant under every shift. -/
private theorem tendsto_etvDist_convPower_self_of_exists_not_mutuallySingular
    (μ : Measure D) [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    (hβ : ¬ (μ.convPower m).MutuallySingular volume) (x : D) :
    Tendsto (fun j : ℕ ↦ etvDist (μ.convPower j) ((μ.convPower j) ∗ Measure.dirac x))
      atTop (𝓝 0) := by
  let β : Measure D := μ.convPower m
  have hβprob : IsProbabilityMeasure β :=
    Kallenberg.Internal.Renewal.isProbabilityMeasure_convPower μ m
  have hblock : Tendsto (fun q : ℕ ↦
      etvDist (β.convPower q) ((β.convPower q) ∗ Measure.dirac x)) atTop (𝓝 0) :=
    tendsto_etvDist_convPower_self_of_not_mutuallySingular hβ x
  have hdiv : Tendsto (fun j : ℕ ↦ j / m) atTop atTop := by
    change Filter.map (fun j : ℕ ↦ j / m) atTop ≤ atTop
    rw [map_div_atTop_eq_nat m hm]
  have hcomp : Tendsto (fun j : ℕ ↦
      etvDist (β.convPower (j / m)) ((β.convPower (j / m)) ∗ Measure.dirac x))
      atTop (𝓝 0) := hblock.comp hdiv
  have hdecomp : ∀ j : ℕ, j = (j / m) * m + j % m := by
    intro j
    have h := Nat.div_add_mod j m
    rw [mul_comm m (j / m)] at h
    exact h.symm
  have hμj : ∀ j : ℕ, μ.convPower j = β.convPower (j / m) ∗ μ.convPower (j % m) := by
    intro j
    calc
      μ.convPower j = μ.convPower ((j / m) * m + j % m) := congrArg μ.convPower (hdecomp j)
      _ = μ.convPower ((j / m) * m) ∗ μ.convPower (j % m) := convPower_add μ _ _
      _ = β.convPower (j / m) ∗ μ.convPower (j % m) := by
        rw [show β.convPower (j / m) = μ.convPower (j / m * m) from
          convPower_convPower μ m (j / m)]
  have hbound : ∀ j : ℕ, etvDist (μ.convPower j) ((μ.convPower j) ∗ Measure.dirac x) ≤
      4 * etvDist (β.convPower (j / m)) ((β.convPower (j / m)) ∗ Measure.dirac x) := by
    intro j
    have hβq : IsProbabilityMeasure (β.convPower (j / m)) :=
      Kallenberg.Internal.Renewal.isProbabilityMeasure_convPower β (j / m)
    have hνprob : IsProbabilityMeasure (μ.convPower (j % m)) :=
      Kallenberg.Internal.Renewal.isProbabilityMeasure_convPower μ (j % m)
    rw [hμj j]
    refine (Kallenberg.Internal.Measure.etvDist_conv_comm_conv_dirac_le
      (β.convPower (j / m)) (μ.convPower (j % m)) x).trans ?_
    rw [measure_univ, one_mul]
    rw [show (2 : ℝ≥0∞) * (2 * etvDist (β.convPower (j / m))
      ((β.convPower (j / m)) ∗ Measure.dirac x)) =
        4 * etvDist (β.convPower (j / m)) ((β.convPower (j / m)) ∗ Measure.dirac x) by
      rw [← mul_assoc]
      norm_num]
  have hcomp4 : Tendsto (fun j : ℕ ↦ 4 * etvDist (β.convPower (j / m))
      ((β.convPower (j / m)) ∗ Measure.dirac x)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := 4) hcomp (Or.inr ENNReal.ofNat_ne_top)
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcomp4
    (fun _ ↦ zero_le) hbound

end StrongPowers

variable {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]

/-- [kallenberg2021], Theorem 30.14 (ii) (Maruyama): the convolution powers of a probability
measure `μ` on `ℝ^d` are asymptotically invariant iff one of them, of order `n ≥ 1`, is not
singular with respect to Lebesgue measure. -/
theorem isAsymptoticallyInvariant_convPower_iff_exists_not_mutuallySingular :
    Measure.IsAsymptoticallyInvariant (fun n : ℕ ↦ μ.convPower n) atTop ↔
      ∃ n : ℕ, 0 < n ∧ ¬ (μ.convPower n).MutuallySingular volume := by
  constructor
  · intro h
    by_contra hno
    push Not at hno
    have hlim := Measure.IsAsymptoticallyInvariant.tendsto_singularPart_univ
      (fun n : ℕ ↦ μ.convPower n) h
    have hev_lt : ∀ᶠ n in atTop,
        ((μ.convPower n).singularPart volume) Set.univ < 1 :=
      hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
    have hev_pos : ∀ᶠ n in atTop, 0 < n := eventually_gt_atTop 0
    obtain ⟨n, hnlt, hnpos⟩ := (hev_lt.and hev_pos).exists
    have hms : (μ.convPower n).MutuallySingular volume := hno n hnpos
    have : IsProbabilityMeasure (μ.convPower n) :=
      Kallenberg.Internal.Renewal.isProbabilityMeasure_convPower μ n
    rw [Measure.singularPart_eq_self.2 hms, measure_univ] at hnlt
    exact (lt_irrefl (1 : ℝ≥0∞)) hnlt
  · rintro ⟨m, hmpos, hm⟩
    refine ⟨⟨1, ENNReal.one_lt_top, fun n ↦ ?_⟩, fun x ↦ ?_⟩
    · have : IsProbabilityMeasure (μ.convPower n) :=
        Kallenberg.Internal.Renewal.isProbabilityMeasure_convPower μ n
      rw [measure_univ]
    · exact StrongPowers.tendsto_etvDist_convPower_self_of_exists_not_mutuallySingular μ hmpos hm x

end Kallenberg.Internal.ParticleSystems
