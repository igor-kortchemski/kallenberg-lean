/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsNullArrays
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.Normed.Group.Real
import Kallenberg.VagueConvergence.VagueCompactness
import Kallenberg.VagueConvergence.VagueTopology
import Kallenberg.Internal.VagueConvergence.ConvergenceInLawCriteria
import Kallenberg.Internal.PointProcesses.Laws
import Kallenberg.Internal.InfinitelyDivisible.LevyIto
import Kallenberg.Internal.Measure.TotalVariation

/-! # Auxiliary results: Null evaluations and comparison of laws

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ArrayLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

/-! ### Auxiliary lemmas -/

/-- For a random measure and a bounded measurable set, the truncated absolute first moment of the
real-valued mass agrees with the truncated ENNReal mass. -/
private lemma lintegral_min_enorm_toReal_eq {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Bornology S]
    {P : Measure Ω} {ι : ℕ → Type*} {ξ : (n : ℕ) → ι n → Ω → Measure S} {n : ℕ} {j : ι n}
    (hξ : IsRandomMeasure (ξ n j) P) {B : Set S} (hb : Bornology.IsBounded B) :
    ∫⁻ ω, min ‖(ξ n j ω B).toReal‖ₑ 1 ∂P = ∫⁻ ω, min (ξ n j ω B) 1 ∂P := by
  refine lintegral_congr_ae ?_
  filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
  have hfin : ξ n j ω B ≠ ∞ := ne_of_lt (hω.measure_lt_top_of_isBounded hb)
  rw [Real.enorm_toReal hfin]

/-- A real-valued triangular array of bounded masses is null iff the corresponding ENNReal
truncated moments tend to zero. -/
private lemma isNullArray_of_toReal_of_isRandomMeasure {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [Bornology S] {P : Measure Ω} {ι : ℕ → Type*} {ξ : (n : ℕ) → ι n → Ω → Measure S}
    (hξ : ∀ n j, IsRandomMeasure (ξ n j) P) (hind : ∀ n, iIndepFun (ξ n) P)
    {B : Set S} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) :
    IsNullArray (fun n j ω ↦ (ξ n j ω B).toReal) P ↔
      Tendsto (fun n ↦ ⨆ j, ∫⁻ ω, min (ξ n j ω B) 1 ∂P) atTop (𝓝 0) := by
  have hmeas : ∀ n j, Measurable (fun ω ↦ (ξ n j ω B).toReal) := fun n j ↦
    ENNReal.measurable_toReal.comp ((Measure.measurable_coe hB).comp (hξ n j).measurable)
  have hind' : ∀ n, iIndepFun (fun j ω ↦ (ξ n j ω B).toReal) P := by
    intro n
    simpa only [Function.comp_def] using
      (hind n).comp (fun _ : ι n ↦ fun μ : Measure S ↦ (μ B).toReal)
        (fun _ ↦ ENNReal.measurable_toReal.comp (Measure.measurable_coe hB))
  have heq : (fun n ↦ ⨆ j, ∫⁻ ω, min ‖(ξ n j ω B).toReal‖ₑ 1 ∂P) =
      (fun n ↦ ⨆ j, ∫⁻ ω, min (ξ n j ω B) 1 ∂P) := by
    funext n
    congr 1 with j
    exact lintegral_min_enorm_toReal_eq (hξ n j) hb
  constructor
  · intro h
    have h' := h.tendsto_iSup_lintegral
    rwa [heq] at h'
  · intro h
    refine ⟨hmeas, hind', ?_⟩
    rw [heq]
    exact h

/-- Triangle inequality for extended total variation convergence. -/
private lemma tendsto_etvDist_iff_of_tendsto_etvDist_zero {α ι : Type*} [MeasurableSpace α] {l : Filter ι}
    {X Y Z : ι → Measure α}
    (h : Tendsto (fun i ↦ etvDist (X i) (Y i)) l (𝓝 0)) :
    Tendsto (fun i ↦ etvDist (X i) (Z i)) l (𝓝 0) ↔
      Tendsto (fun i ↦ etvDist (Y i) (Z i)) l (𝓝 0) := by
  constructor
  · intro hXZ
    have hsum : Tendsto (fun i ↦ etvDist (X i) (Y i) + etvDist (X i) (Z i)) l (𝓝 0) := by
      simpa using h.add hXZ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ zero_le) fun i ↦ ?_
    calc etvDist (Y i) (Z i) = etvDist (Z i) (Y i) := etvDist_comm _ _
      _ ≤ etvDist (Z i) (X i) + etvDist (X i) (Y i) := etvDist_triangle _ _ _
      _ = etvDist (X i) (Z i) + etvDist (X i) (Y i) := by rw [etvDist_comm (Z i) (X i)]
      _ = etvDist (X i) (Y i) + etvDist (X i) (Z i) := add_comm _ _
  · intro hYZ
    have hsum : Tendsto (fun i ↦ etvDist (X i) (Y i) + etvDist (Y i) (Z i)) l (𝓝 0) := by
      simpa using h.add hYZ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ zero_le) fun i ↦ etvDist_triangle (X i) (Y i) (Z i)

namespace ArrayChecks

/-- Check of `IsNullRandomMeasureArray`: for random measures with independent rows, the array is
null iff the random variables `ξ_{nj} B` form a null array, for every bounded measurable set
`B`. They are almost surely finite; the value `∞` is read as `0`. -/
theorem isNullRandomMeasureArray_iff_forall_isNullArray {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace S] [Bornology S] {ι : ℕ → Type*} {ξ : (n : ℕ) → ι n → Ω → Measure S}
    (hξ : ∀ n j, IsRandomMeasure (ξ n j) P) (hind : ∀ n, iIndepFun (ξ n) P) :
    IsNullRandomMeasureArray ξ P ↔
      ∀ B, MeasurableSet B → Bornology.IsBounded B → IsNullArray (fun n j ω ↦ (ξ n j ω B).toReal) P := by
  constructor
  · intro h B hB hb
    exact (isNullArray_of_toReal_of_isRandomMeasure hξ hind hB hb).2
      (h.tendsto_iSup_lintegral B hB hb)
  · intro h
    refine ⟨hξ, hind, fun B hB hb ↦ ?_⟩
    exact (isNullArray_of_toReal_of_isRandomMeasure hξ hind hB hb).1 (h B hB hb)

/-- Check of `SubseqEquivInLawVague`: the limits may be random measures `ζ` on any probability
space. The case `k = id` is that of the full sequences. -/
theorem tendstoInLawVague_iff_of_subseqEquivInLawVague {S : Type*} [MetricSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
    {Ω' : ℕ → Type*} {m' : ∀ n, MeasurableSpace (Ω' n)} {P' : ∀ n, Measure (Ω' n)}
    {ξ : ∀ n, Ω n → Measure S} {η : ∀ n, Ω' n → Measure S}
    (h : SubseqEquivInLawVague ξ η P P') {k : ℕ → ℕ} (hk : StrictMono k) {Ω₀ : Type*}
    {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {ζ : Ω₀ → Measure S}
    (hζ : IsRandomMeasure ζ P₀) :
    TendstoInLawVague (fun n ↦ ξ (k n)) atTop ζ (fun n ↦ P (k n)) P₀ ↔
      TendstoInLawVague (fun n ↦ η (k n)) atTop ζ (fun n ↦ P' (k n)) P₀ := by
  let ρ : Measure (Measure S) := P₀.map ζ
  have hρprob : IsProbabilityMeasure ρ := by
    dsimp [ρ]
    infer_instance
  have hρ : ∀ᵐ μ ∂ρ, μ.IsBoundedlyFinite := Kallenberg.Internal.PointProcesses.ae_isBoundedlyFinite_map hζ
  have hBor : BorelSpace (BoundedlyFiniteMeasure S) := borelSpace_boundedlyFiniteMeasure (S := S)
  have hζid : IdentDistrib ζ (fun μ : Measure S ↦ μ) P₀ ρ := by
    refine ⟨hζ.measurable.aemeasurable, measurable_id.aemeasurable, ?_⟩
    simp [ρ]
  have hid : IsRandomMeasure (fun μ : Measure S ↦ μ) ρ := ⟨measurable_id, hρ⟩
  have hleft := Kallenberg.Internal.VagueConvergence.tendstoInLawVague_congr_identDistrib
    (ξ := fun n ↦ ξ (k n)) (P := fun n ↦ P (k n)) (l := atTop) hζ hid hζid
  have hright := Kallenberg.Internal.VagueConvergence.tendstoInLawVague_congr_identDistrib
    (ξ := fun n ↦ η (k n)) (P := fun n ↦ P' (k n)) (l := atTop) hid hζ hζid.symm
  have hmid := h k hk ρ hρprob hρ
  exact hleft.trans (hmid.trans hright)

/-- Check of `EquivInLawLocalTotalVariation`: two equivalent families have the same limits for
the local convergence in total variation. -/
theorem tendstoInLawLocalTotalVariation_iff_of_equivInLawLocalTotalVariation {S : Type*}
    [MeasurableSpace S] [Bornology S] {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} {Ω' : ι → Type*} {m' : ∀ i, MeasurableSpace (Ω' i)} {P' : ∀ i, Measure (Ω' i)}
    {ξ : ∀ i, Ω i → Measure S} {η : ∀ i, Ω' i → Measure S}
    (h : EquivInLawLocalTotalVariation ξ η l P P') {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀}
    {ζ : Ω₀ → Measure S} :
    TendstoInLawLocalTotalVariation ξ l ζ P P₀ ↔ TendstoInLawLocalTotalVariation η l ζ P' P₀ := by
  constructor
  · intro hξζ B hB hb
    exact (tendsto_etvDist_iff_of_tendsto_etvDist_zero (Z := fun _ ↦ P₀.map fun ω ↦ (ζ ω).restrict B)
      (h B hB hb)).mp (hξζ B hB hb)
  · intro hηζ B hB hb
    exact (tendsto_etvDist_iff_of_tendsto_etvDist_zero (Z := fun _ ↦ P₀.map fun ω ↦ (ζ ω).restrict B)
      (h B hB hb)).mpr (hηζ B hB hb)

end ArrayChecks

/-- Check of `IsNullRandomMeasureArray`: for random measures with independent rows, the array is
null iff the random variables `ξ_{nj} B` form a null array, for every bounded measurable set
`B`. They are almost surely finite; the value `∞` is read as `0`. -/
theorem isNullRandomMeasureArray_iff_forall_isNullArray {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace S] [Bornology S] {ι : ℕ → Type*} {ξ : (n : ℕ) → ι n → Ω → Measure S}
    (hξ : ∀ n j, IsRandomMeasure (ξ n j) P) (hind : ∀ n, iIndepFun (ξ n) P) :
    IsNullRandomMeasureArray ξ P ↔
      ∀ B, MeasurableSet B → Bornology.IsBounded B → IsNullArray (fun n j ω ↦ (ξ n j ω B).toReal) P :=
  ArrayChecks.isNullRandomMeasureArray_iff_forall_isNullArray hξ hind

/-- Check of `SubseqEquivInLawVague`: the limits may be random measures `ζ` on any probability
space. The case `k = id` is that of the full sequences. -/
theorem tendstoInLawVague_iff_of_subseqEquivInLawVague {S : Type*} [MetricSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
    {Ω' : ℕ → Type*} {m' : ∀ n, MeasurableSpace (Ω' n)} {P' : ∀ n, Measure (Ω' n)}
    {ξ : ∀ n, Ω n → Measure S} {η : ∀ n, Ω' n → Measure S}
    (h : SubseqEquivInLawVague ξ η P P') {k : ℕ → ℕ} (hk : StrictMono k) {Ω₀ : Type*}
    {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {ζ : Ω₀ → Measure S}
    (hζ : IsRandomMeasure ζ P₀) :
    TendstoInLawVague (fun n ↦ ξ (k n)) atTop ζ (fun n ↦ P (k n)) P₀ ↔
      TendstoInLawVague (fun n ↦ η (k n)) atTop ζ (fun n ↦ P' (k n)) P₀ :=
  ArrayChecks.tendstoInLawVague_iff_of_subseqEquivInLawVague h hk hζ

/-- Check of `EquivInLawLocalTotalVariation`: two equivalent families have the same limits for
the local convergence in total variation. -/
theorem tendstoInLawLocalTotalVariation_iff_of_equivInLawLocalTotalVariation {S : Type*}
    [MeasurableSpace S] [Bornology S] {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} {Ω' : ι → Type*} {m' : ∀ i, MeasurableSpace (Ω' i)} {P' : ∀ i, Measure (Ω' i)}
    {ξ : ∀ i, Ω i → Measure S} {η : ∀ i, Ω' i → Measure S}
    (h : EquivInLawLocalTotalVariation ξ η l P P') {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀}
    {ζ : Ω₀ → Measure S} :
    TendstoInLawLocalTotalVariation ξ l ζ P P₀ ↔ TendstoInLawLocalTotalVariation η l ζ P' P₀ :=
  ArrayChecks.tendstoInLawLocalTotalVariation_iff_of_equivInLawLocalTotalVariation h

/-- Check of `EquivInLawTotalVariation`: on a bounded space, the local version is the same relation.
-/
theorem equivInLawLocalTotalVariation_iff_equivInLawTotalVariation {S : Type*} [MeasurableSpace S]
    [Bornology S] [BoundedSpace S] {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)} {Ω' : ι → Type*}
    {m' : ∀ i, MeasurableSpace (Ω' i)} {P' : ∀ i, Measure (Ω' i)} {ξ : ∀ i, Ω i → Measure S}
    {η : ∀ i, Ω' i → Measure S} (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i)) :
    EquivInLawLocalTotalVariation ξ η l P P' ↔ EquivInLawTotalVariation ξ η l P P' := by
  constructor
  · intro h
    have hU := h Set.univ MeasurableSet.univ (Bornology.IsBounded.all Set.univ)
    simpa only [Measure.restrict_univ] using hU
  · intro h B hB hb
    have hev : ∀ᶠ i in l, etvDist ((P i).map (ξ i)) ((P' i).map (η i)) < ∞ :=
      h.eventually (Iio_mem_nhds (by simp))
    have h2 : Tendsto (fun i ↦ 2 * etvDist ((P i).map (ξ i)) ((P' i).map (η i))) l (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul h (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ∞))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun i ↦ zero_le) ?_
    filter_upwards [hev] with i hi
    have hfin := etvDist_lt_top_iff.mp hi
    let : IsFiniteMeasure ((P i).map (ξ i)) := hfin.1
    let : IsFiniteMeasure ((P' i).map (η i)) := hfin.2
    calc etvDist ((P i).map fun ω ↦ (ξ i ω).restrict B)
          ((P' i).map fun ω ↦ (η i ω).restrict B)
        = etvDist (((P i).map (ξ i)).map fun μ : Measure S ↦ μ.restrict B)
            (((P' i).map (η i)).map fun μ : Measure S ↦ μ.restrict B) := by
          rw [Measure.map_map (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hB) (hξ i),
              Measure.map_map (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hB) (hη i)]
          simp only [Function.comp_def]
      _ ≤ 2 * etvDist ((P i).map (ξ i)) ((P' i).map (η i)) :=
          Kallenberg.Internal.Measure.etvDist_map_le_two_mul
            (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hB)

/-- Check of `HasTightBoundedMasses`: on a metric space whose closed balls are compact, it is
vague tightness. -/
theorem isVaguelyTight_iff_hasTightBoundedMasses {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {ξ : ∀ i, Ω i → Measure S}
    (hξ : ∀ i, IsRandomMeasure (ξ i) (P i)) : IsVaguelyTight ξ P ↔ HasTightBoundedMasses ξ P := by
  have htail : ∀ B, MeasurableSet B → Bornology.IsBounded B →
      ⨅ (K : Set S) (_ : IsCompact K), ⨆ i, ∫⁻ ω, min (ξ i ω (B \ K)) 1 ∂P i = 0 := by
    intro B _ hb
    have hK : IsCompact (closure B) := hb.isCompact_closure
    have hdiff : B \ closure B = ∅ := Set.sdiff_eq_empty.2 subset_closure
    refine le_antisymm ?_ zero_le
    calc (⨅ (K : Set S) (_ : IsCompact K), ⨆ i, ∫⁻ ω, min (ξ i ω (B \ K)) 1 ∂P i)
        ≤ ⨆ i, ∫⁻ ω, min (ξ i ω (B \ closure B)) 1 ∂P i :=
          iInf_le_of_le (closure B) (iInf_le_of_le hK le_rfl)
      _ = 0 := by simp [hdiff]
  rw [isVaguelyTight_iff_tendsto_measure_and_iInf_lintegral hξ]
  constructor
  · intro h
    exact h.1
  · intro h
    exact ⟨h, htail⟩

end Kallenberg.Internal.ParticleSystems
