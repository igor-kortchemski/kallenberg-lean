/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticIntegrators.Definitions
public import Kallenberg.Internal.StochasticIntegrators.InducedExchangeability
public import Kallenberg.Exchangeability.HalfLineProcesses
public import Kallenberg.Exchangeability.BridgeRepresentation
public import Kallenberg.Internal.Exchangeability.IncrementSymmetryChecks
public import Kallenberg.Internal.LevyProcesses.CadlagRegularization
public import Kallenberg.LevyProcesses.DefinitionChecks
public import Kallenberg.Feller.Characteristics
public import Kallenberg.FunctionalConvergence.PathSpaceChecks
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Topology.Order.Cadlag

/-! # Stochastic integrators and predictable transformations helpers: regular versions of `𝓕`-exchangeable processes

Lemmas for the proofs of the statements of `Kallenberg.StochasticIntegrators.RegularVersions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

local notation "I" => unitInterval

namespace Kallenberg.Internal.StochasticIntegrators

universe u

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-! ### General lemmas -/

omit [IsProbabilityMeasure P] in
/-- A function that equals an `𝓕 t`-measurable function almost everywhere is `𝓕 t`-measurable when
`𝓕` is complete. -/
private lemma measurable_of_ae_eq_of_isCompleteFor {T E : Type*} [Preorder T] {𝓕 : Filtration T m}
    (h𝓕 : 𝓕.IsCompleteFor P) [MeasurableSpace E] {f g : Ω → E} {t : T}
    (hf : Measurable[𝓕 t] f) (hfg : f =ᵐ[P] g) : Measurable[𝓕 t] g := by
  intro B hB
  let N : Set Ω := {ω | f ω ≠ g ω}
  have hN0 : P N = 0 := ae_iff.1 hfg
  have hN : MeasurableSet[𝓕 t] N := h𝓕.measurableSet_of_null t N hN0
  have h1 : MeasurableSet[𝓕 t] (f ⁻¹' B ∩ Nᶜ) := (hf hB).inter hN.compl
  have h2 : MeasurableSet[𝓕 t] (g ⁻¹' B ∩ N) := by
    refine h𝓕.measurableSet_of_null t _ (measure_mono_null ?_ hN0)
    exact Set.inter_subset_right
  have hEq : g ⁻¹' B = (f ⁻¹' B ∩ Nᶜ) ∪ (g ⁻¹' B ∩ N) := by
    ext ω
    by_cases h : ω ∈ N
    · simp [h]
    · have hfgω : f ω = g ω := by
        by_contra hne
        exact h (by simp [N, hne])
      simp [h, hfgω]
  rw [hEq]
  exact h1.union h2

omit [IsProbabilityMeasure P] in
/-- Passing to a version preserves being an `𝓕`-exchangeable process if the filtration is complete.
-/
private lemma isFiltrationExchangeableProcess_of_isVersion {T E : Type*} [PseudoMetricSpace T] [Preorder T] [Zero T]
    [NormedAddCommGroup E] [MeasurableSpace E] {𝓕 : Filtration T m}
    (h𝓕 : 𝓕.IsCompleteFor P) {X Z : T → Ω → E}
    (hXZ : IsVersion P X Z) (hX : IsFiltrationExchangeableProcess 𝓕 X P) :
    IsFiltrationExchangeableProcess 𝓕 Z P := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    exact measurable_of_ae_eq_of_isCompleteFor h𝓕 (hX.adapted t) (hXZ t)
  · filter_upwards [hX.zero, hXZ 0] with ω h0 h1
    rw [← h1]
    exact h0
  · intro t
    exact TendstoInMeasure.congr (fun s ↦ hXZ s) (hXZ t) (hX.isContinuousInProbability t)
  · intro r n s t h hst hrs A hA
    have hinc : ∀ i : Fin n, (fun ω ↦ X (t i) ω - X (s i) ω) =ᵐ[P.restrict A]
        (fun ω ↦ Z (t i) ω - Z (s i) ω) := by
      intro i
      filter_upwards [ae_restrict_of_ae (hXZ (t i)), ae_restrict_of_ae (hXZ (s i))] with ω ht hs
      rw [ht, hs]
    exact Kallenberg.Internal.Exchangeability.isExchangeable_congr_of_ae_eq hinc (hX.isExchangeableGiven r n s t h hst hrs A hA)

/-- Càdlàg functions on `T` that agree on the range of a map `t : ι → T` whose range is dense from
the right and contains every maximal element of `T` are equal. -/
private lemma cadlagMap_eq_of_eq_on_range {T E : Type*} [TopologicalSpace T] [PartialOrder T] [TopologicalSpace E] [T2Space E]
    {ι : Type*} {t : ι → T}
    (ht_right : ∀ x : T, (∃ y : T, x < y) → ∃ u : ℕ → ι, Tendsto (fun k ↦ t (u k)) atTop (𝓝[>] x))
    (ht_max : ∀ x : T, (∀ y : T, x ≤ y → y = x) → ∃ i : ι, t i = x)
    {f g : CadlagMap T E} (hfg : ∀ i : ι, f (t i) = g (t i)) : f = g := by
  ext x
  by_cases hx : ∃ i : ι, t i = x
  · obtain ⟨i, rfl⟩ := hx
    exact hfg i
  · have hnonmax : ∃ y : T, x < y := by
      by_contra h
      have hle : ∀ y : T, x ≤ y → y = x := by
        intro y hy
        rcases lt_or_eq_of_le hy with hlt | heq
        · exact absurd hlt (by intro hlt'; exact h ⟨y, hlt'⟩)
        · exact heq.symm
      exact hx (ht_max x hle)
    obtain ⟨u, hu⟩ := ht_right x hnonmax
    have hfr : Tendsto (⇑f) (𝓝[>] x) (𝓝 (f x)) := f.isCadlag.isRightContinuous x
    have hgr : Tendsto (⇑g) (𝓝[>] x) (𝓝 (g x)) := g.isCadlag.isRightContinuous x
    have hf : Tendsto (fun k ↦ f (t (u k))) atTop (𝓝 (f x)) := hfr.comp hu
    have hg : Tendsto (fun k ↦ g (t (u k))) atTop (𝓝 (g x)) := hgr.comp hu
    have hfeq : (fun k ↦ f (t (u k))) = fun k ↦ g (t (u k)) := funext fun k ↦ hfg (u k)
    rw [hfeq] at hf
    exact tendsto_nhds_unique hf hg

/-- The set of restrictions of càdlàg paths to the range of an injective map `t : ι → T` is
measurable. -/
private lemma measurableSet_range_restrict_cadlagMap {T E ι : Type*} [TopologicalSpace T] [Preorder T]
    [TopologicalSpace E] [MeasurableSpace E] [StandardBorelSpace (CadlagMap T E)] [Countable ι]
    [StandardBorelSpace E] (t : ι → T)
    (ht_inj : ∀ f g : CadlagMap T E, (∀ i : ι, f (t i) = g (t i)) → f = g) :
    MeasurableSet (Set.range (fun (f : CadlagMap T E) (i : ι) ↦ f (t i))) := by
  have : StandardBorelSpace (ι → E) := StandardBorelSpace.pi_countable
  have hρ_meas : Measurable (fun (f : CadlagMap T E) (i : ι) ↦ f (t i)) :=
    measurable_pi_iff.2 fun i ↦ measurable_cadlagMap_iff.1 measurable_id (t i)
  have hρ_inj : Function.Injective (fun (f : CadlagMap T E) (i : ι) ↦ f (t i)) := by
    intro f g hfg
    exact ht_inj f g fun i ↦ congrFun hfg i
  exact (hρ_meas.measurableEmbedding hρ_inj).measurableSet_range

/-- If an `𝓕`-exchangeable process has a càdlàg extension of its restriction to the range of `t`
almost surely, then it has a version with càdlàg paths that is again `𝓕`-exchangeable. -/
private lemma exists_isCadlag_version_of_dense_range
    {T E : Type*} [PseudoMetricSpace T] [PartialOrder T] [Zero T]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [PolishSpace E]
    [StandardBorelSpace (CadlagMap T E)]
    {𝓕 : Filtration T m} (h𝓕 : 𝓕.IsCompleteFor P)
    {X : T → Ω → E} (hX : IsFiltrationExchangeableProcess 𝓕 X P)
    {ι : Type*} [Countable ι] (t : ι → T)
    (ht_right : ∀ x : T, (∃ y : T, x < y) → ∃ u : ℕ → ι, Tendsto (fun k ↦ t (u k)) atTop (𝓝[>] x))
    (ht_max : ∀ x : T, (∀ y : T, x ≤ y → y = x) → ∃ i : ι, t i = x)
    (hprob : P {ω | (fun i : ι ↦ X (t i) ω) ∈ Set.range (fun (f : CadlagMap T E) (i : ι) ↦ f (t i))} = 1) :
    ∃ Z : T → Ω → E, (∀ ω, IsCadlag fun s ↦ Z s ω) ∧ IsVersion P X Z ∧
      IsFiltrationExchangeableProcess 𝓕 Z P := by
  classical
  let ρ : CadlagMap T E → (ι → E) := fun f i ↦ f (t i)
  let S : Set (ι → E) := Set.range ρ
  have hρ_inj : Function.Injective ρ := by
    intro f g hfg
    exact cadlagMap_eq_of_eq_on_range ht_right ht_max fun i ↦ congrFun hfg i
  have hS_meas : MeasurableSet S := measurableSet_range_restrict_cadlagMap t (fun f g hfg ↦ hρ_inj (funext hfg))
  let Φ : Ω → (ι → E) := fun ω i ↦ X (t i) ω
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.2 fun i ↦ (hX.adapted (t i)).mono (𝓕.le (t i)) (by rfl)
  let ext : (ι → E) → CadlagMap T E := fun x ↦
    if hx : x ∈ S then Classical.choose hx else ⟨fun _ ↦ 0, IsCadlag.const⟩
  have h_ext_spec : ∀ x (hx : x ∈ S), ρ (ext x) = x := by
    intro x hx
    simp [ext, hx, Classical.choose_spec hx]
  let Z : T → Ω → E := fun s ω ↦ ext (Φ ω) s
  have hZ_cad : ∀ ω, IsCadlag fun s ↦ Z s ω := fun ω ↦ (ext (Φ ω)).isCadlag
  have hZ_on_range : ∀ ω, Φ ω ∈ S → ∀ i : ι, Z (t i) ω = X (t i) ω := by
    intro ω hx i
    have h := congrFun (h_ext_spec (Φ ω) hx) i
    simpa [Z, ρ, Φ] using h
  have hS₀_meas : MeasurableSet {ω : Ω | Φ ω ∈ S} := hΦ_meas hS_meas
  have hS₀_ae : ∀ᵐ ω ∂P, Φ ω ∈ S := (mem_ae_iff_prob_eq_one hS₀_meas).2 hprob
  have hver : IsVersion P X Z := by
    intro s
    by_cases hs : ∃ i : ι, t i = s
    · obtain ⟨i, rfl⟩ := hs
      filter_upwards [hS₀_ae] with ω hω
      exact (hZ_on_range ω hω i).symm
    · have hnonmax : ∃ y : T, s < y := by
        by_contra h
        have hle : ∀ y : T, s ≤ y → y = s := by
          intro y hy
          rcases lt_or_eq_of_le hy with hlt | heq
          · exact absurd hlt (by intro hlt'; exact h ⟨y, hlt'⟩)
          · exact heq.symm
        exact hs (ht_max s hle)
      obtain ⟨u, hu⟩ := ht_right s hnonmax
      have hu_nhds : Tendsto (fun k ↦ t (u k)) atTop (𝓝 s) := hu.mono_right nhdsWithin_le_nhds
      have h1 : TendstoInMeasure P (fun k ω ↦ X (t (u k)) ω) atTop (X s) :=
        (hX.isContinuousInProbability s).comp hu_nhds
      have hae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ X (t (u k)) ω) atTop (𝓝 (Z s ω)) := by
        filter_upwards [hS₀_ae] with ω hω
        have hZright : Tendsto (fun r : T ↦ Z r ω) (𝓝[>] s) (𝓝 (Z s ω)) :=
          (ext (Φ ω)).isCadlag.isRightContinuous s
        have hcomp : Tendsto (fun k ↦ Z (t (u k)) ω) atTop (𝓝 (Z s ω)) := hZright.comp hu
        have hZe : (fun k ↦ Z (t (u k)) ω) = fun k ↦ X (t (u k)) ω :=
          funext fun k ↦ hZ_on_range ω hω (u k)
        rwa [hZe] at hcomp
      have hmeas : ∀ k, AEStronglyMeasurable (fun ω ↦ X (t (u k)) ω) P :=
        fun k ↦ ((hX.adapted (t (u k))).mono (𝓕.le _) (by rfl)).aestronglyMeasurable
      have h2 : TendstoInMeasure P (fun k ω ↦ X (t (u k)) ω) atTop (fun ω ↦ Z s ω) :=
        tendstoInMeasure_of_tendsto_ae hmeas hae
      exact tendstoInMeasure_ae_unique h1 h2
  exact ⟨Z, hZ_cad, hver, isFiltrationExchangeableProcess_of_isVersion h𝓕 hver hX⟩

/-! ### Restriction to `ℚ` on `ℝ≥0` and on `[0, 1]` -/

/-- The map `ℚ → ℝ≥0` given by `q ↦ max q 0`. -/
private noncomputable def ratToNNReal (q : ℚ) : ℝ≥0 := ⟨max (q : ℝ) 0, le_max_right _ _⟩

/-- The map `ℚ → [0, 1]` given by `q ↦ min (max q 0) 1`. -/
private noncomputable def ratToUnitInterval (q : ℚ) : I :=
  unitInterval.capOne (ratToNNReal q)

private lemma exists_rat_seq_tendsto_nhdsGT_nnreal (x : ℝ≥0) :
    ∃ u : ℕ → ℚ, Tendsto (fun k ↦ ratToNNReal (u k)) atTop (𝓝[>] x) := by
  have hpos : ∀ k : ℕ, 0 < (1 : ℝ) / (k + 1) := fun k ↦ by positivity
  choose u hu1 hu2 using fun k : ℕ ↦
    exists_rat_btwn (show (x : ℝ) < (x : ℝ) + 1 / (k + 1) by linarith [hpos k])
  have hgt : ∀ k : ℕ, x < ratToNNReal (u k) := by
    intro k
    have hreal : (x : ℝ) < ((ratToNNReal (u k) : ℝ≥0) : ℝ) := by
      change (x : ℝ) < max (u k : ℝ) 0
      rw [max_eq_left (le_trans x.coe_nonneg (le_of_lt (hu1 k)))]
      exact hu1 k
    exact NNReal.coe_lt_coe.mpr hreal
  have hdist : Tendsto (fun k : ℕ ↦ dist (ratToNNReal (u k)) x) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ dist_nonneg) (fun k ↦ ?_) (tendsto_one_div_add_atTop_nhds_zero_nat)
    have h1 : (x : ℝ) ≤ (u k : ℝ) := le_of_lt (hu1 k)
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (x : ℝ) ≤ ((ratToNNReal (u k) : ℝ≥0) : ℝ) from le_of_lt (hgt k)))]
    have hdiff : ((ratToNNReal (u k) : ℝ≥0) : ℝ) - (x : ℝ) = (u k : ℝ) - (x : ℝ) := by
      change max (u k : ℝ) 0 - (x : ℝ) = (u k : ℝ) - (x : ℝ)
      rw [max_eq_left (le_trans x.coe_nonneg h1)]
    rw [hdiff]
    linarith [hu2 k]
  have hlim : Tendsto (fun k ↦ ratToNNReal (u k)) atTop (𝓝 x) := by
    rwa [tendsto_iff_dist_tendsto_zero]
  refine ⟨u, ?_⟩
  rw [tendsto_nhdsWithin_iff]
  exact ⟨hlim, Filter.Eventually.of_forall hgt⟩

private lemma exists_rat_seq_tendsto_nhdsGT_unitInterval {x : I} (hx : x < 1) :
    ∃ u : ℕ → ℚ, Tendsto (fun k ↦ ratToUnitInterval (u k)) atTop (𝓝[>] x) := by
  have hx1 : (x : ℝ) < 1 := by simpa using hx
  have hgap : 0 < 1 - (x : ℝ) := sub_pos.2 hx1
  have hpos : ∀ k : ℕ, 0 < min ((1 - (x : ℝ)) / 2) (1 / (k + 1)) := fun k ↦ lt_min (by positivity) (by positivity)
  choose u hu1 hu2 using fun k : ℕ ↦
    exists_rat_btwn (show (x : ℝ) < (x : ℝ) + min ((1 - (x : ℝ)) / 2) (1 / (k + 1)) by linarith [hpos k])
  have hu_lt1 : ∀ k : ℕ, (u k : ℝ) < 1 := by
    intro k
    have h1 : (u k : ℝ) < (x : ℝ) + min ((1 - (x : ℝ)) / 2) (1 / (k + 1)) := hu2 k
    have h2 : min ((1 - (x : ℝ)) / 2) (1 / (k + 1)) ≤ (1 - (x : ℝ)) / 2 := min_le_left _ _
    linarith
  have hgt : ∀ k : ℕ, x < ratToUnitInterval (u k) := by
    intro k
    have hreal : (x : ℝ) < ((ratToUnitInterval (u k) : I) : ℝ) := by
      change (x : ℝ) < min (max (u k : ℝ) 0) 1
      rw [max_eq_left (le_trans x.2.1 (le_of_lt (hu1 k))), min_eq_left (le_of_lt (hu_lt1 k))]
      exact hu1 k
    exact Subtype.coe_lt_coe.mpr hreal
  have hdist : Tendsto (fun k : ℕ ↦ dist (ratToUnitInterval (u k)) x) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ dist_nonneg) (fun k ↦ ?_) (tendsto_one_div_add_atTop_nhds_zero_nat)
    have h1 : (x : ℝ) ≤ (u k : ℝ) := le_of_lt (hu1 k)
    rw [Subtype.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (show (x : ℝ) ≤ ((ratToUnitInterval (u k) : I) : ℝ) from le_of_lt (hgt k)))]
    have hval : ((ratToUnitInterval (u k) : I) : ℝ) = (u k : ℝ) := by
      change min (max (u k : ℝ) 0) 1 = (u k : ℝ)
      rw [max_eq_left (le_trans x.2.1 h1), min_eq_left (le_of_lt (hu_lt1 k))]
    rw [hval]
    linarith [hu2 k, min_le_right ((1 - (x : ℝ)) / 2) (1 / (k + 1))]
  have hlim : Tendsto (fun k ↦ ratToUnitInterval (u k)) atTop (𝓝 x) := by
    rwa [tendsto_iff_dist_tendsto_zero]
  refine ⟨u, ?_⟩
  rw [tendsto_nhdsWithin_iff]
  exact ⟨hlim, Filter.Eventually.of_forall hgt⟩

private lemma ratToNNReal_right (x : ℝ≥0) :
    (∃ y : ℝ≥0, x < y) → ∃ u : ℕ → ℚ, Tendsto (fun k ↦ ratToNNReal (u k)) atTop (𝓝[>] x) :=
  fun _ ↦ exists_rat_seq_tendsto_nhdsGT_nnreal x

private lemma ratToNNReal_max (x : ℝ≥0) : (∀ y : ℝ≥0, x ≤ y → y = x) → ∃ i : ℚ, ratToNNReal i = x := by
  intro hx
  exfalso
  have h := hx (x + 1) (le_add_right le_rfl)
  have h' : ((x + 1 : ℝ≥0) : ℝ) = (x : ℝ) := congrArg (fun z : ℝ≥0 ↦ (z : ℝ)) h
  rw [NNReal.coe_add, NNReal.coe_one] at h'
  linarith

private lemma ratToUnitInterval_right (x : I) :
    (∃ y : I, x < y) → ∃ u : ℕ → ℚ, Tendsto (fun k ↦ ratToUnitInterval (u k)) atTop (𝓝[>] x) := by
  intro hx
  have hxlt : x < 1 := by
    obtain ⟨y, hy⟩ := hx
    exact lt_of_lt_of_le hy y.2.2
  exact exists_rat_seq_tendsto_nhdsGT_unitInterval hxlt

private lemma ratToUnitInterval_max (x : I) : (∀ y : I, x ≤ y → y = x) → ∃ i : ℚ, ratToUnitInterval i = x := by
  intro hx
  have h1 : (1 : I) = x := hx 1 x.2.2
  refine ⟨1, ?_⟩
  have hval : ratToUnitInterval 1 = (1 : I) := by
    apply Subtype.ext
    change min (max ((1 : ℚ) : ℝ) 0) 1 = (1 : ℝ)
    norm_num
  exact hval.trans h1

/-! ### A Lévy process has càdlàg restrictions on `ℚ` almost surely -/

private lemma measure_restrict_range_eq_one_of_isLevyProcess {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [PolishSpace E] [CompleteSpace E]
    [StandardBorelSpace (CadlagMap ℝ≥0 E)]
    {μ : Measure (ℝ≥0 → E)} [IsProbabilityMeasure μ]
    (hL : IsLevyProcess (fun (s : ℝ≥0) (x : ℝ≥0 → E) ↦ x s) μ)
    (t : ℚ → ℝ≥0)
    (ht_inj : ∀ f g : CadlagMap ℝ≥0 E, (∀ i : ℚ, f (t i) = g (t i)) → f = g) :
    μ {x : ℝ≥0 → E | (fun i : ℚ ↦ x (t i)) ∈ Set.range (fun (f : CadlagMap ℝ≥0 E) (i : ℚ) ↦ f (t i))} = 1 := by
  let S : Set (ℚ → E) := Set.range (fun (f : CadlagMap ℝ≥0 E) (i : ℚ) ↦ f (t i))
  have hS_meas : MeasurableSet S := measurableSet_range_restrict_cadlagMap t ht_inj
  have hAm : ∀ s : ℝ≥0, AEMeasurable (fun (x : ℝ≥0 → E) ↦ x s) μ :=
    (Kallenberg.IsLevyProcess.isProbabilityMeasure_and_aemeasurable hL).2
  have hcont : IsContinuousInProbability (fun (s : ℝ≥0) (x : ℝ≥0 → E) ↦ x s) μ := hL.tendstoInMeasure
  have hcad : IsCadlagInProbability (fun (s : ℝ≥0) (x : ℝ≥0 → E) ↦ x s) μ :=
    (Kallenberg.isLevyProcess_iff_and_isCadlagInProbability_of_isContinuousInProbability hAm).2 hcont
  obtain ⟨Y, -, hYver, hYcad⟩ :=
    Kallenberg.Internal.LevyProcesses.exists_isCadlag_version_of_hasIndepIncrements hAm hL.hasIndepIncrements hcad
  have hae : ∀ᵐ x ∂μ, ∀ i : ℚ, x (t i) = Y (t i) x := by
    rw [ae_all_iff]
    intro i
    exact hYver (t i)
  have haeS : ∀ᵐ x ∂μ, x ∈ (fun (x : ℝ≥0 → E) (i : ℚ) ↦ x (t i)) ⁻¹' S := by
    filter_upwards [hae] with x hx
    refine ⟨⟨fun s ↦ Y s x, hYcad x⟩, ?_⟩
    funext i
    exact (hx i).symm
  exact (measure_congr (eventuallyEqSet_univ.2 haeS)).trans measure_univ

/-! ### The half-line case -/

private lemma measure_restrict_range_nnreal_eq_one {𝓕 : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsFiltrationExchangeableProcess 𝓕 X P) :
    P {ω | (fun i : ℚ ↦ X (ratToNNReal i) ω) ∈
      Set.range (fun (f : CadlagMap ℝ≥0 (EuclideanSpace ℝ (Fin d))) (i : ℚ) ↦ f (ratToNNReal i))} = 1 := by
  let E := EuclideanSpace ℝ (Fin d)
  let S : Set (ℚ → E) := Set.range (fun (f : CadlagMap ℝ≥0 E) (i : ℚ) ↦ f (ratToNNReal i))
  let Φ : Ω → (ℚ → E) := fun ω i ↦ X (ratToNNReal i) ω
  have hXm : ∀ s : ℝ≥0, Measurable (X s) := fun s ↦ (hX.adapted s).mono (𝓕.le s) (by rfl)
  have hXex : IsExchangeableProcess X P := isExchangeableProcess_of_isFiltrationExchangeableProcess hX
  have hmix : IsMixedLevyProcess X P :=
    (Kallenberg.isExchangeableProcess_isMixedLevyProcess_tfae hXm).out 1 3 |>.mp hXex
  obtain ⟨-, Λ, mΛ, Q, κ, hQ, hκL, hlaw⟩ := hmix
  have : IsProbabilityMeasure Q := hQ
  have hSB : StandardBorelSpace (CadlagMap ℝ≥0 E) := (standardBorelSpace_cadlagMap E).2
  have ht_inj : ∀ f g : CadlagMap ℝ≥0 E, (∀ i : ℚ, f (ratToNNReal i) = g (ratToNNReal i)) → f = g := by
    intro f g hfg
    exact cadlagMap_eq_of_eq_on_range ratToNNReal_right ratToNNReal_max hfg
  have hS_meas : MeasurableSet S := measurableSet_range_restrict_cadlagMap ratToNNReal ht_inj
  have hrestrict_meas : Measurable (fun (x : ℝ≥0 → E) (i : ℚ) ↦ x (ratToNNReal i)) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply (ratToNNReal i)
  have hpre_meas : MeasurableSet ((fun (x : ℝ≥0 → E) (i : ℚ) ↦ x (ratToNNReal i)) ⁻¹' S) :=
    hrestrict_meas hS_meas
  have hpath_meas : Measurable (fun ω : Ω ↦ fun s : ℝ≥0 ↦ X s ω) := measurable_pi_iff.2 hXm
  have hκS : ∀ a : Λ, (κ a) ((fun (x : ℝ≥0 → E) (i : ℚ) ↦ x (ratToNNReal i)) ⁻¹' S) = 1 := by
    intro a
    have : IsProbabilityMeasure (κ a) := (Kallenberg.IsLevyProcess.isProbabilityMeasure_and_aemeasurable (hκL a)).1
    exact measure_restrict_range_eq_one_of_isLevyProcess (hκL a) ratToNNReal ht_inj
  calc
    P {ω | Φ ω ∈ S} = P (Φ ⁻¹' S) := rfl
    _ = (P.map (fun ω : Ω ↦ fun s : ℝ≥0 ↦ X s ω))
          ((fun (x : ℝ≥0 → E) (i : ℚ) ↦ x (ratToNNReal i)) ⁻¹' S) := by
        rw [Measure.map_apply hpath_meas hpre_meas]
        rfl
    _ = (Q.bind κ) ((fun (x : ℝ≥0 → E) (i : ℚ) ↦ x (ratToNNReal i)) ⁻¹' S) := by rw [hlaw]
    _ = ∫⁻ a, (κ a) ((fun (x : ℝ≥0 → E) (i : ℚ) ↦ x (ratToNNReal i)) ⁻¹' S) ∂Q := by
        exact Measure.bind_apply hpre_meas κ.measurable.aemeasurable
    _ = ∫⁻ _a : Λ, (1 : ℝ≥0∞) ∂Q := by
        exact lintegral_congr fun a ↦ hκS a
    _ = 1 := by simp

/-! ### The unit interval case -/

private lemma measure_restrict_range_unitInterval_eq_one {𝓕 : Filtration I m}
    {X : I → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsFiltrationExchangeableProcess 𝓕 X P) :
    P {ω | (fun i : ℚ ↦ X (ratToUnitInterval i) ω) ∈
      Set.range (fun (f : CadlagMap I (EuclideanSpace ℝ (Fin d))) (i : ℚ) ↦ f (ratToUnitInterval i))} = 1 := by
  let E := EuclideanSpace ℝ (Fin d)
  let S : Set (ℚ → E) := Set.range (fun (f : CadlagMap I E) (i : ℚ) ↦ f (ratToUnitInterval i))
  let Φ : Ω → (ℚ → E) := fun ω i ↦ X (ratToUnitInterval i) ω
  have hXm : ∀ s : I, Measurable (X s) := fun s ↦ (hX.adapted s).mono (𝓕.le s) (by rfl)
  have hXex : IsExchangeableProcess X P := isExchangeableProcess_of_isFiltrationExchangeableProcess hX
  obtain ⟨Ω', mΩ', P', π, Z₀, α, σ, β, B, τ, hP', hπ, -, hZ₀, hXZ₀⟩ :=
    (Kallenberg.isExchangeableProcess_iff_exists_isBridgeJumpRepresentationVec hXm).mp hXex
  have : IsProbabilityMeasure P' := hP'
  have hSB : StandardBorelSpace (CadlagMap I E) := (standardBorelSpace_cadlagMap E).1
  have ht_inj : ∀ f g : CadlagMap I E, (∀ i : ℚ, f (ratToUnitInterval i) = g (ratToUnitInterval i)) → f = g := by
    intro f g hfg
    exact cadlagMap_eq_of_eq_on_range ratToUnitInterval_right ratToUnitInterval_max hfg
  have hS_meas : MeasurableSet S := measurableSet_range_restrict_cadlagMap ratToUnitInterval ht_inj
  obtain ⟨Z₁, -, hZ₁cad, hZ₁⟩ :=
    Kallenberg.exists_isCadlag_isBridgeJumpRepresentationVec_of_isBridgeJumpSystemVec hZ₀.toIsBridgeJumpSystemVec
  have hZ₀Z₁ : IsVersion P' Z₀ Z₁ := by
    intro s
    filter_upwards [hZ₀.ae_tendstoUniformly, hZ₁.ae_tendstoUniformly] with ω h0 h1
    exact tendsto_nhds_unique (h0.tendsto_at s) (h1.tendsto_at s)
  have hXZ₁ : IsVersion P' (fun s ω' ↦ X s (π ω')) Z₁ := by
    intro s
    filter_upwards [hXZ₀ s, hZ₀Z₁ s] with ω h1 h2
    exact h1.trans h2
  have hae : ∀ᵐ ω' ∂P', ∀ i : ℚ, X (ratToUnitInterval i) (π ω') = Z₁ (ratToUnitInterval i) ω' := by
    rw [ae_all_iff]
    intro i
    exact hXZ₁ (ratToUnitInterval i)
  have haeS : ∀ᵐ ω' ∂P', (fun i : ℚ ↦ X (ratToUnitInterval i) (π ω')) ∈ S := by
    filter_upwards [hae] with ω' hω'
    refine ⟨⟨fun s ↦ Z₁ s ω', hZ₁cad ω'⟩, ?_⟩
    funext i
    exact (hω' i).symm
  have hS₀_meas : MeasurableSet {ω : Ω | Φ ω ∈ S} := by
    exact (measurable_pi_iff.2 fun i ↦ hXm (ratToUnitInterval i)) hS_meas
  have hpre : P' (π ⁻¹' {ω : Ω | Φ ω ∈ S}) = 1 := by
    have hEq : π ⁻¹' {ω : Ω | Φ ω ∈ S} = {ω' : Ω' | (fun i : ℚ ↦ X (ratToUnitInterval i) (π ω')) ∈ S} := rfl
    rw [hEq]
    exact (measure_congr (eventuallyEqSet_univ.2 haeS)).trans measure_univ
  have hP'eq : P' (π ⁻¹' {ω : Ω | Φ ω ∈ S}) = P {ω : Ω | Φ ω ∈ S} :=
    hπ.measure_preimage hS₀_meas.nullMeasurableSet
  rw [← hP'eq, hpre]

/-! ### The main statements -/

/-- [kallenberg2021], Theorem 27.16, implicit, for `I = ℝ₊`: an `𝓕`-exchangeable process has a
version with regular paths, which is again `𝓕`-exchangeable. So the regularity assumed in
`exists_isPredictableImage_and_identDistrib` is only the choice of a version. -/
theorem exists_isCadlag_isVersion_of_isFiltrationExchangeableProcess {𝓕 : Filtration ℝ≥0 m} (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsFiltrationExchangeableProcess 𝓕 X P) :
    ∃ Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), (∀ ω, IsCadlag fun t ↦ Z t ω) ∧ IsVersion P X Z ∧
      IsFiltrationExchangeableProcess 𝓕 Z P := by
  have : StandardBorelSpace (CadlagMap ℝ≥0 (EuclideanSpace ℝ (Fin d))) :=
    (standardBorelSpace_cadlagMap (EuclideanSpace ℝ (Fin d))).2
  exact exists_isCadlag_version_of_dense_range h𝓕 hX ratToNNReal ratToNNReal_right ratToNNReal_max
    (measure_restrict_range_nnreal_eq_one hX)

/-- [kallenberg2021], Theorem 27.16, implicit, for `I = [0, 1]`: an `𝓕`-exchangeable process has a
version with regular paths, which is again `𝓕`-exchangeable. -/
theorem exists_isCadlag_isVersion_of_isFiltrationExchangeableProcess_unitInterval {𝓕 : Filtration I m} (h𝓕 : 𝓕.IsCompleteFor P)
    {X : I → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsFiltrationExchangeableProcess 𝓕 X P) :
    ∃ Z : I → Ω → EuclideanSpace ℝ (Fin d), (∀ ω, IsCadlag fun t ↦ Z t ω) ∧ IsVersion P X Z ∧
      IsFiltrationExchangeableProcess 𝓕 Z P := by
  have : StandardBorelSpace (CadlagMap I (EuclideanSpace ℝ (Fin d))) :=
    (standardBorelSpace_cadlagMap (EuclideanSpace ℝ (Fin d))).1
  exact exists_isCadlag_version_of_dense_range h𝓕 hX ratToUnitInterval ratToUnitInterval_right ratToUnitInterval_max
    (measure_restrict_range_unitInterval_eq_one hX)

end Kallenberg.Internal.StochasticIntegrators
