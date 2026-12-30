/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.Internal.FunctionalConvergence.TransferSequenceGluing
public import Kallenberg.Internal.FunctionalConvergence.CadlagPathSpaceChecks
public import Kallenberg.Internal.FunctionalConvergence.CadlagPathStandardBorel
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! # Auxiliary results: functionals of nearby processes, continuity at the limit only

Lemmas for the proofs of the statements of
`Kallenberg.FunctionalConvergence.FunctionalLimitTheorems`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.FunctionalConvergence

local notation "ContinuousAt[" t "]" => @ContinuousAt _ _ t _

/-- From convergence to zero in measure of `ℝ≥0∞`-valued functions, every subsequence has a
further subsequence that converges to zero almost everywhere. -/
private lemma exists_subseq_tendsto_ae_of_tendsto_measure_ge {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {D : ℕ → α → ℝ≥0∞}
    (hD : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ μ {ω | ε ≤ D n ω}) atTop (𝓝 0))
    (ns : ℕ → ℕ) (hns : StrictMono ns) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧
      ∀ᵐ ω ∂μ, Tendsto (fun i ↦ D (ns (ms i)) ω) atTop (𝓝 0) := by
  let E : ℕ → α → ℝ≥0∞ := fun i ↦ D (ns i)
  have hE : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun i ↦ μ {ω | ε ≤ E i ω}) atTop (𝓝 0) :=
    fun ε hε ↦ (hD ε hε).comp hns.tendsto_atTop
  have hNexists : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N,
      μ {ω | (2 : ℝ≥0∞)⁻¹ ^ k ≤ E m ω} ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
    intro k
    have hpos : 0 < (2 : ℝ≥0∞)⁻¹ ^ k := ENNReal.pow_pos (by norm_num) k
    have hk := hE ((2 : ℝ≥0∞)⁻¹ ^ k) hpos
    rw [ENNReal.tendsto_atTop_zero] at hk
    exact hk ((2 : ℝ≥0∞)⁻¹ ^ k) (pos_iff_ne_zero.mpr (pow_ne_zero k (by norm_num)))
  choose N hN using hNexists
  let ms : ℕ → ℕ := Nat.rec (N 0) (fun k prev ↦ max (N (k + 1)) (prev + 1))
  have hms_succ (k : ℕ) : ms (k + 1) = max (N (k + 1)) (ms k + 1) := rfl
  have hms_strict : StrictMono ms := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    rw [hms_succ]
    exact lt_of_lt_of_le (lt_add_one (ms k)) (le_max_right _ _)
  have hms_ge (k : ℕ) : N k ≤ ms k := by
    cases k with
    | zero => exact le_rfl
    | succ k => rw [hms_succ]; exact le_max_left _ _
  let S : ℕ → Set α := fun k ↦ {ω | (2 : ℝ≥0∞)⁻¹ ^ k ≤ E (ms k) ω}
  have hμS (k : ℕ) : μ (S k) ≤ (2 : ℝ≥0∞)⁻¹ ^ k := hN k (ms k) (hms_ge k)
  have hlim : μ (atTop.limsup S) = 0 := by
    refine measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hμS))
    simpa only [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv] using ENNReal.ofNat_ne_top
  refine ⟨ms, hms_strict, ?_⟩
  have hae : ∀ᵐ ω ∂μ, ω ∉ atTop.limsup S := by
    rw [ae_iff]
    simpa using hlim
  filter_upwards [hae] with ω hω
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_two_pow_lt hε.ne'
  have h_k' : 2 * (2 : ℝ≥0∞)⁻¹ ^ (k + 1) < ε := by
    rw [pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    exact hk
  have hω' : ω ∈ (atTop.limsup S)ᶜ := hω
  rw [limsup_eq_iInf_iSup_of_nat] at hω'
  simp only [S, Set.iSup_eq_iUnion, Set.iInf_eq_iInter, Set.compl_iInter, Set.compl_iUnion,
    Set.mem_iUnion, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω'
  obtain ⟨N₀, hN₀⟩ := hω'
  refine ⟨max N₀ (k + 1), fun i hi ↦ ?_⟩
  have hNle : N₀ ≤ i := le_trans (le_max_left _ _) hi
  have hk_le : k + 1 ≤ i := le_trans (le_max_right _ _) hi
  have hlt : E (ms i) ω < (2 : ℝ≥0∞)⁻¹ ^ i := hN₀ i hNle
  have hpow_le : (2 : ℝ≥0∞)⁻¹ ^ i ≤ 2 * (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
    calc
      (2 : ℝ≥0∞)⁻¹ ^ i ≤ (2 : ℝ≥0∞)⁻¹ ^ (k + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_le
      _ ≤ 2 * (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
        rw [two_mul]
        exact le_add_of_nonneg_right zero_le
  exact le_of_lt (lt_of_lt_of_le hlt (le_of_lt (lt_of_le_of_lt hpow_le h_k')))

/-- [kallenberg2021], Lemma 22.10: for each `n`, let `X n` and `Y n` be càdlàg processes on
`[0, 1]`, defined on the same space, where `Y n` has the law of a fixed process `Y`, and let
`‖X n - Y n‖ → 0` in probability, for the uniform norm. Let the functional `f` be measurable, and
almost surely continuous at `Y` for the uniform norm. Then `f (X n) → f Y` in distribution. The
space may depend on `n`, and the paths have values in a separable and complete metric space, `ℝ` in
the book. -/
theorem tendstoInDistribution_comp_of_tendstoInMeasure_iSup_edist {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {E : Type*} [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {X Y : ∀ n, Ω n → CadlagMap I E} {Z : Ω' → CadlagMap I E}
    (hX : ∀ n, AEMeasurable (X n) (P n))
    (hY : ∀ n, IdentDistrib (Y n) Z (P n) P')
    (hXY : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ P n {ω | ε ≤ ⨆ t, edist (X n ω t) (Y n ω t)}) atTop (𝓝 0))
    {f : CadlagMap I E → ℝ} (hf : Measurable f) (hfZ : ∀ᵐ ω ∂P', ContinuousAt[CadlagMap.locallyUniformTopology I E] f (Z ω)) :
    TendstoInDistribution (fun n ω ↦ f (X n ω)) atTop (fun ω ↦ f (Z ω)) P P' := by
  -- Replace the processes by measurable versions.
  let X' : ∀ n, Ω n → CadlagMap I E := fun n ↦ (hX n).mk (X n)
  let Y' : ∀ n, Ω n → CadlagMap I E := fun n ↦ (hY n).aemeasurable_fst.mk (Y n)
  let Z' : Ω' → CadlagMap I E := ((hY 0).aemeasurable_snd).mk Z
  have hX'meas : ∀ n, Measurable (X' n) := fun n ↦ (hX n).measurable_mk
  have hY'meas : ∀ n, Measurable (Y' n) := fun n ↦ (hY n).aemeasurable_fst.measurable_mk
  have hZ'meas : Measurable Z' := ((hY 0).aemeasurable_snd).measurable_mk
  have hX'eq : ∀ n, X' n =ᵐ[P n] X n := fun n ↦ (hX n).ae_eq_mk.symm
  have hY'eq : ∀ n, Y' n =ᵐ[P n] Y n := fun n ↦ (hY n).aemeasurable_fst.ae_eq_mk.symm
  have hZ'eq : Z' =ᵐ[P'] Z := ((hY 0).aemeasurable_snd).ae_eq_mk.symm
  have hY' : ∀ n, IdentDistrib (Y' n) Z' (P n) P' := fun n ↦ by
    exact ((((hY n).aemeasurable_fst.identDistrib_mk).symm.trans (hY n)).trans
      (((hY 0).aemeasurable_snd).identDistrib_mk))
  -- Transfer the pair `(Y' n, X' n)` to one extension of `Ω'`.
  obtain ⟨Ω'', m'', P'', π, η, hP'', hπ, _hsurj, hηmeas, hηdist⟩ :=
    @exists_extension_transfer_seq Ω' m' P' _ (fun _ : ℕ ↦ CadlagMap I E) (fun _ : ℕ ↦ CadlagMap I E)
      (fun _ : ℕ ↦ (inferInstance : MeasurableSpace (CadlagMap I E)))
      (fun _ : ℕ ↦ (inferInstance : MeasurableSpace (CadlagMap I E)))
      (fun _ : ℕ ↦ standardBorelSpace_cadlagMap_unitInterval E)
      Ω m P _ (fun _ : ℕ ↦ Z') (fun _ ↦ hZ'meas) Y' hY'meas X' hX'meas (fun n ↦ (hY' n).symm)
  -- The uniform distance has the same law as on the original space.
  have hφ : Measurable fun p : CadlagMap I E × CadlagMap I E ↦ ⨆ t : I, edist (p.2 t) (p.1 t) :=
    (measurable_iSup_edist_and_measurableSet_iSup_edist_lt (E := E)).1.comp
      (measurable_snd.prodMk measurable_fst)
  have hset_eq (n : ℕ) (ε : ℝ≥0∞) :
      P'' {ω | ε ≤ ⨆ t, edist (η n ω t) (Z' (π ω) t)} =
        P n {ω | ε ≤ ⨆ t, edist (X n ω t) (Y n ω t)} := by
    have hs : MeasurableSet {p : CadlagMap I E × CadlagMap I E | ε ≤ ⨆ t, edist (p.2 t) (p.1 t)} :=
      hφ measurableSet_Ici
    have h1 := (hηdist n).measure_mem_eq hs
    have h1' : P'' {ω | ε ≤ ⨆ t, edist (η n ω t) (Z' (π ω) t)} =
        P n {ω | ε ≤ ⨆ t, edist (X' n ω t) (Y' n ω t)} := by
      exact h1
    have hDae : (fun ω ↦ ⨆ t : I, edist (X' n ω t) (Y' n ω t)) =ᵐ[P n]
        (fun ω ↦ ⨆ t : I, edist (X n ω t) (Y n ω t)) := by
      filter_upwards [hX'eq n, hY'eq n] with ω hx hy
      simp only [hx, hy]
    have hsetae : {ω | ε ≤ ⨆ t : I, edist (X' n ω t) (Y' n ω t)} =ᵐ[P n]
        {ω | ε ≤ ⨆ t : I, edist (X n ω t) (Y n ω t)} := by
      filter_upwards [hDae] with ω hω
      simp only [hω]
    exact h1'.trans (measure_congr hsetae)
  have hD'' : ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun n ↦ P'' {ω | ε ≤ ⨆ t, edist (η n ω t) (Z' (π ω) t)}) atTop (𝓝 0) := by
    intro ε hε
    have hfun : (fun n ↦ P'' {ω | ε ≤ ⨆ t, edist (η n ω t) (Z' (π ω) t)}) =
        fun n ↦ P n {ω | ε ≤ ⨆ t, edist (X n ω t) (Y n ω t)} := by
      funext n
      exact hset_eq n ε
    rw [hfun]
    exact hXY ε hε
  -- Almost sure continuity at the limit on the extension.
  have hfZ' : ∀ᵐ ω ∂P', ContinuousAt[CadlagMap.locallyUniformTopology I E] f (Z' ω) := by
    filter_upwards [hfZ, hZ'eq] with ω hc hz
    simpa [hz] using hc
  have hfZ'' : ∀ᵐ ω ∂P'', ContinuousAt[CadlagMap.locallyUniformTopology I E] f (Z' (π ω)) :=
    hπ.quasiMeasurePreserving.ae hfZ'
  -- Convergence of `f (η n)` to `f (Z' ∘ π)` in probability.
  let F : ℕ → Ω'' → ℝ := fun n ω ↦ f (η n ω)
  let G : Ω'' → ℝ := fun ω ↦ f (Z' (π ω))
  have hFmeas : ∀ n, Measurable (F n) := fun n ↦ hf.comp (hηmeas n)
  have hTIM : TendstoInMeasure P'' F atTop G := by
    rw [exists_seq_tendstoInMeasure_atTop_iff (fun n ↦ (hFmeas n).aestronglyMeasurable)]
    intro ns hns
    obtain ⟨ms, hms, hae⟩ := exists_subseq_tendsto_ae_of_tendsto_measure_ge hD'' ns hns
    refine ⟨ms, hms, ?_⟩
    filter_upwards [hae, hfZ''] with ω hωD hωc
    exact tendsto_of_continuousAt_of_tendsto_iSup_edist hωc hωD
  have hDist'' : TendstoInDistribution F atTop G (fun _ ↦ P'') P'' :=
    hTIM.tendstoInDistribution (fun n ↦ (hFmeas n).aemeasurable)
  -- Identification of the laws.
  have hLawF : ∀ n, P''.map (F n) = (P n).map (fun ω ↦ f (X' n ω)) := by
    intro n
    have hcomp := (hηdist n).comp (hf.comp measurable_snd)
    simpa only [Function.comp_def, F] using hcomp.map_eq
  have hLawG : P''.map G = P'.map (fun ω ↦ f (Z' ω)) := by
    have hmap := Measure.map_map (μ := P'') (f := π) (g := fun x : Ω' ↦ f (Z' x))
      (hf.comp hZ'meas) hπ.measurable
    rw [hπ.map_eq] at hmap
    simpa only [G, Function.comp_def] using hmap.symm
  -- Conclude on the measurable versions, then pass back to `X` and `Z`.
  have hDist' : TendstoInDistribution (fun n ω ↦ f (X' n ω)) atTop (fun ω ↦ f (Z' ω)) P P' := by
    refine ⟨fun n ↦ hf.comp_aemeasurable (hX'meas n).aemeasurable,
      hf.comp_aemeasurable hZ'meas.aemeasurable, ?_⟩
    have hfun : (fun n ↦ (⟨(P n).map (fun ω ↦ f (X' n ω)), inferInstance⟩ : ProbabilityMeasure ℝ)) =
        fun n ↦ (⟨P''.map (F n), inferInstance⟩ : ProbabilityMeasure ℝ) := by
      funext n
      apply Subtype.ext
      exact (hLawF n).symm
    have hpt : (⟨P'.map (fun ω ↦ f (Z' ω)), inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨P''.map G, inferInstance⟩ := by
      apply Subtype.ext
      exact hLawG.symm
    rw [hfun, hpt]
    exact hDist''.tendsto
  refine TendstoInDistribution.congr ?_ ?_ hDist'
  · intro n
    filter_upwards [hX'eq n] with ω hx
    simp [hx]
  · filter_upwards [hZ'eq] with ω hz
    simp [hz]

/-- Used for the renewal processes: Lemma 22.10 with a convergence index in `ℝ≥0` that tends to
infinity, that is, the same conclusion as
`tendstoInDistribution_comp_of_tendstoInMeasure_iSup_edist`, for a family indexed by `ℝ≥0`. -/
theorem tendstoInDistribution_comp_of_tendstoInMeasure_atTop {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Ω : ℝ≥0 → Type*} {m : ∀ r, MeasurableSpace (Ω r)}
    {P : ∀ r, Measure (Ω r)} [∀ r, IsProbabilityMeasure (P r)]
    {E : Type*} [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {X Y : ∀ r, Ω r → CadlagMap I E} {Z : Ω' → CadlagMap I E}
    (hX : ∀ r, AEMeasurable (X r) (P r))
    (hY : ∀ r, IdentDistrib (Y r) Z (P r) P')
    (hXY : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun r ↦ P r {ω | ε ≤ ⨆ t, edist (X r ω t) (Y r ω t)}) atTop (𝓝 0))
    {f : CadlagMap I E → ℝ} (hf : Measurable f) (hfZ : ∀ᵐ ω ∂P', ContinuousAt[CadlagMap.locallyUniformTopology I E] f (Z ω)) :
    TendstoInDistribution (fun r ω ↦ f (X r ω)) atTop (fun ω ↦ f (Z ω)) P P' := by
  refine ⟨fun r ↦ hf.comp_aemeasurable (hX r), hf.comp_aemeasurable (hY 0).aemeasurable_snd, ?_⟩
  refine tendsto_iff_seq_tendsto.2 fun u hu ↦ ?_
  have hDist_u := tendstoInDistribution_comp_of_tendstoInMeasure_iSup_edist
    (Ω := fun n ↦ Ω (u n)) (m := fun n ↦ m (u n)) (P := fun n ↦ P (u n))
    (X := fun n ↦ X (u n)) (Y := fun n ↦ Y (u n)) (Z := Z)
    (fun n ↦ hX (u n)) (fun n ↦ hY (u n))
    (fun ε hε ↦ (hXY ε hε).comp hu) hf hfZ
  exact hDist_u.tendsto

end Kallenberg.Internal.FunctionalConvergence
