/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DirectingPairs
public import Kallenberg.Internal.Exchangeability.PairTightness
public import Kallenberg.Internal.Exchangeability.ProcessLimit
public import Kallenberg.Internal.Exchangeability.IncrementSymmetryChecks
-- `import all` for the private `aemeasurable_pair`
import all Kallenberg.Internal.Exchangeability.IncrementLimits
public import Kallenberg.FunctionalConvergence.SkorohodSpace
import Kallenberg.Internal.VagueConvergence.MeasureVersion
import Kallenberg.Internal.VagueConvergence.ConvergenceInLawCriteria
import Kallenberg.Internal.VagueConvergence.WeakVagueTopology
import Mathlib.Probability.IdentDistrib

/-! # Auxiliary results: Identify every subsequential joint law

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ExchangeableLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

attribute [local instance] Kallenberg.Internal.VagueConvergence.metrizableSpace_finiteMeasure
  Kallenberg.Internal.VagueConvergence.secondCountableTopology_finiteMeasure Kallenberg.Internal.VagueConvergence.borelSpace_finiteMeasure

/-- Exchangeability transfers between càdlàg processes with the same law. -/
private lemma JointLimit.isExchangeableProcess_of_measures_eq
    {Λ Ω' : Type*} [MeasurableSpace Λ] [MeasurableSpace Ω']
    {P'' : Measure Λ} {P' : Measure Ω'} [IsProbabilityMeasure P'']
    {W : Λ → CadlagMap I ℝ} {Z : Ω' → CadlagMap I ℝ}
    {αW : Λ → ℝ} {νW : Λ → Measure ℝ}
    (hWdir : IsExchangeableProcessDirectedBy (fun t ω ↦ W ω t) αW νW P'')
    (hW_aem : AEMeasurable W P'') (hZ_aem : AEMeasurable Z P')
    (hlaw : P''.map W = P'.map Z) :
    IsExchangeableProcess (fun t ω ↦ Z ω t) P' := by
  have hWex : IsExchangeableProcess (fun t ω ↦ W ω t) P'' :=
    (isExchangeableProcess_iff_exists_isExchangeableProcessDirectedBy hWdir.aemeasurable).2
      ⟨αW, νW, hWdir⟩
  let Wm : Λ → CadlagMap I ℝ := hW_aem.mk W
  have hWm_meas : Measurable Wm := hW_aem.measurable_mk
  have hW_eq : W =ᵐ[P''] Wm := hW_aem.ae_eq_mk
  let Zm : Ω' → CadlagMap I ℝ := hZ_aem.mk Z
  have hZm_meas : Measurable Zm := hZ_aem.measurable_mk
  have hZ_eq : Z =ᵐ[P'] Zm := hZ_aem.ae_eq_mk
  let ev : I → CadlagMap I ℝ → ℝ := fun t x ↦ x t
  have hev_meas : ∀ t : I, Measurable (ev t) := fun t ↦
    Kallenberg.Internal.FunctionalConvergence.measurable_cadlagMap_eval t
  have hWm_ex : IsExchangeableProcess (fun t ω ↦ Wm ω t) P'' := by
    refine isExchangeableProcess_of_isVersion ?_ hWex
    intro t
    filter_upwards [hW_eq] with ω hω
    exact congrArg (fun x : CadlagMap I ℝ ↦ x t) hω
  let μ : Measure (CadlagMap I ℝ) := P''.map Wm
  have hWm_mp : MeasurePreserving Wm P'' μ := ⟨hWm_meas, rfl⟩
  have hev_ex : IsExchangeableProcess ev μ :=
    isExchangeableProcess_of_comp_measurePreserving hWm_mp hev_meas (by simpa [ev] using hWm_ex)
  have hμ_eq : μ = P'.map Zm := by
    dsimp [μ]
    rw [← Measure.map_congr hW_eq, hlaw, Measure.map_congr hZ_eq]
  have hZm_mp : MeasurePreserving Zm P' μ := ⟨hZm_meas, hμ_eq.symm⟩
  have hZm_ex : IsExchangeableProcess (fun t ω ↦ Zm ω t) P' := by
    simpa [ev] using isExchangeableProcess_comp_measurePreserving hZm_mp hev_ex
  refine isExchangeableProcess_of_isVersion ?_ hZm_ex
  intro t
  filter_upwards [hZ_eq] with ω hω
  exact (congrArg (fun x : CadlagMap I ℝ ↦ x t) hω).symm

/-- For a converging subsequence of the laws of the finite-version pairs, construct a process `W`
on an extension of the base space `ℝ × FiniteMeasure ℝ` that has the law of `Z` and is directed by
the canonical pair. -/
private lemma JointLimit.exists_limit_process_of_subseq
    {Ω : ℕ → Type u} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Ω n → CadlagMap I ℝ} {α : ∀ n, Ω n → ℝ} {ν : ∀ n, Ω n → Measure ℝ}
    {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → CadlagMap I ℝ}
    (hX : ∀ n, IsExchangeableProcessDirectedBy (fun t ω ↦ X n ω t) (α n) (ν n) (P n))
    (h : TendstoInDistribution X atTop Z P P')
    {Q : ProbabilityMeasure (ℝ × FiniteMeasure ℝ)} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hQ : Tendsto (β := ProbabilityMeasure (ℝ × FiniteMeasure ℝ)) (fun k : ℕ ↦ (⟨(P (φ k)).map (fun ω ↦ (α (φ k) ω, (ν (φ k) ω).finiteVersion)), inferInstance⟩ : ProbabilityMeasure (ℝ × FiniteMeasure ℝ))) atTop (𝓝 Q)) :
    ∃ (Λ : Type) (_ : MeasurableSpace Λ) (P'' : Measure Λ) (_ : IsProbabilityMeasure P'')
      (π : Λ → ℝ × FiniteMeasure ℝ) (W : Λ → CadlagMap I ℝ),
      MeasurePreserving π P'' (Q : Measure (ℝ × FiniteMeasure ℝ)) ∧
      IsExchangeableProcessDirectedBy (fun t ω ↦ W ω t) (fun ω ↦ (π ω).1) (fun ω ↦ ((π ω).2 : Measure ℝ)) P'' ∧
      P''.map W = P'.map Z ∧ AEMeasurable W P'' := by
  let Xφ : ∀ k, Ω (φ k) → CadlagMap I ℝ := fun k ↦ X (φ k)
  let αφ : ∀ k, Ω (φ k) → ℝ := fun k ↦ α (φ k)
  let νφ : ∀ k, Ω (φ k) → Measure ℝ := fun k ↦ ν (φ k)
  let Pφ : ∀ k, Measure (Ω (φ k)) := fun k ↦ P (φ k)
  have hXφ : ∀ k, IsExchangeableProcessDirectedBy (fun t ω ↦ Xφ k ω t) (αφ k) (νφ k) (Pφ k) :=
    fun k ↦ hX (φ k)
  let Uφ : ∀ k, Ω (φ k) → ℝ × FiniteMeasure ℝ := fun k ω ↦ (α (φ k) ω, (ν (φ k) ω).finiteVersion)
  have hUφ_aem : ∀ k, AEMeasurable (Uφ k) (P (φ k)) := fun k ↦
    IncrementLimits.aemeasurable_pair (hX (φ k)).aemeasurable_drift (hX (φ k)).aemeasurable_measure
  have hpairT : TendstoInDistribution Uφ atTop (id : ℝ × FiniteMeasure ℝ → ℝ × FiniteMeasure ℝ)
      Pφ (Q : Measure (ℝ × FiniteMeasure ℝ)) := by
    refine ⟨hUφ_aem, aemeasurable_id, ?_⟩
    have hQmap : ((Q : Measure (ℝ × FiniteMeasure ℝ)).map id) = (Q : Measure (ℝ × FiniteMeasure ℝ)) :=
      Measure.map_id
    have hlim : (⟨((Q : Measure (ℝ × FiniteMeasure ℝ)).map id), inferInstance⟩ :
        ProbabilityMeasure (ℝ × FiniteMeasure ℝ)) = Q :=
      Subtype.ext hQmap
    have hQ'eq : Tendsto (β := ProbabilityMeasure (ℝ × FiniteMeasure ℝ))
        (fun k : ℕ ↦ (⟨(P (φ k)).map (fun ω ↦ (α (φ k) ω, (ν (φ k) ω).finiteVersion)), inferInstance⟩ : ProbabilityMeasure (ℝ × FiniteMeasure ℝ)))
        atTop (𝓝 (⟨((Q : Measure (ℝ × FiniteMeasure ℝ)).map id), inferInstance⟩ : ProbabilityMeasure (ℝ × FiniteMeasure ℝ))) := by
      rwa [hlim]
    exact hQ'eq
  let αE : ℝ × FiniteMeasure ℝ → ℝ := fun p ↦ p.1
  let νE : ℝ × FiniteMeasure ℝ → Measure ℝ := fun p ↦ (p.2 : Measure ℝ)
  have hαE : AEMeasurable αE (Q : Measure (ℝ × FiniteMeasure ℝ)) := measurable_fst.aemeasurable
  have hνE : AEMeasurable νE (Q : Measure (ℝ × FiniteMeasure ℝ)) :=
    (measurable_subtype_coe.comp measurable_snd).aemeasurable
  have hfinE : ∀ᵐ p ∂(Q : Measure (ℝ × FiniteMeasure ℝ)), IsFiniteMeasure (νE p) :=
    Eventually.of_forall fun _ ↦ inferInstance
  have hQ' : TendstoInLawProdWeak αφ νφ atTop αE νE Pφ (Q : Measure (ℝ × FiniteMeasure ℝ)) := by
    have hT := (Kallenberg.Internal.VagueConvergence.tendstoInLaw_iff_tendstoInDistribution
      (X := Uφ) (Z := (id : ℝ × FiniteMeasure ℝ → ℝ × FiniteMeasure ℝ))
      (P := Pφ) (P' := (Q : Measure (ℝ × FiniteMeasure ℝ))) hUφ_aem aemeasurable_id).2 hpairT
    have hright : (fun p : ℝ × FiniteMeasure ℝ ↦ (αE p, (νE p).finiteVersion)) = id := by
      funext p
      exact Prod.ext rfl
        (Subtype.ext (Kallenberg.Internal.VagueConvergence.coe_finiteVersion_of_isFiniteMeasure inferInstance))
    change TendstoInLaw (fun k ω ↦ (αφ k ω, (νφ k ω).finiteVersion)) atTop
      (fun p ↦ (αE p, (νE p).finiteVersion)) Pφ (Q : Measure (ℝ × FiniteMeasure ℝ))
    rw [hright]
    simpa [Uφ, αφ, νφ, Pφ] using hT
  obtain ⟨Λ, mΛ, P'', hP'', π, W, hπ, _hsurj, hWdir, hWφ⟩ :=
    exists_isExchangeableProcessDirectedBy_and_tendstoInDistribution (Ω := fun k ↦ Ω (φ k)) (m := fun k ↦ m (φ k)) (P := Pφ)
      (X := Xφ) (α := αφ) (ν := νφ) hXφ hαE hνE hfinE hQ'
  have hZφ : TendstoInDistribution Xφ atTop Z Pφ P' :=
    ⟨fun k ↦ h.forall_aemeasurable (φ k), h.aemeasurable_limit, h.tendsto.comp hφ⟩
  have hlaw : P''.map W = P'.map Z :=
    (tendstoInDistribution_unique Xφ hZφ hWφ).symm
  exact ⟨Λ, mΛ, P'', hP'', π, W, hπ, hWdir, hlaw, hWφ.aemeasurable_limit⟩

section ExchangeableProcesses

variable {Ω : ℕ → Type u} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {X : ∀ n, Ω n → CadlagMap I ℝ} {α : ∀ n, Ω n → ℝ} {ν : ∀ n, Ω n → Measure ℝ} {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}

/-- [kallenberg2021], Theorem 27.12, first implication: let `X n` be exchangeable processes on
`[0, 1]` directed by the pairs `(α n, ν n)`. If `X n → Z` in distribution for the Skorohod topology,
for any process `Z`, then `Z` is exchangeable and directed by some pair `(α', ν')`, and
`(α n, ν n) → (α', ν')` in distribution, for the weak topology on the finite measures. -/
theorem exists_isExchangeableProcessDirectedBy_and_tendstoInLawProdWeak [IsProbabilityMeasure P']
    (hX : ∀ n, IsExchangeableProcessDirectedBy (fun t ω ↦ X n ω t) (α n) (ν n) (P n)) {Z : Ω' → CadlagMap I ℝ}
    (h : TendstoInDistribution X atTop Z P P') :
    ∃ (α' : Ω' → ℝ) (ν' : Ω' → Measure ℝ), IsExchangeableProcessDirectedBy (fun t ω ↦ Z ω t) α' ν' P' ∧
      TendstoInLawProdWeak α ν atTop α' ν' P P' := by
  let U : ∀ n, Ω n → ℝ × FiniteMeasure ℝ := fun n ω ↦ (α n ω, (ν n ω).finiteVersion)
  have hU_aem : ∀ n, AEMeasurable (U n) (P n) := fun n ↦
    IncrementLimits.aemeasurable_pair (hX n).aemeasurable_drift (hX n).aemeasurable_measure
  have htight : IsTightMeasureSet (Set.range fun n ↦ (P n).map (U n)) :=
    PairTightness.tight hX h
  obtain ⟨Q₀, φ₀, hφ₀, hQ₀⟩ :=
    Kallenberg.Internal.VagueConvergence.exists_tendsto_subseq_law_of_isTightMeasureSet
      (X := U) htight
  have hφ₀_t : Tendsto φ₀ atTop atTop := hφ₀.tendsto_atTop
  obtain ⟨Λ₀, mΛ₀, P₀, hP₀, π₀, W₀, hπ₀, hW₀dir, hlaw₀, hW₀_aem⟩ :=
    JointLimit.exists_limit_process_of_subseq hX h hφ₀_t hQ₀
  have hZ_aem : AEMeasurable Z P' := h.aemeasurable_limit
  have hZex : IsExchangeableProcess (fun t ω ↦ Z ω t) P' :=
    JointLimit.isExchangeableProcess_of_measures_eq hW₀dir hW₀_aem hZ_aem hlaw₀
  have hZ_coord_aem : ∀ t : I, AEMeasurable (fun ω ↦ Z ω t) P' := fun t ↦
    (Kallenberg.Internal.FunctionalConvergence.measurable_cadlagMap_eval t).comp_aemeasurable hZ_aem
  obtain ⟨α', ν', hdir'⟩ :=
    (isExchangeableProcess_iff_exists_isExchangeableProcessDirectedBy hZ_coord_aem).1 hZex
  let Zpair : Ω' → ℝ × FiniteMeasure ℝ := fun ω ↦ (α' ω, (ν' ω).finiteVersion)
  have hZpair_aem : AEMeasurable Zpair P' :=
    IncrementLimits.aemeasurable_pair hdir'.aemeasurable_drift hdir'.aemeasurable_measure
  have hconv : TendstoInLaw U atTop Zpair P P' := by
    refine Kallenberg.Internal.VagueConvergence.tendstoInLaw_of_tight_of_subseq_unique hU_aem hZpair_aem htight ?_
    intro Q φ hφ hQ
    obtain ⟨Λ, mΛ, P'', hP'', π, W, hπ, hWdir, hlaw, hW_aem⟩ :=
      JointLimit.exists_limit_process_of_subseq hX h hφ hQ
    have hWZ : IdentDistrib W Z P'' P' := ⟨hW_aem, hZ_aem, hlaw⟩
    have hraw : IdentDistrib (fun ω ↦ ((π ω).1, ((π ω).2 : Measure ℝ)))
        (fun ω ↦ (α' ω, ν' ω)) P'' P' :=
      (identDistrib_iff_of_isExchangeableProcessDirectedBy hWdir hdir').1 hWZ
    let g : ℝ × Measure ℝ → ℝ × FiniteMeasure ℝ := fun p ↦ (p.1, p.2.finiteVersion)
    have hg : Measurable g :=
      measurable_fst.prodMk
        (Kallenberg.Internal.VagueConvergence.measurable_finiteVersion.comp measurable_snd)
    have hcomp : IdentDistrib (fun ω ↦ ((π ω).1, (((π ω).2 : Measure ℝ)).finiteVersion))
        Zpair P'' P' := by
      have h := hraw.comp hg
      simpa [Zpair, g, Function.comp_def] using h
    have hleft : (fun ω : Λ ↦ ((π ω).1, (((π ω).2 : Measure ℝ)).finiteVersion)) = π := by
      funext ω
      exact Prod.ext rfl
        (Subtype.ext (Kallenberg.Internal.VagueConvergence.coe_finiteVersion_of_isFiniteMeasure inferInstance))
    have hπdist : IdentDistrib π Zpair P'' P' := by
      rwa [hleft] at hcomp
    have hQeq : (Q : Measure (ℝ × FiniteMeasure ℝ)) = P'.map Zpair :=
      hπ.map_eq.symm.trans hπdist.map_eq
    exact Subtype.ext hQeq
  exact ⟨α', ν', hdir', hconv⟩

end ExchangeableProcesses

end Kallenberg.Internal.Exchangeability
