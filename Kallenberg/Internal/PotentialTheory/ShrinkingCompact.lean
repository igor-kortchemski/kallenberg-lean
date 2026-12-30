/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.GrowingCompact
-- `import all` for the private `ae_of_forall_ae_bind`, `lastExitTime_mono`
import all Kallenberg.Internal.PotentialTheory.GrowingCompact
import Kallenberg.Internal.PotentialTheory.FiniteLastExit
import Kallenberg.Internal.PotentialTheory.LastVisits
import Kallenberg.Internal.PotentialTheory.TraceHit
import Kallenberg.Internal.PotentialTheory.RandomEvaluation
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.WithTop

/-! # Auxiliary results: Limits of successful hits

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.GreenCapacity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Corollary 34.16 (ii), decreasing case: the equilibrium measures of a
decreasing sequence of sets in `regularCompacts Q D` converge weakly, as finite measures, to the
equilibrium measure of their intersection, when the intersection is also in
`regularCompacts Q D`. -/
theorem tendsto_equilibriumMeasure_of_antitone (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {K : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hK : ∀ n, K n ∈ regularCompacts Q D) (hanti : Antitone K)
    (hlim : (⋂ n, K n) ∈ regularCompacts Q D) :
    Tendsto (β := FiniteMeasure (EuclideanSpace ℝ (Fin d))) (fun n ↦ ⟨equilibriumMeasure Q D (K n), inferInstance⟩) atTop
      (𝓝 ⟨equilibriumMeasure Q D (⋂ n, K n), inferInstance⟩) := by
  classical
  let L : Set (EuclideanSpace ℝ (Fin d)) := ⋂ n, K n
  let μB : Measure (EuclideanSpace ℝ (Fin d)) := equilibriumMeasure Q D (K 0)
  let ν : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d))) := μB.bind Q
  let A : Set (EuclideanSpace ℝ (Fin d)) → Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    fun S => {ω | 0 < lastExitTime D S ω ∧ lastExitTime D S ω < ⊤}
  have hlast0 : Measurable (lastExitTime D (K 0)) :=
    RandomEvaluation.last hD (hK 0).1.isClosed
  have hlastL : Measurable (lastExitTime D L) :=
    RandomEvaluation.last hD hlim.1.isClosed
  have heval0 : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) => ω.1 (0 : ℝ≥0) :=
    Kallenberg.Internal.LocalTime.measurable_continuousPath_eval (0 : ℝ≥0)
  have hLmeas : MeasurableSet L := hlim.1.isClosed.measurableSet
  have hPmeas : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      lastExitTime D (K 0) ω < ⊤ ∧ (ω.1 0 ∈ L → 0 < lastExitTime D L ω)} := by
    have h1 : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
        lastExitTime D (K 0) ω < ⊤} :=
      measurableSet_lt hlast0 measurable_const
    have h2 : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | ω.1 0 ∈ L} :=
      hLmeas.preimage heval0
    have h3 : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
        0 < lastExitTime D L ω} :=
      measurableSet_lt measurable_const hlastL
    have h4 : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
        ω.1 0 ∈ L → 0 < lastExitTime D L ω} := by
      have hEq : {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
          ω.1 0 ∈ L → 0 < lastExitTime D L ω} =
          {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | ω.1 0 ∉ L} ∪
            {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | 0 < lastExitTime D L ω} := by
        ext ω
        simp [imp_iff_not_or]
      rw [hEq]
      exact h2.compl.union h3
    exact h1.inter h4
  have hconull : ∀ᵐ ω ∂ν,
      lastExitTime D (K 0) ω < ⊤ ∧ (ω.1 0 ∈ L → 0 < lastExitTime D L ω) := by
    refine ae_of_forall_ae_bind (f := Q) (Kernel.aemeasurable Q) hPmeas.compl ?_
    intro x
    have htrans := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
    have hfin : ∀ᵐ ω ∂Q x, lastExitTime D (K 0) ω < ⊤ :=
      ae_lastExitTime_lt_top hQ hD hG (hK 0).1 x
    have himp : ∀ᵐ ω ∂Q x, ω.1 0 ∈ L → 0 < lastExitTime D L ω := by
      by_cases hx : x ∈ L
      · filter_upwards [TraceHit.instant hQ hD hlim.2 hx] with ω hω _
        exact (lastExitTime_pos_iff D L ω).2 (by rw [hω.1]; exact hω.2)
      · filter_upwards [htrans.ae_eval_zero x] with ω hω0
        intro hmem
        exfalso
        exact hx (hω0 ▸ hmem)
    filter_upwards [hfin, himp] with ω h1 h2
    exact ⟨h1, h2⟩
  have hν_univ : ν Set.univ ≠ ⊤ := by
    have hQm : IsMarkovKernel Q :=
      (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
    rw [show ν = μB.bind Q from rfl, Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable Q)]
    have h1 : ∫⁻ x : EuclideanSpace ℝ (Fin d), Q x Set.univ ∂μB =
        ∫⁻ _ : EuclideanSpace ℝ (Fin d), 1 ∂μB :=
      lintegral_congr fun x => (hQm.isProbabilityMeasure x).measure_univ
    rw [h1, lintegral_one]
    exact measure_ne_top μB Set.univ
  refine (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto).2 ?_
  intro f
  let F : ℕ → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun n ω =>
    (A (K n)).indicator (fun ω =>
      (f (ω.1 ((lastExitTime D (K n) ω).untopD 0)) : ℝ≥0∞)) ω
  let Flim : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun ω =>
    (A L).indicator (fun ω =>
      (f (ω.1 ((lastExitTime D L ω).untopD 0)) : ℝ≥0∞)) ω
  have hA_meas : ∀ S, S ∈ regularCompacts Q D → MeasurableSet (A S) := by
    intro S hS
    have hlast : Measurable (lastExitTime D S) := RandomEvaluation.last hD hS.1.isClosed
    exact (measurableSet_lt measurable_const hlast).inter (measurableSet_lt hlast measurable_const)
  have hf_meas : Measurable fun y : EuclideanSpace ℝ (Fin d) => (f y : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp f.continuous.measurable
  have htest : ∀ S (hS : S ∈ regularCompacts Q D), S ⊆ K 0 →
      ∫⁻ x, (f x : ℝ≥0∞) ∂equilibriumMeasure Q D S = ∫⁻ ω, (A S).indicator
        (fun ω => (f (ω.1 ((lastExitTime D S ω).untopD 0)) : ℝ≥0∞)) ω ∂ν := by
    intro S hS hSK
    rw [GrowingCompact.lintegral_equilibriumMeasure_eq_lintegral_lastExitTime hQ hD hG (hK 0) hS hSK f]
    rw [← lintegral_indicator (hA_meas S hS)]
  have hF_meas : ∀ n, Measurable (F n) := by
    intro n
    have hlast : Measurable (lastExitTime D (K n)) := RandomEvaluation.last hD (hK n).1.isClosed
    have hev : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
        ω.1 ((lastExitTime D (K n) ω).untopD 0) := RandomEvaluation.eval hlast
    exact (hf_meas.comp hev).indicator (hA_meas (K n) (hK n))
  have hbound : ∀ n, F n ≤ᵐ[ν] fun _ => ((nndist 0 f : ℝ≥0) : ℝ≥0∞) := by
    intro n
    refine Filter.Eventually.of_forall fun ω => ?_
    by_cases hmem : ω ∈ A (K n)
    · simp only [F, Set.indicator_of_mem hmem]
      exact ENNReal.coe_le_coe.2 (f.apply_le_nndist_zero _)
    · simp only [F, Set.indicator_of_notMem hmem]
      exact zero_le
  have h_fin : ∫⁻ _ : ContinuousPath (EuclideanSpace ℝ (Fin d)),
      ((nndist 0 f : ℝ≥0) : ℝ≥0∞) ∂ν ≠ ∞ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hν_univ
  have hK_subset0 : ∀ n, K n ⊆ K 0 := fun n => hanti (Nat.zero_le n)
  have hKD : ∀ n, K n ⊆ D := fun n =>
    (RegularUnions.subset_and_isOpen_diff_of_isRegularClosedIn Q hD (hK n).2).1
  have hlim_ae : ∀ᵐ ω ∂ν, Tendsto (fun n => F n ω) atTop (𝓝 (Flim ω)) := by
    filter_upwards [hconull] with ω hω
    obtain ⟨hω0_fin, hω0_imply⟩ := hω
    let γ : ℕ → WithTop ℝ≥0 := fun n => lastExitTime D (K n) ω
    let γL : WithTop ℝ≥0 := lastExitTime D L ω
    let b : WithTop ℝ≥0 := ⨅ n, γ n
    have hγ_anti : Antitone γ := fun m n hmn => lastExitTime_mono (hanti hmn) ω
    have hγ_tendsto : Tendsto γ atTop (𝓝 b) := tendsto_atTop_iInf hγ_anti
    have hγ_le_0 : ∀ n, γ n ≤ γ 0 := fun n => hγ_anti (Nat.zero_le n)
    have hγ_fin : ∀ n, γ n < ⊤ := fun n => lt_of_le_of_lt (hγ_le_0 n) hω0_fin
    have hb_le_0 : b ≤ γ 0 := iInf_le γ 0
    have hb_fin : b < ⊤ := lt_of_le_of_lt hb_le_0 hω0_fin
    have hb_ne_top : b ≠ ⊤ := ne_of_lt hb_fin
    by_cases hpos : ∀ n, 0 < γ n
    · have hγ_lt_ζ : ∀ n, γ n < domainExitTime D ω ∧
          ω.1 ((γ n).untopD 0) ∈ frontier (K n) := fun n => by
          have h := lastExitTime_lt_domainExitTime_and_mem_frontier hD (hK n).1.isClosed (hKD n)
            (hpos n) (hγ_fin n)
          exact ⟨h.1, h.2.1⟩
      have hγn_mem : ∀ n, ω.1 ((γ n).untopD 0) ∈ K n := by
        intro n
        have hfr := (lastExitTime_lt_domainExitTime_and_mem_frontier hD (hK n).1.isClosed (hKD n)
          (hpos n) (hγ_fin n)).2.1
        have hcl : ω.1 ((γ n).untopD 0) ∈ closure (K n) := frontier_subset_closure hfr
        rwa [(hK n).1.isClosed.closure_eq] at hcl
      have hωb_mem : ω.1 (b.untopD 0) ∈ L := by
        refine Set.mem_iInter.mpr fun j => ?_
        have h_untop : Tendsto (fun n => (γ n).untopD 0) atTop (𝓝 (b.untopD 0)) :=
          (WithTop.tendsto_untopD (0 : ℝ≥0) hb_ne_top).comp hγ_tendsto
        have hpath : Tendsto (fun n => ω.1 ((γ n).untopD 0)) atTop
            (𝓝 (ω.1 (b.untopD 0))) :=
          (ω.2.tendsto _).comp h_untop
        refine (hK j).1.isClosed.mem_of_tendsto hpath ?_
        refine eventually_atTop.mpr ⟨j, fun n hn => ?_⟩
        exact (hanti hn) (hγn_mem n)
      have hγL_le_b : γL ≤ b := by
        refine le_iInf fun n => ?_
        exact lastExitTime_mono (Set.iInter_subset K n) ω
      have hb_lt_ζ : b < domainExitTime D ω := lt_of_le_of_lt hb_le_0 (hγ_lt_ζ 0).1
      have hb_coe : b = (((b.untopD 0) : ℝ≥0) : WithTop ℝ≥0) := by
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hb_ne_top
        rw [← hr, WithTop.untopD_coe]
      have hb_le_γL : b ≤ γL := by
        have hmem : (((b.untopD 0) : ℝ≥0) : WithTop ℝ≥0) ∈
            (fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
              {t | (t : WithTop ℝ≥0) < domainExitTime D ω ∧ ω.1 t ∈ L} :=
          ⟨b.untopD 0, ⟨by rw [← hb_coe]; exact hb_lt_ζ, hωb_mem⟩, rfl⟩
        rw [hb_coe]
        exact le_sSup hmem
      have hγL_eq_b : γL = b := le_antisymm hγL_le_b hb_le_γL
      have hγL_pos : 0 < γL := by
        have hb_pos : 0 < b := by
          by_contra hbnot
          have hb0 : b = 0 := le_antisymm (le_of_not_gt hbnot) zero_le
          have hbuntop0 : b.untopD 0 = 0 := by simp [hb0]
          have h0L : ω.1 (0 : ℝ≥0) ∈ L := by
            have := hωb_mem
            rwa [hbuntop0] at this
          have hposL : 0 < γL := hω0_imply h0L
          rw [hγL_eq_b, hb0] at hposL
          exact lt_irrefl _ hposL
        rwa [hγL_eq_b]
      have hγL_fin : γL < ⊤ := by
        rwa [hγL_eq_b]
      have h_untop : Tendsto (fun n => (γ n).untopD 0) atTop (𝓝 (γL.untopD 0)) := by
        have h_untop_b : Tendsto (fun n => (γ n).untopD 0) atTop (𝓝 (b.untopD 0)) :=
          (WithTop.tendsto_untopD (0 : ℝ≥0) hb_ne_top).comp hγ_tendsto
        rwa [hγL_eq_b]
      have hpath : Tendsto (fun n => ω.1 ((γ n).untopD 0)) atTop
          (𝓝 (ω.1 (γL.untopD 0))) :=
        (ω.2.tendsto _).comp h_untop
      have hf_cont : Continuous fun y : EuclideanSpace ℝ (Fin d) => (f y : ℝ≥0∞) :=
        ENNReal.continuous_coe.comp f.continuous
      have hf_tendsto : Tendsto
          (fun n => (f (ω.1 ((γ n).untopD 0)) : ℝ≥0∞)) atTop
          (𝓝 (f (ω.1 (γL.untopD 0)) : ℝ≥0∞)) :=
        (hf_cont.tendsto _).comp hpath
      have hF_eq : (fun n => F n ω) =ᶠ[atTop]
          (fun n => (f (ω.1 ((γ n).untopD 0)) : ℝ≥0∞)) := by
        refine Filter.Eventually.of_forall fun n => ?_
        have hmem : ω ∈ A (K n) := ⟨hpos n, hγ_fin n⟩
        simp only [F, Set.indicator_of_mem hmem]
        rfl
      have hFlim_eq : Flim ω = (f (ω.1 (γL.untopD 0)) : ℝ≥0∞) := by
        have hmem : ω ∈ A L := ⟨hγL_pos, hγL_fin⟩
        simp only [Flim, Set.indicator_of_mem hmem]
        rfl
      rw [hFlim_eq]
      exact hf_tendsto.congr' hF_eq.symm
    · obtain ⟨n0, hn0⟩ := not_forall.mp hpos
      have hγn0_zero : γ n0 = 0 := le_antisymm (le_of_not_gt hn0) zero_le
      have hFlim_zero : Flim ω = 0 := by
        have hγL0 : γL = 0 :=
          le_antisymm ((lastExitTime_mono (Set.iInter_subset K n0) ω).trans_eq hγn0_zero) zero_le
        have hnotmem : ω ∉ A L := fun hmem => not_lt_of_ge (le_of_eq hγL0) hmem.1
        simp only [Flim, Set.indicator_of_notMem hnotmem]
      have hev : ∀ᶠ n in atTop, F n ω = 0 := by
        refine eventually_atTop.mpr ⟨n0, fun n hn => ?_⟩
        have hγn_zero : γ n = 0 := le_antisymm ((hγ_anti hn).trans_eq hγn0_zero) zero_le
        have hnotmem : ω ∉ A (K n) := fun hmem =>
          not_lt_of_ge (le_of_eq hγn_zero) hmem.1
        simp only [F, Set.indicator_of_notMem hnotmem]
      rw [hFlim_zero]
      have hconst : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 (0 : ℝ≥0∞)) :=
        tendsto_const_nhds
      exact hconst.congr' (hev.mono fun n hn => hn.symm)
  have hgoal : Tendsto (fun n => ∫⁻ ω, F n ω ∂ν) atTop (𝓝 (∫⁻ ω, Flim ω ∂ν)) :=
    tendsto_lintegral_of_dominated_convergence (fun _ => ((nndist 0 f : ℝ≥0) : ℝ≥0∞))
      hF_meas hbound h_fin hlim_ae
  have hleft : ∀ n, ∫⁻ x, (f x : ℝ≥0∞) ∂equilibriumMeasure Q D (K n) = ∫⁻ ω, F n ω ∂ν :=
    fun n => htest (K n) (hK n) (hK_subset0 n)
  have hright : ∫⁻ x, (f x : ℝ≥0∞) ∂equilibriumMeasure Q D L = ∫⁻ ω, Flim ω ∂ν :=
    htest L hlim (Set.iInter_subset K 0)
  change Tendsto (fun n => ∫⁻ x, (f x : ℝ≥0∞) ∂equilibriumMeasure Q D (K n)) atTop
    (𝓝 (∫⁻ x, (f x : ℝ≥0∞) ∂equilibriumMeasure Q D L))
  simp_rw [hleft]
  rw [hright]
  exact hgoal

end Kallenberg.Internal.PotentialTheory
