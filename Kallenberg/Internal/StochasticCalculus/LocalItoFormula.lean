/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.SemimartingalesBeforeStopping
public import Kallenberg.Internal.StochasticCalculus.IntegralStopping
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralDefinition
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.ItoFormulaChecks
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Order.Cadlag
public import Kallenberg.Internal.StochasticCalculus.CompactExhaustion

/-! # Auxiliary results ([kallenberg2021], 18.19: the local Itô formula)

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.Ito`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

namespace Kallenberg.Internal.StochasticCalculus

attribute [local simp] stoppedProcess_zero_time

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

private lemma exists_announcing_compact_exhaustion [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ} {D : Set (Fin d → ℝ)} (hD : IsOpen D)
    {ζ : Ω → WithTop ℝ≥0} {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : IsAnnouncedBy 𝓕 P ζ σ)
    (hXD : ∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) < ζ ω → X t ω ∈ D)
    (hXσ : ∀ i n, IsContinuousSemimartingale 𝓕 P fun t ω => stoppedProcess X (σ n) t ω i) :
    ∃ θ : ℕ → Ω → WithTop ℝ≥0, IsAnnouncedBy 𝓕 P ζ θ ∧
      (∀ n ω, θ n ω ≤ σ n ω) ∧
      (∀ i n, IsContinuousSemimartingale 𝓕 P fun t ω => stoppedProcess X (θ n) t ω i) ∧
      (∀ᵐ ω ∂P, ∀ n (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ θ n ω → 0 < θ n ω →
        X t ω ∈ compactExhaustion D n) := by
  classical
  let Yn : ℕ → ℝ≥0 → Ω → Fin d → ℝ := fun n => stoppedProcess X (σ n)
  have hYn_cont : ∀ n, ∀ᵐ ω ∂P, Continuous fun t => Yn n t ω := by
    intro n
    filter_upwards [ae_all_iff.2 (fun i => IsContinuousSemimartingale.continuous (hXσ i n))] with ω hω
    exact continuous_pi fun i => hω i
  let N : Set Ω := {ω : Ω | ∃ n, ¬ Continuous fun t => Yn n t ω}
  have hN0 : P N = 0 := by
    have hunion : N = ⋃ n, {ω : Ω | ¬ Continuous fun t => Yn n t ω} := by
      ext ω; simp [N]
    rw [hunion]
    exact measure_iUnion_null fun n => by
      have h := hYn_cont n
      rwa [ae_iff] at h
  have hNmeas : MeasurableSet[𝓕 0] N := h𝓕.measurableSet_of_null 0 N hN0
  let Zn : ℕ → ℝ≥0 → Ω → Fin d → ℝ := fun n t ω i => if ω ∈ N then (0 : ℝ) else Yn n t ω i
  have hZn_adapt : ∀ n, Adapted 𝓕 (Zn n) := by
    intro n t
    have hNt : MeasurableSet[𝓕 t] N :=
      𝓕.mono (show (0 : ℝ≥0) ≤ t from zero_le) N hNmeas
    have hcomp : ∀ i, Measurable[𝓕 t] (fun ω => Zn n t ω i) := by
      intro i
      have hYi : Measurable[𝓕 t] (fun ω => Yn n t ω i) :=
        IsContinuousSemimartingale.adapted (hXσ i n) t
      exact Measurable.ite hNt measurable_const hYi
    exact @measurable_pi_iff Ω (Fin d) (fun _ => ℝ) (𝓕 t) (fun _ => inferInstance)
      (fun ω => Zn n t ω) |>.mpr hcomp
  have hZn_strong : ∀ n, StronglyAdapted 𝓕 (Zn n) := fun n t => (hZn_adapt n t).stronglyMeasurable
  have hZn_pathcont : ∀ n ω, Continuous fun t => Zn n t ω := by
    intro n ω
    by_cases hωN : ω ∈ N
    · have hconst : (fun t => Zn n t ω) = fun _ => (0 : Fin d → ℝ) := by
        funext t i; simp [Zn, hωN]
      rw [hconst]; exact continuous_const
    · have hY : Continuous fun t => Yn n t ω := by
        by_contra h
        exact hωN ⟨n, h⟩
      have hfun : (fun t => Zn n t ω) = fun t => Yn n t ω := by
        funext t i; simp [Zn, hωN]
      rw [hfun]; exact hY
  have hZn_prog : ∀ n, IsStronglyProgressive 𝓕 (Zn n) := fun n =>
    (hZn_strong n).isStronglyProgressive_of_continuous (hZn_pathcont n)
  let η : ℕ → Ω → WithTop ℝ≥0 := fun n =>
    debut {p : ℝ≥0 × Ω | Zn n p.1 p.2 ∉ compactExhaustion D n}
  have hη_stop : ∀ n, IsStoppingTime 𝓕 (η n) := by
    intro n
    refine Kallenberg.Internal.Martingale.isStoppingTime_debut h𝓕 ?_
    intro t
    let g : Set.Iic t × Ω → Fin d → ℝ := fun p => Zn n p.1 p.2
    have hg : StronglyMeasurable[Subtype.instMeasurableSpace.prod (𝓕 t)] g := hZn_prog n t
    have hopen : IsOpen (compactExhaustion D n)ᶜ := (compactExhaustion_compact D n).isClosed.isOpen_compl
    have hB : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 t)]
        {p : Set.Iic t × Ω | g p ∉ compactExhaustion D n} :=
      hopen.measurableSet.preimage hg.measurable
    have hEq : (fun p : Set.Iic t × Ω =>
        ({p : ℝ≥0 × Ω | Zn n p.1 p.2 ∉ compactExhaustion D n}.indicator (fun _ => (1 : ℝ)) (p.1, p.2))) =
        ({p : Set.Iic t × Ω | g p ∉ compactExhaustion D n}).indicator (fun _ => (1 : ℝ)) := by
      funext p; simp [g, Set.indicator]
    rw [hEq]
    exact Measurable.indicator measurable_const hB
  let θ : ℕ → Ω → WithTop ℝ≥0 := fun n ω => min (σ n ω) (η n ω)
  have hθ_stop : ∀ n, IsStoppingTime 𝓕 (θ n) := fun n => (hσ.isStoppingTime n).min (hη_stop n)
  have hNmem : ∀ᵐ ω ∂P, ω ∉ N := by
    rw [ae_iff]
    simpa [N] using hN0
  have hθ_eq : ∀ᵐ ω ∂P, ∀ n, θ n ω =
      min (σ n ω) (debut {p : ℝ≥0 × Ω | X p.1 p.2 ∉ compactExhaustion D n} ω) := by
    filter_upwards [hNmem] with ω hωN n
    have hZnYn : ∀ (t : ℝ≥0), Zn n t ω = Yn n t ω := fun t => by
      funext i; simp [Zn, hωN]
    have hZnX : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ n ω → Zn n t ω = X t ω := by
      intro t ht
      rw [hZnYn t]
      exact stoppedProcess_eq_of_le ht
    have hmem : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ n ω →
        ((t, ω) ∈ {p : ℝ≥0 × Ω | Zn n p.1 p.2 ∉ compactExhaustion D n} ↔
          (t, ω) ∈ {p : ℝ≥0 × Ω | X p.1 p.2 ∉ compactExhaustion D n}) := by
      intro t ht
      simp only [Set.mem_ofPred_eq]
      rw [hZnX t ht]
    exact min_debut_eq_of_eqOn_Iic hmem
  have hθ_ann : IsAnnouncedBy 𝓕 P ζ θ := by
    refine ⟨hθ_stop, ?_, ?_, ?_⟩
    · filter_upwards [hσ.mono, hθ_eq] with ω hσmono hθeq
      refine monotone_nat_of_le_succ fun n => ?_
      rw [hθeq n, hθeq (n+1)]
      have hτmono : debut {p : ℝ≥0 × Ω | X p.1 p.2 ∉ compactExhaustion D n} ω ≤
          debut {p : ℝ≥0 × Ω | X p.1 p.2 ∉ compactExhaustion D (n+1)} ω := by
        rw [debut_eq_firstInf, debut_eq_firstInf]
        apply firstInfSet_mono
        intro t ht
        simp only [Set.mem_ofPred_eq] at ht ⊢
        exact fun hmem => ht (compactExhaustion_mono D n hmem)
      exact min_le_min (hσmono (Nat.le_succ n)) hτmono
    · filter_upwards [hσ.mono, hσ.tendsto, hσ.lt, hθ_eq,
        ae_all_iff.2 (fun n => ae_all_iff.2 (fun i =>
          IsContinuousSemimartingale.continuous (hXσ i n)))] with ω hσmono hσtend hσlt hθeq hXcont
      have hYn_contω : ∀ n, Continuous fun t => Yn n t ω :=
        fun n => continuous_pi fun i => hXcont n i
      by_cases hζ0 : ζ ω = 0
      · have hσn0 : ∀ n, σ n ω = 0 := by
          intro n
          by_contra hne
          have hpos : (0 : WithTop ℝ≥0) < σ n ω := by
            by_contra hnot
            exact hne (le_antisymm (le_of_not_gt hnot) bot_le)
          rw [hζ0] at hσtend
          obtain ⟨k, hk1, hk2⟩ :=
            ((hσtend.eventually (Iio_mem_nhds hpos)).and (eventually_ge_atTop n)).exists
          exact not_lt_of_ge (hσmono hk2) hk1
        have hθ0 : ∀ n, θ n ω = 0 := by
          intro n
          rw [hθeq n]
          simp [hσn0 n]
        rw [hζ0]
        have hfun : (fun n => θ n ω) = fun _ => (0 : WithTop ℝ≥0) := funext hθ0
        rw [hfun]
        exact tendsto_const_nhds
      · have hζpos : (0 : WithTop ℝ≥0) < ζ ω := by
          by_contra hnot
          exact hζ0 (le_antisymm (le_of_not_gt hnot) bot_le)
        refine tendsto_order.2 ⟨?_, ?_⟩
        · intro a' ha'
          cases a' with
          | top => exact absurd ha' (not_lt_of_ge le_top)
          | coe t =>
            obtain ⟨m1, hm1⟩ := (hσtend.eventually (Ioi_mem_nhds ha')).exists
            have hσm1_lt : σ m1 ω < ζ ω := hσlt hζpos m1
            have hσm1_ne : σ m1 ω ≠ ⊤ := by
              intro h
              rw [h] at hσm1_lt
              exact not_lt_of_ge le_top hσm1_lt
            let s_m : ℝ≥0 := (σ m1 ω).untop hσm1_ne
            have hσm1_eq : ((s_m : ℝ≥0) : WithTop ℝ≥0) = σ m1 ω :=
              WithTop.coe_untop (σ m1 ω) hσm1_ne
            have ht_lt_sm : t < s_m := by
              rw [← WithTop.coe_lt_coe, hσm1_eq]
              exact hm1
            let C : Set (Fin d → ℝ) := (fun s => Yn m1 s ω) '' Set.Icc 0 t
            have hCcompact : IsCompact C := isCompact_Icc.image (hYn_contω m1)
            have hCD : C ⊆ D := by
              rintro y ⟨s, hs, rfl⟩
              have hs_le_t : s ≤ t := hs.2
              have hs_le_sm : s ≤ s_m := hs_le_t.trans ht_lt_sm.le
              have hs_le_sigma : (s : WithTop ℝ≥0) ≤ σ m1 ω := by
                rw [← hσm1_eq]
                exact WithTop.coe_le_coe.mpr hs_le_sm
              change (stoppedProcess X (σ m1)) s ω ∈ D
              rw [stoppedProcess_eq_of_le hs_le_sigma]
              exact hXD ω s (((WithTop.coe_le_coe.mpr hs_le_t).trans_lt hm1).trans hσm1_lt)
            obtain ⟨N₁, hCN₁⟩ := compact_subset_compactExhaustion hD hCcompact hCD
            have hCN₁_ev : ∀ᶠ s in 𝓝 t, Yn m1 s ω ∈ interior (compactExhaustion D N₁) := by
              have hmem_t : Yn m1 t ω ∈ interior (compactExhaustion D N₁) :=
                hCN₁ ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩
              exact (hYn_contω m1).continuousAt.eventually (isOpen_interior.mem_nhds hmem_t)
            obtain ⟨ε, hεpos, hεsub⟩ := Metric.mem_nhds_iff.mp hCN₁_ev
            let δ_nn : ℝ≥0 := min (Real.toNNReal (ε / 2)) ((s_m - t) / 2)
            have hδ_nn_pos : 0 < δ_nn := by
              refine lt_min ?_ ?_
              · exact Real.toNNReal_pos.mpr (by positivity)
              · exact half_pos (tsub_pos_of_lt ht_lt_sm)
            have hδ_lt_ε : (δ_nn : ℝ) < ε := by
              have hle : (δ_nn : ℝ) ≤ (Real.toNNReal (ε / 2) : ℝ) := by
                exact_mod_cast min_le_left _ _
              have hto : (Real.toNNReal (ε / 2) : ℝ) = ε / 2 :=
                Real.coe_toNNReal _ (by linarith)
              linarith
            have ht_add_δ_lt : t + δ_nn < s_m := by
              have hle : δ_nn ≤ (s_m - t) / 2 := min_le_right _ _
              have hlt_half : δ_nn < s_m - t :=
                lt_of_le_of_lt hle (half_lt_self (tsub_pos_of_lt ht_lt_sm))
              have h1 : δ_nn + t < (s_m - t) + t := add_lt_add_left hlt_half t
              rw [tsub_add_cancel_of_le ht_lt_sm.le] at h1
              rwa [add_comm t δ_nn]
            have hXmem : ∀ s : ℝ≥0, s ≤ t + δ_nn →
                X s ω ∈ compactExhaustion D N₁ := by
              intro s hs
              have hs_lt_sm : s < s_m := lt_of_le_of_lt hs ht_add_δ_lt
              have hs_le_sigma : (s : WithTop ℝ≥0) ≤ σ m1 ω := by
                rw [← hσm1_eq]
                exact WithTop.coe_le_coe.mpr hs_lt_sm.le
              have hXeq : X s ω = Yn m1 s ω := (stoppedProcess_eq_of_le hs_le_sigma).symm
              rw [hXeq]
              by_cases hst : s ≤ t
              · have hsC : s ∈ Set.Icc 0 t := ⟨zero_le, hst⟩
                exact interior_subset (hCN₁ ⟨s, hsC, rfl⟩)
              · have hts : t < s := lt_of_not_ge hst
                have hs_ball : s ∈ Metric.ball t ε := by
                  rw [Metric.mem_ball]
                  have hdist : dist s t = |(s : ℝ) - (t : ℝ)| := by
                    rw [← Real.dist_eq]
                    rfl
                  rw [hdist, abs_of_pos (sub_pos.mpr (by exact_mod_cast hts))]
                  have hsR : (s : ℝ) ≤ (t : ℝ) + (δ_nn : ℝ) := by exact_mod_cast hs
                  linarith
                exact interior_subset (hεsub hs_ball)
            have hdebut_N₁ : ((t : ℝ≥0) : WithTop ℝ≥0) <
                debut {p : ℝ≥0 × Ω | X p.1 p.2 ∉ compactExhaustion D N₁} ω := by
              have hle : ((t + δ_nn : ℝ≥0) : WithTop ℝ≥0) ≤
                  debut {p : ℝ≥0 × Ω | X p.1 p.2 ∉ compactExhaustion D N₁} ω := by
                rw [debut_eq_firstInf, coe_le_firstInfSet_iff]
                intro s hs
                by_cases hle_s : s ≤ t + δ_nn
                · exact absurd (hXmem s hle_s) hs
                · exact le_of_lt (lt_of_not_ge hle_s)
              have hlt : ((t : ℝ≥0) : WithTop ℝ≥0) < ((t + δ_nn : ℝ≥0) : WithTop ℝ≥0) :=
                WithTop.coe_lt_coe.mpr (lt_add_of_pos_right t hδ_nn_pos)
              exact hlt.trans_le hle
            filter_upwards [eventually_ge_atTop (max m1 N₁)] with n hn
            have hdebut_le : debut {p : ℝ≥0 × Ω | X p.1 p.2 ∉ compactExhaustion D N₁} ω ≤
                debut {p : ℝ≥0 × Ω | X p.1 p.2 ∉ compactExhaustion D n} ω := by
              rw [debut_eq_firstInf, debut_eq_firstInf]
              apply firstInfSet_mono
              intro s hs
              simp only [Set.mem_ofPred_eq] at hs ⊢
              exact fun hmem => hs (compactExhaustion_mono_le D
                (le_trans (le_max_right _ _) hn) hmem)
            have hτ_gt : ((t : ℝ≥0) : WithTop ℝ≥0) <
                debut {p : ℝ≥0 × Ω | X p.1 p.2 ∉ compactExhaustion D n} ω :=
              hdebut_N₁.trans_le hdebut_le
            have hσ_gt : ((t : ℝ≥0) : WithTop ℝ≥0) < σ n ω :=
              hm1.trans_le (hσmono (le_trans (le_max_left _ _) hn))
            rw [hθeq n]
            exact lt_min_iff.mpr ⟨hσ_gt, hτ_gt⟩
        · intro a' ha'
          refine Filter.Eventually.of_forall fun n => ?_
          rw [hθeq n]
          exact lt_of_le_of_lt (min_le_left _ _) ((hσlt hζpos n).trans ha')
    · filter_upwards [hσ.lt, hθ_eq] with ω hσlt hθeq hpos n
      rw [hθeq n]
      exact lt_of_le_of_lt (min_le_left _ _) (hσlt hpos n)
  have hθ_le_sigma : ∀ n ω, θ n ω ≤ σ n ω := fun n ω => min_le_left _ _
  have hθ_sm : ∀ i n, IsContinuousSemimartingale 𝓕 P fun t ω => stoppedProcess X (θ n) t ω i := by
    intro i n
    obtain ⟨M, A, hdec⟩ := hXσ i n
    have hdec' := IsContinuousSemimartingaleDecomposition.stoppedProcess h𝓕 hdec (hθ_stop n)
    have h1 : (fun t ω => stoppedProcess X (σ n) t ω i) =
        stoppedProcess (fun t ω => X t ω i) (σ n) := rfl
    rw [h1, stoppedProcess_stoppedProcess_of_le_right (hθ_le_sigma n)] at hdec'
    exact ⟨stoppedProcess M (θ n), stoppedProcess A (θ n), hdec'⟩
  have hθ_in_K : ∀ᵐ ω ∂P, ∀ n (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ θ n ω → 0 < θ n ω →
      X t ω ∈ compactExhaustion D n := by
    filter_upwards [hNmem, hθ_eq,
      ae_all_iff.2 (fun n => ae_all_iff.2 (fun i =>
        IsContinuousSemimartingale.continuous (hXσ i n)))] with ω hωN hθeq hXcont n t ht hθpos
    have hYn_contω : Continuous fun s => Yn n s ω := continuous_pi fun i => hXcont n i
    let τ : WithTop ℝ≥0 := debut {p : ℝ≥0 × Ω | X p.1 p.2 ∉ compactExhaustion D n} ω
    have hθ_le_τ : θ n ω ≤ τ := by
      rw [hθeq n]; exact min_le_right _ _
    have hθ_le_σ : θ n ω ≤ σ n ω := by
      rw [hθeq n]; exact min_le_left _ _
    rcases lt_or_eq_of_le (ht.trans hθ_le_τ) with htτ | htτ
    · by_contra hnot
      have hτle : τ ≤ (t : WithTop ℝ≥0) := debut_le_coe (show (t, ω) ∈
        {p : ℝ≥0 × Ω | X p.1 p.2 ∉ compactExhaustion D n} from hnot)
      exact not_lt_of_ge hτle htτ
    · have hθ_eq_t : θ n ω = (t : WithTop ℝ≥0) :=
        le_antisymm (by rwa [← htτ] at hθ_le_τ) ht
      have ht_pos : 0 < t := by
        have : (0 : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := by rwa [hθ_eq_t] at hθpos
        exact WithTop.coe_lt_coe.mp this
      have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht_pos⟩
      have hmem_ev : ∀ᶠ s in 𝓝[<] t, Yn n s ω ∈ compactExhaustion D n := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hst : s < t := hs
        have hs_lt_τ : (s : WithTop ℝ≥0) < τ := by
          rw [← htτ]
          exact WithTop.coe_lt_coe.mpr hst
        have hs_mem : X s ω ∈ compactExhaustion D n := by
          by_contra hnot
          have hmem : (s, ω) ∈ {p : ℝ≥0 × Ω | X p.1 p.2 ∉ compactExhaustion D n} := hnot
          have hτle : τ ≤ (s : WithTop ℝ≥0) := debut_le_coe hmem
          exact not_lt_of_ge hτle hs_lt_τ
        have hs_le_σ : (s : WithTop ℝ≥0) ≤ σ n ω := by
          have hs_lt_t : (s : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := WithTop.coe_lt_coe.mpr hst
          exact (hs_lt_t.le.trans ht).trans hθ_le_σ
        change (stoppedProcess X (σ n)) s ω ∈ compactExhaustion D n
        rw [stoppedProcess_eq_of_le hs_le_σ]
        exact hs_mem
      have hYmem : Yn n t ω ∈ compactExhaustion D n :=
        @IsClosed.mem_of_tendsto (Fin d → ℝ) _ ℝ≥0 (Yn n t ω) (compactExhaustion D n)
          (fun s => Yn n s ω) (𝓝[<] t) hne (compactExhaustion_compact D n).isClosed
          ((hYn_contω.continuousAt).tendsto.mono_left nhdsWithin_le_nhds) hmem_ev
      have ht_le_σ : (t : WithTop ℝ≥0) ≤ σ n ω := ht.trans hθ_le_σ
      change (stoppedProcess X (σ n)) t ω ∈ compactExhaustion D n at hYmem
      rw [stoppedProcess_eq_of_le ht_le_σ] at hYmem
      exact hYmem
  exact ⟨θ, hθ_ann, hθ_le_sigma, hθ_sm, hθ_in_K⟩

private lemma continuous_and_locallyBoundedVariation_of_isSemimartingaleCovariation
    {X Y C : ℝ≥0 → Ω → ℝ} (h : IsSemimartingaleCovariation 𝓕 P X Y C) :
    (∀ᵐ ω ∂P, Continuous fun t => C t ω) ∧ HasLocallyFiniteVariation P C := by
  obtain ⟨M, A, N, B, -, -, hCov⟩ := h
  exact ⟨hCov.continuous, hCov.hasLocallyFiniteVariation⟩

section LocalIto

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 400000 in
-- The proof elaborates the compact exhaustion, the stopped semi-martingale integrals and Itô's formula for each stage.
/-- [kallenberg2021], Corollary 18.19: let `D` be an open set of `ℝ^d`, `X` a continuous
semi-martingale on `[0, ζ_D)` and `f` of class `C²` on `D`. Then the integrals
`I i = ∂_i f (X) · X^i` and the covariations `C i j = [X^i, X^j]` exist on `[0, ζ_D)`, and Itô's
formula (9) holds almost surely, at all times `t < ζ_D` together. In the last sum the path of
`C i j` is stopped at `t`, since its variation may be infinite on `[0, ζ_D)`. The set `D` need not
be connected, and `X_0` need not be in `D`. -/
theorem local_ito_formula (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hX : ∀ i, IsContinuousSemimartingaleBefore 𝓕 P (firstExitTime X D) fun t ω ↦ X t ω i)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ 2 f D) :
    (∀ i, ∃ J : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegralBefore 𝓕 P (firstExitTime X D) (fun t ω ↦ X t ω i)
      (fun t ω ↦ partialDeriv i f (X t ω)) J) ∧
      (∀ i j, ∃ Q : ℝ≥0 → Ω → ℝ, IsSemimartingaleCovariationBefore 𝓕 P (firstExitTime X D) (fun t ω ↦ X t ω i)
        (fun t ω ↦ X t ω j) Q) ∧
      ∀ (I : Fin d → ℝ≥0 → Ω → ℝ) (C : Fin d → Fin d → ℝ≥0 → Ω → ℝ),
        (∀ i, IsSemimartingaleIntegralBefore 𝓕 P (firstExitTime X D) (fun t ω ↦ X t ω i)
          (fun t ω ↦ partialDeriv i f (X t ω)) (I i)) →
        (∀ i j, IsSemimartingaleCovariationBefore 𝓕 P (firstExitTime X D) (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (C i j)) →
          ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t < firstExitTime X D ω → f (X t ω) = f (X 0 ω) + ∑ i, I i t ω +
            1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ partialDeriv i (partialDeriv j f) (X s ω))
              (fun s ω ↦ C i j (min s t) ω) t ω := by
  classical
  by_cases hd : d = 0
  · subst d
    refine ⟨?_, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro I C hI hC
      filter_upwards with ω t ht
      have hXeq : X t ω = X 0 ω := Subsingleton.elim _ _
      rw [hXeq]
      simp
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    let i0 : Fin d := ⟨0, hdpos⟩
    let ζ : Ω → WithTop ℝ≥0 := firstExitTime X D
    obtain ⟨σ, hσ, -⟩ := hX i0
    have hXσ : ∀ i n, IsContinuousSemimartingale 𝓕 P fun t ω => stoppedProcess X (σ n) t ω i := by
      intro i n
      exact (isContinuousSemimartingaleBefore_iff h𝓕 hσ (fun t ω => X t ω i)).1 (hX i) n
    have hXD : ∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) < ζ ω → X t ω ∈ D :=
      fun ω t ht => firstExitTime_mem_of_lt ht
    obtain ⟨θ, hθ_ann, hθ_le_sigma, hθ_sm, hθ_in_K⟩ :=
      exists_announcing_compact_exhaustion h𝓕 hD hσ hXD hXσ
    have hKsubD : ∀ n, compactExhaustion D n ⊆ D := compactExhaustion_subset
    choose fn hfn_diff hfn_eqOn hfn_nhds using fun n =>
      exists_contDiff_eqOn_nhds_compact hD hf (compactExhaustion_compact D n) (hKsubD n)
    let Xi : Fin d → ℝ≥0 → Ω → ℝ := fun i t ω => X t ω i
    let Xθ : ℕ → ℝ≥0 → Ω → Fin d → ℝ := fun n => stoppedProcess X (θ n)
    let Xiθ : Fin d → ℕ → ℝ≥0 → Ω → ℝ := fun i n => stoppedProcess (Xi i) (θ n)
    have hXiθ_sm : ∀ i n, IsContinuousSemimartingale 𝓕 P (Xiθ i n) := by
      intro i n
      exact hθ_sm i n
    let V : Fin d → ℝ≥0 → Ω → ℝ := fun i t ω => partialDeriv i f (X t ω)
    let Vn : Fin d → ℕ → ℝ≥0 → Ω → ℝ := fun i n t ω => partialDeriv i (fn n) (Xθ n t ω)
    have hXn_adapt : ∀ n, Adapted 𝓕 (Xθ n) := by
      intro n t
      have hcomp : ∀ i, Measurable[𝓕 t] (fun ω => Xθ n t ω i) := fun i =>
        IsContinuousSemimartingale.adapted (hθ_sm i n) t
      exact @measurable_pi_iff Ω (Fin d) (fun _ => ℝ) (𝓕 t) (fun _ => inferInstance)
        (fun ω => Xθ n t ω) |>.mpr hcomp
    have hpartial_cont : ∀ i n, Continuous (partialDeriv i (fn n)) := by
      intro i n
      exact continuous_partialDeriv i ((hfn_diff n).of_le (by norm_num))
    have hθ_nhds_mono : ∀ᵐ ω ∂P, Monotone fun n => θ n ω := hθ_ann.mono
    have hJn_exist : ∀ i n, ∃ J : ℝ≥0 → Ω → ℝ,
        IsSemimartingaleIntegral 𝓕 P (Xiθ i n) (Vn i n) J ∧
        IsSemimartingaleIntegral 𝓕 P (Xiθ i n) (V i) J := by
      intro i n
      have hVn_adapt : Adapted 𝓕 (Vn i n) := by
        intro t
        exact (hpartial_cont i n).measurable.comp (hXn_adapt n t)
      have hVn_cont : ∀ᵐ ω ∂P, Continuous fun t => Vn i n t ω := by
        filter_upwards [ae_all_iff.2 (fun j => IsContinuousSemimartingale.continuous (hθ_sm j n))] with ω hω
        exact (hpartial_cont i n).comp (continuous_pi fun j => hω j)
      obtain ⟨J, hJVn⟩ := (exists_isSemimartingaleIntegral_of_continuous h𝓕 (hXiθ_sm i n) hVn_adapt).2 hVn_cont
      obtain ⟨M0, A0, hdec0⟩ := hXσ i n
      have hdec := IsContinuousSemimartingaleDecomposition.stoppedProcess h𝓕 hdec0 (hθ_ann.isStoppingTime n)
      have hstopXi : stoppedProcess (stoppedProcess (Xi i) (σ n)) (θ n) = Xiθ i n := by
        simpa [Xiθ, Xi] using stoppedProcess_stoppedProcess_of_le_right (u := Xi i)
          (τ := σ n) (σ := θ n) (hθ_le_sigma n)
      have h1 : (fun t ω => stoppedProcess X (σ n) t ω i) = stoppedProcess (Xi i) (σ n) := rfl
      rw [h1, hstopXi] at hdec
      have hsupp := ae_mem_Ioc_of_integratorMeasure_stoppedProcess h𝓕
        hdec0.isContinuousLocalMartingale hdec0.continuous_variation hdec0.hasLocallyFiniteVariation
        (hθ_ann.isStoppingTime n)
      have hJV : IsSemimartingaleIntegral 𝓕 P (Xiθ i n) (V i) J := by
        refine IsSemimartingaleIntegral.congr_ae h𝓕 hdec hJVn ?_
        filter_upwards [hsupp, hθ_in_K] with ω hsuppω hKω
        filter_upwards [hsuppω] with s hs
        rcases hs with ⟨hs_pos, hs_le⟩
        have hθpos : 0 < θ n ω :=
          lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hs_pos) hs_le
        have hXeq : Xθ n s ω = X s ω := stoppedProcess_eq_of_le hs_le
        have hKmem : X s ω ∈ compactExhaustion D n := hKω n s hs_le hθpos
        have hpd : partialDeriv i (fn n) (Xθ n s ω) = partialDeriv i f (X s ω) := by
          rw [hXeq]
          exact partialDeriv_eq_of_eventuallyEq i
            (eventually_nhdsSet_iff_forall.mp (hfn_nhds n) (X s ω) hKmem)
        exact hpd
      exact ⟨J, hJVn, hJV⟩
    choose J hJnVn hJnV using hJn_exist
    have hJ_stop_idem : ∀ i n, stoppedProcess (Xiθ i n) (θ n) = Xiθ i n := by
      intro i n
      simp [Xiθ]
    have hJcons : ∀ i n, Indistinguishable P (stoppedProcess (J i n) (θ n))
        (stoppedProcess (J i (n+1)) (θ n)) := by
      intro i n
      have h1 := IsSemimartingaleIntegral.stoppedProcess h𝓕 (hJnV i n) (hθ_ann.isStoppingTime n)
      rw [hJ_stop_idem i n] at h1
      have h2a := IsSemimartingaleIntegral.stoppedProcess h𝓕 (hJnV i (n+1)) (hθ_ann.isStoppingTime n)
      have hXind : Indistinguishable P (stoppedProcess (Xiθ i (n+1)) (θ n)) (Xiθ i n) := by
        simpa [Xiθ] using stoppedProcess_stoppedProcess_of_ae_le (P := P) (u := Xi i)
          (τ := θ n) (σ := θ (n+1)) (hθ_nhds_mono.mono fun ω hω => hω (Nat.le_succ n))
      have h2 := IsSemimartingaleIntegral.congr h𝓕 h2a hXind (Indistinguishable.refl P _)
      exact isSemimartingaleIntegral_unique h𝓕 h1 h2
    have hJ_exist : ∀ i, ∃ J' : ℝ≥0 → Ω → ℝ,
        IsSemimartingaleIntegralBefore 𝓕 P ζ (Xi i) (V i) J' ∧
        (∀ᵐ ω ∂P, ∀ n (s : ℝ≥0), (s : WithTop ℝ≥0) ≤ θ n ω → J' s ω = J i n s ω) := by
      intro i
      obtain ⟨J', hJ'stop, hJ'eq⟩ := exists_glue_before (P := P) (θ := θ) hθ_nhds_mono (hJcons i)
      refine ⟨J', ?_, hJ'eq⟩
      refine ⟨θ, hθ_ann, fun n => ?_⟩
      have h1 := IsSemimartingaleIntegral.stoppedProcess h𝓕 (hJnV i n) (hθ_ann.isStoppingTime n)
      rw [hJ_stop_idem i n] at h1
      exact IsSemimartingaleIntegral.congr h𝓕 h1 (Indistinguishable.refl P _)
        (hJ'stop n).symm
    choose Qn hQn using fun (i : Fin d) (j : Fin d) (n : ℕ) =>
      (exists_isSemimartingaleCovariation_and_unique h𝓕 (hXiθ_sm i n) (hXiθ_sm j n)).1
    have hQ_exist : ∀ i j, ∃ Q' : ℝ≥0 → Ω → ℝ,
        IsSemimartingaleCovariationBefore 𝓕 P ζ (Xi i) (Xi j) Q' ∧
        (∀ᵐ ω ∂P, ∀ n (s : ℝ≥0), (s : WithTop ℝ≥0) ≤ θ n ω → Q' s ω = Qn i j n s ω) := by
      intro i j
      have hQcons : ∀ n, Indistinguishable P (stoppedProcess (Qn i j n) (θ n))
          (stoppedProcess (Qn i j (n+1)) (θ n)) := by
        intro n
        have h1a := IsSemimartingaleCovariation.stoppedProcess h𝓕 (hQn i j n) (hθ_ann.isStoppingTime n)
        have h1 : IsSemimartingaleCovariation 𝓕 P (Xiθ i n) (Xiθ j n) (stoppedProcess (Qn i j n) (θ n)) := by
          refine isSemimartingaleCovariation_congr h𝓕 h1a ?_ ?_ (Indistinguishable.refl P _)
          · rw [hJ_stop_idem i n]
          · rw [hJ_stop_idem j n]
        have h2a := IsSemimartingaleCovariation.stoppedProcess h𝓕 (hQn i j (n+1)) (hθ_ann.isStoppingTime n)
        have hXind_i : Indistinguishable P (stoppedProcess (Xiθ i (n+1)) (θ n)) (Xiθ i n) := by
          simpa [Xiθ] using stoppedProcess_stoppedProcess_of_ae_le (P := P) (u := Xi i)
            (τ := θ n) (σ := θ (n+1)) (hθ_nhds_mono.mono fun ω hω => hω (Nat.le_succ n))
        have hXind_j : Indistinguishable P (stoppedProcess (Xiθ j (n+1)) (θ n)) (Xiθ j n) := by
          simpa [Xiθ] using stoppedProcess_stoppedProcess_of_ae_le (P := P) (u := Xi j)
            (τ := θ n) (σ := θ (n+1)) (hθ_nhds_mono.mono fun ω hω => hω (Nat.le_succ n))
        have h2 := isSemimartingaleCovariation_congr h𝓕 h2a hXind_i hXind_j (Indistinguishable.refl P _)
        exact (exists_isSemimartingaleCovariation_and_unique h𝓕 (hXiθ_sm i n) (hXiθ_sm j n)).2 _ _ h1 h2
      obtain ⟨Q', hQ'stop, hQ'eq⟩ := exists_glue_before (P := P) (θ := θ) hθ_nhds_mono hQcons
      refine ⟨Q', ?_, hQ'eq⟩
      refine ⟨θ, hθ_ann, fun n => ?_⟩
      have h1a := IsSemimartingaleCovariation.stoppedProcess h𝓕 (hQn i j n) (hθ_ann.isStoppingTime n)
      have h1 : IsSemimartingaleCovariation 𝓕 P (Xiθ i n) (Xiθ j n) (stoppedProcess (Qn i j n) (θ n)) := by
        refine isSemimartingaleCovariation_congr h𝓕 h1a ?_ ?_ (Indistinguishable.refl P _)
        · rw [hJ_stop_idem i n]
        · rw [hJ_stop_idem j n]
      exact isSemimartingaleCovariation_congr h𝓕 h1 (Indistinguishable.refl P _)
        (Indistinguishable.refl P _) (hQ'stop n).symm
    -- Now the formula
    have hformula_aux : ∀ (I : Fin d → ℝ≥0 → Ω → ℝ) (C : Fin d → Fin d → ℝ≥0 → Ω → ℝ),
        (∀ i, IsSemimartingaleIntegralBefore 𝓕 P ζ (Xi i) (V i) (I i)) →
        (∀ i j, IsSemimartingaleCovariationBefore 𝓕 P ζ (Xi i) (Xi j) (C i j)) →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t < ζ ω → f (X t ω) = f (X 0 ω) + ∑ i, I i t ω +
          1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω => partialDeriv i (partialDeriv j f) (X s ω))
            (fun s ω => C i j (min s t) ω) t ω := by
      intro I C hI hC
      choose Jb hJb_before hJb_eq using hJ_exist
      choose Qb hQb_before hQb_eq using hQ_exist
      have hIeq : ∀ᵐ ω ∂P, ∀ i, ∀ t : ℝ≥0, t < ζ ω → I i t ω = Jb i t ω := by
        rw [ae_all_iff]
        intro i
        exact (before_unique h𝓕 (ζ := ζ) (X := Xi i) (Y := Xi i) (V := V i)
          (C := fun _ _ => 0) (C' := fun _ _ => 0) (I := I i) (I' := Jb i)).2
          (hI i) (hJb_before i)
      have hCeq : ∀ᵐ ω ∂P, ∀ i j, ∀ t : ℝ≥0, t < ζ ω → C i j t ω = Qb i j t ω := by
        rw [ae_all_iff]
        intro i
        rw [ae_all_iff]
        intro j
        exact (before_unique h𝓕 (ζ := ζ) (X := Xi i) (Y := Xi j) (V := V i)
          (C := C i j) (C' := Qb i j) (I := fun _ _ => 0) (I' := fun _ _ => 0)).1
          (hC i j) (hQb_before i j)
      have hito_n : ∀ n, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
          fn n (Xθ n t ω) = fn n (Xθ n 0 ω) + ∑ i, J i n t ω +
            1 / 2 * ∑ i, ∑ j, finiteVariationIntegral
              (fun s ω => partialDeriv i (partialDeriv j (fn n)) (Xθ n s ω)) (Qn i j n) t ω := by
        intro n
        have hvec : IsVectorContinuousSemimartingale 𝓕 P (Xθ n) := fun i => hXiθ_sm i n
        simpa only [Indistinguishable] using
          ito_formula h𝓕 hvec (hfn_diff n) (fun i => hJnVn i n) (fun i j => hQn i j n)
      have hQcv : ∀ᵐ ω ∂P, ∀ n i j, Continuous (fun t => Qn i j n t ω) ∧
          LocallyBoundedVariationOn (fun t => Qn i j n t ω) Set.univ := by
        rw [ae_all_iff]
        intro n
        rw [ae_all_iff]
        intro i
        rw [ae_all_iff]
        intro j
        have h := continuous_and_locallyBoundedVariation_of_isSemimartingaleCovariation (hQn i j n)
        filter_upwards [h.1, h.2] with ω hcont hvar
        exact ⟨hcont, hvar⟩
      filter_upwards [ae_all_iff.2 hito_n, hθ_ann.tendsto, hIeq, hCeq, hθ_in_K,
        ae_all_iff.2 (fun i => hJb_eq i),
        ae_all_iff.2 (fun i => ae_all_iff.2 (fun j => hQb_eq i j)), hQcv]
        with ω hitoω hθtend hIω hCω hKω hJbω hQbω hQcvω
      intro t htζ
      obtain ⟨n, htn⟩ := (hθtend.eventually (Ioi_mem_nhds htζ)).exists
      have hθpos : 0 < θ n ω :=
        lt_of_le_of_lt (bot_le : (0 : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)) htn
      have htn_le : (t : WithTop ℝ≥0) ≤ θ n ω := htn.le
      have hX_eq : Xθ n t ω = X t ω := stoppedProcess_eq_of_le htn_le
      have hX0_eq : Xθ n 0 ω = X 0 ω := by simp only [Xθ, stoppedProcess_zero_time]
      have hKt : X t ω ∈ compactExhaustion D n := hKω n t htn_le hθpos
      have hK0 : X 0 ω ∈ compactExhaustion D n := hKω n 0 hθpos.le hθpos
      have hfn_t : fn n (Xθ n t ω) = f (X t ω) := by
        rw [hX_eq]
        exact (hfn_nhds n).self_of_nhdsSet (X t ω) hKt
      have hfn_0 : fn n (Xθ n 0 ω) = f (X 0 ω) := by
        rw [hX0_eq]
        exact (hfn_nhds n).self_of_nhdsSet (X 0 ω) hK0
      have hsumI : ∑ i, J i n t ω = ∑ i, I i t ω := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact ((hIω i t htζ).trans (hJbω i n t htn_le)).symm
      have hsumC : ∀ i j, finiteVariationIntegral
            (fun s ω => partialDeriv i (partialDeriv j (fn n)) (Xθ n s ω)) (Qn i j n) t ω =
          finiteVariationIntegral (fun s ω => partialDeriv i (partialDeriv j f) (X s ω))
            (fun s ω => C i j (min s t) ω) t ω := by
        intro i j
        let vn : ℝ≥0 → ℝ := fun s => partialDeriv i (partialDeriv j (fn n)) (Xθ n s ω)
        let v : ℝ≥0 → ℝ := fun s => partialDeriv i (partialDeriv j f) (X s ω)
        let q : ℝ≥0 → ℝ := fun s => Qn i j n s ω
        let cpath : ℝ≥0 → ℝ := fun s => C i j (min s t) ω
        have hcpath : cpath = fun s => q (min s t) := by
          funext s
          simp only [cpath, q]
          have hmin_le : (min s t : ℝ≥0) ≤ t := min_le_right s t
          have hmin_lt_ζ : (min s t : WithTop ℝ≥0) < ζ ω :=
            (WithTop.coe_le_coe.mpr hmin_le).trans_lt htζ
          have hmin_le_θ : (min s t : WithTop ℝ≥0) ≤ θ n ω :=
            (WithTop.coe_le_coe.mpr hmin_le).trans htn_le
          rw [hCω i j (min s t) hmin_lt_ζ, hQbω i j n (min s t) hmin_le_θ]
        have hVeq : ∀ s : ℝ≥0, 0 < s → s ≤ t → vn s = v s := by
          intro s hs_pos hs_le_t
          have hs_le_t' : (s : WithTop ℝ≥0) ≤ θ n ω :=
            (WithTop.coe_le_coe.mpr hs_le_t).trans htn_le
          have hs_θpos : 0 < θ n ω :=
            lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hs_pos) hs_le_t'
          have hKs : X s ω ∈ compactExhaustion D n := hKω n s hs_le_t' hs_θpos
          have hXs_eq : Xθ n s ω = X s ω := stoppedProcess_eq_of_le hs_le_t'
          have hpd : partialDeriv i (partialDeriv j (fn n)) (Xθ n s ω) =
              partialDeriv i (partialDeriv j f) (X s ω) := by
            rw [hXs_eq]
            exact partialDeriv_partialDeriv_eq_of_eventuallyEq i j (hfn_nhds n) hKs
          exact hpd
        have hqcv : Continuous q ∧ LocallyBoundedVariationOn q Set.univ := hQcvω n i j
        have hq_rc : IsRightContinuous q := hqcv.1.isRightContinuous
        calc
          finiteVariationIntegral (fun s ω => partialDeriv i (partialDeriv j (fn n)) (Xθ n s ω))
              (Qn i j n) t ω = pathIntegral vn q t := rfl
          _ = pathIntegral vn (fun s => q (min s t)) t := by
                rw [pathIntegral_stop hqcv.2 hq_rc vn t t, min_self]
          _ = pathIntegral vn cpath t := by rw [hcpath]
          _ = pathIntegral v cpath t := pathIntegral_congr cpath hVeq
          _ = finiteVariationIntegral (fun s ω => partialDeriv i (partialDeriv j f) (X s ω))
                (fun s ω => C i j (min s t) ω) t ω := rfl
      have hdouble : (∑ i, ∑ j, finiteVariationIntegral
            (fun s ω => partialDeriv i (partialDeriv j (fn n)) (Xθ n s ω)) (Qn i j n) t ω) =
          ∑ i, ∑ j, finiteVariationIntegral (fun s ω => partialDeriv i (partialDeriv j f) (X s ω))
            (fun s ω => C i j (min s t) ω) t ω := by
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsumC i j
      rw [← hfn_t, ← hfn_0, hitoω n t, hsumI, hdouble]
    have hJ_plain : ∀ i, ∃ J : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegralBefore 𝓕 P ζ (Xi i) (V i) J := by
      intro i
      obtain ⟨J', hJ', -⟩ := hJ_exist i
      exact ⟨J', hJ'⟩
    have hQ_plain : ∀ i j, ∃ Q : ℝ≥0 → Ω → ℝ, IsSemimartingaleCovariationBefore 𝓕 P ζ (Xi i) (Xi j) Q := by
      intro i j
      obtain ⟨Q', hQ', -⟩ := hQ_exist i j
      exact ⟨Q', hQ'⟩
    refine ⟨hJ_plain, hQ_plain, fun I C hI hC => hformula_aux I C hI hC⟩

end LocalIto

end Kallenberg.Internal.StochasticCalculus
