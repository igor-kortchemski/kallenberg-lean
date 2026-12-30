/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.MartingaleHilbertSpace
public import Kallenberg.Internal.Semimartingales.PredictableCovariationAlgebra
public import Kallenberg.Internal.Semimartingales.SignedCompensatorTheory
public import Kallenberg.Internal.BrownianCalculus.StoppedProcess
public import Kallenberg.Internal.Semimartingales.LocalL2Martingales
public import Kallenberg.Internal.Semimartingales.LocalMartingales
public import Kallenberg.Internal.Semimartingales.ElementaryInequalities
public import Kallenberg.Internal.BrownianCalculus.TerminalCompensator

/-! # Small ⟨M⟩ implies a small supremum of M

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.PredictableCovariation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-! ### Elementary auxiliary lemmas -/

/-- The square of a supremum in `ℝ≥0∞` is the supremum of the squares. -/
private lemma iSup_sq_eq_iSup_sq {ι : Type*} [LinearOrder ι] {a : ι → ℝ≥0∞} :
    (⨆ i, a i) ^ 2 = ⨆ i, (a i) ^ 2 :=
  ENNReal.iSup_pow_of_ne_zero (by norm_num) a

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- An inequality between real integrals of a square and a nonnegative function gives the same
inequality between the corresponding lower Lebesgue integrals. -/
private lemma lintegral_ofReal_sq_eq_ofReal {X Q : Ω → ℝ} (hX : Integrable (fun ω => X ω ^ 2) P)
    (hQ : Integrable Q P) (hQnn : 0 ≤ᵐ[P] Q) (hint : ∫ ω, X ω ^ 2 ∂P = ∫ ω, Q ω ∂P) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P = ∫⁻ ω, ENNReal.ofReal (Q ω) ∂P := by
  rw [← ofReal_integral_eq_lintegral_ofReal hX (.of_forall fun ω => sq_nonneg (X ω)),
    ← ofReal_integral_eq_lintegral_ofReal hQ hQnn, hint]

/-- If `F` has finite integral of its square, then `(F.toReal)^2 + c` is integrable. -/
private lemma integrable_toReal_sq_add_const {F : Ω → ℝ≥0∞} (hF : AEMeasurable F P)
    (hfin : ∫⁻ ω, F ω ^ 2 ∂P < ∞) (c : ℝ≥0) :
    Integrable (fun ω => (F ω).toReal ^ 2 + (c : ℝ)) P := by
  have hFreal : AEMeasurable (fun ω => (F ω).toReal) P := hF.ennreal_toReal
  have hg_meas : AEMeasurable (fun ω => (F ω).toReal ^ 2 + (c : ℝ)) P :=
    (hFreal.pow_const 2).add_const (c : ℝ)
  have hofle : ∀ ω : Ω, ENNReal.ofReal ((F ω).toReal ^ 2 + (c : ℝ)) ≤ F ω ^ 2 + (c : ℝ≥0∞) := by
    intro ω
    by_cases htop : F ω = ⊤
    · rw [htop]
      simp [ENNReal.toReal_top, ENNReal.top_pow (by norm_num : (2 : ℕ) ≠ 0)]
    · have hto : ENNReal.ofReal (F ω).toReal = F ω := ENNReal.ofReal_toReal htop
      rw [ENNReal.ofReal_add (sq_nonneg _) c.coe_nonneg]
      rw [ENNReal.ofReal_pow (F ω).toReal_nonneg, hto, ENNReal.ofReal_coe_nnreal]
  have hmeas_to : AEMeasurable (fun ω => ENNReal.ofReal ((F ω).toReal ^ 2 + (c : ℝ))) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable hg_meas
  have hlin : ∫⁻ ω, ENNReal.ofReal ((F ω).toReal ^ 2 + (c : ℝ)) ∂P ≤
      ∫⁻ ω, (F ω ^ 2 + (c : ℝ≥0∞)) ∂P := lintegral_mono hofle
  have hfin2 : ∫⁻ ω, (F ω ^ 2 + (c : ℝ≥0∞)) ∂P < ∞ := by
    rw [lintegral_add_left' (hF.pow_const 2)]
    exact ENNReal.add_lt_top.2 ⟨hfin, by simp⟩
  have hint : ∫⁻ ω, ‖(F ω).toReal ^ 2 + (c : ℝ)‖ₑ ∂P < ∞ := by
    have hEq : (fun ω => ‖(F ω).toReal ^ 2 + (c : ℝ)‖ₑ) =
        fun ω => ENNReal.ofReal ((F ω).toReal ^ 2 + (c : ℝ)) := by
      funext ω
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg]
      positivity
    rw [hEq]
    exact lt_of_le_of_lt hlin hfin2
  exact ⟨hg_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_enorm).2 hint⟩

/-- If a path starts below `c` and is right-continuous, the first time it reaches `c` is positive.
-/
private lemma debut_level_pos {S : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hmono : Monotone fun t => S t ω) (hrc : IsRightContinuous fun t => S t ω)
    (h0 : S 0 ω = 0) {c : ℝ} (hc : 0 < c) :
    0 < debut {p : ℝ≥0 × Ω | c ≤ S p.1 p.2} ω := by
  have hlt0 : S 0 ω < c := by rw [h0]; exact hc
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ≥0), S t ω < c :=
    (hrc 0).eventually (gt_mem_nhds hlt0)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hu0 : 0 < u := hu
  let w : ℝ≥0 := u / 2
  have hw0 : 0 < w := half_pos hu0
  have hwu : w < u := half_lt_self hu0
  have hSw : S w ω < c := hsub ⟨hw0, hwu⟩
  have hdebut : (w : WithTop ℝ≥0) ≤ debut {p : ℝ≥0 × Ω | c ≤ S p.1 p.2} ω := by
    unfold debut
    refine le_sInf ?_
    rintro _ ⟨r, hr, rfl⟩
    have hr' : c ≤ S r ω := by simpa using hr
    by_contra hwlt
    have hrw : r < w := WithTop.coe_lt_coe.mp (not_le.mp hwlt)
    exact absurd ((hr'.trans (hmono hrw.le)).trans_lt hSw) (lt_irrefl c)
  exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 hw0) hdebut

/-- If a path never reaches `c`, its debut in `{c ≤ Y}` is `⊤`. -/
private lemma debut_eq_top_of_forall_lt {Y : ℝ≥0 → Ω → ℝ} {c : ℝ} {ω : Ω}
    (h : ∀ t : ℝ≥0, Y t ω < c) :
    debut {p : ℝ≥0 × Ω | c ≤ Y p.1 p.2} ω = ⊤ := by
  have hempty : ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
      {t | (t, ω) ∈ {p : ℝ≥0 × Ω | c ≤ Y p.1 p.2}}) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨t, ht, _⟩
    exact not_le.2 (h t) ht
  unfold debut
  rw [hempty, WithTop.sInf_empty]

/-- A predictable self-covariation has a genuinely increasing, right-continuous predictable version.
-/
private lemma exists_increasing_predictable_version (h𝓕 : 𝓕.IsCompleteFor P)
    {L Q : ℝ≥0 → Ω → ℝ} (hL : IsLocalL2Martingale 𝓕 P L)
    (hQ : IsPredictableCovariation 𝓕 P L L Q) :
    ∃ Q' : ℝ≥0 → Ω → ℝ, IsStronglyPredictable 𝓕 Q' ∧
      (∀ ω, Monotone fun t => Q' t ω) ∧
      (∀ ω, IsRightContinuous fun t => Q' t ω) ∧
      (∀ ω, Q' 0 ω = 0) ∧ Indistinguishable P Q Q' := by
  obtain ⟨-, Qc, hQc, huniq⟩ :=
    isLocalSubmartingale_sq_and_exists_isCompensator_of_isLocalL2Martingale h𝓕 hL
  have hQind : Indistinguishable P Q Qc := (huniq Q).1 hQ
  exact ⟨Qc, hQc.isPredictable, fun ω => hQc.isIncreasingProcess.mono ω,
    fun ω => hQc.isIncreasingProcess.isRightContinuous ω,
    fun ω => hQc.isIncreasingProcess.zero ω, hQind⟩

/-- For one announcing time and one localizing time, the maximal inequality bounds the expected
squared total supremum by `4 e` when the stopping level is `e`. -/
private lemma lintegral_totalSup_stopped_sq_le
    (h𝓕 : 𝓕.IsCompleteFor P) {L Q : ℝ≥0 → Ω → ℝ}
    (hL : IsLocalL2Martingale 𝓕 P L) (hL0 : ∀ ω, L 0 ω = 0)
    (hQ : IsPredictableCovariation 𝓕 P L L Q)
    (hQmono : ∀ ω, Monotone fun t => Q t ω)
    (hQrc : ∀ ω, IsRightContinuous fun t => Q t ω)
    (hQ0 : ∀ ω, Q 0 ω = 0) {e : ℝ≥0} (he : 0 < e)
    (σ ρ : ℕ → Ω → WithTop ℝ≥0) (hσ : IsAnnouncedBy 𝓕 P
      (debut {p : ℝ≥0 × Ω | (e : ℝ) ≤ Q p.1 p.2}) σ)
    (hσlt : ∀ᵐ ω ∂P, 0 < debut {p : ℝ≥0 × Ω | (e : ℝ) ≤ Q p.1 p.2} ω →
      ∀ (k : ℕ) (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ σ k ω → Q t ω < (e : ℝ))
    (ρ_local : IsLocalizingSequence 𝓕 ρ P)
    (hρL2 : ∀ n, IsL2BoundedMartingale 𝓕 P (stoppedProcess L (ρ n)))
    (j : ℕ) :
    ∫⁻ ω, (totalSup (stoppedProcess L (σ j ⊓ ρ j)) ω) ^ 2 ∂P ≤ 4 * (e : ℝ≥0∞) := by
  classical
  let T : Ω → WithTop ℝ≥0 := debut {p : ℝ≥0 × Ω | (e : ℝ) ≤ Q p.1 p.2}
  let τ : Ω → WithTop ℝ≥0 := σ j ⊓ ρ j
  let N : ℝ≥0 → Ω → ℝ := stoppedProcess L τ
  let Qτ : ℝ≥0 → Ω → ℝ := stoppedProcess Q τ
  have he_real : (0 : ℝ) < e := by exact_mod_cast he
  have hTpos : ∀ ω, 0 < T ω := fun ω =>
    debut_level_pos (hQmono ω) (hQrc ω) (hQ0 ω) he_real
  have hQnonneg : ∀ (t : ℝ≥0) (ω : Ω), 0 ≤ Q t ω := by
    intro t ω
    simpa [hQ0 ω] using hQmono ω (zero_le (a := t))
  have hτ_st : IsStoppingTime 𝓕 τ :=
    (hσ.isStoppingTime j).min (ρ_local.isStoppingTime j)
  have hN_L2 : IsL2BoundedMartingale 𝓕 P N := by
    have h := isL2BoundedMartingale_stoppedProcess h𝓕 (hρL2 j) (hσ.isStoppingTime j)
    rw [stoppedProcess_stoppedProcess] at h
    exact h
  have hstop := isPredictableCovariation_stoppedProcess h𝓕 hL hL hQ hτ_st
  have hQτ : IsPredictableCovariation 𝓕 P N N Qτ := hstop.2.2
  -- The stopped second moment is integrable, and its square root is bounded in L².
  have hQτ_signed : IsSignedCompensator 𝓕 P (fun t ω => (N t ω) ^ 2) Qτ := by
    refine IsSignedCompensator.congr h𝓕 hQτ ?_ (.of_forall fun _ _ => rfl)
    exact .of_forall fun _ _ => by ring
  have hA_loc : IsLocalMartingale 𝓕 P (fun t ω => (N t ω) ^ 2 - Qτ t ω) := by
    simpa only [Pi.sub_apply] using hQτ_signed.isLocalMartingale
  let A : ℝ≥0 → Ω → ℝ := fun t ω => (N t ω) ^ 2 - Qτ t ω
  -- Pathwise measurability of the total supremum of `N`.
  have hN_meas : ∀ t : ℝ≥0, AEMeasurable (N t) P := fun t =>
    (((hN_L2.martingale.stronglyAdapted t).mono (𝓕.le t)).aemeasurable)
  have hN_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t => N t ω :=
    hN_L2.isCadlag.mono fun ω hω => hω.isRightContinuous
  have hNsup_meas : AEMeasurable (fun ω => totalSup N ω) P :=
    aemeasurable_totalSup N hN_meas hN_rc
  have hNsup_eLp_lt : eLpNorm (totalSup N) 2 P < ∞ := by
    refine lt_of_le_of_lt (eLpNorm_totalSup_le_two_mul_of_isL2BoundedMartingale hN_L2) ?_
    exact ENNReal.mul_lt_top (by norm_num) hN_L2.bounded
  have hNsup_sq_fin : ∫⁻ ω, (totalSup N ω) ^ 2 ∂P < ∞ := by
    rw [← eLpNorm_two_sq_of_ennreal hNsup_meas]
    exact ENNReal.pow_lt_top hNsup_eLp_lt
  have hNsup_lt_ae : ∀ᵐ ω ∂P, totalSup N ω < ⊤ := by
    have h2 := ae_lt_top' (hNsup_meas.pow_const 2) hNsup_sq_fin.ne
    filter_upwards [h2] with ω hω
    by_contra htop
    have htap : totalSup N ω = ⊤ := top_le_iff.mp (le_of_not_gt htop)
    rw [htap] at hω
    simp [ENNReal.top_pow (by norm_num : (2 : ℕ) ≠ 0)] at hω
  have hG_int : Integrable (fun ω => (totalSup N ω).toReal ^ 2 + (e : ℝ)) P :=
    integrable_toReal_sq_add_const hNsup_meas hNsup_sq_fin e
  -- On the announcement event, `Qτ` stays below `e`.
  have hQσ_bound : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ Qτ t ω ∧ Qτ t ω ≤ (e : ℝ) := by
    filter_upwards [hσlt] with ω hω t
    have hTω : 0 < T ω := hTpos ω
    have hlt := hω hTω j ((min (t : WithTop ℝ≥0) (τ ω)).untopA)
      (by
        rw [coe_untopA_min]
        exact (min_le_right _ _).trans (min_le_left _ _))
    refine ⟨hQnonneg _ ω, le_of_lt ?_⟩
    simpa only [Qτ, τ, stoppedProcess] using hlt
  have hA0_ae : ∀ᵐ ω ∂P, A 0 ω = 0 := by
    filter_upwards with ω
    have hN0 : N 0 ω = 0 := by
      rw [show N 0 ω = L 0 ω by rw [show N = stoppedProcess L τ from rfl, stoppedProcess_zero_time], hL0 ω]
    have hQ0' : Qτ 0 ω = 0 := by
      rw [show Qτ 0 ω = Q 0 ω by rw [show Qτ = stoppedProcess Q τ from rfl, stoppedProcess_zero_time], hQ0 ω]
    simp [A, hN0, hQ0']
  have hboundA : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |A t ω - A 0 ω| ≤
      (totalSup N ω).toReal ^ 2 + (e : ℝ) := by
    filter_upwards [hNsup_lt_ae, hQσ_bound, hA0_ae] with ω hFlt hQb hA0ω t
    have hNle : ‖N t ω‖ₑ ≤ totalSup N ω := le_iSup (fun s => ‖N s ω‖ₑ) t
    have hNt_sq_le : (N t ω) ^ 2 ≤ (totalSup N ω).toReal ^ 2 := by
      have hnorm : ENNReal.ofReal |N t ω| ≤ totalSup N ω := by
        simpa [Real.enorm_eq_ofReal_abs] using hNle
      have h1 : ENNReal.ofReal ((N t ω) ^ 2) ≤ (totalSup N ω) ^ 2 := by
        have hpow : (ENNReal.ofReal |N t ω|) ^ 2 ≤ (totalSup N ω) ^ 2 :=
          pow_le_pow_left' hnorm 2
        rw [← ENNReal.ofReal_pow (abs_nonneg (N t ω))] at hpow
        simpa [sq_abs] using hpow
      have h2 := ENNReal.toReal_mono (ne_of_lt (ENNReal.pow_lt_top hFlt)) h1
      rwa [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_pow] at h2
    have hQnonnegω : 0 ≤ Qτ t ω := (hQb t).1
    have hQleω : Qτ t ω ≤ (e : ℝ) := (hQb t).2
    rw [hA0ω, sub_zero]
    dsimp only [A]
    rw [abs_le]
    constructor <;> nlinarith [hNt_sq_le, hQnonnegω, hQleω, sq_nonneg ((N t ω))]
  have hA0_eq : (fun ω => A 0 ω) =ᵐ[P] (0 : Ω → ℝ) := hA0_ae
  have hA0_int : Integrable (A 0) P :=
    (integrable_zero Ω ℝ P).congr hA0_eq.symm
  have hA_mart : Martingale A 𝓕 P :=
    martingale_of_isLocalMartingale_of_abs_le_integrable hA_loc hG_int hA0_int hboundA
  -- Expected stopped square equals expected `Qτ`.
  have hN_memLp : ∀ t : ℝ≥0, MemLp (N t) 2 P := fun t =>
    memLp_iff.mpr (lt_of_le_of_lt (le_iSup (fun s => eLpNorm (N s) 2 P) t) hN_L2.bounded)
  have hN_sq_int : ∀ t : ℝ≥0, Integrable (fun ω => (N t ω) ^ 2) P := fun t =>
    (hN_memLp t).integrable_sq
  have hmean_zero : ∀ t : ℝ≥0, ∫ ω, A t ω ∂P = 0 := by
    intro t
    have h := hA_mart.setIntegral_eq (i := 0) (j := t) (zero_le)
      (s := Set.univ) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at h
    have hzero : ∫ ω, A 0 ω ∂P = 0 := by
      simpa using integral_congr_ae hA0_eq
    rw [← h, hzero]
  have hQτ_int : ∀ t : ℝ≥0, Integrable (Qτ t) P := by
    intro t
    have h := (hN_sq_int t).sub (hA_mart.integrable t)
    refine h.congr ?_
    filter_upwards with ω
    simp only [Pi.sub_apply, A]
    ring
  have hEq_mean : ∀ t : ℝ≥0, ∫ ω, (N t ω) ^ 2 ∂P = ∫ ω, Qτ t ω ∂P := by
    intro t
    have hsub := integral_sub (hN_sq_int t) (hQτ_int t)
    have hz := hmean_zero t
    have hAeq : (fun ω => (N t ω) ^ 2 - Qτ t ω) = fun ω => A t ω := rfl
    rw [hAeq, hz] at hsub
    exact sub_eq_zero.mp hsub.symm
  have hNt_lint_le : ∀ t : ℝ≥0, ∫⁻ ω, ENNReal.ofReal ((N t ω) ^ 2) ∂P ≤ (e : ℝ≥0∞) := by
    intro t
    have hQnn : 0 ≤ᵐ[P] Qτ t := by
      filter_upwards [hQσ_bound] with ω hω using (hω t).1
    have hQle : ∀ᵐ ω ∂P, Qτ t ω ≤ (e : ℝ) := by
      filter_upwards [hQσ_bound] with ω hω using (hω t).2
    have hintQ_le : ∫ ω, Qτ t ω ∂P ≤ (e : ℝ) := by
      calc ∫ ω, Qτ t ω ∂P ≤ ∫ _ : Ω, (e : ℝ) ∂P :=
            integral_mono_ae (hQτ_int t) (integrable_const _) hQle
        _ = (e : ℝ) := by simp
    have hlintQ_le : ∫⁻ ω, ENNReal.ofReal (Qτ t ω) ∂P ≤ (e : ℝ≥0∞) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hQτ_int t) hQnn]
      simpa [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hintQ_le
    have hEqL : ∫⁻ ω, ENNReal.ofReal ((N t ω) ^ 2) ∂P =
        ∫⁻ ω, ENNReal.ofReal (Qτ t ω) ∂P :=
      lintegral_ofReal_sq_eq_ofReal (hN_sq_int t) (hQτ_int t) hQnn (hEq_mean t)
    rw [hEqL]
    exact hlintQ_le
  have hNt_norm_sq_le : ∀ t : ℝ≥0, (eLpNorm (N t) 2 P) ^ 2 ≤ (e : ℝ≥0∞) := by
    intro t
    rw [eLpNorm_two_sq (hN_meas t).aestronglyMeasurable, lintegral_congr fun ω ↦ enorm_sq_eq_ofReal_sq _]
    exact hNt_lint_le t
  have hsup_norm_sq_le : (eLpNorm (totalSup N) 2 P) ^ 2 ≤ 4 * (e : ℝ≥0∞) := by
    calc (eLpNorm (totalSup N) 2 P) ^ 2
        ≤ (2 * (⨆ t, eLpNorm (N t) 2 P)) ^ 2 := by
          gcongr
          exact eLpNorm_totalSup_le_two_mul_of_isL2BoundedMartingale hN_L2
      _ = 4 * (⨆ t, (eLpNorm (N t) 2 P) ^ 2) := by
          rw [mul_pow, iSup_sq_eq_iSup_sq]
          norm_num
      _ ≤ 4 * (e : ℝ≥0∞) := by
          gcongr
          exact iSup_le hNt_norm_sq_le
  change ∫⁻ ω, (totalSup N ω) ^ 2 ∂P ≤ 4 * (e : ℝ≥0∞)
  rw [← eLpNorm_two_sq_of_ennreal hNsup_meas]
  exact hsup_norm_sq_le

/-- The total supremum is the supremum of the running suprema at natural times. -/
private lemma totalSup_eq_iSup_runningSup_nat (M : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    totalSup M ω = ⨆ n : ℕ, runningSup M (n : ℝ≥0) ω := by
  apply le_antisymm
  · refine iSup_le fun t => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (t : ℝ)
    have hnt : t ≤ (n : ℝ≥0) := by exact_mod_cast hn
    exact le_iSup_of_le n (le_iSup₂_of_le t hnt le_rfl)
  · refine iSup_le fun n => ?_
    exact iSup₂_le fun s _ => le_iSup (fun t => ‖M t ω‖ₑ) s

/-- Finite-level quantitative estimate for a local `L²`-martingale and an increasing,
right-continuous predictable version of its predictable covariation. -/
private lemma measure_totalSup_ge_le_finite
    (h𝓕 : 𝓕.IsCompleteFor P) {L Q : ℝ≥0 → Ω → ℝ}
    (hL : IsLocalL2Martingale 𝓕 P L) (hL0 : ∀ ω, L 0 ω = 0)
    (hQ : IsPredictableCovariation 𝓕 P L L Q)
    (hQpred : IsStronglyPredictable 𝓕 Q)
    (hQmono : ∀ ω, Monotone fun t => Q t ω)
    (hQrc : ∀ ω, IsRightContinuous fun t => Q t ω)
    (hQ0 : ∀ ω, Q 0 ω = 0) {e d : ℝ≥0} (he : 0 < e) (hd : 0 < d) :
    P {ω | (d : ℝ≥0∞) ≤ totalSup L ω} ≤
      P {ω | (e : ℝ≥0∞) ≤ terminalValue Q ω} + 4 * (e : ℝ≥0∞) / (d : ℝ≥0∞) ^ 2 := by
  classical
  let T : Ω → WithTop ℝ≥0 := debut {p : ℝ≥0 × Ω | (e : ℝ) ≤ Q p.1 p.2}
  have hTpos : ∀ ω, 0 < T ω := fun ω =>
    debut_level_pos (hQmono ω) (hQrc ω) (hQ0 ω) (by exact_mod_cast he)
  obtain ⟨hTpred, σ, hσ, hσlt⟩ :=
    isPredictableTime_level h𝓕 hQpred hQmono hQrc (e : ℝ)
  obtain ⟨ρ, ρ_local, hρL2⟩ := hL.exists_localizing
  -- A measurable terminal value of `Q`.
  have hQ_meas : ∀ t : ℝ≥0, Measurable (Q t) := fun t =>
    (hQpred.stronglyAdapted t).measurable.mono (𝓕.le t) le_rfl
  have hQterm_meas : Measurable (terminalValue Q) :=
    Kallenberg.Internal.BrownianCalculus.measurable_terminalValue hQmono hQ_meas
  let E : Set Ω := {ω | terminalValue Q ω < (e : ℝ≥0∞)}
  have hEmeas : MeasurableSet E := hQterm_meas measurableSet_Iio
  -- For every pair of announcing and localizing indices, the stopped maximal inequality holds.
  have hN_L2 (j : ℕ) : IsL2BoundedMartingale 𝓕 P (stoppedProcess L (σ j ⊓ ρ j)) := by
    have h := isL2BoundedMartingale_stoppedProcess h𝓕 (hρL2 j) (hσ.isStoppingTime j)
    rw [stoppedProcess_stoppedProcess] at h
    exact h
  have hbound_j (j : ℕ) :
      ∫⁻ ω, (totalSup (stoppedProcess L (σ j ⊓ ρ j)) ω) ^ 2 ∂P ≤ 4 * (e : ℝ≥0∞) := by
    have hσlt' : ∀ᵐ ω ∂P, 0 < T ω → ∀ (k : ℕ) (t : ℝ≥0),
        (t : WithTop ℝ≥0) ≤ σ k ω → Q t ω < (e : ℝ) := hσlt
    exact lintegral_totalSup_stopped_sq_le h𝓕 hL hL0 hQ hQmono hQrc hQ0 he
      σ ρ hσ hσlt' ρ_local hρL2 j
  -- Integral estimate for each natural horizon.
  have hE_bound_r (r : ℝ≥0) :
      ∫⁻ ω in E, (runningSup L r ω) ^ 2 ∂P ≤ 4 * (e : ℝ≥0∞) := by
    let N : ℕ → ℝ≥0 → Ω → ℝ := fun j => stoppedProcess L (σ j ⊓ ρ j)
    let g : ℕ → Ω → ℝ≥0∞ := fun j =>
      E.indicator fun ω => (runningSup (N j) r ω) ^ 2
    have hN_meas (j : ℕ) : ∀ t : ℝ≥0, AEMeasurable (N j t) P := fun t =>
      ((hN_L2 j).martingale.stronglyAdapted t).mono (𝓕.le t) |>.aemeasurable
    have hN_rc (j : ℕ) : ∀ᵐ ω ∂P, IsRightContinuous fun t => N j t ω :=
      (hN_L2 j).isCadlag.mono fun ω hω => hω.isRightContinuous
    have hg_meas (j : ℕ) : AEMeasurable (g j) P := by
      have hrun : AEMeasurable (fun ω => runningSup (N j) r ω) P :=
        aemeasurable_runningSup (N j) (hN_meas j) (hN_rc j) r
      exact (hrun.pow_const 2).indicator hEmeas
    have hg_le (j : ℕ) : ∫⁻ ω, g j ω ∂P ≤ 4 * (e : ℝ≥0∞) := by
      calc ∫⁻ ω, g j ω ∂P
          ≤ ∫⁻ ω, (totalSup (N j) ω) ^ 2 ∂P := by
            refine lintegral_mono fun ω => ?_
            by_cases hω : ω ∈ E
            · simp only [g, Set.indicator_of_mem hω]
              exact pow_le_pow_left' (runningSup_le_totalSup (N j) r ω) 2
            · simp only [g, Set.indicator_of_notMem hω, zero_le]
        _ ≤ 4 * (e : ℝ≥0∞) := hbound_j j
    -- Pointwise convergence of the liminf on `E`.
    have hlim_eq : ∀ᵐ ω ∂P, liminf (fun j => g j ω) atTop =
        E.indicator (fun ω => (runningSup L r ω) ^ 2) ω := by
      filter_upwards [hσ.tendsto, ρ_local.tendsto_top] with ω hσT hρT
      by_cases hωE : ω ∈ E
      · have hQlt : ∀ t : ℝ≥0, Q t ω < (e : ℝ) := by
          intro t
          have h1 : ENNReal.ofReal (Q t ω) < (e : ℝ≥0∞) :=
            lt_of_le_of_lt (le_iSup (fun s => ENNReal.ofReal (Q s ω)) t) hωE
          have h2 : ENNReal.ofReal (Q t ω) < ENNReal.ofReal (e : ℝ) := by
            simpa [ENNReal.ofReal_coe_nnreal] using h1
          exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast he)).1 h2
        have hTtop : T ω = ⊤ := debut_eq_top_of_forall_lt hQlt
        have hσtop : Tendsto (fun j => σ j ω) atTop (𝓝 (⊤ : WithTop ℝ≥0)) := by
          simpa [T, hTtop] using hσT
        have hσev : ∀ᶠ j in atTop, (r : WithTop ℝ≥0) < σ j ω :=
          hσtop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top r))
        have hρev : ∀ᶠ j in atTop, (r : WithTop ℝ≥0) < ρ j ω :=
          hρT.eventually (Ioi_mem_nhds (WithTop.coe_lt_top r))
        have hev : ∀ᶠ j in atTop, g j ω = (runningSup L r ω) ^ 2 := by
          filter_upwards [hσev, hρev] with j hσj hρj
          have hτgt : (r : WithTop ℝ≥0) < (σ j ⊓ ρ j) ω := by
            rw [Pi.inf_apply, lt_inf_iff]
            exact ⟨hσj, hρj⟩
          have heq : ∀ s : ℝ≥0, s ≤ r → N j s ω = L s ω := by
            intro s hs
            exact stoppedProcess_eq_of_le ((WithTop.coe_le_coe.2 hs).trans (le_of_lt hτgt))
          have hrun : runningSup (N j) r ω = runningSup L r ω := by
            simp only [runningSup]
            exact iSup_congr fun s => iSup_congr fun hs => by rw [heq s hs]
          simp only [g, Set.indicator_of_mem hωE, hrun]
        have htend : Tendsto (fun j => g j ω) atTop (𝓝 ((runningSup L r ω) ^ 2)) :=
          tendsto_const_nhds.congr' (hev.mono fun j hj => hj.symm)
        rw [htend.liminf_eq]
        simp [hωE]
      · have hzero : ∀ j, g j ω = 0 := by
          intro j
          simp [g, Set.indicator_of_notMem hωE]
        rw [show (fun j => g j ω) = fun _ => 0 from funext hzero]
        simp [hωE]
    have hFatou : ∫⁻ ω, liminf (fun j => g j ω) atTop ∂P ≤
        liminf (fun j => ∫⁻ ω, g j ω ∂P) atTop :=
      lintegral_liminf_le' hg_meas
    have hliminf_le : liminf (fun j => ∫⁻ ω, g j ω ∂P) atTop ≤ 4 * (e : ℝ≥0∞) := by
      refine Filter.liminf_le_of_frequently_le ?_
      exact Eventually.frequently (Eventually.of_forall hg_le)
    have hleft : ∫⁻ ω, liminf (fun j => g j ω) atTop ∂P =
        ∫⁻ ω in E, (runningSup L r ω) ^ 2 ∂P := by
      rw [lintegral_congr_ae hlim_eq]
      exact lintegral_indicator hEmeas (fun ω => (runningSup L r ω) ^ 2)
    rw [hleft] at hFatou
    exact hFatou.trans hliminf_le
  -- Pass to the total supremum by monotone convergence.
  have hE_bound_total : ∫⁻ ω in E, (totalSup L ω) ^ 2 ∂P ≤ 4 * (e : ℝ≥0∞) := by
    let h : ℕ → Ω → ℝ≥0∞ := fun n =>
      E.indicator fun ω => (runningSup L (n : ℝ≥0) ω) ^ 2
    have hh_meas (n : ℕ) : AEMeasurable (h n) P := by
      have hN_meas : ∀ t : ℝ≥0, AEMeasurable (L t) P := fun t =>
        (hL.stronglyAdapted t).mono (𝓕.le t) |>.aemeasurable
      have hL_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t => L t ω :=
        (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hL hL).1.2.1.mono
          fun ω hω => hω.isRightContinuous
      have hrun : AEMeasurable (fun ω => runningSup L (n : ℝ≥0) ω) P :=
        aemeasurable_runningSup L hN_meas hL_rc (n : ℝ≥0)
      exact (hrun.pow_const 2).indicator hEmeas
    have hh_mono : Monotone h := by
      intro m n hmn ω
      by_cases hω : ω ∈ E
      · simp only [h, Set.indicator_of_mem hω]
        exact pow_le_pow_left' ((monotone_runningSup_and_iSup_eq L ω).1 (by exact_mod_cast hmn)) 2
      · simp only [h, Set.indicator_of_notMem hω, le_refl]
    have hh_iSup : (fun ω => ⨆ n : ℕ, h n ω) =
        E.indicator fun ω => (totalSup L ω) ^ 2 := by
      funext ω
      by_cases hω : ω ∈ E
      · simp only [h, Set.indicator_of_mem hω]
        rw [← iSup_sq_eq_iSup_sq, ← totalSup_eq_iSup_runningSup_nat L ω]
      · simp [h, Set.indicator_of_notMem hω]
    have hsup_lin : ∫⁻ ω, (⨆ n : ℕ, h n ω) ∂P =
        ⨆ n : ℕ, ∫⁻ ω, h n ω ∂P := by
      refine lintegral_iSup' hh_meas ?_
      exact ae_of_all P fun ω m n hmn => (hh_mono hmn) ω
    have hInt_le : ∫⁻ ω, (E.indicator fun ω => (totalSup L ω) ^ 2) ω ∂P ≤ 4 * (e : ℝ≥0∞) := by
      rw [← hh_iSup, hsup_lin]
      refine iSup_le fun n => ?_
      have hn : ∫⁻ ω, h n ω ∂P = ∫⁻ ω in E, (runningSup L (n : ℝ≥0) ω) ^ 2 ∂P :=
        lintegral_indicator hEmeas (fun ω => (runningSup L (n : ℝ≥0) ω) ^ 2)
      rw [hn]
      exact hE_bound_r (n : ℝ≥0)
    rw [← lintegral_indicator hEmeas (fun ω => (totalSup L ω) ^ 2)]
    exact hInt_le
  -- Markov's inequality on `E`.
  have hL_meas : ∀ t : ℝ≥0, AEMeasurable (L t) P := fun t =>
    (hL.stronglyAdapted t).mono (𝓕.le t) |>.aemeasurable
  have hL_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t => L t ω :=
    (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hL hL).1.2.1.mono
      fun ω hω => hω.isRightContinuous
  have hLsup_meas : AEMeasurable (fun ω => totalSup L ω) P :=
    aemeasurable_totalSup L hL_meas hL_rc
  let F : Ω → ℝ≥0∞ := E.indicator fun ω => (totalSup L ω) ^ 2
  have hF_meas : AEMeasurable F P :=
    (hLsup_meas.pow_const 2).indicator hEmeas
  have hF_int : ∫⁻ ω, F ω ∂P ≤ 4 * (e : ℝ≥0∞) := by
    simpa [F] using (by
      have htmp := hE_bound_total
      rwa [← lintegral_indicator hEmeas (fun ω => (totalSup L ω) ^ 2)] at htmp)
  have hMarkov : P {ω | (d : ℝ≥0∞) ^ 2 ≤ F ω} ≤ 4 * (e : ℝ≥0∞) / (d : ℝ≥0∞) ^ 2 := by
    have h1 := mul_meas_ge_le_lintegral₀ hF_meas ((d : ℝ≥0∞) ^ 2)
    have h2 : (d : ℝ≥0∞) ^ 2 * P {ω | (d : ℝ≥0∞) ^ 2 ≤ F ω} ≤ 4 * (e : ℝ≥0∞) :=
      h1.trans hF_int
    have hd2_0 : (d : ℝ≥0∞) ^ 2 ≠ 0 := ENNReal.pow_ne_zero (by exact_mod_cast hd.ne') 2
    have hd2_top : (d : ℝ≥0∞) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
    calc P {ω | (d : ℝ≥0∞) ^ 2 ≤ F ω}
        = ((d : ℝ≥0∞) ^ 2)⁻¹ * ((d : ℝ≥0∞) ^ 2 * P {ω | (d : ℝ≥0∞) ^ 2 ≤ F ω}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hd2_0 hd2_top, one_mul]
      _ ≤ ((d : ℝ≥0∞) ^ 2)⁻¹ * (4 * (e : ℝ≥0∞)) := mul_le_mul_right h2 _
      _ = 4 * (e : ℝ≥0∞) / (d : ℝ≥0∞) ^ 2 := by rw [div_eq_mul_inv, mul_comm]
  have hset : {ω | (d : ℝ≥0∞) ^ 2 ≤ F ω} = E ∩ {ω | (d : ℝ≥0∞) ≤ totalSup L ω} := by
    ext ω
    by_cases hω : ω ∈ E
    · simp only [F, Set.indicator_of_mem hω, Set.mem_inter_iff, Set.mem_ofPred_eq, hω, true_and]
      exact ENNReal.pow_le_pow_left_iff (by norm_num : (2 : ℕ) ≠ 0)
    · have hd2pos : (0 : ℝ≥0∞) < (d : ℝ≥0∞) ^ 2 :=
        ENNReal.pow_pos (by exact_mod_cast hd) 2
      simp [F, hω, not_le_of_gt hd2pos]
  have hE_target : P (E ∩ {ω | (d : ℝ≥0∞) ≤ totalSup L ω}) ≤
      4 * (e : ℝ≥0∞) / (d : ℝ≥0∞) ^ 2 := by
    rw [← hset]
    exact hMarkov
  have hpartition : {ω | (d : ℝ≥0∞) ≤ totalSup L ω} ⊆
      {ω | (e : ℝ≥0∞) ≤ terminalValue Q ω} ∪
        (E ∩ {ω | (d : ℝ≥0∞) ≤ totalSup L ω}) := by
    intro ω hω
    by_cases hE : ω ∈ E
    · exact Or.inr ⟨hE, hω⟩
    · left
      exact le_of_not_gt (by simpa [E] using hE)
  calc P {ω | (d : ℝ≥0∞) ≤ totalSup L ω}
      ≤ P ({ω | (e : ℝ≥0∞) ≤ terminalValue Q ω} ∪
          (E ∩ {ω | (d : ℝ≥0∞) ≤ totalSup L ω})) := measure_mono hpartition
    _ ≤ P {ω | (e : ℝ≥0∞) ≤ terminalValue Q ω} +
        P (E ∩ {ω | (d : ℝ≥0∞) ≤ totalSup L ω}) := measure_union_le _ _
    _ ≤ P {ω | (e : ℝ≥0∞) ≤ terminalValue Q ω} +
        4 * (e : ℝ≥0∞) / (d : ℝ≥0∞) ^ 2 := by gcongr

/-- Finite-level quantitative estimate for an arbitrary local `L²`-martingale and a version of its
predictable covariation. -/
private lemma measure_totalSup_ge_le_finite_of_cov
    (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M)
    (hQ : IsPredictableCovariation 𝓕 P M M Q)
    {e d : ℝ≥0} (he : 0 < e) (hd : 0 < d) :
    P {ω | (d : ℝ≥0∞) ≤ totalSup (fun t ω => M t ω - M 0 ω) ω} ≤
      4 * (e : ℝ≥0∞) / (d : ℝ≥0∞) ^ 2 +
        P {ω | (e : ℝ≥0∞) ≤ terminalValue Q ω} := by
  let L : ℝ≥0 → Ω → ℝ := fun t ω => M t ω - M 0 ω
  have hL : IsLocalL2Martingale 𝓕 P L := isLocalL2Martingale_sub_initial h𝓕 hM
  have hL0 : ∀ ω, L 0 ω = 0 := fun ω => by simp [L]
  have hQL : IsPredictableCovariation 𝓕 P L L Q :=
    (isPredictableCovariation_sub_initial_iff h𝓕 hM hM).2.mp hQ
  obtain ⟨Q', hQ'pred, hQ'mono, hQ'rc, hQ'0, hQind⟩ :=
    exists_increasing_predictable_version h𝓕 hL hQL
  have hQ' : IsPredictableCovariation 𝓕 P L L Q' :=
    IsPredictableCovariation.congr h𝓕 hQL (Indistinguishable.refl P L)
      (Indistinguishable.refl P L) hQind
  have hcore := measure_totalSup_ge_le_finite h𝓕 hL hL0 hQ' hQ'pred
    hQ'mono hQ'rc hQ'0 he hd
  have hterm_eq : terminalValue Q =ᵐ[P] terminalValue Q' := by
    filter_upwards [hQind] with ω hω
    simp only [terminalValue]
    exact iSup_congr fun t => by rw [hω t]
  have hmeas_eq : P {ω | (e : ℝ≥0∞) ≤ terminalValue Q ω} =
      P {ω | (e : ℝ≥0∞) ≤ terminalValue Q' ω} := by
    refine measure_congr ?_
    filter_upwards [hterm_eq] with ω hω
    rw [hω]
  calc P {ω | (d : ℝ≥0∞) ≤ totalSup L ω}
      ≤ P {ω | (e : ℝ≥0∞) ≤ terminalValue Q' ω} +
          4 * (e : ℝ≥0∞) / (d : ℝ≥0∞) ^ 2 := hcore
    _ = 4 * (e : ℝ≥0∞) / (d : ℝ≥0∞) ^ 2 +
          P {ω | (e : ℝ≥0∞) ≤ terminalValue Q ω} := by
        rw [add_comm, hmeas_eq]

/-- A finite constant divided by `((n + 1) : ℝ≥0∞) ^ 2` tends to `0`. -/
private lemma tendsto_const_div_sq_nat_succ_zero {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Tendsto (fun n : ℕ => c / ((n + 1 : ℕ) : ℝ≥0∞) ^ 2) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hdiv : Tendsto (fun n : ℕ => c / ((n + 1 : ℕ) : ℝ≥0∞)) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => c * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 (c * 0)) :=
      ENNReal.Tendsto.const_mul hinv (Or.inr hc)
    simpa [div_eq_mul_inv] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
    (fun _ => zero_le) ?_
  intro n
  refine ENNReal.div_le_div_left ?_ c
  have h1 : (1 : ℝ≥0∞) ≤ ((n + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.succ_pos n
  calc ((n + 1 : ℕ) : ℝ≥0∞) = ((n + 1 : ℕ) : ℝ≥0∞) * 1 := by rw [mul_one]
    _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞) := by gcongr
    _ = ((n + 1 : ℕ) : ℝ≥0∞) ^ 2 := by rw [pow_two]

/-- For a finite measure and an almost surely measurable `[0, ∞]`-valued variable `W`,
`P {n + 1 ≤ W}` tends to `P {∞ ≤ W}`. -/
private lemma tendsto_measure_ge_nat_succ {W : Ω → ℝ≥0∞} (hW : AEMeasurable W P) :
    Tendsto (fun n : ℕ => P {ω | ((n + 1 : ℕ) : ℝ≥0∞) ≤ W ω}) atTop
      (𝓝 (P {ω | (∞ : ℝ≥0∞) ≤ W ω})) := by
  let s : ℕ → Set Ω := fun n => {ω | ((n + 1 : ℕ) : ℝ≥0∞) ≤ W ω}
  have hs_meas : ∀ n, NullMeasurableSet (s n) P := fun n =>
    hW.nullMeasurableSet_preimage (measurableSet_le measurable_const measurable_id)
  have hs_anti : Antitone s := by
    intro i j hij ω hω
    have hcast : ((i + 1 : ℕ) : ℝ≥0∞) ≤ ((j + 1 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast Nat.add_le_add_right hij 1
    exact hcast.trans hω
  have hs_fin : ∃ i, P (s i) ≠ ∞ := ⟨0, measure_ne_top P _⟩
  have h_inter : (⋂ n, s n) = {ω | (∞ : ℝ≥0∞) ≤ W ω} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, s]
    constructor
    · intro h
      by_contra hnot
      have hlt : W ω < ∞ := lt_of_not_ge hnot
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hlt.ne
      have hle : ((n + 1 : ℕ) : ℝ≥0∞) ≤ W ω := h n
      have hlt' : W ω < ((n + 1 : ℕ) : ℝ≥0∞) := by
        refine lt_of_lt_of_le hn ?_
        exact_mod_cast Nat.le_succ n
      exact not_le.2 hlt' hle
    · intro h n
      have htop : W ω = ∞ := le_antisymm le_top h
      rw [htop]
      exact le_top
  have hlim := tendsto_measure_iInter_atTop (s := s) (μ := P) hs_meas hs_anti hs_fin
  rwa [h_inter] at hlim

/-- In the infinite-level case with finite quadratic-variation level, the quotient term vanishes. -/
private lemma measure_totalSup_ge_infty_le_of_cov
    (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M)
    (hQ : IsPredictableCovariation 𝓕 P M M Q) {e : ℝ≥0} (he : 0 < e) :
    P {ω | (∞ : ℝ≥0∞) ≤ totalSup (fun t ω => M t ω - M 0 ω) ω} ≤
      P {ω | (e : ℝ≥0∞) ≤ terminalValue Q ω} := by
  let A := P {ω | (∞ : ℝ≥0∞) ≤ totalSup (fun t ω => M t ω - M 0 ω) ω}
  let B := P {ω | (e : ℝ≥0∞) ≤ terminalValue Q ω}
  have hle_n : ∀ n : ℕ, A ≤ 4 * (e : ℝ≥0∞) / (((n + 1 : ℕ) : ℝ≥0∞) ^ 2) + B := by
    intro n
    let d : ℝ≥0 := (n + 1 : ℕ)
    have hd : 0 < d := by dsimp [d]; positivity
    have hfin := measure_totalSup_ge_le_finite_of_cov h𝓕 hM hQ he hd
    have hset : {ω | (∞ : ℝ≥0∞) ≤ totalSup (fun t ω => M t ω - M 0 ω) ω} ⊆
        {ω | (d : ℝ≥0∞) ≤ totalSup (fun t ω => M t ω - M 0 ω) ω} := by
      intro ω hω
      exact (le_top : (d : ℝ≥0∞) ≤ ∞).trans hω
    have h := measure_mono (μ := P) hset
    have hdcast : (d : ℝ≥0∞) = ((n + 1 : ℕ) : ℝ≥0∞) := by simp [d]
    have hfin' : P {ω | (d : ℝ≥0∞) ≤
        totalSup (fun t ω => M t ω - M 0 ω) ω} ≤
        4 * (e : ℝ≥0∞) / ((n + 1 : ℕ) : ℝ≥0∞) ^ 2 + B := by
      simpa [B, hdcast] using hfin
    exact h.trans hfin'
  have hc : (4 * (e : ℝ≥0∞)) ≠ ∞ := by finiteness
  have htend : Tendsto (fun n : ℕ => 4 * (e : ℝ≥0∞) / ((n + 1 : ℕ) : ℝ≥0∞) ^ 2 + B)
      atTop (𝓝 B) := by
    simpa using (tendsto_const_div_sq_nat_succ_zero hc).add_const B
  exact ge_of_tendsto htend (Eventually.of_forall hle_n)

/-- The terminal value of the predictable quadratic variation is almost surely measurable. -/
private lemma aemeasurable_terminalValue_of_cov
    (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M)
    (hQ : IsPredictableCovariation 𝓕 P M M Q) :
    AEMeasurable (terminalValue Q) P := by
  let L : ℝ≥0 → Ω → ℝ := fun t ω => M t ω - M 0 ω
  have hL : IsLocalL2Martingale 𝓕 P L := isLocalL2Martingale_sub_initial h𝓕 hM
  have hQL : IsPredictableCovariation 𝓕 P L L Q :=
    (isPredictableCovariation_sub_initial_iff h𝓕 hM hM).2.mp hQ
  obtain ⟨Q', hQ'pred, hQ'mono, -, -, hQind⟩ :=
    exists_increasing_predictable_version h𝓕 hL hQL
  have hQ'_meas : Measurable (terminalValue Q') :=
    Kallenberg.Internal.BrownianCalculus.measurable_terminalValue hQ'mono fun t =>
      (hQ'pred.stronglyAdapted t).measurable.mono (𝓕.le t) le_rfl
  have hterm_eq : terminalValue Q =ᵐ[P] terminalValue Q' := by
    filter_upwards [hQind] with ω hω
    simp only [terminalValue]
    exact iSup_congr fun t => by rw [hω t]
  exact hQ'_meas.aemeasurable.congr hterm_eq.symm

/-- Step for [kallenberg2021], Proposition 20.1 (v), quantitative estimate: for a local
`L²`-martingale `M` with predictable covariation `Q`, and positive levels `ε, δ` in `[0, ∞]`,
`P {sup_t |M_t - M_0| ≥ δ} ≤ 4 ε / δ² + P {Q_∞ ≥ ε}`. -/
theorem measure_totalSup_ge_le_of_predictableCovariation
    (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M)
    (hQ : IsPredictableCovariation 𝓕 P M M Q)
    {ε δ : ℝ≥0∞} (hε : 0 < ε) (hδ : 0 < δ) :
    P {ω | δ ≤ totalSup (fun t ω => M t ω - M 0 ω) ω} ≤
      4 * ε / δ ^ 2 + P {ω | ε ≤ terminalValue Q ω} := by
  by_cases hδ_top : δ = ∞
  · subst δ
    have hδ2 : (∞ : ℝ≥0∞) ^ 2 = ∞ := ENNReal.top_pow (by norm_num)
    simp only [hδ2, ENNReal.div_top, zero_add]
    by_cases hε_top : ε = ∞
    · subst ε
      have hZ : AEMeasurable (terminalValue Q) P :=
        aemeasurable_terminalValue_of_cov h𝓕 hM hQ
      have hlim := tendsto_measure_ge_nat_succ (P := P) hZ
      refine ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)
      have h := measure_totalSup_ge_infty_le_of_cov h𝓕 hM hQ
        (e := ((n + 1 : ℕ) : ℝ≥0)) (by positivity)
      simpa using h
    · obtain ⟨e, he_eq⟩ : ∃ e : ℝ≥0, (e : ℝ≥0∞) = ε :=
        ⟨ε.toNNReal, ENNReal.coe_toNNReal hε_top⟩
      have he : 0 < e := by
        rw [← ENNReal.coe_lt_coe, he_eq]
        exact hε
      have h := measure_totalSup_ge_infty_le_of_cov h𝓕 hM hQ he
      simpa [he_eq] using h
  · by_cases hε_top : ε = ∞
    · subst ε
      have hδ2_top : δ ^ 2 ≠ ∞ := ENNReal.pow_ne_top hδ_top
      have htop : 4 * (∞ : ℝ≥0∞) / δ ^ 2 = ∞ := by
        have h4 : (4 : ℝ≥0∞) * ∞ = ∞ := ENNReal.mul_top (by norm_num)
        rw [h4]
        exact ENNReal.top_div_of_ne_top hδ2_top
      rw [htop, top_add]
      exact le_top
    · obtain ⟨e, he_eq⟩ : ∃ e : ℝ≥0, (e : ℝ≥0∞) = ε :=
        ⟨ε.toNNReal, ENNReal.coe_toNNReal hε_top⟩
      obtain ⟨d, hd_eq⟩ : ∃ d : ℝ≥0, (d : ℝ≥0∞) = δ :=
        ⟨δ.toNNReal, ENNReal.coe_toNNReal hδ_top⟩
      have he : 0 < e := by
        rw [← ENNReal.coe_lt_coe, he_eq]
        exact hε
      have hd : 0 < d := by
        rw [← ENNReal.coe_lt_coe, hd_eq]
        exact hδ
      have h := measure_totalSup_ge_le_finite_of_cov h𝓕 hM hQ he hd
      simpa [he_eq, hd_eq] using h

/-- Stopping at a constant time `t` turns the total supremum into the running supremum at `t`. -/
private lemma totalSup_stoppedProcess_const_time (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    totalSup (stoppedProcess X (fun _ ↦ (t : WithTop ℝ≥0))) ω = runningSup X t ω := by
  unfold totalSup runningSup
  refine le_antisymm ?_ ?_
  · refine iSup_le fun u => ?_
    rw [Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply]
    calc ‖X (min u t) ω‖ₑ
        ≤ ⨆ (_ : min u t ≤ t), ‖X (min u t) ω‖ₑ :=
          le_iSup (fun _ => ‖X (min u t) ω‖ₑ) (min_le_right u t)
      _ ≤ ⨆ s : ℝ≥0, ⨆ (_ : s ≤ t), ‖X s ω‖ₑ :=
          le_iSup (fun s : ℝ≥0 => ⨆ (_ : s ≤ t), ‖X s ω‖ₑ) (min u t)
  · refine iSup_le fun s => iSup_le fun hs => ?_
    have hmin : min s t = s := min_eq_left hs
    rw [← hmin, ← Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply X t s ω]
    exact le_iSup (fun u : ℝ≥0 => ‖stoppedProcess X (fun _ => (t : WithTop ℝ≥0)) u ω‖ₑ) s

/-- Step for [kallenberg2021], Proposition 20.1 (v), finite-horizon quantitative estimate: for a
local `L²`-martingale `M` with predictable covariation `Q`, a time `t`, and positive levels `ε, δ`
in `[0, ∞]`, `P {sup_{s ≤ t} |M_s - M_0| ≥ δ} ≤ 4 ε / δ² + P {Q_t ≥ ε}`. -/
theorem measure_runningSup_ge_le_of_predictableCovariation
    (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M)
    (hQ : IsPredictableCovariation 𝓕 P M M Q)
    (t : ℝ≥0) {ε δ : ℝ≥0∞} (hε : 0 < ε) (hδ : 0 < δ) :
    P {ω | δ ≤ runningSup (fun s ω => M s ω - M 0 ω) t ω} ≤
      4 * ε / δ ^ 2 + P {ω | ε ≤ ENNReal.ofReal (Q t ω)} := by
  let L : ℝ≥0 → Ω → ℝ := fun s ω => M s ω - M 0 ω
  let τ : Ω → WithTop ℝ≥0 := fun _ => (t : WithTop ℝ≥0)
  have hτ : IsStoppingTime 𝓕 τ := isStoppingTime_const 𝓕 t
  have hL : IsLocalL2Martingale 𝓕 P L := isLocalL2Martingale_sub_initial h𝓕 hM
  have hQL : IsPredictableCovariation 𝓕 P L L Q :=
    (isPredictableCovariation_sub_initial_iff h𝓕 hM hM).2.mp hQ
  obtain ⟨Q', hQ'pred, hQ'mono, hQ'rc, hQ'0, hQind⟩ :=
    exists_increasing_predictable_version h𝓕 hL hQL
  have hQ' : IsPredictableCovariation 𝓕 P L L Q' :=
    IsPredictableCovariation.congr h𝓕 hQL (Indistinguishable.refl P L)
      (Indistinguishable.refl P L) hQind
  have hstop := isPredictableCovariation_stoppedProcess h𝓕 hL hL hQ' hτ
  have hLτ : IsLocalL2Martingale 𝓕 P (stoppedProcess L τ) := hstop.1
  have hQ'τ : IsPredictableCovariation 𝓕 P (stoppedProcess L τ) (stoppedProcess L τ)
      (stoppedProcess Q' τ) := hstop.2.2
  have hbound := measure_totalSup_ge_le_of_predictableCovariation h𝓕 hLτ hQ'τ hε hδ
  have hLτ0 : ∀ ω, stoppedProcess L τ 0 ω = 0 := by
    intro ω
    rw [stoppedProcess_zero_time]
    simp [L]
  have hsup_fun : (fun s ω => stoppedProcess L τ s ω - stoppedProcess L τ 0 ω) =
      stoppedProcess L τ := by
    funext s ω
    rw [hLτ0 ω, sub_zero]
  have hsup_eq : ∀ ω, totalSup (fun s ω => stoppedProcess L τ s ω - stoppedProcess L τ 0 ω) ω =
      runningSup L t ω := by
    intro ω
    rw [hsup_fun]
    exact totalSup_stoppedProcess_const_time L t ω
  have htermQ' : ∀ ω, terminalValue (stoppedProcess Q' τ) ω = ENNReal.ofReal (Q' t ω) := by
    intro ω
    simp only [terminalValue]
    apply le_antisymm
    · refine iSup_le fun s => ?_
      rw [Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply]
      exact ENNReal.ofReal_le_ofReal (hQ'mono ω (min_le_right s t))
    · have h := le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (stoppedProcess Q' τ s ω)) t
      have hst : stoppedProcess Q' τ t ω = Q' t ω := by
        rw [Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply]
        simp
      simpa [hst] using h
  have hsetL : {ω | δ ≤ runningSup (fun s ω => M s ω - M 0 ω) t ω} =
      {ω | δ ≤ totalSup (fun s ω => stoppedProcess L τ s ω - stoppedProcess L τ 0 ω) ω} := by
    ext ω
    simp only [L, Set.mem_ofPred_eq, hsup_eq ω]
  have hsetQ : P {ω | ε ≤ terminalValue (stoppedProcess Q' τ) ω} =
      P {ω | ε ≤ ENNReal.ofReal (Q t ω)} := by
    have hQt_eq : ∀ᵐ ω ∂P, ENNReal.ofReal (Q t ω) = ENNReal.ofReal (Q' t ω) := by
      filter_upwards [hQind] with ω hω
      rw [hω t]
    refine measure_congr ?_
    filter_upwards [Eventually.of_forall htermQ', hQt_eq] with ω hterm hQt
    rw [hterm, hQt]
  calc P {ω | δ ≤ runningSup (fun s ω => M s ω - M 0 ω) t ω}
      = P {ω | δ ≤ totalSup (fun s ω => stoppedProcess L τ s ω - stoppedProcess L τ 0 ω) ω} := by
          rw [hsetL]
    _ ≤ 4 * ε / δ ^ 2 + P {ω | ε ≤ terminalValue (stoppedProcess Q' τ) ω} := hbound
    _ = 4 * ε / δ ^ 2 + P {ω | ε ≤ ENNReal.ofReal (Q t ω)} := by rw [hsetQ]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The terminal value depends only on the path. -/
private lemma terminalValue_congr_indistinguishable {Q Q' : ℝ≥0 → Ω → ℝ}
    (h : Indistinguishable P Q Q') : terminalValue Q =ᵐ[P] terminalValue Q' := by
  filter_upwards [h] with ω hω
  simp only [terminalValue]
  exact iSup_congr fun t => by rw [hω t]

/-- Step for [kallenberg2021], Proposition 20.1 (v), consequence: if the predictable quadratic
variation of a local `L²`-martingale is indistinguishable from `0`, then the process is almost
surely constant in time. -/
theorem indistinguishable_initial_of_predictableCovariation_zero
    (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M)
    (hQ : IsPredictableCovariation 𝓕 P M M Q)
    (hQzero : Indistinguishable P Q (fun _ _ => 0)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, M t ω = M 0 ω := by
  let L : ℝ≥0 → Ω → ℝ := fun t ω => M t ω - M 0 ω
  have htermQ_zero : terminalValue Q =ᵐ[P] 0 := by
    have h := terminalValue_congr_indistinguishable hQzero
    have hzeroTerm : terminalValue (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) = 0 := by
      funext ω
      simp [terminalValue]
    rwa [hzeroTerm] at h
  have hzero_event (ε : ℝ≥0∞) (hε : 0 < ε) :
      P {ω | ε ≤ terminalValue Q ω} = 0 := by
    have hset : P {ω | ε ≤ terminalValue Q ω} = P {ω | ε ≤ (0 : ℝ≥0∞)} := by
      refine measure_congr ?_
      filter_upwards [htermQ_zero] with ω hω
      simp [hω]
    have hempty : {ω : Ω | ε ≤ (0 : ℝ≥0∞)} = ∅ := by
      ext ω
      simp [not_le.mpr hε]
    rw [hempty, measure_empty] at hset
    exact hset
  have hfinite_zero : ∀ δ : ℝ≥0∞, 0 < δ → δ ≠ ∞ →
      P {ω | δ ≤ totalSup L ω} = 0 := by
    intro δ hδ hδ_top
    have hδ2_top : δ ^ 2 ≠ ∞ := ENNReal.pow_ne_top hδ_top
    have hbound_n (n : ℕ) : P {ω | δ ≤ totalSup L ω} ≤
        4 * (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) / δ ^ 2 := by
      have hεpos : (0 : ℝ≥0∞) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
        ENNReal.inv_pos.2 (by norm_num)
      have h := measure_totalSup_ge_le_of_predictableCovariation h𝓕 hM hQ hεpos hδ
      have hz : P {ω | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ terminalValue Q ω} = 0 :=
        hzero_event _ hεpos
      rw [hz, add_zero] at h
      simpa [L] using h
    have hc : (4 / δ ^ 2) ≠ ∞ := by finiteness
    have htend : Tendsto (fun n : ℕ => (4 / δ ^ 2) * (((n + 1 : ℕ) : ℝ≥0∞)⁻¹))
        atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
        ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      simpa using (ENNReal.Tendsto.const_mul hinv (Or.inr hc))
    have hbound_n' (n : ℕ) : P {ω | δ ≤ totalSup L ω} ≤
        (4 / δ ^ 2) * (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) := by
      refine (hbound_n n).trans (le_of_eq ?_)
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    have hA_le : P {ω | δ ≤ totalSup L ω} ≤ 0 :=
      ge_of_tendsto htend (Eventually.of_forall hbound_n')
    exact le_antisymm hA_le zero_le
  have hA_null (n : ℕ) :
      P {ω | (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ totalSup L ω} = 0 := by
    refine hfinite_zero _ ?_ ?_
    · exact ENNReal.inv_pos.2 (by norm_num)
    · exact ENNReal.inv_ne_top.2 (by norm_num)
  have hsubset : {ω | totalSup L ω ≠ 0} ⊆
      ⋃ n : ℕ, {ω | (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ totalSup L ω} := by
    intro ω hω
    have hpos : 0 < totalSup L ω := lt_of_le_of_ne zero_le (Ne.symm hω)
    have htend : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hpos)).exists
    exact Set.mem_iUnion.mpr ⟨n, le_of_lt hn⟩
  have hnull : P {ω | totalSup L ω ≠ 0} = 0 :=
    measure_mono_null hsubset (measure_iUnion_null hA_null)
  have hsup_zero : ∀ᵐ ω ∂P, totalSup L ω = 0 := by
    rw [ae_iff]
    exact hnull
  filter_upwards [hsup_zero] with ω hω t
  have hle : ‖L t ω‖ₑ ≤ totalSup L ω := le_iSup (fun s => ‖L s ω‖ₑ) t
  rw [hω] at hle
  have hnorm : ‖L t ω‖ₑ = 0 := le_antisymm hle zero_le
  rw [Real.enorm_eq_ofReal_abs] at hnorm
  have hLzero : L t ω = 0 := by
    have habs : |L t ω| = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hnorm) (abs_nonneg _)
    exact abs_eq_zero.mp habs
  exact sub_eq_zero.mp hLzero

/-- For positive `δ, η` in `[0, ∞]`, there is a positive `ε` with `4 * ε / δ² ≤ η / 2`. -/
private lemma exists_pos_four_mul_div_sq_le {δ η : ℝ≥0∞} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ 4 * ε / δ ^ 2 ≤ η / 2 := by
  by_cases hδ_top : δ = ∞
  · refine ⟨1, zero_lt_one, ?_⟩
    have hδ2 : (∞ : ℝ≥0∞) ^ 2 = ∞ := ENNReal.top_pow (by norm_num)
    rw [hδ_top, hδ2, ENNReal.div_top]
    exact zero_le
  · let ε : ℝ≥0∞ := δ ^ 2 * (η / 2) / 4
    have hδ2_0 : δ ^ 2 ≠ 0 := ENNReal.pow_ne_zero hδ.ne' 2
    have hδ2_top : δ ^ 2 ≠ ∞ := ENNReal.pow_ne_top hδ_top
    have hη2_pos : 0 < η / 2 := ENNReal.div_pos hη.ne' (by norm_num)
    have hε_pos : 0 < ε :=
      ENNReal.div_pos (ENNReal.mul_pos hδ2_0 hη2_pos.ne').ne' (by norm_num : (4 : ℝ≥0∞) ≠ ∞)
    refine ⟨ε, hε_pos, ?_⟩
    have hcalc : 4 * ε / δ ^ 2 = η / 2 := by
      dsimp only [ε]
      rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
      rw [mul_comm (δ ^ 2) (η / 2), ENNReal.mul_div_cancel_right hδ2_0 hδ2_top]
    rw [hcalc]

/-- [kallenberg2021], Proposition 20.1 (v): for local `L²`-martingales `M n`, if `⟨M n⟩_∞ → 0` in
probability, then `sup_t |M n t - M n 0| → 0` in probability. Both variables have values in
`[0, ∞]`. The converse fails for processes with jumps. -/
theorem tendstoInMeasure_totalSup_of_predictableCovariation
    (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℕ → ℝ≥0 → Ω → ℝ}
    (hM : ∀ n, IsLocalL2Martingale 𝓕 P (M n))
    (hQ : ∀ n, IsPredictableCovariation 𝓕 P (M n) (M n) (Q n))
    (hlim : TendstoInMeasure P (fun n => terminalValue (Q n)) atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n => totalSup fun t ω => M n t ω - M n 0 ω) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_zero_iff] at hlim ⊢
  intro δ hδ
  rw [ENNReal.tendsto_atTop_zero]
  intro η hη
  obtain ⟨ε, hε, hε_le⟩ := exists_pos_four_mul_div_sq_le hδ hη
  have hη2 : 0 < η / 2 := ENNReal.div_pos hη.ne' (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp (hlim ε hε)) (η / 2) hη2
  refine ⟨N, fun n hn => ?_⟩
  calc P {ω | δ ≤ totalSup (fun t ω => M n t ω - M n 0 ω) ω}
      ≤ 4 * ε / δ ^ 2 + P {ω | ε ≤ terminalValue (Q n) ω} :=
        measure_totalSup_ge_le_of_predictableCovariation h𝓕 (hM n) (hQ n) hε hδ
    _ ≤ η / 2 + η / 2 := add_le_add hε_le (hN n hn)
    _ = η := ENNReal.add_halves η
