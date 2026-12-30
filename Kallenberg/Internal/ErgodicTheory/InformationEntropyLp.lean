/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.InformationEntropyAlmostSure
public import Kallenberg.Internal.ErgodicTheory.VaryingFunctionErgodicTheorem
public import Kallenberg.Internal.ErgodicTheory.BirkhoffPointwiseConvergence
public import Kallenberg.Internal.ErgodicTheory.EntropyInformationBasics
public import Kallenberg.Internal.ErgodicTheory.ConditionalInformationBound
public import Kallenberg.Internal.ErgodicTheory.InformationEntropyChainRule

/-! # Auxiliary results

The Shannon, McMillan and Breiman theorem: convergence in L¹ and of the entropies.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.InformationLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

universe u v w

namespace Kallenberg.Internal.ErgodicTheory

/-- Step for [kallenberg2021], Theorem 25.29, on the space of the two-sided sequences: convergence
in `L¹` of `n⁻¹ I(x_1, …, x_n)` to `H(x_0 | x_{-1}, x_{-2}, …)`. -/
theorem tendsto_lintegral_abs_inv_mul_information_sub_condEntropy_of_ergodic_shift
    {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    {Q : Measure (ℤ → S)} [IsProbabilityMeasure Q]
    (herg : Ergodic (shiftPath (1 : ℤ) : (ℤ → S) → ℤ → S) Q)
    (hH : entropy Q (fun x : ℤ → S ↦ x 0) < ∞) :
    Tendsto (fun n : ℕ ↦ ∫⁻ x,
      (((n : ℝ≥0∞)⁻¹ * information Q (fun x (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ)) x -
          condEntropy (⨆ n, pastFiltration (S := S) n) Q (fun x : ℤ → S ↦ x 0)) +
        (condEntropy (⨆ n, pastFiltration (S := S) n) Q (fun x : ℤ → S ↦ x 0) -
          (n : ℝ≥0∞)⁻¹ * information Q (fun x (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ)) x)) ∂Q)
      atTop (𝓝 0) := by
  classical
  let T : (ℤ → S) → (ℤ → S) := shiftPath (1 : ℤ)
  let X0 : (ℤ → S) → S := fun x ↦ x 0
  let h : ℝ≥0∞ := condEntropy (⨆ n, pastFiltration (S := S) n) Q X0
  let g : ℕ → (ℤ → S) → ℝ≥0∞ := fun k x ↦ condInformationPast Q k x
  let gLim : (ℤ → S) → ℝ≥0∞ := fun x ↦ condInformationPastLimit Q x
  have hX0 : Measurable X0 := measurable_pi_apply 0
  have hT : MeasurePreserving T Q Q := herg.toMeasurePreserving
  have hT_shift : MeasurePreserving (shiftPath (1 : ℤ)) Q Q := herg.toMeasurePreserving
  have hmeas_g : ∀ k, Measurable (g k) := fun k ↦
    measurable_condInformation (P := Q) (pastFiltration (S := S) k) hX0
  have hmeas_gLim : Measurable gLim :=
    measurable_condInformation (P := Q) (⨆ n, pastFiltration (S := S) n) hX0
  have hcond_fin : h < ∞ := condEntropy_past_lt_top (S := S) (Q := Q) hH
  have hfin_sup : (∫⁻ x, (⨆ k, g k x) ∂Q) < ∞ := by
    have hbound := lintegral_iSup_condInformationPast_le_entropy_add_one (S := S) (Q := Q)
    have : (∫⁻ x, ⨆ k, condInformationPast Q k x ∂Q) < ∞ :=
      hbound.trans_lt (by simp [hH])
    simpa [g] using this
  have hae_sup_lt : ∀ᵐ x ∂Q, (⨆ k, g k x) < ∞ := by
    have hmeas : Measurable (fun x ↦ ⨆ k, g k x) := Measurable.iSup hmeas_g
    exact ae_lt_top hmeas hfin_sup.ne
  have hae_le : ∀ᵐ x ∂Q, gLim x ≤ ⨆ k, g k x := by
    filter_upwards [tendsto_condInformationPast (S := S) (Q := Q)] with x hx
    exact le_of_tendsto hx (Eventually.of_forall fun k ↦
      le_iSup (fun k ↦ g k x) k)
  have hae_g_fin : ∀ᵐ x ∂Q, gLim x < ∞ := by
    filter_upwards [hae_le, hae_sup_lt] with x hx hlt
    exact lt_of_le_of_lt hx hlt
  have hae_all_fin : ∀ᵐ x ∂Q, ∀ k : ℕ, g k x < ∞ := by
    filter_upwards [hae_sup_lt] with x hx k
    exact lt_of_le_of_lt (le_iSup (fun k ↦ g k x) k) hx
  let F : ℕ → ℕ → (ℤ → S) → ℝ := fun _ k x ↦ (g k (T x)).toReal
  let f : (ℤ → S) → ℝ := fun x ↦ (gLim (T x)).toReal
  let M : (ℤ → S) → ℝ≥0∞ := fun x ↦ ⨆ k, g k (T x)
  have hM_meas : Measurable M :=
    Measurable.iSup fun k ↦ (hmeas_g k).comp (measurable_shiftPath (1 : ℤ))
  have hfin_M : (∫⁻ x, M x ∂Q) < ∞ := by
    have hmeas_sup : Measurable (fun x ↦ ⨆ k, g k x) := Measurable.iSup hmeas_g
    have hmap := lintegral_map (μ := Q) (g := T) (f := fun x ↦ ⨆ k, g k x)
      hmeas_sup (measurable_shiftPath (1 : ℤ))
    rw [hT.map_eq] at hmap
    have hlin : (∫⁻ x, M x ∂Q) = ∫⁻ x, (⨆ k, g k x) ∂Q := hmap.symm
    rw [hlin]
    exact hfin_sup
  have hF : ∀ m k, Measurable (F m k) := by
    intro m k
    exact ENNReal.measurable_toReal.comp ((hmeas_g k).comp (measurable_shiftPath (1 : ℤ)))
  have hf_meas : Measurable f :=
    ENNReal.measurable_toReal.comp (hmeas_gLim.comp (measurable_shiftPath (1 : ℤ)))
  have hae_T_lim : ∀ᵐ x ∂Q, Tendsto (fun k ↦ g k (T x)) atTop (𝓝 (gLim (T x))) :=
    hT.quasiMeasurePreserving.ae (tendsto_condInformationPast (S := S) (Q := Q))
  have hae_T_fin : ∀ᵐ x ∂Q, gLim (T x) < ∞ :=
    hT.quasiMeasurePreserving.ae hae_g_fin
  have hae_le_T : ∀ᵐ x ∂Q, gLim (T x) ≤ M x :=
    hT.quasiMeasurePreserving.ae hae_le
  have hf_ae_le : ∀ᵐ x ∂Q, ‖f x‖ₑ ≤ M x := by
    filter_upwards [hae_le_T] with x hx
    calc ‖f x‖ₑ = ‖(gLim (T x)).toReal‖ₑ := rfl
      _ ≤ gLim (T x) := enorm_toReal_le _
      _ ≤ M x := hx
  have hf_int : Integrable f Q := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    exact (lintegral_mono_ae hf_ae_le).trans_lt hfin_M
  have hint_T : ∫ x, f x ∂Q = ∫ x, (gLim x).toReal ∂Q := by
    have hfm : AEStronglyMeasurable (fun y ↦ (gLim y).toReal) (Q.map T) := by
      rw [hT.map_eq]
      exact (ENNReal.measurable_toReal.comp hmeas_gLim).aestronglyMeasurable
    have h := integral_map (μ := Q) (φ := T) hT.measurable.aemeasurable
      (f := fun y ↦ (gLim y).toReal) hfm
    rw [hT.map_eq] at h
    simpa [f] using h.symm
  have hint_toReal : ∫ x, (gLim x).toReal ∂Q = (∫⁻ x, gLim x ∂Q).toReal :=
    integral_toReal hmeas_gLim.aemeasurable hae_g_fin
  have hlimit_real : ∫ x, f x ∂Q = h.toReal := by
    rw [hint_T, hint_toReal]
    rfl
  have herg_const : Q[f | MeasurableSpace.invariants T] =ᵐ[Q] fun _ ↦ h.toReal := by
    filter_upwards [Ergodic.condExp_invariants_ae_eq (μ := Q) herg hf_int] with x hx
    rw [hx, hlimit_real]
  have hlim_seq : Tendsto (fun k : ℕ ↦ eLpNorm (F 0 k - f) 1 Q) atTop (𝓝 0) := by
    have hbound_fin : (∫⁻ x, M x + M x ∂Q) ≠ ∞ := by
      rw [lintegral_add_left hM_meas M]
      exact (ENNReal.add_lt_top.mpr ⟨hfin_M, hfin_M⟩).ne
    have hmeas_norm : ∀ k : ℕ, Measurable (fun x : ℤ → S ↦ ‖(F 0 k - f) x‖ₑ) := fun k ↦
      ((hF 0 k).sub hf_meas).enorm
    have hbound : ∀ k : ℕ, (fun x : ℤ → S ↦ ‖(F 0 k - f) x‖ₑ) ≤ᵐ[Q]
        fun x ↦ M x + M x := by
      intro k
      filter_upwards [hae_le_T] with x hx
      calc ‖(F 0 k - f) x‖ₑ = ‖(g k (T x)).toReal - (gLim (T x)).toReal‖ₑ := rfl
        _ ≤ ‖(g k (T x)).toReal‖ₑ + ‖(gLim (T x)).toReal‖ₑ := enorm_sub_le
        _ ≤ g k (T x) + gLim (T x) :=
            add_le_add (enorm_toReal_le _) (enorm_toReal_le _)
        _ ≤ M x + M x := add_le_add (le_iSup (fun k ↦ g k (T x)) k) hx
    have hlim_pointwise : ∀ᵐ x ∂Q, Tendsto (fun k : ℕ ↦ ‖(F 0 k - f) x‖ₑ) atTop (𝓝 0) := by
      filter_upwards [hae_T_lim, hae_T_fin] with x hx hfin
      have hreal : Tendsto (fun k : ℕ ↦ (g k (T x)).toReal) atTop
          (𝓝 ((gLim (T x)).toReal)) :=
        (ENNReal.tendsto_toReal hfin.ne).comp hx
      have hsub := hreal.sub (tendsto_const_nhds (x := (gLim (T x)).toReal))
      have hnorm := hsub.enorm
      simpa [F, f] using hnorm
    have hdct := tendsto_lintegral_of_dominated_convergence (μ := Q)
      (bound := fun x ↦ M x + M x) (F := fun k x ↦ ‖(F 0 k - f) x‖ₑ)
      (f := fun _ ↦ 0) hmeas_norm hbound hbound_fin hlim_pointwise
    have hdct' : Tendsto (fun k : ℕ ↦ ∫⁻ x, ‖(F 0 k - f) x‖ₑ ∂Q) atTop (𝓝 0) := by
      simpa using hdct
    refine hdct'.congr' (Eventually.of_forall fun k ↦ ?_)
    exact (eLpNorm_one_eq_lintegral_enorm ((hF 0 k).sub hf_meas).aestronglyMeasurable).symm
  have hlim_prod : Tendsto (fun q : ℕ × ℕ ↦ eLpNorm (F q.1 q.2 - f) 1 Q)
      (atTop ×ˢ atTop) (𝓝 0) := by
    have h := hlim_seq.comp
      (tendsto_snd : Tendsto Prod.snd (atTop ×ˢ atTop : Filter (ℕ × ℕ)) atTop)
    exact h.congr' (Eventually.of_forall fun q ↦ by simp only [Function.comp_apply, F])
  have hbdd : ∀ k : ℕ, (⨆ m, eLpNorm (F m k) 1 Q) < ∞ := by
    intro k
    refine (iSup_le fun m ↦ ?_).trans_lt hfin_M
    calc eLpNorm (F m k) 1 Q
        = ∫⁻ x, ‖F m k x‖ₑ ∂Q :=
          eLpNorm_one_eq_lintegral_enorm (hF m k).aestronglyMeasurable
      _ ≤ ∫⁻ x, M x ∂Q := by
          refine lintegral_mono fun x ↦ ?_
          calc ‖F m k x‖ₑ = ‖(g k (T x)).toReal‖ₑ := rfl
            _ ≤ g k (T x) := enorm_toReal_le _
            _ ≤ M x := le_iSup (fun k ↦ g k (T x)) k
  have hT_id : MeasurePreserving T (Q.map id) (Q.map id) := by
    simpa using hT
  have hlim_id : Tendsto (fun q : ℕ × ℕ ↦ eLpNorm (F q.1 q.2 - f) 1 (Q.map id))
      (atTop ×ˢ atTop) (𝓝 0) := by
    simpa using hlim_prod
  have hbdd_id : ∀ k : ℕ, (⨆ m, eLpNorm (F m k) 1 (Q.map id)) < ∞ := by
    simpa using hbdd
  have hmk := tendsto_eLpNorm_inv_mul_sum_varying_sub_condExp_invariants
    (P := Q) (ξ := id) (T := T) (p := 1) (f := f) (F := F)
    measurable_id hT_id le_rfl ENNReal.one_ne_top hf_meas hF hlim_id hbdd_id
  have hdiag : Tendsto (fun n : ℕ ↦ (n, n)) atTop (atTop ×ˢ atTop) := by
    rw [tendsto_prod_iff']
    exact ⟨tendsto_id, tendsto_id⟩
  have hmk_diag := hmk.comp hdiag
  let avg : ℕ → (ℤ → S) → ℝ := fun n x ↦
    (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (g k (T^[k + 1] x)).toReal
  have hfun_eq : ∀ n : ℕ,
      (fun x : ℤ → S ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, F n k (T^[k] (id x)) -
        Q[fun x ↦ f (id x) | (MeasurableSpace.invariants T).comap id] x) =
      (fun x : ℤ → S ↦ avg n x - (Q[f | MeasurableSpace.invariants T]) x) := by
    intro n
    funext x
    have hsum : (∑ k ∈ Finset.range n, F n k (T^[k] x)) =
        ∑ k ∈ Finset.range n, (g k (T^[k + 1] x)).toReal := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [F]
      rw [← Function.iterate_succ_apply' T k x]
    have hid : (MeasurableSpace.invariants T).comap id = MeasurableSpace.invariants T := by
      simp
    simp only [id_eq]
    rw [hsum, hid]
  have hmk_diag' : Tendsto (fun n : ℕ ↦
      eLpNorm (fun x : ℤ → S ↦ avg n x - (Q[f | MeasurableSpace.invariants T]) x) 1 Q)
      atTop (𝓝 0) :=
    hmk_diag.congr' (Eventually.of_forall fun n ↦
      congrArg (fun G : (ℤ → S) → ℝ ↦ eLpNorm G 1 Q) (hfun_eq n))
  have hchain := information_eq_sum_condInformationPast (S := S) (Q := Q) hT_shift
  have hfin_shift : ∀ᵐ x ∂Q, ∀ k : ℕ, g k (T^[k + 1] x) < ∞ := by
    rw [ae_all_iff]
    intro k
    have hk : ∀ᵐ x ∂Q, g k x < ∞ := by
      filter_upwards [hae_all_fin] with x hx
      exact hx k
    have h := (hT.iterate (k + 1)).quasiMeasurePreserving.ae hk
    simpa [T] using h
  have htarget_eq : ∀ᶠ n : ℕ in atTop,
      (fun x : ℤ → S ↦
        (((n : ℝ≥0∞)⁻¹ * information Q (fun x (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ)) x - h) +
          (h - (n : ℝ≥0∞)⁻¹ * information Q (fun x (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ)) x))) =ᵐ[Q]
      (fun x : ℤ → S ↦ ‖avg n x - (Q[f | MeasurableSpace.invariants T]) x‖ₑ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    filter_upwards [hchain, hfin_shift, herg_const] with x hchainx hfinx hx_herg
    let an : ℝ≥0∞ :=
      (n : ℝ≥0∞)⁻¹ * information Q (fun x (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ)) x
    have han_eq : an = ENNReal.ofReal (avg n x) := by
      have h1 : an = (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, g k (T^[k + 1] x) := by
        simp only [an, hchainx n, g, T]
      rw [h1]
      exact inv_nat_mul_sum_eq_ofReal (Finset.range n) hn (fun k ↦ g k (T^[k + 1] x))
        (fun k _ ↦ (hfinx k).ne)
    have han_ne : an ≠ ∞ := by
      rw [han_eq]
      exact ENNReal.ofReal_ne_top
    have havg_nonneg : 0 ≤ avg n x := by
      refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) ?_
      exact Finset.sum_nonneg fun k _ ↦ ENNReal.toReal_nonneg
    change (an - h) + (h - an) = _
    rw [add_tsub_add_tsub_eq_ofReal_abs_toReal_sub han_ne hcond_fin.ne, han_eq,
      ENNReal.toReal_ofReal havg_nonneg, hx_herg]
    exact (Real.enorm_eq_ofReal_abs _).symm
  have hmk_diag_aes : ∀ n : ℕ,
      AEStronglyMeasurable (fun x : ℤ → S ↦ avg n x - (Q[f | MeasurableSpace.invariants T]) x) Q := by
    intro n
    have havg_meas : Measurable (avg n) := by
      refine Measurable.const_mul ?_ ((n : ℝ)⁻¹)
      refine Finset.measurable_sum _ fun k _ ↦ ?_
      exact ENNReal.measurable_toReal.comp
        ((hmeas_g k).comp ((measurable_shiftPath (1 : ℤ)).iterate (k + 1)))
    have hcond_aes : AEStronglyMeasurable (Q[f | MeasurableSpace.invariants T]) Q :=
      (stronglyMeasurable_condExp.mono (MeasurableSpace.invariants_le T)).aestronglyMeasurable
    exact havg_meas.aestronglyMeasurable.sub hcond_aes
  refine hmk_diag'.congr' ?_
  filter_upwards [htarget_eq] with n hn
  rw [eLpNorm_one_eq_lintegral_enorm (hmk_diag_aes n)]
  exact (lintegral_congr_ae hn).symm

/-- Step for [kallenberg2021], Theorem 25.29, on the space of the two-sided sequences: convergence
of the averages of the entropies `n⁻¹ H(x_1, …, x_n)` to `H(x_0 | x_{-1}, x_{-2}, …)`. -/
theorem tendsto_inv_mul_entropy_condEntropy_of_ergodic_shift
    {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    {Q : Measure (ℤ → S)} [IsProbabilityMeasure Q]
    (herg : Ergodic (shiftPath (1 : ℤ) : (ℤ → S) → ℤ → S) Q)
    (hH : entropy Q (fun x : ℤ → S ↦ x 0) < ∞) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ≥0∞)⁻¹ * entropy Q (fun x (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ))) atTop
      (𝓝 (condEntropy (⨆ n, pastFiltration (S := S) n) Q (fun x : ℤ → S ↦ x 0))) := by
  classical
  let X0 : (ℤ → S) → S := fun x ↦ x 0
  let h : ℝ≥0∞ := condEntropy (⨆ n, pastFiltration (S := S) n) Q X0
  let a : ℕ → (ℤ → S) → ℝ≥0∞ := fun n x ↦
    (n : ℝ≥0∞)⁻¹ * information Q (fun x (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ)) x
  have hcond_fin : h < ∞ := condEntropy_past_lt_top (S := S) (Q := Q) hH
  have ha_meas : ∀ n, Measurable (a n) := by
    intro n
    exact Measurable.const_mul
      (measurable_information (X := fun (x : ℤ → S) (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ))
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply ((i : ℕ) + 1 : ℤ)))
      ((n : ℝ≥0∞)⁻¹)
  have hdelta := tendsto_lintegral_abs_inv_mul_information_sub_condEntropy_of_ergodic_shift
    (S := S) (Q := Q) herg hH
  let δ : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ x, ((a n x - h) + (h - a n x)) ∂Q
  have ha_int : ∀ n : ℕ, ∫⁻ x, a n x ∂Q =
      (n : ℝ≥0∞)⁻¹ * entropy Q (fun x (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ)) := by
    intro n
    exact lintegral_const_mul (n : ℝ≥0∞)⁻¹
      (measurable_information (P := Q)
        (X := fun (x : ℤ → S) (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ))
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply ((i : ℕ) + 1 : ℤ)))
  have hupper : ∀ n : ℕ,
      (n : ℝ≥0∞)⁻¹ * entropy Q (fun x (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ)) ≤ h + δ n := by
    intro n
    rw [← ha_int n]
    calc ∫⁻ x, a n x ∂Q
        ≤ ∫⁻ x, (h + ((a n x - h) + (h - a n x))) ∂Q := by
          refine lintegral_mono fun x ↦ ?_
          calc a n x ≤ h + (a n x - h) := le_add_tsub
            _ ≤ h + ((a n x - h) + (h - a n x)) := by
                gcongr
                exact le_self_add
      _ = ∫⁻ x, h ∂Q + ∫⁻ x, ((a n x - h) + (h - a n x)) ∂Q := by
          rw [lintegral_add_left measurable_const]
      _ = h + δ n := by
          rw [lintegral_const]
          simp only [measure_univ, mul_one]
          rfl
  have hlower : ∀ n : ℕ,
      h - δ n ≤ (n : ℝ≥0∞)⁻¹ * entropy Q (fun x (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ)) := by
    intro n
    rw [← ha_int n]
    rw [tsub_le_iff_left, add_comm]
    calc h = ∫⁻ x, h ∂Q := by
          rw [lintegral_const]
          simp
      _ ≤ ∫⁻ x, (a n x + (h - a n x)) ∂Q := by
          refine lintegral_mono fun x ↦ ?_
          exact le_add_tsub
      _ = ∫⁻ x, a n x ∂Q + ∫⁻ x, (h - a n x) ∂Q := by
          rw [lintegral_add_left (ha_meas n)]
      _ ≤ ∫⁻ x, a n x ∂Q + δ n := by
          gcongr
          exact lintegral_mono fun x ↦ le_add_self
  have hlower_tendsto : Tendsto (fun n : ℕ ↦ h - δ n) atTop (𝓝 h) := by
    have hsub := ENNReal.Tendsto.sub (tendsto_const_nhds (x := h)) hdelta (Or.inl hcond_fin.ne)
    simpa using hsub
  have hupper_tendsto : Tendsto (fun n : ℕ ↦ h + δ n) atTop (𝓝 h) := by
    simpa using (tendsto_const_nhds (x := h)).add hdelta
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlower_tendsto hupper_tendsto hlower hupper

/-- A measurable integrand for the symmetric distance between an average information and a
constant. -/
private lemma measurable_sub_abs_integrand
    {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    {Q : Measure (ℤ → S)} (n : ℕ) (h : ℝ≥0∞) :
    Measurable (fun x : ℤ → S ↦
      (((n : ℝ≥0∞)⁻¹ * information Q (fun x (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ)) x - h) +
        (h - (n : ℝ≥0∞)⁻¹ * information Q (fun x (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ)) x))) := by
  have hinfo : Measurable (fun x : ℤ → S ↦
      information Q (fun x (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ)) x) :=
    measurable_information (X := fun (x : ℤ → S) (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ))
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply ((i : ℕ) + 1 : ℤ))
  have hmul : Measurable (fun x : ℤ → S ↦
      (n : ℝ≥0∞)⁻¹ * information Q (fun x (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ)) x) :=
    Measurable.const_mul hinfo _
  exact (hmul.sub measurable_const).add (measurable_const.sub hmul)

/-- [kallenberg2021], Theorem 25.29 (Shannon, McMillan, Breiman, Ionescu Tulcea), convergence in
`L¹`. The distance `|a - b|` of two numbers of `[0, ∞]` is written `(a - b) + (b - a)`, where the
subtraction is truncated at `0`; so no infinite value is hidden. -/
theorem tendsto_lintegral_abs_inv_mul_information_sub_condEntropy
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    {ξ : ℤ → Ω → S}
    (hξ : ∀ k, Measurable (ξ k))
    (herg : Ergodic (shiftPath 1 : (ℤ → S) → ℤ → S) (P.map fun ω k ↦ ξ k ω))
    (hH : entropy P (ξ 0) < ∞) :
    Tendsto (fun n : ℕ ↦ ∫⁻ ω,
      (((n : ℝ≥0∞)⁻¹ * information P (fun ω (i : Fin n) ↦ ξ ((i : ℕ) + 1 : ℤ) ω) ω -
          condEntropy (⨆ k : ℕ, MeasurableSpace.comap (ξ (-(k + 1 : ℤ))) inferInstance) P (ξ 0)) +
        (condEntropy (⨆ k : ℕ, MeasurableSpace.comap (ξ (-(k + 1 : ℤ))) inferInstance) P (ξ 0) -
          (n : ℝ≥0∞)⁻¹ * information P (fun ω (i : Fin n) ↦ ξ ((i : ℕ) + 1 : ℤ) ω) ω)) ∂P) atTop (𝓝 0) := by
  classical
  let path : Ω → ℤ → S := fun ω k ↦ ξ k ω
  have hpath : Measurable path := measurable_pi_iff.mpr hξ
  let Q : Measure (ℤ → S) := P.map path
  have hQprob : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hpath.aemeasurable).mpr inferInstance
  have hpath_mp : MeasurePreserving path P Q := ⟨hpath, rfl⟩
  let X0 : (ℤ → S) → S := fun x ↦ x 0
  have hX0 : Measurable X0 := measurable_pi_apply 0
  have hH_Q : entropy Q X0 < ∞ := by
    have hred := entropy_comp_measurePreserving (P := Q) (P' := P) hpath_mp
      (X := X0) hX0
    have hcomp : X0 ∘ path = ξ 0 := rfl
    rw [hcomp] at hred
    rw [← hred]
    exact hH
  have hergQ : Ergodic (shiftPath 1 : (ℤ → S) → ℤ → S) Q := herg
  let hP : ℝ≥0∞ :=
    condEntropy (⨆ k : ℕ, MeasurableSpace.comap (ξ (-(k + 1 : ℤ))) inferInstance) P (ξ 0)
  let hQ : ℝ≥0∞ := condEntropy (⨆ n, pastFiltration (S := S) n) Q X0
  have hcondEnt_eq : hP = hQ := by
    change condEntropy (⨆ k : ℕ, MeasurableSpace.comap (ξ (-(k + 1 : ℤ))) inferInstance) P (ξ 0) =
      condEntropy (⨆ n, pastFiltration (S := S) n) Q (fun x : ℤ → S ↦ x 0)
    rw [comap_iSup_shift_coord ξ, ← iSup_pastFiltration]
    have hle : (⨆ n, pastFiltration (S := S) n) ≤ (inferInstance : MeasurableSpace (ℤ → S)) :=
      iSup_le fun n ↦ (pastFiltration (S := S)).le n
    have hred := condEntropy_comp_measurePreserving (P := Q) (P' := P) hpath_mp
      (⨆ n, pastFiltration (S := S) n) hle (X := X0) hX0
    have hcomp : X0 ∘ path = ξ 0 := rfl
    rw [hcomp] at hred
    exact hred
  have hcanon := tendsto_lintegral_abs_inv_mul_information_sub_condEntropy_of_ergodic_shift
    (S := S) (Q := Q) hergQ hH_Q
  have hinfo_n : ∀ n : ℕ,
      information P (fun ω (i : Fin n) ↦ ξ ((i : ℕ) + 1 : ℤ) ω) =
        fun ω ↦ information Q (fun x (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ)) (path ω) := by
    intro n
    exact information_comp_measurePreserving (P := Q) (P' := P) hpath_mp
      (X := fun (x : ℤ → S) (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ))
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply ((i : ℕ) + 1 : ℤ))
  have hseq_eq : (fun n : ℕ ↦ ∫⁻ ω,
      (((n : ℝ≥0∞)⁻¹ * information P (fun ω (i : Fin n) ↦ ξ ((i : ℕ) + 1 : ℤ) ω) ω - hP) +
        (hP - (n : ℝ≥0∞)⁻¹ * information P (fun ω (i : Fin n) ↦ ξ ((i : ℕ) + 1 : ℤ) ω) ω)) ∂P) =
      fun n : ℕ ↦ ∫⁻ x,
      (((n : ℝ≥0∞)⁻¹ * information Q (fun x (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ)) x - hQ) +
        (hQ - (n : ℝ≥0∞)⁻¹ * information Q (fun x (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ)) x)) ∂Q := by
    funext n
    have hfun : (fun ω ↦
        (((n : ℝ≥0∞)⁻¹ * information P (fun ω (i : Fin n) ↦ ξ ((i : ℕ) + 1 : ℤ) ω) ω - hP) +
          (hP - (n : ℝ≥0∞)⁻¹ * information P (fun ω (i : Fin n) ↦ ξ ((i : ℕ) + 1 : ℤ) ω) ω))) =
        (fun x ↦
          (((n : ℝ≥0∞)⁻¹ * information Q (fun x (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ)) x - hQ) +
            (hQ - (n : ℝ≥0∞)⁻¹ * information Q (fun x (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ)) x))) ∘ path := by
      funext ω
      simp only [Function.comp_apply]
      rw [congrFun (hinfo_n n) ω, hcondEnt_eq]
    rw [hfun]
    exact hpath_mp.lintegral_comp (measurable_sub_abs_integrand (Q := Q) n hQ)
  rw [hseq_eq]
  exact hcanon

/-- [kallenberg2021], before Theorem 25.29: under the same hypotheses, the averages
`n⁻¹ H(ξ_1, …, ξ_n)` of the entropies in formula (27) have the same limit as the averages of
the information. -/
theorem tendsto_inv_mul_entropy_condEntropy
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    {ξ : ℤ → Ω → S}
    (hξ : ∀ k, Measurable (ξ k))
    (herg : Ergodic (shiftPath 1 : (ℤ → S) → ℤ → S) (P.map fun ω k ↦ ξ k ω))
    (hH : entropy P (ξ 0) < ∞) :
    Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * entropy P (fun ω (i : Fin n) ↦ ξ ((i : ℕ) + 1 : ℤ) ω)) atTop
      (𝓝 (condEntropy (⨆ k : ℕ, MeasurableSpace.comap (ξ (-(k + 1 : ℤ))) inferInstance) P (ξ 0))) := by
  classical
  let path : Ω → ℤ → S := fun ω k ↦ ξ k ω
  have hpath : Measurable path := measurable_pi_iff.mpr hξ
  let Q : Measure (ℤ → S) := P.map path
  have hQprob : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hpath.aemeasurable).mpr inferInstance
  have hpath_mp : MeasurePreserving path P Q := ⟨hpath, rfl⟩
  let X0 : (ℤ → S) → S := fun x ↦ x 0
  have hX0 : Measurable X0 := measurable_pi_apply 0
  have hH_Q : entropy Q X0 < ∞ := by
    have hred := entropy_comp_measurePreserving (P := Q) (P' := P) hpath_mp
      (X := X0) hX0
    have hcomp : X0 ∘ path = ξ 0 := rfl
    rw [hcomp] at hred
    rw [← hred]
    exact hH
  have hergQ : Ergodic (shiftPath 1 : (ℤ → S) → ℤ → S) Q := herg
  have hcondEnt_eq :
      condEntropy (⨆ k : ℕ, MeasurableSpace.comap (ξ (-(k + 1 : ℤ))) inferInstance) P (ξ 0) =
        condEntropy (⨆ n, pastFiltration (S := S) n) Q X0 := by
    rw [comap_iSup_shift_coord ξ, ← iSup_pastFiltration]
    have hle : (⨆ n, pastFiltration (S := S) n) ≤ (inferInstance : MeasurableSpace (ℤ → S)) :=
      iSup_le fun n ↦ (pastFiltration (S := S)).le n
    have hred := condEntropy_comp_measurePreserving (P := Q) (P' := P) hpath_mp
      (⨆ n, pastFiltration (S := S) n) hle (X := X0) hX0
    have hcomp : X0 ∘ path = ξ 0 := rfl
    rw [hcomp] at hred
    exact hred
  have hcanon := tendsto_inv_mul_entropy_condEntropy_of_ergodic_shift (S := S) (Q := Q) hergQ hH_Q
  have hentropy_n : ∀ n : ℕ, entropy P (fun ω (i : Fin n) ↦ ξ ((i : ℕ) + 1 : ℤ) ω) =
      entropy Q (fun x (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ)) := by
    intro n
    exact entropy_comp_measurePreserving (P := Q) (P' := P) hpath_mp
      (X := fun (x : ℤ → S) (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ))
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply ((i : ℕ) + 1 : ℤ))
  have hseq_eq : (fun n : ℕ ↦
        (n : ℝ≥0∞)⁻¹ * entropy P (fun ω (i : Fin n) ↦ ξ ((i : ℕ) + 1 : ℤ) ω)) =
      fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * entropy Q (fun x (i : Fin n) ↦ x ((i : ℕ) + 1 : ℤ)) := by
    funext n
    rw [hentropy_n n]
  rw [hseq_eq, hcondEnt_eq]
  exact hcanon

end Kallenberg.Internal.ErgodicTheory
