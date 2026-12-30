/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Internal.Feller.ZeroAtInfty
public import Kallenberg.Internal.Feller.ResolventSupermartingale
public import Kallenberg.Internal.Feller.ResolventRangeDensity
public import Kallenberg.Internal.Feller.SemigroupContinuityEquations
public import Kallenberg.Internal.Feller.CompactifiedSemigroupChecks
public import Kallenberg.Martingale.ContinuousTime
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.LeftRightNhds

/-! # Auxiliary results ([kallenberg2021], 17.15 (i): regularization of a Feller process)

Lemmas for the proofs of the statements of `Kallenberg.Feller.Regularization`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ZeroAtInfty
namespace Kallenberg.Internal.Feller
variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

private lemma fellerResolvent_nonneg (hT : IsFellerSemigroup T) {f : C₀(S, ℝ)}
    (hf : ∀ x, 0 ≤ f x) (x : S) : 0 ≤ fellerResolvent T 1 f x := by
  rw [(fellerResolvent_apply hT zero_lt_one f x).2.2]
  apply integral_nonneg
  intro t
  exact mul_nonneg (Real.exp_pos _).le (hT.nonneg t f hf x)

private lemma fellerResolvent_pos_of_pos (hT : IsFellerSemigroup T) {f : C₀(S, ℝ)}
    (hf : ∀ x, 0 < f x) (x : S) : 0 < fellerResolvent T 1 f x := by
  have hnonneg : ∀ x, 0 ≤ f x := fun x ↦ (hf x).le
  rw [(fellerResolvent_apply hT zero_lt_one f x).2.2]
  apply (integral_pos_iff_support_of_nonneg
    (fun t ↦ mul_nonneg (Real.exp_pos _).le (hT.nonneg t f hnonneg x))
    (integrable_weighted_semigroup_apply hT zero_lt_one f x)).2
  obtain ⟨δ, hδ, hbound⟩ := Metric.tendsto_nhds_nhds.1 (hT.tendsto_zero f x) (f x) (hf x)
  let δ' : ℝ≥0 := ⟨δ, hδ.le⟩
  have hδ' : 0 < δ' := hδ
  have hne (t : ℝ≥0) (ht : t < δ') :
      Real.exp (-1 * (t : ℝ)) * T t f x ≠ 0 := by
    apply ne_of_gt
    apply mul_pos (Real.exp_pos _)
    by_contra! hzero
    have hzero' : T t f x = 0 := le_antisymm hzero (hT.nonneg t f hnonneg x)
    have hdist : dist t 0 < δ := by
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg]
      exact ht
    have := hbound hdist
    rw [hzero', Real.dist_eq, zero_sub, abs_neg, abs_of_pos (hf x)] at this
    exact (lt_irrefl _ this).elim
  have hIio : 0 < lebesgueNNReal (Set.Iio δ') := by
    have hcomap : lebesgueNNReal (Set.Iio δ') =
        volume (((↑) : ℝ≥0 → ℝ) '' Set.Iio δ') := by
      exact (MeasurableEmbedding.subtype_coe measurableSet_Ici).comap_apply volume _
    rw [hcomap]
    have himage : ((↑) : ℝ≥0 → ℝ) '' Set.Iio δ' = Set.Ico 0 (δ : ℝ) := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t.coe_nonneg, ht⟩
      · rintro ⟨hy0, hyδ⟩
        exact ⟨⟨y, hy0⟩, hyδ, rfl⟩
    rw [himage, Real.volume_Ico]
    simpa using ENNReal.ofReal_pos.mpr hδ
  exact hIio.trans_le (measure_mono fun t ht ↦ hne t ht)

/-- A countable nonnegative family whose resolvents embed the one-point compactification. -/
theorem exists_isClosedEmbedding_fellerResolvent (hT : IsFellerSemigroup T) :
    ∃ f : ℕ → C₀(S, ℝ), (∀ k x, 0 ≤ f k x) ∧ (∀ x, 0 < f 0 x) ∧
      Topology.IsClosedEmbedding
        (fun z : OnePoint S ↦ fun k ↦ (fellerResolvent T 1 (f k)).toOnePoint z) ∧
      ∀ z : OnePoint S, (fellerResolvent T 1 (f 0)).toOnePoint z = 0 ↔ z = OnePoint.infty := by
  let _ : SecondCountableTopology C₀(S, ℝ) := secondCountableTopology_zeroAtInfty
  have hRdense : Dense (Set.range (fellerResolvent T 1)) :=
    (range_fellerResolvent_eq_and_dense hT).2 1 zero_lt_one
  let _ : Nonempty (Set.range (fellerResolvent T 1)) :=
    ⟨⟨0, ⟨0, map_zero _⟩⟩⟩
  let g : ℕ → C₀(S, ℝ) := fun n ↦
    (TopologicalSpace.denseSeq (Set.range (fellerResolvent T 1)) n : C₀(S, ℝ))
  have hg : DenseRange g := by
    have h := hRdense.denseRange_val.comp
      (TopologicalSpace.denseRange_denseSeq (Set.range (fellerResolvent T 1))) continuous_subtype_val
    simpa only [g, Function.comp_def] using h
  choose a ha using fun n ↦
    (TopologicalSpace.denseSeq (Set.range (fellerResolvent T 1)) n).2
  obtain ⟨f₀, hf₀pos, -⟩ := exists_forall_pos S
  let f : ℕ → C₀(S, ℝ) := fun k ↦ Nat.rec f₀ (fun j _ ↦
    if (Nat.unpair j).2 = 0 then zeroAtInftyPosPart (a (Nat.unpair j).1)
    else zeroAtInftyPosPart (-a (Nat.unpair j).1)) k
  have hf (k : ℕ) (x : S) : 0 ≤ f k x := by
    cases k with
    | zero => exact (hf₀pos x).le
    | succ j =>
      dsimp only [f]
      split_ifs <;> exact zeroAtInftyPosPart_nonneg _ _
  have hdecomp (n : ℕ) : fellerResolvent T 1 (a n) =
      fellerResolvent T 1 (f (Nat.pair n 0 + 1)) -
        fellerResolvent T 1 (f (Nat.pair n 1 + 1)) := by
    rw [show f (Nat.pair n 0 + 1) = zeroAtInftyPosPart (a n) by simp [f],
      show f (Nat.pair n 1 + 1) = zeroAtInftyPosPart (-a n) by simp [f],
      ← map_sub, zeroAtInftyPosPart_sub_zeroAtInftyPosPart_neg]
  have hga (n : ℕ) : fellerResolvent T 1 (a n) = g n := ha n
  have hinj : Function.Injective
      (fun z : OnePoint S ↦ fun k ↦ (fellerResolvent T 1 (f k)).toOnePoint z) := by
    intro z w hzw
    have hzw' (k : ℕ) : (fellerResolvent T 1 (f k)).toOnePoint z =
        (fellerResolvent T 1 (f k)).toOnePoint w := congrFun hzw k
    apply eq_of_forall_toOnePoint z w
    have hcont (y : OnePoint S) : Continuous (fun h : C₀(S, ℝ) ↦ h.toOnePoint y) :=
      (continuous_eval_const y).comp isometry_toOnePoint.continuous
    let A : Set C₀(S, ℝ) := {h | h.toOnePoint z = h.toOnePoint w}
    have hA : IsClosed A := isClosed_eq (hcont z) (hcont w)
    have hsub_eval (u v : C₀(S, ℝ)) (y : OnePoint S) :
        (u - v).toOnePoint y = u.toOnePoint y - v.toOnePoint y := by
      induction y using OnePoint.rec with
      | infty => simp
      | coe x => rfl
    have hrange : Set.range g ⊆ A := by
      rintro _ ⟨n, rfl⟩
      change (g n).toOnePoint z = (g n).toOnePoint w
      simp_rw [← hga n, hdecomp n, hsub_eval]
      exact congrArg₂ (· - ·) (hzw' (Nat.pair n 0 + 1)) (hzw' (Nat.pair n 1 + 1))
    have hsub : closure (Set.range g) ⊆ A := closure_minimal hrange hA
    rw [hg.closure_eq] at hsub
    intro h
    exact hsub (Set.mem_univ h)
  refine ⟨f, hf, hf₀pos, ?_, ?_⟩
  · apply Continuous.isClosedEmbedding _ hinj
    exact continuous_pi fun k ↦ (fellerResolvent T 1 (f k)).toOnePoint.continuous
  · intro z
    induction z using OnePoint.rec with
    | infty => simp
    | coe x =>
      simp only [ZeroAtInftyContinuousMap.toOnePoint_coe, OnePoint.coe_ne_infty, iff_false]
      exact (fellerResolvent_pos_of_pos hT hf₀pos x).ne'

end Kallenberg.Internal.Feller

namespace Kallenberg.Internal.Feller

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ZeroAtInfty

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

private lemma integrable_continuous_comp {K Ω : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (g : C(K, ℝ)) {Y : Ω → K} (hY : Measurable Y) :
    Integrable (fun ω ↦ g (Y ω)) P := by
  apply Integrable.of_bound ((g.continuous.measurable.comp hY).aestronglyMeasurable) ‖g‖
  exact ae_of_all _ fun ω ↦ g.norm_coe_le_norm (Y ω)

private lemma joint_integral_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → OnePoint S}
    (hX : IsFellerProcess T X 𝓕 P) (X₀ : ℝ≥0 → Ω → OnePoint S) (N : Set Ω) (hN : P N = 0)
    (t : ℝ≥0) (q : ℕ → ℝ≥0) (hq : Tendsto q atTop (𝓝[>] t))
    (hqle : ∀ n, t ≤ q n) (hgood : ∀ ω ∉ N, Tendsto (fun n ↦ X (q n) ω) atTop (𝓝 (X₀ t ω)))
    (g h : C(OnePoint S, ℝ)) :
    (∫ ω, g (X t ω) * h (X₀ t ω) ∂P) = ∫ ω, g (X t ω) * h (X t ω) ∂P := by
  obtain ⟨μ, hμ, hXμ⟩ := hX.exists_kernels
  have hT : IsFellerSemigroup T := hX.isFellerSemigroup
  have hXm (s : ℝ≥0) : Measurable (X s) := (hXμ.adapted s).mono (𝓕.le s) le_rfl
  have hgF : StronglyMeasurable[𝓕 t] (fun ω ↦ g (X t ω)) :=
    (g.continuous.measurable.comp (hXμ.adapted t)).stronglyMeasurable
  let h₀ : C₀(S, ℝ) := h.toZeroAtInfty
  have hdecomp (z : OnePoint S) : h z = h OnePoint.infty + h₀.toOnePoint z := by
    induction z using OnePoint.rec with
    | infty => simp
    | coe x =>
      change h x = h OnePoint.infty + (h x - h OnePoint.infty)
      ring
  have hce (n : ℕ) : P[fun ω ↦ h (X (q n) ω) | 𝓕 t] =ᵐ[P]
      fun ω ↦ h OnePoint.infty + (T (q n - t) h₀).toOnePoint (X t ω) := by
    have hadd := condExp_add (μ := P) (m := 𝓕 t) (integrable_const (h OnePoint.infty))
      (integrable_continuous_comp h₀.toOnePoint (hXm (q n)))
    have hc := condExp_toOnePoint_ae_eq hX (hqle n) h₀
    have hconst := condExp_const (μ := P) (m := 𝓕 t) (𝓕.le t) (h OnePoint.infty)
    filter_upwards [hadd, hc] with ω h₁ h₂
    have heq : (fun ω ↦ h (X (q n) ω)) = (fun _ ↦ h OnePoint.infty) +
        (fun ω ↦ h₀.toOnePoint (X (q n) ω)) := by
      funext ω
      rw [Pi.add_apply, ← hdecomp]
    rw [heq, h₁, Pi.add_apply, h₂, hconst]
  have hpull (n : ℕ) : P[(fun ω ↦ g (X t ω)) * (fun ω ↦ h (X (q n) ω)) | 𝓕 t] =ᵐ[P]
      (fun ω ↦ g (X t ω)) * P[fun ω ↦ h (X (q n) ω) | 𝓕 t] := by
    apply condExp_stronglyMeasurable_mul_of_bound (𝓕.le t) hgF
      (integrable_continuous_comp h (hXm (q n))) ‖g‖
    exact ae_of_all _ fun ω ↦ g.norm_coe_le_norm (X t ω)
  have hcond (n : ℕ) : (∫ ω, g (X t ω) * h (X (q n) ω) ∂P) =
      ∫ ω, g (X t ω) * (h OnePoint.infty + (T (q n - t) h₀).toOnePoint (X t ω)) ∂P := by
    calc
      (∫ ω, g (X t ω) * h (X (q n) ω) ∂P) =
          ∫ ω, P[(fun ω ↦ g (X t ω)) * (fun ω ↦ h (X (q n) ω)) | 𝓕 t] ω ∂P :=
        (integral_condExp (𝓕.le t)).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hpull n, hce n] with ω h₁ h₂
        simp only [Pi.mul_apply] at h₁ ⊢
        rw [h₁, h₂]
  have hdiff : Tendsto (fun n ↦ q n - t) atTop (𝓝 0) := by
    have hc : Tendsto (fun s : ℝ≥0 ↦ s - t) (𝓝 t) (𝓝 (t - t)) :=
      (continuous_id.sub continuous_const).tendsto t
    simpa only [Function.comp_def, tsub_self] using hc.comp (hq.mono_right nhdsWithin_le_nhds)
  have hsem : Tendsto (fun n ↦ T (q n - t) h₀) atTop (𝓝 h₀) := by
    have hc : Tendsto (fun r : ℝ≥0 ↦ T r h₀) (𝓝 0) (𝓝 (T 0 h₀)) :=
      ((continuous_and_sub_eq_integral hT).1 h₀).continuousAt.tendsto
    simpa only [Function.comp_def, hT.zero, ContinuousLinearMap.id_apply] using hc.comp hdiff
  have hA : Tendsto (fun n ↦ ∫ ω, g (X t ω) * h (X (q n) ω) ∂P) atTop
      (𝓝 (∫ ω, g (X t ω) * h (X₀ t ω) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖ * ‖h‖)
    · intro n
      exact (((g.continuous.measurable.comp (hXm t)).mul
        (h.continuous.measurable.comp (hXm (q n)))).aestronglyMeasurable)
    · exact integrable_const _
    · intro n
      exact ae_of_all _ fun ω ↦ norm_mul_le_of_le (g.norm_coe_le_norm _) (h.norm_coe_le_norm _)
    · filter_upwards [show ∀ᵐ ω ∂P, ω ∉ N from ae_iff.2 (by simpa using hN)] with ω hω
      exact tendsto_const_nhds.mul ((h.continuous.tendsto (X₀ t ω)).comp (hgood ω hω))
  have hC : Tendsto (fun n ↦ ∫ ω, g (X t ω) *
      (h OnePoint.infty + (T (q n - t) h₀).toOnePoint (X t ω)) ∂P) atTop
      (𝓝 (∫ ω, g (X t ω) * h (X t ω) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖ * (‖h‖ + ‖h₀‖))
    · intro n
      exact (((g.continuous.measurable.comp (hXm t)).mul
        ((continuous_const.add (T (q n - t) h₀).toOnePoint.continuous).measurable.comp
          (hXm t))).aestronglyMeasurable)
    · exact integrable_const _
    · intro n
      apply ae_of_all _ fun ω ↦ ?_
      rw [norm_mul]
      apply mul_le_mul (g.norm_coe_le_norm _) _ (norm_nonneg _) (norm_nonneg _)
      calc
        ‖h OnePoint.infty + (T (q n - t) h₀).toOnePoint (X t ω)‖ ≤
            ‖h OnePoint.infty‖ + ‖(T (q n - t) h₀).toOnePoint (X t ω)‖ := norm_add_le _ _
        _ ≤ ‖h‖ + ‖h₀‖ := by
          apply add_le_add (h.norm_coe_le_norm _)
          induction X t ω using OnePoint.rec with
          | infty => simp
          | coe x =>
            exact ((T (q n - t) h₀).toBCF.norm_coe_le_norm x).trans
              (norm_semigroup_le hT h₀ (q n - t))
    · apply ae_of_all _ fun ω ↦ ?_
      have heval : Tendsto (fun n ↦ (T (q n - t) h₀).toOnePoint (X t ω)) atTop
          (𝓝 (h₀.toOnePoint (X t ω))) :=
        (((continuous_eval_const (X t ω)).comp isometry_toOnePoint.continuous).continuousAt.tendsto).comp
          hsem
      simpa only [hdecomp (X t ω)] using tendsto_const_nhds.mul (tendsto_const_nhds.add heval)
  exact tendsto_nhds_unique hA (hC.congr' (Eventually.of_forall fun n ↦ (hcond n).symm))

end Kallenberg.Internal.Feller

namespace Kallenberg.Internal.Feller

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ZeroAtInfty

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

private lemma ae_eq_regularized {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → OnePoint S}
    (hX : IsFellerProcess T X 𝓕 P) (X₀ : ℝ≥0 → Ω → OnePoint S) (N : Set Ω) (hN : P N = 0)
    (t : ℝ≥0) (q : ℕ → ℝ≥0) (hq : Tendsto q atTop (𝓝[>] t))
    (hqle : ∀ n, t ≤ q n)
    (hgood : ∀ ω ∉ N, Tendsto (fun n ↦ X (q n) ω) atTop (𝓝 (X₀ t ω)))
    (h : C(OnePoint S, ℝ)) : (fun ω ↦ h (X t ω)) =ᵐ[P] fun ω ↦ h (X₀ t ω) := by
  let _ : PolishSpace (OnePoint S) := polishSpace_onePoint S
  obtain ⟨μ, hμ, hXμ⟩ := hX.exists_kernels
  have hXm (s : ℝ≥0) : Measurable (X s) := (hXμ.adapted s).mono (𝓕.le s) le_rfl
  have hNae : ∀ᵐ ω ∂P, ω ∉ N := ae_iff.2 (by simpa using hN)
  have hX₀meas : AEMeasurable (X₀ t) P := by
    apply aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (hXm (q n)).aemeasurable)
    filter_upwards [hNae] with ω hω
    exact hgood ω hω
  have h₁ := joint_integral_eq hX X₀ N hN t q hq hqle hgood h h
  have h₂ := joint_integral_eq hX X₀ N hN t q hq hqle hgood 1 (h * h)
  simp only [ContinuousMap.one_apply, one_mul, ContinuousMap.mul_apply] at h₂
  have hAi : Integrable (fun ω ↦ h (X t ω)) P := integrable_continuous_comp h (hXm t)
  have hBi : Integrable (fun ω ↦ h (X₀ t ω)) P := by
    apply Integrable.of_bound ((h.continuous.measurable.comp_aemeasurable hX₀meas).aestronglyMeasurable) ‖h‖
    exact ae_of_all _ fun ω ↦ h.norm_coe_le_norm _
  have hFmeas : AEStronglyMeasurable (fun ω ↦ (h (X t ω) - h (X₀ t ω)) ^ 2) P :=
    (((h.continuous.measurable.comp (hXm t)).aemeasurable.sub
      (h.continuous.measurable.comp_aemeasurable hX₀meas)).pow_const 2).aestronglyMeasurable
  have hFint : Integrable (fun ω ↦ (h (X t ω) - h (X₀ t ω)) ^ 2) P := by
    apply Integrable.of_bound hFmeas ((2 * ‖h‖) ^ 2)
    apply ae_of_all _ fun ω ↦ ?_
    rw [norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    calc
      ‖h (X t ω) - h (X₀ t ω)‖ ≤ ‖h (X t ω)‖ + ‖h (X₀ t ω)‖ := norm_sub_le _ _
      _ ≤ ‖h‖ + ‖h‖ := add_le_add (h.norm_coe_le_norm _) (h.norm_coe_le_norm _)
      _ = 2 * ‖h‖ := by ring
  have hA2i : Integrable (fun ω ↦ h (X t ω) ^ 2) P := by
    simpa only [pow_two, ContinuousMap.mul_apply] using integrable_continuous_comp (h * h) (hXm t)
  have hB2i : Integrable (fun ω ↦ h (X₀ t ω) ^ 2) P := by
    apply Integrable.of_bound (((h.continuous.measurable.comp_aemeasurable hX₀meas).pow_const 2).aestronglyMeasurable)
      (‖h‖ ^ 2)
    exact ae_of_all _ fun ω ↦ by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h.norm_coe_le_norm _) 2
  have hABi : Integrable (fun ω ↦ h (X t ω) * h (X₀ t ω)) P := by
    apply Integrable.of_bound (((h.continuous.measurable.comp (hXm t)).aemeasurable.mul
      (h.continuous.measurable.comp_aemeasurable hX₀meas)).aestronglyMeasurable) (‖h‖ * ‖h‖)
    exact ae_of_all _ fun ω ↦ norm_mul_le_of_le (h.norm_coe_le_norm _) (h.norm_coe_le_norm _)
  simp only [← pow_two] at h₁ h₂
  have hzero : (∫ ω, (h (X t ω) - h (X₀ t ω)) ^ 2 ∂P) = 0 := by
    calc
      (∫ ω, (h (X t ω) - h (X₀ t ω)) ^ 2 ∂P) =
          ∫ ω, h (X t ω) ^ 2 + h (X₀ t ω) ^ 2 -
            2 * (h (X t ω) * h (X₀ t ω)) ∂P := by
        apply integral_congr_ae
        exact ae_of_all _ fun ω ↦ by ring
      _ = (∫ ω, h (X t ω) ^ 2 ∂P) + (∫ ω, h (X₀ t ω) ^ 2 ∂P) -
            2 * ∫ ω, h (X t ω) * h (X₀ t ω) ∂P := by
        change (∫ ω, (((fun ω ↦ h (X t ω) ^ 2) + (fun ω ↦ h (X₀ t ω) ^ 2)) -
          (fun ω ↦ 2 * (h (X t ω) * h (X₀ t ω)))) ω ∂P) = _
        exact (integral_sub (hA2i.add hB2i) (hABi.const_mul 2)).trans
          (congrArg₂ (· - ·) (integral_add hA2i hB2i) (integral_const_mul 2 _))
      _ = 0 := by rw [h₁, h₂]; ring
  have hF := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) hFint).1 hzero
  filter_upwards [hF] with ω hω
  have hdiff : h (X t ω) - h (X₀ t ω) = 0 := by
    exact sq_eq_zero_iff.mp hω
  exact sub_eq_zero.mp hdiff

private lemma isVersion_regularized {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → OnePoint S}
    (hX : IsFellerProcess T X 𝓕 P) (X₀ : ℝ≥0 → Ω → OnePoint S) (N : Set Ω) (hN : P N = 0)
    (f : ℕ → C₀(S, ℝ))
    (hΦ : Topology.IsClosedEmbedding
      (fun z : OnePoint S ↦ fun k ↦ (fellerResolvent T 1 (f k)).toOnePoint z))
    (hseq : ∀ t, ∃ q : ℕ → ℝ≥0, (∀ n, t < q n) ∧
      (∀ n, q n ∈ Set.range (fun r : ℚ ↦ Real.toNNReal (r : ℝ))) ∧
      Tendsto q atTop (𝓝[>] t) ∧
      ∀ ω ∉ N, Tendsto (fun n ↦ X (q n) ω) atTop (𝓝 (X₀ t ω))) :
    IsVersion P X X₀ := by
  intro t
  obtain ⟨q, hqlt, hqQ, hq, hgood⟩ := hseq t
  have hk (k : ℕ) : (fun ω ↦ (fellerResolvent T 1 (f k)).toOnePoint (X t ω)) =ᵐ[P]
      fun ω ↦ (fellerResolvent T 1 (f k)).toOnePoint (X₀ t ω) :=
    ae_eq_regularized hX X₀ N hN t q hq (fun n ↦ (hqlt n).le) hgood _
  filter_upwards [ae_all_iff.2 hk] with ω hω
  apply hΦ.isEmbedding.injective
  funext k
  exact hω k

private lemma toNNReal_nnrat (r : ℚ≥0) : Real.toNNReal ((r : ℚ) : ℝ) = (r : ℝ≥0) := by
  ext
  have h : ((r : ℝ≥0) : ℝ) = (r : ℝ) := map_nnratCast NNReal.toRealHom r
  rw [Real.coe_toNNReal _ (Rat.cast_nonneg.2 r.coe_nonneg), h]
  simp

private lemma exists_nnrat_seq (t : ℝ≥0) : ∃ u : ℕ → ℚ≥0, (∀ n, t < (u n : ℝ≥0)) ∧
    Tendsto (fun n ↦ (u n : ℝ≥0)) atTop (𝓝[>] t) := by
  have hd : DenseRange fun q : ℚ≥0 ↦ (q : ℝ≥0) := dense_of_exists_between fun a b hab ↦ by
    obtain ⟨q, hq0, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn a b).1 hab
    lift q to ℚ≥0 using hq0
    rw [toNNReal_nnrat] at h1 h2
    exact ⟨_, ⟨q, rfl⟩, h1, h2⟩
  obtain ⟨u, -, htu, hut⟩ := hd.exists_seq_strictAnti_tendsto NNRat.cast_mono t
  exact ⟨u, htu, tendsto_nhdsWithin_iff.2 ⟨hut, .of_forall htu⟩⟩

private lemma isCadlag_of_isClosedEmbedding {K E : Type*} [TopologicalSpace K] [TopologicalSpace E]
    {φ : K → E} (hφ : Topology.IsClosedEmbedding φ) {x : ℝ≥0 → K}
    (hx : IsCadlag fun t ↦ φ (x t)) : IsCadlag x where
  isRightContinuous t := hφ.isInducing.tendsto_nhds_iff.2 (hx.isRightContinuous t)
  tendsto_nhdsLT t := by
    rcases eq_or_neBot (𝓝[<] t) with h | h
    · exact ⟨x t, by simp [h]⟩
    obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT t
    obtain ⟨z, rfl⟩ := hφ.isClosed_range.mem_of_tendsto hl (.of_forall fun s ↦ ⟨x s, rfl⟩)
    exact ⟨z, hφ.isInducing.tendsto_nhds_iff.2 hl⟩

private lemma isCadlag_pi {ι : Type*} {x : ℝ≥0 → ι → ℝ} (hx : ∀ i, IsCadlag fun t ↦ x t i) :
    IsCadlag x where
  isRightContinuous t := tendsto_pi_nhds.2 fun i ↦ (hx i).isRightContinuous t
  tendsto_nhdsLT t := by
    choose l hl using fun i ↦ (hx i).tendsto_nhdsLT t
    exact ⟨l, tendsto_pi_nhds.2 hl⟩

private lemma exists_regularized_coordinates {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → OnePoint S} (hX : IsFellerProcess T X 𝓕 P)
    (f : ℕ → C₀(S, ℝ)) (hf : ∀ k x, 0 ≤ f k x)
    (hΦ : Topology.IsClosedEmbedding
      (fun z : OnePoint S ↦ fun k ↦ (fellerResolvent T 1 (f k)).toOnePoint z)) :
    ∃ Z : ℕ → ℝ≥0 → Ω → ℝ, ∃ X₀ : ℝ≥0 → Ω → OnePoint S, ∃ N : Set Ω,
      MeasurableSet N ∧ P N = 0 ∧
      (∀ k, Submartingale (Ω := NullMeasurableSpace Ω P) (Z k) (𝓕.augmentation P) P.completion) ∧
      (∀ ω ∉ N, ∀ k, IsCadlag (Z k · ω)) ∧
      (∀ ω ∉ N, IsCadlag (X₀ · ω)) ∧
      (∀ ω ∉ N, ∀ t k, (fellerResolvent T 1 (f k)).toOnePoint (X₀ t ω) =
        -Real.exp (t : ℝ) * Z k t ω) ∧
      (∀ t, ∃ q : ℕ → ℝ≥0, (∀ n, t < q n) ∧
        (∀ n, q n ∈ Set.range (fun r : ℚ ↦ Real.toNNReal (r : ℝ))) ∧
        Tendsto q atTop (𝓝[>] t) ∧
        ∀ ω ∉ N, Tendsto (fun n ↦ X (q n) ω) atTop (𝓝 (X₀ t ω))) := by
  choose A Z hA hlim _ hcad hsub using fun k ↦
    exists_isCadlag_rational_rightLimit (supermartingale_exp_mul_fellerResolvent hX (hf k)).neg
  let N : Set Ω := toMeasurable P (⋃ k, A k)
  have hN : P N = 0 := by
    rw [measure_toMeasurable]
    exact measure_iUnion_null hA
  have hAN {ω : Ω} (hω : ω ∉ N) (k : ℕ) : ω ∉ A k := fun h ↦
    hω (subset_toMeasurable P _ (Set.mem_iUnion.2 ⟨k, h⟩))
  have hexp : Continuous fun t : ℝ≥0 ↦ -Real.exp (t : ℝ) :=
    (Real.continuous_exp.comp NNReal.continuous_coe).neg
  choose u htu hut using exists_nnrat_seq
  have hΦlim {ω : Ω} (hω : ω ∉ N) (t : ℝ≥0) :
      Tendsto (fun n ↦ fun k ↦ (fellerResolvent T 1 (f k)).toOnePoint (X (u t n) ω)) atTop
        (𝓝 fun k ↦ -Real.exp (t : ℝ) * Z k t ω) := by
    refine tendsto_pi_nhds.2 fun k ↦ ?_
    have h1 := (hlim k ω (hAN hω k) t).comp (tendsto_comap_iff.2 (hut t))
    have h2 := ((hexp.tendsto t).comp ((hut t).mono_right nhdsWithin_le_nhds)).mul h1
    refine h2.congr fun n ↦ ?_
    change -Real.exp ((u t n : ℝ≥0) : ℝ) * -(Real.exp (-((u t n : ℝ≥0) : ℝ)) *
      (fellerResolvent T 1 (f k)).toOnePoint (X (u t n) ω)) = _
    rw [neg_mul_neg, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hex (t : ℝ≥0) (ω : Ω) : ∃ z : OnePoint S, ω ∉ N →
      (fun k ↦ (fellerResolvent T 1 (f k)).toOnePoint z) = fun k ↦ -Real.exp (t : ℝ) * Z k t ω := by
    by_cases hω : ω ∈ N
    · exact ⟨OnePoint.infty, fun h ↦ absurd hω h⟩
    obtain ⟨z, hz⟩ := hΦ.isClosed_range.mem_of_tendsto (hΦlim hω t) (.of_forall fun n ↦ ⟨_, rfl⟩)
    exact ⟨z, fun _ ↦ hz⟩
  choose X₀ hX₀ using hex
  refine ⟨Z, X₀, N, measurableSet_toMeasurable _ _, hN, hsub, fun ω _ k ↦ hcad k ω, fun ω hω ↦ ?_,
    fun ω hω t k ↦ congrFun (hX₀ t ω hω) k, fun t ↦ ⟨fun n ↦ u t n, htu t, fun n ↦
      ⟨u t n, toNNReal_nnrat _⟩, hut t, fun ω hω ↦ ?_⟩⟩
  · have hpi : IsCadlag fun (t : ℝ≥0) (k : ℕ) ↦ -Real.exp (t : ℝ) * Z k t ω :=
      isCadlag_pi fun k ↦ hexp.isCadlag.fun_mul (hcad k ω)
    rw [← funext fun t ↦ hX₀ t ω hω] at hpi
    exact isCadlag_of_isClosedEmbedding hΦ hpi
  · rw [hΦ.isInducing.tendsto_nhds_iff, hX₀ t ω hω]
    exact hΦlim hω t

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace (OnePoint S)]
  [BorelSpace (OnePoint S)] in
/-- A path is absorbed at infinity once a nonnegative function of it, which vanishes only at
infinity, vanishes from its debut at zero on. -/
private lemma absorbing_of_debut {Ω : Type*} {g : C(OnePoint S, ℝ)} (hg : ∀ z, 0 ≤ g z)
    (hg0 : ∀ z, g z = 0 ↔ z = OnePoint.infty) {W : ℝ≥0 → Ω → ℝ} {x : ℝ≥0 → OnePoint S} {ω : Ω}
    (hx : IsCadlag x) (hW : ∀ t, W t ω = Real.exp (-(t : ℝ)) * g (x t))
    (h : ∀ t : ℝ≥0, debut {p : ℝ≥0 × Ω | min (W p.1 p.2)
      (Function.leftLim (fun s ↦ W s p.2) p.1) = 0} ω ≤ t → W t ω = 0) :
    ∀ t, x t = OnePoint.infty ∨ Function.leftLim x t = OnePoint.infty →
      ∀ u, t ≤ u → x u = OnePoint.infty := by
  intro t ht u htu
  have hleft : Function.leftLim (fun s ↦ W s ω) t =
      Real.exp (-(t : ℝ)) * g (Function.leftLim x t) := by
    rcases eq_or_neBot (𝓝[<] t) with h0 | h0
    · rw [leftLim_eq_of_eq_bot _ h0, leftLim_eq_of_eq_bot _ h0, hW]
    · apply leftLim_eq_of_tendsto
      simp only [hW]
      have hexp : Continuous fun s : ℝ≥0 ↦ Real.exp (-(s : ℝ)) :=
        Real.continuous_exp.comp NNReal.continuous_coe.neg
      exact ((hexp.tendsto t).mono_left nhdsWithin_le_nhds).mul
        ((g.continuous.tendsto _).comp (hx.tendsto_nhdsLT_leftLim t))
  have hmin : min (W t ω) (Function.leftLim (fun s ↦ W s ω) t) = 0 := by
    rw [hleft, hW]
    have h1 := mul_nonneg (Real.exp_pos (-(t : ℝ))).le (hg (x t))
    have h2 := mul_nonneg (Real.exp_pos (-(t : ℝ))).le (hg (Function.leftLim x t))
    rcases ht with ht | ht
    · rw [(hg0 _).2 ht, mul_zero]
      exact min_eq_left h2
    · rw [(hg0 (Function.leftLim x t)).2 ht, mul_zero]
      exact min_eq_right h1
  have hdebut : debut {p : ℝ≥0 × Ω | min (W p.1 p.2)
      (Function.leftLim (fun s ↦ W s p.2) p.1) = 0} ω ≤ u := by
    refine le_trans ?_ (WithTop.coe_le_coe.2 htu)
    unfold debut
    exact sInf_le ⟨t, hmin, rfl⟩
  have h0 := h u hdebut
  rw [hW] at h0
  exact (hg0 _).1 ((mul_eq_zero.1 h0).resolve_left (Real.exp_pos _).ne')

/-- [kallenberg2021], Theorem 17.15 (i) (Kinney): a Feller process has a version whose paths are all
right-continuous with left limits in `S ∪ {∞}`, and absorbed at `∞`. -/
theorem exists_isFellerPath_version {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → OnePoint S}
    (hX : IsFellerProcess T X 𝓕 P) :
    ∃ X' : ℝ≥0 → Ω → OnePoint S, (∀ t, Measurable (X' t)) ∧ (∀ ω, IsFellerPath fun t ↦ X' t ω) ∧
      IsVersion P X X' := by
  classical
  let _ : PolishSpace (OnePoint S) := polishSpace_onePoint S
  have hT : IsFellerSemigroup T := hX.isFellerSemigroup
  obtain ⟨μ, hμ, hXμ⟩ := hX.exists_kernels
  have hXm (s : ℝ≥0) : Measurable (X s) := (hXμ.adapted s).mono (𝓕.le s) le_rfl
  obtain ⟨f, hf, -, hΦ, hinf⟩ := exists_isClosedEmbedding_fellerResolvent hT
  obtain ⟨Z, X₀, N, -, hN, hsub, hZcad, hXcad, hZX, hseq⟩ := exists_regularized_coordinates hX f hf hΦ
  let g : C(OnePoint S, ℝ) := (fellerResolvent T 1 (f 0)).toOnePoint
  have hg (z : OnePoint S) : 0 ≤ g z := by
    induction z using OnePoint.rec with
    | infty => simp [g]
    | coe x => exact fellerResolvent_nonneg hT (hf 0) x
  have hW (ω : Ω) (hω : ω ∉ N) (t : ℝ≥0) :
      (-Z 0) t ω = Real.exp (-(t : ℝ)) * g (X₀ t ω) := by
    change -Z 0 t ω = Real.exp (-(t : ℝ)) * (fellerResolvent T 1 (f 0)).toOnePoint (X₀ t ω)
    rw [hZX ω hω t 0, ← mul_assoc, mul_neg, ← Real.exp_add, neg_add_cancel, Real.exp_zero, neg_one_mul]
  have hNae : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN
  have hPc : IsProbabilityMeasure P.completion :=
    ⟨(Measure.completion_apply P Set.univ).trans measure_univ⟩
  have habs := supermartingale_ae_eq_zero_of_debut_le (Ω := NullMeasurableSpace Ω P)
    (P := P.completion) (hsub 0).neg
    (hNae.mono fun ω hω ↦ (hZcad ω hω 0).isRightContinuous.fun_neg)
    (fun t ↦ hNae.mono fun ω hω ↦ (mul_nonneg (Real.exp_pos _).le (hg _)).trans_eq (hW ω hω t).symm)
  rw [Measure.ae_completion] at habs
  have hgood := hNae.and habs
  let N' : Set Ω := toMeasurable P {ω | ¬ (ω ∉ N ∧ ∀ t : ℝ≥0, debut {p : ℝ≥0 × Ω |
    min ((-Z 0) p.1 p.2) (Function.leftLim (fun s ↦ (-Z 0) s p.2) p.1) = 0} ω ≤ t → (-Z 0) t ω = 0)}
  have hN' : P N' = 0 := (measure_toMeasurable _).trans (ae_iff.1 hgood)
  have hout {ω : Ω} (hω : ω ∉ N') := not_not.1 fun h ↦ hω (subset_toMeasurable P _ h)
  have hN'm : MeasurableSet N' := measurableSet_toMeasurable _ _
  refine ⟨fun t ↦ N'.piecewise (fun _ ↦ OnePoint.infty) (X₀ t), fun t ↦ ?_, fun ω ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨q, -, -, -, hq⟩ := hseq t
    refine measurable_of_tendsto_metrizable (f := fun n ↦ N'.piecewise (fun _ ↦ OnePoint.infty) (X (q n)))
      (fun n ↦ measurable_const.piecewise hN'm (hXm (q n))) (tendsto_pi_nhds.2 fun ω ↦ ?_)
    by_cases hω : ω ∈ N'
    · simp [hω]
    · simpa [hω] using hq ω (hout hω).1
  · by_cases hω : ω ∈ N'
    · simp only [Set.piecewise_eq_of_mem _ _ _ hω]
      exact ⟨IsCadlag.const, fun _ _ _ _ ↦ rfl⟩
    · simp only [Set.piecewise_eq_of_notMem _ _ _ hω]
      obtain ⟨h1, h2⟩ := hout hω
      exact ⟨hXcad ω h1, absorbing_of_debut hg hinf (hXcad ω h1) (hW ω h1) h2⟩
  · filter_upwards [isVersion_regularized hX X₀ N hN f hΦ hseq t,
      measure_eq_zero_iff_ae_notMem.1 hN'] with ω h1 h2
    rw [h1, Set.piecewise_eq_of_notMem _ _ _ h2]

end Kallenberg.Internal.Feller
