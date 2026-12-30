/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Internal.Compensator.NullSets
public import Kallenberg.Internal.Compensator.PredictableSigmaField
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.Topology.Order.LiminfLimsup
import all Kallenberg.Internal.Compensator.Rao

/-! # Auxiliary results ([kallenberg2021], 10.10)

Lemmas for the proofs of the statements of `Kallenberg.Compensator.NaturalProcesses`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.unusedSectionVars false
set_option linter.style.longFile 0

namespace Kallenberg.Internal.Compensator

section NodeC10Natural

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Between two nonnegative reals there is a nonnegative rational. -/
private lemma node_exists_nnrat_between {a b : ℝ≥0} (h : a < b) :
    ∃ q : ℚ≥0, a < (q : ℝ≥0) ∧ (q : ℝ≥0) < b := by
  obtain ⟨q, hq0, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn a b).1 h
  lift q to ℚ≥0 using hq0
  have hq : Real.toNNReal ((q : ℚ) : ℝ) = (q : ℝ≥0) := by
    ext
    have h3 : ((q : ℝ≥0) : ℝ) = (q : ℝ) := map_nnratCast NNReal.toRealHom q
    rw [Real.coe_toNNReal _ (Rat.cast_nonneg.2 q.coe_nonneg), h3]
    simp
  rw [hq] at h1 h2
  exact ⟨q, h1, h2⟩

/-- There is a sequence of nonnegative rationals above `t` tending to `t`. -/
private lemma node_exists_antitone_nnrat_gt (t : ℝ≥0) :
    ∃ u : ℕ → ℚ≥0, (∀ n, t < (u n : ℝ≥0)) ∧
      Tendsto (fun n ↦ (u n : ℝ≥0)) atTop (𝓝 t) := by
  have hd : DenseRange fun q : ℚ≥0 ↦ (q : ℝ≥0) :=
    dense_of_exists_between fun a b hab ↦ by
      obtain ⟨q, h1, h2⟩ := node_exists_nnrat_between hab
      exact ⟨(q : ℝ≥0), ⟨q, rfl⟩, h1, h2⟩
  obtain ⟨u, -, htu, hut⟩ := hd.exists_seq_strictAnti_tendsto NNRat.cast_mono t
  exact ⟨u, fun n ↦ htu n, by simpa [Function.comp_def] using hut⟩

/-- A right-continuous process with measurable slices is jointly measurable. -/
private lemma node_measurable_uncurry_of_rightContinuous {X : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted 𝓕 X) (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) :
    Measurable (Function.uncurry X) := by
  let c : ℕ → ℕ → ℝ≥0 := fun k n ↦ ((n : ℝ≥0) + 1) / ((k : ℝ≥0) + 1)
  let a : ℕ → ℝ≥0 → ℕ := fun k s ↦ ⌊((k : ℝ≥0) + 1) * s⌋₊
  have h1 (k : ℕ) : Measurable fun p : ℝ≥0 × Ω ↦ X (c k (a k p.1)) p.2 := by
    have h : Measurable fun q : ℕ × Ω ↦ X (c k q.1) q.2 :=
      measurable_from_prod_countable_right fun n ↦ ((hX (c k n)).mono (𝓕.le _)).measurable
    have h' : Measurable fun p : ℝ≥0 × Ω ↦ (a k p.1, p.2) :=
      ((Nat.measurable_floor.comp (measurable_id.const_mul _)).comp measurable_fst).prodMk
        measurable_snd
    simpa [Function.comp_def] using h.comp h'
  refine measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun p ↦ ?_)
  obtain ⟨s, ω⟩ := p
  change Tendsto (fun k ↦ X (c k (a k s)) ω) atTop (𝓝 (X s ω))
  have h2 (k : ℕ) : s ≤ c k (a k s) := by
    simp only [c, a]
    rw [le_div_iff₀ (by positivity : (0 : ℝ≥0) < (k : ℝ≥0) + 1)]
    rw [mul_comm s]
    exact_mod_cast (Nat.lt_floor_add_one (((k : ℝ≥0) + 1) * s)).le
  have h3 (k : ℕ) : c k (a k s) ≤ s + 1 / ((k : ℝ≥0) + 1) := by
    have hk : (k : ℝ≥0) + 1 ≠ 0 := by positivity
    simp only [c, a]
    rw [div_le_iff₀ (by positivity)]
    calc
      (⌊((k : ℝ≥0) + 1) * s⌋₊ : ℝ≥0) + 1 ≤ ((k : ℝ≥0) + 1) * s + 1 := by
        have hfloor : (⌊((k : ℝ≥0) + 1) * s⌋₊ : ℝ≥0) ≤ ((k : ℝ≥0) + 1) * s :=
          Nat.floor_le (by positivity)
        exact add_le_add hfloor le_rfl
      _ = (s + 1 / ((k : ℝ≥0) + 1)) * ((k : ℝ≥0) + 1) := by
        field_simp [hk]
  have h4 : Tendsto (fun k ↦ c k (a k s)) atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ h2 h3
    simpa using (tendsto_const_nhds (x := s)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have h5 : ContinuousWithinAt (fun s : ℝ≥0 ↦ X s ω) (Set.Ici s) s :=
    continuousWithinAt_Ioi_iff_Ici.1 (hrc ω s)
  exact h5.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h4, Filter.Eventually.of_forall h2⟩)

/-- An increasing process is nonnegative. -/
private lemma node_isIncreasingProcess_nonneg {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A) :
    ∀ t ω, 0 ≤ A t ω := by
  intro t ω
  have h : A 0 ω ≤ A t ω := hA.mono ω (by positivity : (0 : ℝ≥0) ≤ t)
  rwa [hA.zero ω] at h

/-- A natural increasing process is a submartingale. -/
private lemma node_submartingale_of_isNatural {A : ℝ≥0 → Ω → ℝ} (hA : IsNatural 𝓕 P A) :
    Submartingale A 𝓕 P := by
  have hinc := hA.isIncreasingProcess
  have hmeas : ∀ t, Measurable (A t) := fun t =>
    (hinc.adapted t).mono (𝓕.le t) le_rfl
  have hnonneg := node_isIncreasingProcess_nonneg hinc
  have hfin := terminalValue_lt_top_ae_of_hasIntegrableLimit hinc.mono hmeas hA.hasIntegrableLimit
  have hlim_int := integrable_processLimit_of_hasIntegrableLimit hinc.mono hnonneg hmeas
    hA.hasIntegrableLimit
  have hle : ∀ t, ∀ᵐ ω ∂P, A t ω ≤ processLimit A ω := fun t => le_processLimit_ae hfin
  have hint : ∀ t, Integrable (A t) P := by
    intro t
    refine hlim_int.mono' (hmeas t).aestronglyMeasurable ?_
    filter_upwards [hle t] with ω hω
    have h1 : |A t ω| = A t ω := abs_of_nonneg (hnonneg t ω)
    have h2 : |processLimit A ω| = processLimit A ω :=
      abs_of_nonneg (processLimit_nonneg (A := A) ω)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg t ω)]
    exact hω
  refine ⟨fun t => (hinc.adapted t).stronglyMeasurable, ?_, hint⟩
  intro s t hst
  have h1 : (P[A s | 𝓕 s]) = A s :=
    condExp_of_stronglyMeasurable (𝓕.le s) (hinc.adapted s).stronglyMeasurable (hint s)
  have h2 : (P[A s | 𝓕 s]) ≤ᵐ[P] (P[A t | 𝓕 s]) :=
    condExp_mono (hint s) (hint t) (Eventually.of_forall fun ω => hinc.mono ω hst)
  filter_upwards [h2] with ω h2ω
  rw [show (P[A s | 𝓕 s]) ω = A s ω from congrFun h1 ω] at h2ω
  exact h2ω

/-- A natural increasing process is of class (D). -/
private lemma node_isClassD_of_isNatural {A : ℝ≥0 → Ω → ℝ} (hA : IsNatural 𝓕 P A) :
    IsClassD 𝓕 P A := by
  have hinc := hA.isIncreasingProcess
  have hmeas : ∀ t, Measurable (A t) := fun t =>
    (hinc.adapted t).mono (𝓕.le t) le_rfl
  have hnonneg := node_isIncreasingProcess_nonneg hinc
  have hfin := terminalValue_lt_top_ae_of_hasIntegrableLimit hinc.mono hmeas hA.hasIntegrableLimit
  have hlim_int := integrable_processLimit_of_hasIntegrableLimit hinc.mono hnonneg hmeas
    hA.hasIntegrableLimit
  have hAle_of : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ A t ω ∧ A t ω ≤ processLimit A ω := by
    filter_upwards [hfin] with ω hfinω
    intro t
    refine ⟨hnonneg t ω, ?_⟩
    have ht : ENNReal.ofReal (A t ω) ≤ terminalValue A ω :=
      le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A s ω)) t
    exact (ENNReal.ofReal_le_iff_le_toReal hfinω.ne).1 ht
  have hjoint : Measurable (Function.uncurry A) :=
    node_measurable_uncurry_of_rightContinuous (fun t => (hinc.adapted t).stronglyMeasurable)
      hinc.isRightContinuous
  refine ⟨hjoint, ?_⟩
  let ι := {τ : Ω → ℝ≥0 // IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0)}
  let F : ι → Ω → ℝ := fun τ ω => A (τ.1 ω) ω
  let G : ι → Ω → ℝ := fun _ ω => processLimit A ω
  have hG_memLp : MemLp (processLimit A) 1 P := memLp_one_iff_integrable.2 hlim_int
  have hF_meas : ∀ τ : ι, AEStronglyMeasurable (F τ) P := by
    intro τ
    have hτ_top : Measurable (fun ω => (τ.1 ω : WithTop ℝ≥0)) :=
      (Kallenberg.measurable_ambientSpace τ.2).mono
        (fun _ hA => hA.1) le_rfl
    have hτ_meas : Measurable τ.1 := by
      have hcomp : Measurable (fun ω : Ω => ((τ.1 ω : WithTop ℝ≥0).untopD 0)) :=
        (WithTop.measurable_untopD (0 : ℝ≥0)).comp hτ_top
      have hfun : (fun ω : Ω => ((τ.1 ω : WithTop ℝ≥0).untopD 0)) = τ.1 := by
        funext ω
        exact WithTop.untopD_coe 0 (τ.1 ω)
      rwa [hfun] at hcomp
    have hpair : Measurable fun ω : Ω => (τ.1 ω, ω) :=
      hτ_meas.prodMk measurable_id
    exact (hjoint.comp hpair).aestronglyMeasurable
  have hG_UI : UniformIntegrable G 1 P :=
    uniformIntegrable_const (by norm_num : (1 : ℝ≥0∞) ≤ 1) ENNReal.one_ne_top hG_memLp
  have hF_le : ∀ τ : ι, ∀ᵐ ω ∂P, ‖F τ ω‖ₑ ≤ ‖G τ ω‖ₑ := by
    intro τ
    filter_upwards [hAle_of] with ω hω
    have h1 : 0 ≤ F τ ω := (hω (τ.1 ω)).1
    have h2 : F τ ω ≤ processLimit A ω := (hω (τ.1 ω)).2
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_nonneg h1,
      abs_of_nonneg (processLimit_nonneg (A := A) ω)]
    exact h2
  have hF_unif : UnifIntegrable F 1 P := hG_UI.1.ae_mono hF_meas hF_le
  have hC_mem : eLpNorm (processLimit A) 1 P ≠ ∞ := hG_memLp.eLpNorm_ne_top
  have hF_uniform : UniformIntegrable F 1 P := by
    refine ⟨hF_unif, (eLpNorm (processLimit A) 1 P).toNNReal, fun τ => ?_⟩
    have hle : eLpNorm (F τ) 1 P ≤ eLpNorm (processLimit A) 1 P :=
      eLpNorm_mono_ae (hF_meas τ) (by
        filter_upwards [hAle_of] with ω hω
        have h1 : 0 ≤ F τ ω := (hω (τ.1 ω)).1
        have h2 : F τ ω ≤ processLimit A ω := (hω (τ.1 ω)).2
        have hnorm : ‖F τ ω‖ ≤ ‖processLimit A ω‖ := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          rw [abs_of_nonneg h1,
            abs_of_nonneg (processLimit_nonneg (A := A) ω)]
          exact h2
        exact hnorm)
    calc
      eLpNorm (F τ) 1 P ≤ eLpNorm (processLimit A) 1 P := hle
      _ = ((eLpNorm (processLimit A) 1 P).toNNReal : ℝ≥0∞) :=
        (ENNReal.coe_toNNReal hC_mem).symm
  exact hF_uniform

/-- `gridAn` is measurable for the terminal sigma-field. -/
private lemma node_gridAn_sup_stronglyMeasurable {X : ℝ≥0 → Ω → ℝ} (n k : ℕ) :
    StronglyMeasurable[⨆ t : ℝ≥0, 𝓕 t] (gridAn 𝓕 P X n k) := by
  classical
  unfold gridAn predictablePart
  refine Finset.stronglyMeasurable_sum (Finset.range k) fun i _ => ?_
  exact (stronglyMeasurable_condExp (μ := P) (m := 𝓕 (dyadicTime n i))
    (f := dyadicProcess X n (i + 1) - dyadicProcess X n i)).mono
      (le_iSup (fun t : ℝ≥0 => 𝓕 t) (dyadicTime n i))

/-- `gridAInf` is measurable for the terminal sigma-field. -/
private lemma node_gridAInf_sup_stronglyMeasurable (X : ℝ≥0 → Ω → ℝ) (n : ℕ) :
    StronglyMeasurable[⨆ t : ℝ≥0, 𝓕 t] (gridAInf 𝓕 P X n) := by
  have hE : Measurable[⨆ t : ℝ≥0, 𝓕 t] (gridAInfE 𝓕 P X n) := by
    unfold gridAInfE
    exact Measurable.iSup fun k =>
      (node_gridAn_sup_stronglyMeasurable (X := X) n k).measurable.ennreal_ofReal
  exact (ENNReal.measurable_toReal.comp hE).stronglyMeasurable

/-- The terminal value of an increasing process is measurable for the terminal sigma-field. -/
private lemma node_processLimit_sup_stronglyMeasurable {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X)
    (hmono : ∀ ω, Monotone fun t => X t ω) :
    StronglyMeasurable[⨆ t : ℝ≥0, 𝓕 t] (processLimit X) := by
  have hTV : Measurable[⨆ t : ℝ≥0, 𝓕 t] (terminalValue X) := by
    have hEq : terminalValue X = fun ω => ⨆ n : ℕ, ENNReal.ofReal (X (n : ℝ≥0) ω) := by
      funext ω
      exact terminalValue_eq_iSup_nat hmono ω
    rw [hEq]
    exact Measurable.iSup fun n =>
      ((hX (n : ℝ≥0)).mono (le_iSup (fun t : ℝ≥0 => 𝓕 t) (n : ℝ≥0)) le_rfl).ennreal_ofReal
  unfold processLimit
  exact (ENNReal.measurable_toReal.comp hTV).stronglyMeasurable

/-- Step 1 of the proof of [kallenberg2021], Lemma 10.10: weak convergence of the terminal dyadic
compensators. -/
private lemma node_weak_convergence_of_isNatural (h𝓕 : 𝓕.IsCompleteFor P)
    {A : ℝ≥0 → Ω → ℝ} (hA : IsNatural 𝓕 P A) :
    ∀ g : Ω → ℝ, MemLp g ∞ P →
      Tendsto (fun n : ℕ => ∫ ω, g ω * gridAInf 𝓕 P A n ω ∂P) atTop
        (𝓝 (∫ ω, g ω * processLimit A ω ∂P)) := by
  have hinc := hA.isIncreasingProcess
  have hsub : Submartingale A 𝓕 P := node_submartingale_of_isNatural hA
  have hD : IsClassD 𝓕 P A := node_isClassD_of_isNatural hA
  have hAUI : UniformIntegrable (fun t : ℝ≥0 => A t) 1 P := uniformIntegrable_of_classD hD
  have hmeas : ∀ t, Measurable (A t) := fun t =>
    (hinc.adapted t).mono (𝓕.le t) le_rfl
  have hnonneg := node_isIncreasingProcess_nonneg hinc
  have hfin := terminalValue_lt_top_ae_of_hasIntegrableLimit hinc.mono hmeas hA.hasIntegrableLimit
  have hlim_int : Integrable (processLimit A) P :=
    integrable_processLimit_of_hasIntegrableLimit hinc.mono hnonneg hmeas hA.hasIntegrableLimit
  have hAtend : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => A t ω) atTop (𝓝 (processLimit A ω)) :=
    tendsto_processLimit_ae hinc hfin
  have hAle_of : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ A t ω ∧ A t ω ≤ processLimit A ω := by
    filter_upwards [hfin] with ω hfinω
    intro t
    refine ⟨hnonneg t ω, ?_⟩
    have ht : ENNReal.ofReal (A t ω) ≤ terminalValue A ω :=
      le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A s ω)) t
    exact (ENNReal.ofReal_le_iff_le_toReal hfinω.ne).1 ht
  have hM_mart_zero : Martingale (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) 𝓕 P :=
    martingale_zero ℝ 𝓕 P
  have hM_ver : ∀ t : ℝ≥0, (fun _ : Ω => (0 : ℝ)) =ᵐ[P]
      P[processLimit A - processLimit A | 𝓕 t] := by
    intro t
    have hzero : (processLimit A - processLimit A : Ω → ℝ) = 0 := by
      funext ω
      simp
    rw [hzero, condExp_zero]
    exact Eventually.of_forall fun _ => rfl
  have hAindist : Indistinguishable P (fun t ω => A t ω - (0 : ℝ)) A := by
    filter_upwards with ω t
    simp
  have hAlim_sup : StronglyMeasurable[⨆ t : ℝ≥0, 𝓕 t] (processLimit A) :=
    node_processLimit_sup_stronglyMeasurable hinc.adapted hinc.mono
  intro g hg
  have hg_int : Integrable g P := hg.integrable (by simp : (1 : ℝ≥0∞) ≤ ∞)
  obtain ⟨Cg, hCg⟩ := ae_bound_of_memLp_top hg
  let R : ℝ := |Cg| + 1
  have hR_nonneg : 0 ≤ R := by positivity
  have hg_bdd' : ∀ᵐ ω ∂P, |g ω| ≤ R :=
    hCg.mono fun ω hω => by
      have : Cg ≤ R := by dsimp [R]; linarith [le_abs_self Cg]
      linarith
  obtain ⟨N, hN_mart, hN_UI, hN_cad_all, hN_ver_g⟩ :=
    exists_cadlag_condExp_martingale h𝓕 hg_int
  have hN_int : ∀ t : ℝ≥0, Integrable (N t) P := fun t => hN_mart.integrable t
  have hN_cad : ∀ᵐ ω ∂P, IsCadlag fun t => N t ω := Eventually.of_forall hN_cad_all
  have hNq (q : ℚ≥0) : ∀ᵐ ω ∂P, |N (q : ℝ≥0) ω| ≤ R := by
    have hcond : ∀ᵐ ω ∂P, |(P[g | 𝓕 (q : ℝ≥0)]) ω| ≤ R :=
      ae_bdd_abs_condExp_of_ae_bdd_abs (m := 𝓕 (q : ℝ≥0)) (f := g) hg_bdd'
    filter_upwards [hN_ver_g (q : ℝ≥0), hcond] with ω hver hbound
    rw [hver]
    exact hbound
  have hN_rat : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, |N (q : ℝ≥0) ω| ≤ R := ae_all_iff.2 hNq
  have hN_bdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |N t ω| ≤ R := by
    filter_upwards [hN_rat, hN_cad] with ω hrat hcadω
    intro t
    obtain ⟨u, hgt, hlim⟩ := node_exists_antitone_nnrat_gt t
    have hu : Tendsto (fun n => (u n : ℝ≥0)) atTop (𝓝[>] t) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hgt⟩
    have hcont : Tendsto (fun s : ℝ≥0 => N s ω) (𝓝[>] t) (𝓝 (N t ω)) :=
      (hcadω.isRightContinuous t).tendsto
    have hcomp : Tendsto (fun n : ℕ => |N (u n : ℝ≥0) ω|) atTop (𝓝 |N t ω|) :=
      (hcont.comp hu).abs
    exact le_of_tendsto hcomp (Eventually.of_forall fun n => hrat (u n))
  let Ninf : Ω → ℝ := P[g | ⨆ t : ℝ≥0, 𝓕 t]
  have hNinf_int : Integrable Ninf P := integrable_condExp
  have hNinf_bdd : ∀ᵐ ω ∂P, |Ninf ω| ≤ R :=
    ae_bdd_abs_condExp_of_ae_bdd_abs (m := ⨆ t : ℝ≥0, 𝓕 t) (f := g) hg_bdd'
  have hN_ver : ∀ t : ℝ≥0, N t =ᵐ[P] P[Ninf | 𝓕 t] := by
    intro t
    have hsup_le : (⨆ s : ℝ≥0, 𝓕 s) ≤ m := iSup_le fun s => 𝓕.le s
    have htower : P[Ninf | 𝓕 t] =ᵐ[P] P[g | 𝓕 t] :=
      condExp_condExp_of_le (le_iSup (fun s : ℝ≥0 => 𝓕 s) t) hsup_le
    exact (hN_ver_g t).trans htower.symm
  let F : Ω → ℝ := fun ω => ∫ s, N s ω ∂pathMeasure (fun t => A t ω)
  let G : Ω → ℝ := fun ω => ∫ s, Function.leftLim (fun t => N t ω) s
    ∂pathMeasure (fun t => A t ω)
  have hLeft_eq (n : ℕ) :
      (∫ ω, (∫ s, N (leftDyadicClamp n s) ω ∂pathMeasure (fun t => A t ω)) ∂P) =
        ∫ ω, Ninf ω * gridAInf 𝓕 P A n ω ∂P :=
    left_dyadic_expectation_eq hsub hAUI hlim_int hAtend hM_mart_zero hinc hA.hasIntegrableLimit
      hAindist hNinf_int hR_nonneg hNinf_bdd hN_mart hN_int hN_cad hN_ver hN_bdd n
  have hLeftTend : Tendsto (fun n : ℕ =>
      ∫ ω, (∫ s, N (leftDyadicClamp n s) ω ∂pathMeasure (fun t => A t ω)) ∂P)
      atTop (𝓝 (∫ ω, G ω ∂P)) :=
    tendsto_integral_left_stieltjes hinc hA.hasIntegrableLimit hN_int hN_cad hR_nonneg hN_bdd
  have hLeft_tend_Ninf : Tendsto (fun n : ℕ =>
      ∫ ω, Ninf ω * gridAInf 𝓕 P A n ω ∂P) atTop (𝓝 (∫ ω, G ω ∂P)) := by
    refine hLeftTend.congr fun n => ?_
    exact hLeft_eq n
  have hRight_eq (n : ℕ) :
      (∫ ω, (∫ s, N (rightDyadicClamp n s) ω ∂pathMeasure (fun t => A t ω)) ∂P) =
        ∫ ω, Ninf ω * processLimit A ω ∂P :=
    right_dyadic_expectation_eq hsub hM_mart_zero hinc hA.hasIntegrableLimit hAindist
      hNinf_int hR_nonneg hNinf_bdd hN_int hN_cad hN_ver hN_bdd n
  have hRightTend : Tendsto (fun n : ℕ =>
      ∫ ω, (∫ s, N (rightDyadicClamp n s) ω ∂pathMeasure (fun t => A t ω)) ∂P)
      atTop (𝓝 (∫ ω, F ω ∂P)) :=
    tendsto_integral_right_stieltjes hinc hA.hasIntegrableLimit hN_int hN_cad hR_nonneg hN_bdd
  have hRight_lim : (∫ ω, F ω ∂P) = ∫ ω, Ninf ω * processLimit A ω ∂P := by
    have hconst : Tendsto (fun n : ℕ =>
        ∫ ω, Ninf ω * processLimit A ω ∂P) atTop
        (𝓝 (∫ ω, Ninf ω * processLimit A ω ∂P)) := tendsto_const_nhds
    exact tendsto_nhds_unique hRightTend
      (hconst.congr' (Eventually.of_forall fun n => (hRight_eq n).symm))
  have hN_bounded : IsBoundedCadlagMartingale 𝓕 P N := ⟨hN_mart, hN_cad, ⟨R, hN_bdd⟩⟩
  have hNat := hA.integral_jump_eq_zero N hN_bounded
  have hBound_int : Integrable (fun ω => R * processLimit A ω) P := hlim_int.const_mul R
  have hG_meas : AEStronglyMeasurable G P := by
    have hseq : ∀ n : ℕ, AEStronglyMeasurable (fun ω =>
        ∫ s, N (leftDyadicClamp n s) ω ∂pathMeasure (fun t => A t ω)) P :=
      fun n => aestronglyMeasurable_dyadic_left_integral hinc hA.hasIntegrableLimit hN_int hN_cad
        hR_nonneg hN_bdd n
    have hconv : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
        ∫ s, N (leftDyadicClamp n s) ω ∂pathMeasure (fun t => A t ω)) atTop (𝓝 (G ω)) :=
      tendsto_left_stieltjes_integral_ae hinc hA.hasIntegrableLimit hN_cad hN_bdd
    exact (aemeasurable_of_tendsto_metrizable_ae'
      (fun n => (hseq n).aemeasurable) hconv).aestronglyMeasurable
  have hF_meas : AEStronglyMeasurable F P := by
    have hseq : ∀ n : ℕ, AEStronglyMeasurable (fun ω =>
        ∫ s, N (rightDyadicClamp n s) ω ∂pathMeasure (fun t => A t ω)) P :=
      fun n => aestronglyMeasurable_dyadic_right_integral hinc hA.hasIntegrableLimit hN_int hN_cad
        hR_nonneg hN_bdd n
    have hconv : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
        ∫ s, N (rightDyadicClamp n s) ω ∂pathMeasure (fun t => A t ω)) atTop (𝓝 (F ω)) :=
      tendsto_right_stieltjes_integral_ae hinc hA.hasIntegrableLimit hN_cad hN_bdd
    exact (aemeasurable_of_tendsto_metrizable_ae'
      (fun n => (hseq n).aemeasurable) hconv).aestronglyMeasurable
  have hG_bound : ∀ᵐ ω ∂P, ‖G ω‖ ≤ R * processLimit A ω := by
    filter_upwards [hAle_of, hN_cad, hN_bdd] with ω hAleω hcadω hbddω
    exact abs_integral_le_mul_processLimit (hinc.mono ω) (hinc.isRightContinuous ω)
      (hinc.zero ω) hR_nonneg hAleω
      (fun t => abs_leftLim_le_of_isCadlag hcadω hbddω t)
  have hF_bound : ∀ᵐ ω ∂P, ‖F ω‖ ≤ R * processLimit A ω := by
    filter_upwards [hAle_of, hN_bdd] with ω hAleω hbddω
    exact abs_integral_le_mul_processLimit (hinc.mono ω) (hinc.isRightContinuous ω)
      (hinc.zero ω) hR_nonneg hAleω hbddω
  have hG_int : Integrable G P := Integrable.mono' hBound_int hG_meas hG_bound
  have hF_int : Integrable F P := Integrable.mono' hBound_int hF_meas hF_bound
  have hpathwise : ∀ᵐ ω ∂P,
      stieltjesIntegral (fun t ω => pathJump (fun s => N s ω) t) A ω = F ω - G ω := by
    filter_upwards [hAle_of, hN_cad, hN_bdd] with ω hAleω hcadω hbddω
    let a : ℝ≥0 → ℝ := fun t => A t ω
    let b : ℝ≥0 → ℝ := fun t => N t ω
    have hμfin : IsFiniteMeasure (pathMeasure a) :=
      pathMeasure_isFiniteMeasure (hinc.mono ω) hAleω
    have hb_meas : AEStronglyMeasurable b (pathMeasure a) :=
      aestronglyMeasurable_of_isCadlag (hinc.mono ω) hcadω
    have hleft_meas : AEStronglyMeasurable (Function.leftLim b) (pathMeasure a) :=
      aestronglyMeasurable_leftLim_of_isCadlag (hinc.mono ω) hcadω
    have hb_int : Integrable b (pathMeasure a) :=
      Integrable.mono' (integrable_const R) hb_meas
        (Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hbddω s)
    have hleft_int : Integrable (Function.leftLim b) (pathMeasure a) :=
      Integrable.mono' (integrable_const R) hleft_meas
        (Eventually.of_forall fun s => by
          rw [Real.norm_eq_abs]
          exact abs_leftLim_le_of_isCadlag hcadω hbddω s)
    have hsub := integral_sub hb_int hleft_int
    rw [stieltjesIntegral]
    have hfun : (fun t : ℝ≥0 => pathJump (fun s => N s ω) t) =
        fun t => b t - Function.leftLim b t := by
      funext t
      rfl
    rw [hfun]
    have hFω : F ω = ∫ s, b s ∂pathMeasure a := rfl
    have hGω : G ω = ∫ s, Function.leftLim b s ∂pathMeasure a := rfl
    rw [hFω, hGω]
    exact hsub
  have hEqFG : (∫ ω, G ω ∂P) = ∫ ω, F ω ∂P := by
    have hNat' : (∫ ω, F ω ∂P) - ∫ ω, G ω ∂P = 0 := by
      calc
        (∫ ω, F ω ∂P) - ∫ ω, G ω ∂P = ∫ ω, (F ω - G ω) ∂P :=
          (integral_sub hF_int hG_int).symm
        _ = ∫ ω, stieltjesIntegral (fun t ω => pathJump (fun s => N s ω) t) A ω ∂P :=
          (integral_congr_ae hpathwise).symm
        _ = 0 := hNat
    exact (sub_eq_zero.mp hNat').symm
  have hWeak_Ninf : Tendsto (fun n : ℕ =>
      ∫ ω, Ninf ω * gridAInf 𝓕 P A n ω ∂P) atTop
      (𝓝 (∫ ω, Ninf ω * processLimit A ω ∂P)) := by
    rw [← hRight_lim, ← hEqFG]
    exact hLeft_tend_Ninf
  have hm_sup : (⨆ t : ℝ≥0, 𝓕 t) ≤ m := iSup_le fun t => 𝓕.le t
  have hgrid_int : ∀ n : ℕ, Integrable (gridAInf 𝓕 P A n) P := fun n =>
    (gridAInf_integrable_and_integral hsub hAUI hlim_int hAtend n).1
  have hconv_n (n : ℕ) :
      (∫ ω, Ninf ω * gridAInf 𝓕 P A n ω ∂P) =
        ∫ ω, g ω * gridAInf 𝓕 P A n ω ∂P :=
    integral_condExp_mul_of_stronglyMeasurable hm_sup hg_int hg_bdd'
      (hgrid_int n) (node_gridAInf_sup_stronglyMeasurable (P := P) (𝓕 := 𝓕) A n)
  have hconv_lim :
      (∫ ω, Ninf ω * processLimit A ω ∂P) = ∫ ω, g ω * processLimit A ω ∂P :=
    integral_condExp_mul_of_stronglyMeasurable hm_sup hg_int hg_bdd' hlim_int hAlim_sup
  have hWeak_g : Tendsto (fun n : ℕ =>
      ∫ ω, g ω * gridAInf 𝓕 P A n ω ∂P) atTop
      (𝓝 (∫ ω, g ω * processLimit A ω ∂P)) := by
    rw [← hconv_lim]
    refine hWeak_Ninf.congr fun n => ?_
    exact hconv_n n
  exact hWeak_g

/-- Inclusion `L² → L¹` for a probability measure. -/
private noncomputable def nodeL2ToL1 :
    Lp ℝ 2 P →L[ℝ] Lp ℝ 1 P :=
  LinearMap.mkContinuous
    { toFun := fun u : Lp ℝ 2 P =>
        ((Lp.memLp u).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp (u : Ω → ℝ)
      map_add' := by
        intro u v
        apply Lp.ext
        have hu : MemLp (u : Ω → ℝ) 1 P :=
          (Lp.memLp u).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        have hv : MemLp (v : Ω → ℝ) 1 P :=
          (Lp.memLp v).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        have huv : MemLp ((u : Ω → ℝ) + (v : Ω → ℝ)) 1 P := hu.add hv
        have h1 : (((Lp.memLp (u + v)).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp
            ((u + v : Lp ℝ 2 P) : Ω → ℝ) : Lp ℝ 1 P) =ᵐ[P]
            fun ω => (u : Ω → ℝ) ω + (v : Ω → ℝ) ω := by
          filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (u + v)).mono_exponent
              (by norm_num : (1 : ℝ≥0∞) ≤ 2)), Lp.coeFn_add u v] with ω hω1 hω2
          exact hω1.trans hω2
        have h2 : ((((Lp.memLp u).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp
              (u : Ω → ℝ) +
            ((Lp.memLp v).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp
              (v : Ω → ℝ)) : Lp ℝ 1 P) =ᵐ[P]
            fun ω => (u : Ω → ℝ) ω + (v : Ω → ℝ) ω := by
          filter_upwards [Lp.coeFn_add
              (((Lp.memLp u).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp (u : Ω → ℝ))
              (((Lp.memLp v).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp (v : Ω → ℝ)),
            MemLp.coeFn_toLp ((Lp.memLp u).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)),
            MemLp.coeFn_toLp ((Lp.memLp v).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))]
            with ω hω hω1 hω2
          rw [hω, Pi.add_apply, hω1, hω2]
        exact h1.trans h2.symm
      map_smul' := by
        intro c u
        apply Lp.ext
        have h1 : (((Lp.memLp (c • u)).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp
            ((c • u : Lp ℝ 2 P) : Ω → ℝ) : Lp ℝ 1 P) =ᵐ[P]
            fun ω => c * (u : Ω → ℝ) ω := by
          filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • u)).mono_exponent
              (by norm_num : (1 : ℝ≥0∞) ≤ 2)), Lp.coeFn_smul c u] with ω hω1 hω2
          rw [hω1, hω2]
          rfl
        have h2 : (c • (((Lp.memLp u).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp
              (u : Ω → ℝ)) : Lp ℝ 1 P) =ᵐ[P]
            fun ω => c * (u : Ω → ℝ) ω := by
          filter_upwards [Lp.coeFn_smul c
              (((Lp.memLp u).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp (u : Ω → ℝ)),
            MemLp.coeFn_toLp ((Lp.memLp u).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))]
            with ω hω1 hω2
          rw [hω1, Pi.smul_apply, hω2, smul_eq_mul]
        exact h1.trans h2.symm }
    1
    (fun u => by
      rw [one_mul]
      change ‖((Lp.memLp u).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp
          (u : Ω → ℝ)‖ ≤ ‖u‖
      rw [Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
        (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)))

/-- The canonical inclusion `L² → L¹` preserves representatives almost everywhere. -/
private lemma nodeL2ToL1_coeFn (u : Lp ℝ 2 P) :
    (nodeL2ToL1 (P := P) u : Ω → ℝ) =ᵐ[P] (u : Ω → ℝ) := by
  change (((Lp.memLp u).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp (u : Ω → ℝ) :
      Lp ℝ 1 P) =ᵐ[P] (u : Ω → ℝ)
  exact MemLp.coeFn_toLp ((Lp.memLp u).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))

/-- Every continuous linear functional on `L¹` is integration against a bounded measurable
function. This is used in the Mazur step of [kallenberg2021], Lemma 10.10. -/
private lemma node_dual_L1_representation (φ : StrongDual ℝ (Lp ℝ 1 P)) :
    ∃ g : Ω → ℝ, MemLp g ∞ P ∧
      ∀ f : Lp ℝ 1 P, φ f = ∫ ω, f ω * g ω ∂P := by
  let incl : Lp ℝ 2 P →L[ℝ] Lp ℝ 1 P := nodeL2ToL1 (P := P)
  let ψ : StrongDual ℝ (Lp ℝ 2 P) := φ.comp incl
  let h2 : Lp ℝ 2 P := (InnerProductSpace.toDual ℝ (Lp ℝ 2 P)).symm ψ
  have hRiesz : ∀ u : Lp ℝ 2 P, φ (incl u) = inner ℝ h2 u := by
    intro u
    change ψ u = inner ℝ h2 u
    rw [← (InnerProductSpace.toDual ℝ (Lp ℝ 2 P)).apply_symm_apply ψ]
    exact InnerProductSpace.toDual_apply_apply
  let g : Ω → ℝ := (h2 : Ω → ℝ)
  have h2_mem : MemLp g 2 P := Lp.memLp h2
  have hg_mem1 : MemLp g 1 P := h2_mem.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hg_int : Integrable g P := memLp_one_iff_integrable.1 hg_mem1
  have hset_bound (s : Set Ω) (hs : MeasurableSet s) (hμs : P s < ∞) :
      |∫ ω in s, g ω ∂P| ≤ ‖φ‖ * P.real s := by
    let u2 : Lp ℝ 2 P := indicatorConstLp 2 hs hμs.ne (1 : ℝ)
    let u1 : Lp ℝ 1 P := indicatorConstLp 1 hs hμs.ne (1 : ℝ)
    have hcoe1 : (u1 : Ω → ℝ) =ᵐ[P] s.indicator (fun _ => (1 : ℝ)) :=
      indicatorConstLp_coeFn
    have hcoe2 : (u2 : Ω → ℝ) =ᵐ[P] s.indicator (fun _ => (1 : ℝ)) :=
      indicatorConstLp_coeFn
    have hincl_u2 : incl u2 = u1 := by
      apply Lp.ext
      exact (nodeL2ToL1_coeFn u2).trans (hcoe2.trans hcoe1.symm)
    have hinner1 : inner ℝ h2 u2 = ∫ ω in s, g ω ∂P := by
      rw [real_inner_comm]
      rw [L2.inner_indicatorConstLp_one hs hμs.ne h2]
    have hφ_eq : φ u1 = ∫ ω in s, g ω ∂P := by
      rw [← hincl_u2, hRiesz u2, hinner1]
    have hle : |φ u1| ≤ ‖φ‖ * ‖u1‖ := by
      have := φ.le_opNorm u1
      simpa [Real.norm_eq_abs] using this
    have hu1_norm : ‖u1‖ = P.real s := by
      change ‖indicatorConstLp 1 hs hμs.ne (1 : ℝ)‖ = P.real s
      rw [norm_indicatorConstLp (by norm_num : (1 : ℝ≥0∞) ≠ 0)
        (by norm_num : (1 : ℝ≥0∞) ≠ ∞)]
      simp
    calc
      |∫ ω in s, g ω ∂P| = |φ u1| := by rw [hφ_eq]
      _ ≤ ‖φ‖ * ‖u1‖ := hle
      _ = ‖φ‖ * P.real s := by rw [hu1_norm]
  have hg_le : g ≤ᵐ[P] fun _ => ‖φ‖ := by
    refine ae_le_of_forall_setIntegral_le hg_int (integrable_const (‖φ‖)) ?_
    intro s hs hμs
    calc
      (∫ ω in s, g ω ∂P) ≤ |∫ ω in s, g ω ∂P| := le_abs_self _
      _ ≤ ‖φ‖ * P.real s := hset_bound s hs hμs
      _ = ∫ ω in s, (‖φ‖ : ℝ) ∂P := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hneg_le : (fun _ : Ω => -‖φ‖) ≤ᵐ[P] g := by
    refine ae_le_of_forall_setIntegral_le (integrable_const (-‖φ‖)) hg_int ?_
    intro s hs hμs
    have h1 : -(‖φ‖ * P.real s) ≤ ∫ ω in s, g ω ∂P := by
      have := neg_abs_le (∫ ω in s, g ω ∂P)
      linarith [hset_bound s hs hμs]
    calc
      (∫ ω in s, (-‖φ‖ : ℝ) ∂P) = -(‖φ‖ * P.real s) := by
        rw [setIntegral_const, smul_eq_mul]
        ring
      _ ≤ ∫ ω in s, g ω ∂P := h1
  have hg_bdd : ∀ᵐ ω ∂P, |g ω| ≤ ‖φ‖ := by
    filter_upwards [hg_le, hneg_le] with ω h1 h2
    exact abs_le.mpr ⟨h2, h1⟩
  have hg_norm_bdd : ∀ᵐ ω ∂P, ‖g ω‖ ≤ ‖φ‖ :=
    hg_bdd.mono fun ω hω => by rwa [Real.norm_eq_abs]
  have hg_mem_top : MemLp g ∞ P :=
    MemLp.of_bound (Lp.aestronglyMeasurable h2) ‖φ‖ hg_norm_bdd
  have hφ_incl : ∀ u : Lp ℝ 2 P, φ (incl u) = ∫ ω, u ω * g ω ∂P := by
    intro u
    calc
      φ (incl u) = inner ℝ h2 u := hRiesz u
      _ = ∫ ω, inner ℝ (h2 ω) (u ω) ∂P := L2.inner_def h2 u
      _ = ∫ ω, h2 ω * u ω ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        dsimp only
        rw [Real.inner_apply]
      _ = ∫ ω, u ω * g ω ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        ring
  let gLp : Lp ℝ ∞ P := hg_mem_top.toLp g
  let T : Lp ℝ 1 P →L[ℝ] ℝ :=
    (((ContinuousLinearMap.mul ℝ ℝ).lpPairing P 1 ∞).flip) gLp
  have hT_apply (f : Lp ℝ 1 P) : T f = ∫ ω, f ω * g ω ∂P := by
    change (ContinuousLinearMap.mul ℝ ℝ).lpPairing P 1 ∞ f gLp =
      ∫ ω, f ω * g ω ∂P
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    have hgLp_coe : (gLp : Ω → ℝ) =ᵐ[P] g := hg_mem_top.coeFn_toLp
    refine integral_congr_ae ?_
    filter_upwards [hgLp_coe] with ω hω
    rw [hω]
    rfl
  have hclosed : IsClosed {f : Lp ℝ 1 P | φ f = T f} :=
    isClosed_eq φ.continuous T.continuous
  have hmotive : ∀ f : Lp ℝ 1 P, φ f = T f := by
    refine Lp.induction (p := 1) (E := ℝ) (μ := P) ENNReal.one_ne_top
      (motive := fun f => φ f = T f) ?_ ?_ hclosed
    · intro c s hs hμs
      let u2 : Lp ℝ 2 P := indicatorConstLp 2 hs hμs.ne c
      let u1 : Lp ℝ 1 P := indicatorConstLp 1 hs hμs.ne c
      have hcoe1 : (u1 : Ω → ℝ) =ᵐ[P] s.indicator (fun _ => c) := indicatorConstLp_coeFn
      have hcoe2 : (u2 : Ω → ℝ) =ᵐ[P] s.indicator (fun _ => c) := indicatorConstLp_coeFn
      have hincl_u2 : incl u2 = u1 := by
        apply Lp.ext
        exact (nodeL2ToL1_coeFn u2).trans (hcoe2.trans hcoe1.symm)
      have hinner1 : inner ℝ h2 u2 = ∫ ω, u1 ω * g ω ∂P := by
        rw [real_inner_comm, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hcoe1, hcoe2] with ω hω1 hω2
        rw [Real.inner_apply, hω1, hω2]
      change φ (indicatorConstLp 1 hs hμs.ne c) =
        T (indicatorConstLp 1 hs hμs.ne c)
      calc
        φ u1 = φ (incl u2) := by rw [hincl_u2]
        _ = inner ℝ h2 u2 := hRiesz u2
        _ = ∫ ω, u1 ω * g ω ∂P := hinner1
        _ = T u1 := (hT_apply u1).symm
    · intro f₁ f₂ hf₁ hf₂ hdisj hP₁ hP₂
      rw [map_add, map_add, hP₁, hP₂]
  refine ⟨g, hg_mem_top, fun f => ?_⟩
  rw [hmotive f]
  exact hT_apply f

/-- The `L¹` norm is the integral of the absolute value. -/
private lemma node_norm_Lp_one_eq_integral_abs (f : Lp ℝ 1 P) :
    ‖f‖ = ∫ ω, |f ω| ∂P := by
  have hm : MemLp (f : Ω → ℝ) 1 P := Lp.memLp f
  have hint : Integrable (f : Ω → ℝ) P := memLp_one_iff_integrable.1 hm
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm hint.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hint,
    ENNReal.toReal_ofReal (integral_nonneg fun ω => norm_nonneg (f ω))]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  exact Real.norm_eq_abs _

/-- Mazur's lemma, step 2 of the proof of [kallenberg2021], Lemma 10.10: finite convex
combinations of the terminal dyadic compensators approximate the terminal value in `L¹`. -/
private lemma node_mazur_weights {A : ℝ≥0 → Ω → ℝ} (hA : IsNatural 𝓕 P A)
    (hweak : ∀ g : Ω → ℝ, MemLp g ∞ P →
      Tendsto (fun n : ℕ => ∫ ω, g ω * gridAInf 𝓕 P A n ω ∂P) atTop
        (𝓝 (∫ ω, g ω * processLimit A ω ∂P))) :
    ∀ j : ℕ, ∃ (s : Finset ℕ) (w : ℕ → ℝ),
      (∀ n ∈ s, j ≤ n) ∧ (∀ n, 0 ≤ w n) ∧ (∀ n, n ∉ s → w n = 0) ∧
      (∑ n ∈ s, w n = 1) ∧
      (∫ ω, |(∑ n ∈ s, w n * gridAInf 𝓕 P A n ω) - processLimit A ω| ∂P ≤
        (2 : ℝ)⁻¹ ^ j) := by
  have hinc := hA.isIncreasingProcess
  have hsub : Submartingale A 𝓕 P := node_submartingale_of_isNatural hA
  have hD : IsClassD 𝓕 P A := node_isClassD_of_isNatural hA
  have hAUI : UniformIntegrable (fun t : ℝ≥0 => A t) 1 P := uniformIntegrable_of_classD hD
  have hmeas : ∀ t, Measurable (A t) := fun t =>
    (hinc.adapted t).mono (𝓕.le t) le_rfl
  have hnonneg := node_isIncreasingProcess_nonneg hinc
  have hfin := terminalValue_lt_top_ae_of_hasIntegrableLimit hinc.mono hmeas hA.hasIntegrableLimit
  have hlim_int : Integrable (processLimit A) P :=
    integrable_processLimit_of_hasIntegrableLimit hinc.mono hnonneg hmeas hA.hasIntegrableLimit
  have hAtend : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => A t ω) atTop (𝓝 (processLimit A ω)) :=
    tendsto_processLimit_ae hinc hfin
  have hgrid_int : ∀ n : ℕ, Integrable (gridAInf 𝓕 P A n) P := fun n =>
    (gridAInf_integrable_and_integral hsub hAUI hlim_int hAtend n).1
  have hgrid_mem : ∀ n : ℕ, MemLp (gridAInf 𝓕 P A n) 1 P := fun n =>
    memLp_one_iff_integrable.2 (hgrid_int n)
  let x_n : ℕ → Lp ℝ 1 P := fun n => (hgrid_mem n).toLp (gridAInf 𝓕 P A n)
  have hx_n_coe (n : ℕ) : (x_n n : Ω → ℝ) =ᵐ[P] gridAInf 𝓕 P A n :=
    (hgrid_mem n).coeFn_toLp
  let x : Lp ℝ 1 P := (memLp_one_iff_integrable.2 hlim_int).toLp (processLimit A)
  have hx_coe : (x : Ω → ℝ) =ᵐ[P] processLimit A :=
    (memLp_one_iff_integrable.2 hlim_int).coeFn_toLp
  intro j
  let Tset : Set (Lp ℝ 1 P) := {f | ∃ n : ℕ, j ≤ n ∧ f = x_n n}
  let Rset : Set (Lp ℝ 1 P) :=
    { y | ∃ (s : Finset ℕ) (w : ℕ → ℝ),
      (∀ n ∈ s, j ≤ n) ∧ (∀ n, 0 ≤ w n) ∧ (∀ n, n ∉ s → w n = 0) ∧
      (∑ n ∈ s, w n = 1) ∧ y = ∑ n ∈ s, w n • x_n n }
  have hTsub : Tset ⊆ Rset := by
    intro y hy
    obtain ⟨n, hjn, rfl⟩ := hy
    refine ⟨{n}, fun m => if m = n then (1 : ℝ) else 0, ?_, ?_, ?_, ?_, ?_⟩
    · intro m hm
      simp only [Finset.mem_singleton] at hm
      subst hm
      exact hjn
    · intro m
      dsimp only
      split_ifs <;> norm_num
    · intro m hm
      simp only [Finset.mem_singleton] at hm
      simp [hm]
    · simp
    · simp
  have hRconv : Convex ℝ Rset := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    rcases hy₁ with ⟨s₁, w₁, hj₁, hw₁, hsupp₁, hsum₁, rfl⟩
    rcases hy₂ with ⟨s₂, w₂, hj₂, hw₂, hsupp₂, hsum₂, rfl⟩
    let s : Finset ℕ := s₁ ∪ s₂
    let w : ℕ → ℝ := fun n => a * w₁ n + b * w₂ n
    have hsum_union₁ : (∑ n ∈ s, w₁ n) = ∑ n ∈ s₁, w₁ n := by
      exact (Finset.sum_subset (Finset.subset_union_left : s₁ ⊆ s)
        (fun n _ hn₁ => hsupp₁ n hn₁)).symm
    have hsum_union₂ : (∑ n ∈ s, w₂ n) = ∑ n ∈ s₂, w₂ n := by
      exact (Finset.sum_subset (Finset.subset_union_right : s₂ ⊆ s)
        (fun n _ hn₂ => hsupp₂ n hn₂)).symm
    have hvec₁ : (∑ n ∈ s, (a * w₁ n) • x_n n) =
        a • ∑ n ∈ s₁, w₁ n • x_n n := by
      calc
        (∑ n ∈ s, (a * w₁ n) • x_n n)
            = ∑ n ∈ s, a • (w₁ n • x_n n) :=
              Finset.sum_congr rfl fun n _ => mul_smul a (w₁ n) (x_n n)
        _ = a • ∑ n ∈ s, w₁ n • x_n n := (Finset.smul_sum).symm
        _ = a • ∑ n ∈ s₁, w₁ n • x_n n := by
              congr 1
              exact (Finset.sum_subset (Finset.subset_union_left : s₁ ⊆ s)
                (fun n _ hn₁ => by rw [hsupp₁ n hn₁]; simp)).symm
    have hvec₂ : (∑ n ∈ s, (b * w₂ n) • x_n n) =
        b • ∑ n ∈ s₂, w₂ n • x_n n := by
      calc
        (∑ n ∈ s, (b * w₂ n) • x_n n)
            = ∑ n ∈ s, b • (w₂ n • x_n n) :=
              Finset.sum_congr rfl fun n _ => mul_smul b (w₂ n) (x_n n)
        _ = b • ∑ n ∈ s, w₂ n • x_n n := (Finset.smul_sum).symm
        _ = b • ∑ n ∈ s₂, w₂ n • x_n n := by
              congr 1
              exact (Finset.sum_subset (Finset.subset_union_right : s₂ ⊆ s)
                (fun n _ hn₂ => by rw [hsupp₂ n hn₂]; simp)).symm
    refine ⟨s, w, ?_, ?_, ?_, ?_, ?_⟩
    · intro n hn
      rcases Finset.mem_union.mp hn with h | h
      · exact hj₁ n h
      · exact hj₂ n h
    · intro n
      exact add_nonneg (mul_nonneg ha (hw₁ n)) (mul_nonneg hb (hw₂ n))
    · intro n hn
      have hn₁ : n ∉ s₁ := fun h => hn (Finset.mem_union_left s₂ h)
      have hn₂ : n ∉ s₂ := fun h => hn (Finset.mem_union_right s₁ h)
      dsimp only [w]
      rw [hsupp₁ n hn₁, hsupp₂ n hn₂]
      ring
    · dsimp only [w]
      rw [Finset.sum_add_distrib]
      rw [← Finset.mul_sum s w₁ a, ← Finset.mul_sum s w₂ b,
        hsum_union₁, hsum_union₂, hsum₁, hsum₂]
      linarith
    · calc
        a • (∑ n ∈ s₁, w₁ n • x_n n) + b • (∑ n ∈ s₂, w₂ n • x_n n)
            = ∑ n ∈ s, (a * w₁ n) • x_n n + ∑ n ∈ s, (b * w₂ n) • x_n n := by
              rw [← hvec₁, ← hvec₂]
        _ = ∑ n ∈ s, ((a * w₁ n) + (b * w₂ n)) • x_n n := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun n _ => by rw [add_smul]
        _ = ∑ n ∈ s, w n • x_n n := rfl
  have hconvHull : convexHull ℝ Tset ⊆ Rset := convexHull_min hTsub hRconv
  have hx_mem : x ∈ closure (convexHull ℝ Tset) := by
    by_contra hxnot
    have hCconv : Convex ℝ (closure (convexHull ℝ Tset)) :=
      (convex_convexHull ℝ Tset).closure
    obtain ⟨φ, u, hφ_lt, hu_lt⟩ :=
      geometric_hahn_banach_closed_point hCconv isClosed_closure hxnot
    obtain ⟨g, hg_mem, hφ_g⟩ := node_dual_L1_representation (P := P) φ
    have hφ_xn (n : ℕ) :
        φ (x_n n) = ∫ ω, gridAInf 𝓕 P A n ω * g ω ∂P := by
      rw [hφ_g]
      refine integral_congr_ae ?_
      filter_upwards [hx_n_coe n] with ω hω
      rw [hω]
    have hφ_x : φ x = ∫ ω, processLimit A ω * g ω ∂P := by
      rw [hφ_g]
      refine integral_congr_ae ?_
      filter_upwards [hx_coe] with ω hω
      rw [hω]
    have hweak_g : Tendsto (fun n : ℕ =>
        ∫ ω, gridAInf 𝓕 P A n ω * g ω ∂P) atTop
        (𝓝 (∫ ω, processLimit A ω * g ω ∂P)) := by
      have h := hweak g hg_mem
      have hcomm : (fun n : ℕ => ∫ ω, g ω * gridAInf 𝓕 P A n ω ∂P) =
          fun n : ℕ => ∫ ω, gridAInf 𝓕 P A n ω * g ω ∂P := by
        funext n
        exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
      have hcomm_lim : (∫ ω, g ω * processLimit A ω ∂P) =
          ∫ ω, processLimit A ω * g ω ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
      rw [← hcomm_lim, ← hcomm]
      exact h
    have hφ_tend : Tendsto (fun n : ℕ => φ (x_n n)) atTop (𝓝 (φ x)) := by
      rw [hφ_x]
      exact hweak_g.congr fun n => (hφ_xn n).symm
    have hev_gt : ∀ᶠ n in atTop, u < φ (x_n n) :=
      hφ_tend.eventually (Ioi_mem_nhds hu_lt)
    have hev_ge : ∀ᶠ n in atTop, j ≤ n := eventually_atTop.2 ⟨j, fun n hn => hn⟩
    obtain ⟨n, hn_gt, hn_ge⟩ := (hev_gt.and hev_ge).exists
    have hmem_T : x_n n ∈ Tset := ⟨n, hn_ge, rfl⟩
    have hmem_C : x_n n ∈ closure (convexHull ℝ Tset) :=
      subset_closure (subset_convexHull ℝ Tset hmem_T)
    have hlt := hφ_lt (x_n n) hmem_C
    linarith
  let ε : ℝ := (2 : ℝ)⁻¹ ^ j
  have hε_pos : 0 < ε := by positivity
  obtain ⟨y, hy_hull, hdist⟩ := Metric.mem_closure_iff.1 hx_mem ε hε_pos
  obtain ⟨s, w, hj, hw_nonneg, hw_supp, hw_sum, rfl⟩ := hconvHull hy_hull
  refine ⟨s, w, hj, hw_nonneg, hw_supp, hw_sum, ?_⟩
  have hsum_coe : ((∑ n ∈ s, w n • x_n n : Lp ℝ 1 P) : Ω → ℝ) =ᵐ[P]
      fun ω => ∑ n ∈ s, w n * gridAInf 𝓕 P A n ω := by
    refine (Lp.coeFn_fun_finsetSum s (fun n => w n • x_n n)).trans ?_
    have hterms : ∀ᵐ ω ∂P, ∀ n ∈ s,
        ((w n • x_n n : Lp ℝ 1 P) : Ω → ℝ) ω = w n * gridAInf 𝓕 P A n ω := by
      rw [ae_all_iff]
      intro n
      filter_upwards [Lp.coeFn_smul (w n) (x_n n), hx_n_coe n] with ω h1 h2
      intro _
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    filter_upwards [hterms] with ω hω
    exact Finset.sum_congr rfl fun n hn => hω n hn
  have hdist_eq : dist x (∑ n ∈ s, w n • x_n n) =
      ∫ ω, |(∑ n ∈ s, w n * gridAInf 𝓕 P A n ω) - processLimit A ω| ∂P := by
    rw [dist_eq_norm, node_norm_Lp_one_eq_integral_abs]
    have hsub_coe : ((x - ∑ n ∈ s, w n • x_n n : Lp ℝ 1 P) : Ω → ℝ) =ᵐ[P]
        fun ω => processLimit A ω - ∑ n ∈ s, w n * gridAInf 𝓕 P A n ω := by
      filter_upwards [Lp.coeFn_sub x (∑ n ∈ s, w n • x_n n), hx_coe, hsum_coe]
        with ω hsubω hxω hsumω
      rw [hsubω, Pi.sub_apply, hxω, hsumω]
    refine integral_congr_ae ?_
    filter_upwards [hsub_coe] with ω hω
    rw [hω, abs_sub_comm]
  rw [← hdist_eq]
  exact hdist.le

/-- The dyadic compensator at level `n` is measurable at the previous dyadic time. -/
private lemma node_gridAn_dyadic_stronglyMeasurable (X : ℝ≥0 → Ω → ℝ) (n k : ℕ) :
    StronglyMeasurable[𝓕 (dyadicTime n k)] (gridAn 𝓕 P X n (k + 1)) := by
  induction k with
  | zero =>
    rw [gridAn_add_one]
    have h0 : StronglyMeasurable[𝓕 (dyadicTime n 0)] (gridAn 𝓕 P X n 0) := by
      rw [gridAn_zero]
      exact stronglyMeasurable_const
    exact h0.add (stronglyMeasurable_condExp (μ := P) (m := 𝓕 (dyadicTime n 0))
      (f := dyadicProcess X n (0 + 1) - dyadicProcess X n 0))
  | succ k ih =>
    rw [gridAn_add_one]
    have h1 : StronglyMeasurable[𝓕 (dyadicTime n (k + 1))]
        (gridAn 𝓕 P X n (k + 1)) :=
      ih.mono (𝓕.mono (dyadicTime_mono n (Nat.le_succ k)))
    have h2 : StronglyMeasurable[𝓕 (dyadicTime n (k + 1))]
        (P[dyadicProcess X n (k + 2) - dyadicProcess X n (k + 1) |
          𝓕 (dyadicTime n (k + 1))]) :=
      stronglyMeasurable_condExp (μ := P) (m := 𝓕 (dyadicTime n (k + 1)))
    exact h1.add h2

/-- The left-continuous dyadic step process `Bⁿ_t = Aⁿ_{⌈2ⁿ t⌉}`. -/
private noncomputable def nodeB (A : ℝ≥0 → Ω → ℝ) (n : ℕ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => gridAn 𝓕 P A n ⌈(2 ^ n : ℝ≥0) * t⌉₊ ω

/-- The left-continuous step process is adapted. -/
private lemma nodeB_stronglyAdapted {A : ℝ≥0 → Ω → ℝ} (n : ℕ) :
    StronglyAdapted 𝓕 (nodeB (P := P) (𝓕 := 𝓕) A n) := by
  intro t
  dsimp only [nodeB]
  let k := ⌈(2 ^ n : ℝ≥0) * t⌉₊
  by_cases hk : k = 0
  · have hx0 : (2 ^ n : ℝ≥0) * t = 0 := by
      have hle : (2 ^ n : ℝ≥0) * t ≤ 0 := Nat.ceil_eq_zero.mp hk
      exact le_antisymm hle (by positivity)
    have ht0 : t = 0 := by
      by_contra ht
      have hpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
      have hpos' : 0 < (2 ^ n : ℝ≥0) * t := mul_pos (by positivity) hpos
      exact absurd hx0 (ne_of_gt hpos')
    subst ht0
    have hnode0 : nodeB (P := P) (𝓕 := 𝓕) A n 0 = gridAn 𝓕 P A n 0 := by
      funext ω
      simp [nodeB]
    rw [hnode0, gridAn_zero]
    exact stronglyMeasurable_const
  · obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero hk
    have hk_eq := (Nat.ceil_eq_iff (a := (2 ^ n : ℝ≥0) * t) (n := j + 1)
      (Nat.succ_ne_zero j)).mp hj
    have hlt_mul : (j : ℝ≥0) < (2 ^ n : ℝ≥0) * t := by
      simpa using hk_eq.1
    have hlt : dyadicTime n j < t := by
      unfold dyadicTime
      rw [div_lt_iff₀ (by positivity : (0 : ℝ≥0) < (2 ^ n : ℝ≥0))]
      simpa [mul_comm] using hlt_mul
    change StronglyMeasurable[𝓕 t] (gridAn 𝓕 P A n k)
    rw [hj]
    exact (node_gridAn_dyadic_stronglyMeasurable (P := P) (𝓕 := 𝓕) A n j).mono
      (𝓕.mono hlt.le)

/-- The left-continuous step process has left-continuous paths. -/
private lemma nodeB_leftContinuous {A : ℝ≥0 → Ω → ℝ} (n : ℕ) (ω : Ω) :
    IsLeftContinuous fun t : ℝ≥0 => nodeB (P := P) (𝓕 := 𝓕) A n t ω := by
  intro t
  by_cases ht : t = 0
  · subst ht
    have hempty : 𝓝[Set.Iio (0 : ℝ≥0)] (0 : ℝ≥0) = ⊥ := by simp
    rw [ContinuousWithinAt, hempty]
    exact tendsto_bot
  · have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
    let k := ⌈(2 ^ n : ℝ≥0) * t⌉₊
    have hk_ne : k ≠ 0 := by
      intro hk0
      have hle : (2 ^ n : ℝ≥0) * t ≤ 0 := Nat.ceil_eq_zero.mp hk0
      have hpos : 0 < (2 ^ n : ℝ≥0) * t := mul_pos (by positivity) htpos
      have hzero : (2 ^ n : ℝ≥0) * t = 0 := le_antisymm hle (by positivity)
      exact absurd hzero (ne_of_gt hpos)
    have hk_eq := (Nat.ceil_eq_iff (a := (2 ^ n : ℝ≥0) * t) (n := k) hk_ne).mp rfl
    let u : ℝ≥0 := dyadicTime n (k - 1)
    have hu_lt : u < t := by
      have h1 : ((k - 1 : ℕ) : ℝ≥0) < (2 ^ n : ℝ≥0) * t := hk_eq.1
      unfold u dyadicTime
      rw [div_lt_iff₀ (by positivity : (0 : ℝ≥0) < (2 ^ n : ℝ≥0))]
      simpa [mul_comm] using h1
    have hev : ∀ᶠ s in 𝓝[<] t, ⌈(2 ^ n : ℝ≥0) * s⌉₊ = k := by
      filter_upwards [Ioo_mem_nhdsLT hu_lt] with s hs
      have hs1 : ((k - 1 : ℕ) : ℝ≥0) < (2 ^ n : ℝ≥0) * s := by
        have h := (div_lt_iff₀ (by positivity : (0 : ℝ≥0) < (2 ^ n : ℝ≥0))).mp hs.1
        simpa [u, dyadicTime, mul_comm] using h
      have hs2 : (2 ^ n : ℝ≥0) * s ≤ (k : ℝ≥0) := by
        have hle_t : (2 ^ n : ℝ≥0) * s ≤ (2 ^ n : ℝ≥0) * t :=
          mul_le_mul_of_nonneg_left hs.2.le (by positivity)
        exact hle_t.trans (by simpa using hk_eq.2)
      exact (Nat.ceil_eq_iff (a := (2 ^ n : ℝ≥0) * s) (n := k) hk_ne).mpr ⟨hs1, hs2⟩
    have hconst : Tendsto (fun _ : ℝ≥0 => gridAn 𝓕 P A n k ω) (𝓝[<] t)
        (𝓝 (gridAn 𝓕 P A n k ω)) := tendsto_const_nhds
    have hlim : Tendsto (fun s : ℝ≥0 => gridAn 𝓕 P A n ⌈(2 ^ n : ℝ≥0) * s⌉₊ ω)
        (𝓝[<] t) (𝓝 (gridAn 𝓕 P A n k ω)) :=
      hconst.congr' (hev.mono fun s hs => by simp [hs])
    simpa [ContinuousWithinAt, nodeB, k] using hlim

/-- The left-continuous step process is predictable. -/
private lemma nodeB_predictable {A : ℝ≥0 → Ω → ℝ} (n : ℕ) :
    IsStronglyPredictable 𝓕 (nodeB (P := P) (𝓕 := 𝓕) A n) :=
  isStronglyPredictable_of_isLeftContinuous
    (nodeB_stronglyAdapted (P := P) (𝓕 := 𝓕) (A := A) n)
    (nodeB_leftContinuous (P := P) (𝓕 := 𝓕) (A := A) n)

/-- The left-continuous step process is nondecreasing almost surely. -/
private lemma nodeB_monotone {A : ℝ≥0 → Ω → ℝ} (hsub : Submartingale A 𝓕 P) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → nodeB (P := P) (𝓕 := 𝓕) A n s ω ≤
      nodeB (P := P) (𝓕 := 𝓕) A n t ω := by
  filter_upwards [gridAn_monotone hsub n] with ω hmono s t hst
  dsimp only [nodeB]
  exact hmono (Nat.ceil_le_ceil (mul_le_mul_of_nonneg_left hst (by positivity)))

/-- The left-continuous step process is nonnegative almost surely. -/
private lemma nodeB_nonneg {A : ℝ≥0 → Ω → ℝ} (hsub : Submartingale A 𝓕 P) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ nodeB (P := P) (𝓕 := 𝓕) A n t ω := by
  filter_upwards [gridAn_nonneg hsub n] with ω hnonneg t
  exact hnonneg _

/-- The left-continuous step process is bounded by the terminal dyadic compensator. -/
private lemma nodeB_le_gridAInf {A : ℝ≥0 → Ω → ℝ} (hsub : Submartingale A 𝓕 P)
    (hAUI : UniformIntegrable (fun t : ℝ≥0 => A t) 1 P)
    {hlim : Integrable (processLimit A) P}
    (hAtend : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => A t ω) atTop (𝓝 (processLimit A ω))) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, nodeB (P := P) (𝓕 := 𝓕) A n t ω ≤ gridAInf 𝓕 P A n ω := by
  filter_upwards [gridAn_le_gridAInf_ae hsub hAUI hlim hAtend n] with ω hle t
  exact hle _

/-- If a sequence of integrable functions has a summable bound on the integrals of its absolute
values, then it tends to zero almost surely. -/
private lemma node_ae_tendsto_zero_of_integral_bound {f : ℕ → Ω → ℝ}
    (hint : ∀ j : ℕ, Integrable (f j) P)
    (hbound : ∀ j : ℕ, ∫ ω, |f j ω| ∂P ≤ (2 : ℝ)⁻¹ ^ j) :
    ∀ᵐ ω ∂P, Tendsto (fun j => f j ω) atTop (𝓝 0) := by
  have hG_int : ∀ j : ℕ, Integrable (fun ω => |f j ω|) P := fun j => (hint j).abs
  have hlin_eq (j : ℕ) :
      ∫⁻ ω, ENNReal.ofReal |f j ω| ∂P = ENNReal.ofReal (∫ ω, |f j ω| ∂P) := by
    have h := ofReal_integral_norm_eq_lintegral_enorm (hG_int j)
    simpa [Real.norm_eq_abs, abs_abs, Real.enorm_eq_ofReal_abs] using h.symm
  have hG_meas_term (j : ℕ) :
      AEMeasurable (fun ω => ENNReal.ofReal |f j ω|) P := by
    have h1 : AEStronglyMeasurable (fun ω => |f j ω|) P :=
      (AEStronglyMeasurable.norm (hint j).aestronglyMeasurable).congr
        (Eventually.of_forall fun ω => by
          dsimp only
          rw [Real.norm_eq_abs])
    exact h1.aemeasurable.ennreal_ofReal
  let G : Ω → ℝ≥0∞ := fun ω => ∑' j : ℕ, ENNReal.ofReal |f j ω|
  have hG_meas : AEMeasurable G P := by
    unfold G
    exact AEMeasurable.tsum hG_meas_term
  have hG_lin : ∫⁻ ω, G ω ∂P = ∑' j : ℕ, ∫⁻ ω, ENNReal.ofReal |f j ω| ∂P := by
    unfold G
    exact lintegral_tsum hG_meas_term
  have hgeom : Summable fun j : ℕ => (2 : ℝ)⁻¹ ^ j := by
    simpa using summable_geometric_two
  have hG_lt : ∫⁻ ω, G ω ∂P < ∞ := by
    rw [hG_lin]
    calc
      ∑' j : ℕ, ∫⁻ ω, ENNReal.ofReal |f j ω| ∂P
          = ∑' j : ℕ, ENNReal.ofReal (∫ ω, |f j ω| ∂P) := tsum_congr hlin_eq
      _ ≤ ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ j) :=
            ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal (hbound j)
      _ = ENNReal.ofReal (∑' j : ℕ, (2 : ℝ)⁻¹ ^ j) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hgeom).symm
      _ < ∞ := ENNReal.ofReal_lt_top
  have hG_ae : ∀ᵐ ω ∂P, G ω < ∞ := ae_lt_top' hG_meas hG_lt.ne
  filter_upwards [hG_ae] with ω hω
  have hsum : Summable fun j : ℕ => |f j ω| := by
    refine summable_of_sum_range_le (fun j => abs_nonneg _) (c := (G ω).toReal) ?_
    intro N
    have hpartial :
        (∑ j ∈ Finset.range N, ENNReal.ofReal |f j ω|) =
          ENNReal.ofReal (∑ j ∈ Finset.range N, |f j ω|) :=
      (ENNReal.ofReal_sum_of_nonneg (fun j _ => abs_nonneg (f j ω))).symm
    have hle' : (∑ j ∈ Finset.range N, ENNReal.ofReal |f j ω|) ≤ G ω := by
      dsimp [G]
      exact ENNReal.sum_le_tsum (Finset.range N)
    rw [hpartial] at hle'
    have hto := ENNReal.toReal_mono hω.ne hle'
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ => abs_nonneg (f j ω))] at hto
  have hzero_abs : Tendsto (fun j : ℕ => |f j ω|) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hzero_abs)

/-- The convex combination of left-continuous step processes at stage `j`. -/
private noncomputable def nodeC (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (A : ℝ≥0 → Ω → ℝ)
    (j : ℕ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => ∑ n ∈ s j, w j n * nodeB (P := P) (𝓕 := 𝓕) A n t ω

/-- The matching terminal convex combination. -/
private noncomputable def nodeCInf (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (A : ℝ≥0 → Ω → ℝ)
    (j : ℕ) : Ω → ℝ :=
  fun ω => ∑ n ∈ s j, w j n * gridAInf 𝓕 P A n ω

/-- A finite linear combination of predictable processes is predictable. -/
private lemma nodeC_predictable (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) {A : ℝ≥0 → Ω → ℝ}
    (j : ℕ) : IsStronglyPredictable 𝓕 (nodeC (P := P) (𝓕 := 𝓕) s w A j) := by
  have hterm : ∀ n ∈ s j, StronglyMeasurable[𝓕.predictable]
      (fun p : ℝ≥0 × Ω => w j n * Function.uncurry (nodeB (P := P) (𝓕 := 𝓕) A n) p) :=
    fun n _ => stronglyMeasurable_const.mul (nodeB_predictable (P := P) (𝓕 := 𝓕) (A := A) n)
  have hsum_fun : StronglyMeasurable[𝓕.predictable]
      (fun p : ℝ≥0 × Ω =>
        ∑ n ∈ s j, w j n * Function.uncurry (nodeB (P := P) (𝓕 := 𝓕) A n) p) := by
    have hfun : (∑ n ∈ s j, fun p : ℝ≥0 × Ω =>
        w j n * Function.uncurry (nodeB (P := P) (𝓕 := 𝓕) A n) p) =
        fun p : ℝ≥0 × Ω =>
          ∑ n ∈ s j, w j n * Function.uncurry (nodeB (P := P) (𝓕 := 𝓕) A n) p := by
      funext p
      simp
    rw [← hfun]
    exact Finset.stronglyMeasurable_sum (s j) hterm
  have huncurry : Function.uncurry (nodeC (P := P) (𝓕 := 𝓕) s w A j) =
      fun p : ℝ≥0 × Ω =>
        ∑ n ∈ s j, w j n * Function.uncurry (nodeB (P := P) (𝓕 := 𝓕) A n) p := by
    funext p
    rfl
  unfold IsStronglyPredictable
  rw [huncurry]
  exact hsum_fun

/-- `nodeCInf` is measurable. -/
private lemma nodeCInf_measurable (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) {A : ℝ≥0 → Ω → ℝ}
    (j : ℕ) : Measurable (nodeCInf (P := P) (𝓕 := 𝓕) s w A j) := by
  unfold nodeCInf
  exact Finset.measurable_sum (s j) fun n _ =>
    measurable_const.mul (gridAInf_measurable 𝓕 A n)

/-- `nodeCInf` is integrable when each `gridAInf` is integrable. -/
private lemma nodeCInf_integrable (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) {A : ℝ≥0 → Ω → ℝ}
    (hgrid_int : ∀ n : ℕ, Integrable (gridAInf 𝓕 P A n) P) (j : ℕ) :
    Integrable (nodeCInf (P := P) (𝓕 := 𝓕) s w A j) P := by
  unfold nodeCInf
  exact integrable_finsetSum (s j) fun n _ => (hgrid_int n).const_mul (w j n)

/-- `nodeC` is nondecreasing in time almost surely. -/
private lemma nodeC_monotone {A : ℝ≥0 → Ω → ℝ} (hsub : Submartingale A 𝓕 P)
    (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (hw_nonneg : ∀ j n, 0 ≤ w j n) (j : ℕ) :
    ∀ᵐ ω ∂P, ∀ u v : ℝ≥0, u ≤ v → nodeC (P := P) (𝓕 := 𝓕) s w A j u ω ≤
      nodeC (P := P) (𝓕 := 𝓕) s w A j v ω := by
  have hBmono : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ u v : ℝ≥0, u ≤ v →
      nodeB (P := P) (𝓕 := 𝓕) A n u ω ≤ nodeB (P := P) (𝓕 := 𝓕) A n v ω :=
    ae_all_iff.2 fun n => nodeB_monotone hsub n
  filter_upwards [hBmono] with ω hω u v huv
  exact Finset.sum_le_sum fun n _ =>
    mul_le_mul_of_nonneg_left (hω n u v huv) (hw_nonneg j n)

/-- `nodeC` is nonnegative almost surely. -/
private lemma nodeC_nonneg {A : ℝ≥0 → Ω → ℝ} (hsub : Submartingale A 𝓕 P)
    (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (hw_nonneg : ∀ j n, 0 ≤ w j n) (j : ℕ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ nodeC (P := P) (𝓕 := 𝓕) s w A j t ω := by
  have hBnonneg : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ t : ℝ≥0,
      0 ≤ nodeB (P := P) (𝓕 := 𝓕) A n t ω :=
    ae_all_iff.2 fun n => nodeB_nonneg hsub n
  filter_upwards [hBnonneg] with ω hω t
  exact Finset.sum_nonneg fun n _ => mul_nonneg (hw_nonneg j n) (hω n t)

/-- `nodeC` is bounded by the matching terminal value almost surely. -/
private lemma nodeC_le_CInf {A : ℝ≥0 → Ω → ℝ} (hsub : Submartingale A 𝓕 P)
    (hAUI : UniformIntegrable (fun t : ℝ≥0 => A t) 1 P)
    {hlim : Integrable (processLimit A) P}
    (hAtend : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => A t ω) atTop (𝓝 (processLimit A ω)))
    (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (hw_nonneg : ∀ j n, 0 ≤ w j n) (j : ℕ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, nodeC (P := P) (𝓕 := 𝓕) s w A j t ω ≤
      nodeCInf (P := P) (𝓕 := 𝓕) s w A j ω := by
  have hBle : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ t : ℝ≥0,
      nodeB (P := P) (𝓕 := 𝓕) A n t ω ≤ gridAInf 𝓕 P A n ω :=
    ae_all_iff.2 fun n => nodeB_le_gridAInf (hlim := hlim) hsub hAUI hAtend n
  filter_upwards [hBle] with ω hω t
  unfold nodeC nodeCInf
  exact Finset.sum_le_sum fun n _ =>
    mul_le_mul_of_nonneg_left (hω n t) (hw_nonneg j n)

/-- At a fixed time, `nodeC` is integrable. -/
private lemma nodeC_at_time_integrable {A : ℝ≥0 → Ω → ℝ} (hsub : Submartingale A 𝓕 P)
    (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (j : ℕ) (t : ℝ≥0) :
    Integrable (fun ω => nodeC (P := P) (𝓕 := 𝓕) s w A j t ω) P := by
  unfold nodeC
  exact integrable_finsetSum (s j) fun n _ => by
    have hgrid : Integrable (gridAn 𝓕 P A n ⌈(2 ^ n : ℝ≥0) * t⌉₊) P :=
      gridAn_integrable hsub n _
    simpa [nodeB] using hgrid.const_mul (w j n)

/-- Package the Mazur weights from `node_mazur_weights`. -/
private lemma node_mazur_data {A : ℝ≥0 → Ω → ℝ} (hA : IsNatural 𝓕 P A)
    (hweak : ∀ g : Ω → ℝ, MemLp g ∞ P →
      Tendsto (fun n : ℕ => ∫ ω, g ω * gridAInf 𝓕 P A n ω ∂P) atTop
        (𝓝 (∫ ω, g ω * processLimit A ω ∂P))) :
    ∃ (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ),
      (∀ j n, n ∈ s j → j ≤ n) ∧
      (∀ j n, 0 ≤ w j n) ∧
      (∀ j n, n ∉ s j → w j n = 0) ∧
      (∀ j, ∑ n ∈ s j, w j n = 1) ∧
      (∀ j, ∫ ω, |nodeCInf (P := P) (𝓕 := 𝓕) s w A j ω - processLimit A ω| ∂P ≤
        (2 : ℝ)⁻¹ ^ j) := by
  choose s w h using node_mazur_weights (P := P) (𝓕 := 𝓕) hA hweak
  refine ⟨s, w, ?_, ?_, ?_, ?_, ?_⟩
  · intro j n hn
    exact (h j).1 n hn
  · intro j n
    exact (h j).2.1 n
  · intro j n hn
    exact (h j).2.2.1 n hn
  · intro j
    exact (h j).2.2.2.1
  · intro j
    exact (h j).2.2.2.2

/-- The terminal convex combinations converge almost surely to `A_∞`. -/
private lemma nodeCInf_ae_tendsto {A : ℝ≥0 → Ω → ℝ} (hA : IsNatural 𝓕 P A)
    (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    (happrox : ∀ j, ∫ ω, |nodeCInf (P := P) (𝓕 := 𝓕) s w A j ω - processLimit A ω| ∂P ≤
      (2 : ℝ)⁻¹ ^ j) :
    ∀ᵐ ω ∂P, Tendsto (fun j => nodeCInf (P := P) (𝓕 := 𝓕) s w A j ω) atTop
      (𝓝 (processLimit A ω)) := by
  have hinc := hA.isIncreasingProcess
  have hsub : Submartingale A 𝓕 P := node_submartingale_of_isNatural hA
  have hD : IsClassD 𝓕 P A := node_isClassD_of_isNatural hA
  have hAUI : UniformIntegrable (fun t : ℝ≥0 => A t) 1 P := uniformIntegrable_of_classD hD
  have hmeas : ∀ t, Measurable (A t) := fun t =>
    (hinc.adapted t).mono (𝓕.le t) le_rfl
  have hnonneg := node_isIncreasingProcess_nonneg hinc
  have hfin := terminalValue_lt_top_ae_of_hasIntegrableLimit hinc.mono hmeas hA.hasIntegrableLimit
  have hlim_int : Integrable (processLimit A) P :=
    integrable_processLimit_of_hasIntegrableLimit hinc.mono hnonneg hmeas hA.hasIntegrableLimit
  have hAtend : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => A t ω) atTop (𝓝 (processLimit A ω)) :=
    tendsto_processLimit_ae hinc hfin
  have hgrid_int : ∀ n : ℕ, Integrable (gridAInf 𝓕 P A n) P := fun n =>
    (gridAInf_integrable_and_integral hsub hAUI hlim_int hAtend n).1
  have hCInt_int : ∀ j : ℕ, Integrable (nodeCInf (P := P) (𝓕 := 𝓕) s w A j) P :=
    fun j => nodeCInf_integrable s w hgrid_int j
  have hdiff_int : ∀ j : ℕ, Integrable (fun ω =>
      nodeCInf (P := P) (𝓕 := 𝓕) s w A j ω - processLimit A ω) P :=
    fun j => (hCInt_int j).sub hlim_int
  have hzero := node_ae_tendsto_zero_of_integral_bound hdiff_int happrox
  filter_upwards [hzero] with ω hω
  have := hω.add (tendsto_const_nhds (x := processLimit A ω))
  simpa using this

/-- Conditional expectation at a fixed dyadic time of the difference `A_∞ - C^j_∞` is
`A_s - C^j_s`. -/
private lemma nodeC_dyadic_eq_condExp {A : ℝ≥0 → Ω → ℝ} (hA : IsNatural 𝓕 P A)
    (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    (hj : ∀ j n, n ∈ s j → j ≤ n) (hw_sum : ∀ j, ∑ n ∈ s j, w j n = 1)
    {n₀ k₀ : ℕ} (j : ℕ) (hj_ge : n₀ ≤ j) :
    (fun ω => A (dyadicTime n₀ k₀) ω -
        nodeC (P := P) (𝓕 := 𝓕) s w A j (dyadicTime n₀ k₀) ω) =ᵐ[P]
      P[processLimit A - nodeCInf (P := P) (𝓕 := 𝓕) s w A j |
        𝓕 (dyadicTime n₀ k₀)] := by
  have hinc := hA.isIncreasingProcess
  have hsub : Submartingale A 𝓕 P := node_submartingale_of_isNatural hA
  have hD : IsClassD 𝓕 P A := node_isClassD_of_isNatural hA
  have hAUI : UniformIntegrable (fun t : ℝ≥0 => A t) 1 P := uniformIntegrable_of_classD hD
  have hmeas : ∀ t, Measurable (A t) := fun t =>
    (hinc.adapted t).mono (𝓕.le t) le_rfl
  have hnonneg := node_isIncreasingProcess_nonneg hinc
  have hfin := terminalValue_lt_top_ae_of_hasIntegrableLimit hinc.mono hmeas hA.hasIntegrableLimit
  have hlim_int : Integrable (processLimit A) P :=
    integrable_processLimit_of_hasIntegrableLimit hinc.mono hnonneg hmeas hA.hasIntegrableLimit
  have hAtend : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => A t ω) atTop (𝓝 (processLimit A ω)) :=
    tendsto_processLimit_ae hinc hfin
  have hgrid_int : ∀ n : ℕ, Integrable (gridAInf 𝓕 P A n) P := fun n =>
    (gridAInf_integrable_and_integral hsub hAUI hlim_int hAtend n).1
  have hM_mart_zero : Martingale (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) 𝓕 P :=
    martingale_zero ℝ 𝓕 P
  have hM_ver : ∀ t : ℝ≥0, (fun _ : Ω => (0 : ℝ)) =ᵐ[P]
      P[processLimit A - processLimit A | 𝓕 t] := by
    intro t
    have hzero : (processLimit A - processLimit A : Ω → ℝ) = 0 := by
      funext ω
      simp
    rw [hzero, condExp_zero]
    exact Eventually.of_forall fun _ => rfl
  let t0 : ℝ≥0 := dyadicTime n₀ k₀
  let k : ℕ → ℕ := fun n => ⌊(2 ^ n : ℝ≥0) * t0⌋₊
  have hpow (n : ℕ) (hn : n₀ ≤ n) :
      (2 ^ n : ℝ≥0) * t0 = ((k₀ * 2 ^ (n - n₀) : ℕ) : ℝ≥0) := by
    unfold t0 dyadicTime
    have h2 : (2 ^ n : ℝ≥0) = (2 ^ n₀ : ℝ≥0) * (2 ^ (n - n₀) : ℝ≥0) := by
      rw [← pow_add, Nat.add_sub_of_le hn]
    rw [h2, Nat.cast_mul, Nat.cast_pow]
    field_simp [pow_ne_zero n₀ (by norm_num : (2 : ℝ≥0) ≠ 0)]
    ring
  have hB_eq (n : ℕ) (hn : n₀ ≤ n) :
      nodeB (P := P) (𝓕 := 𝓕) A n t0 = gridAn 𝓕 P A n (k n) := by
    funext ω
    unfold nodeB
    have hceil : ⌈(2 ^ n : ℝ≥0) * t0⌉₊ = k n := by
      dsimp only [k]
      rw [hpow n hn, Nat.ceil_natCast, Nat.floor_natCast]
    rw [hceil]
  have hcond_base (n : ℕ) (hn0 : n₀ ≤ n) :
      (fun ω => A t0 ω - gridAn 𝓕 P A n (k n) ω) =ᵐ[P]
        P[processLimit A - gridAInf 𝓕 P A n | 𝓕 t0] := by
    have hdt : dyadicTime n (k n) = t0 := by
      dsimp only [k]
      exact dyadicTime_floor_eq_of_le hn0 k₀
    have h := dyadic_sub_gridAn_eq_condExp hsub hAUI hD hlim_int hlim_int hAtend hM_ver n (k n)
    filter_upwards [h] with ω hω
    rw [hdt] at hω
    simpa using hω
  have hcond_all : ∀ᵐ ω ∂P, ∀ n : ℕ, n₀ ≤ n →
      (A t0 ω - gridAn 𝓕 P A n (k n) ω) =
        P[processLimit A - gridAInf 𝓕 P A n | 𝓕 t0] ω := by
    rw [ae_all_iff]
    intro n
    by_cases hn0 : n₀ ≤ n
    · filter_upwards [hcond_base n hn0] with ω hω
      intro _
      exact hω
    · filter_upwards [] with ω h
      exact absurd h hn0
  have hsum_decomp : ∀ᵐ ω ∂P,
      (processLimit A ω - nodeCInf (P := P) (𝓕 := 𝓕) s w A j ω) =
        ∑ n ∈ s j, w j n * (processLimit A ω - gridAInf 𝓕 P A n ω) := by
    filter_upwards with ω
    unfold nodeCInf
    calc
      processLimit A ω - ∑ n ∈ s j, w j n * gridAInf 𝓕 P A n ω
          = (∑ n ∈ s j, w j n) * processLimit A ω -
              ∑ n ∈ s j, w j n * gridAInf 𝓕 P A n ω := by
                rw [hw_sum j, one_mul]
      _ = ∑ n ∈ s j, w j n * processLimit A ω -
            ∑ n ∈ s j, w j n * gridAInf 𝓕 P A n ω := by
              rw [Finset.sum_mul]
      _ = ∑ n ∈ s j, (w j n * processLimit A ω -
            w j n * gridAInf 𝓕 P A n ω) := by
              rw [Finset.sum_sub_distrib]
      _ = ∑ n ∈ s j, w j n * (processLimit A ω - gridAInf 𝓕 P A n ω) :=
            Finset.sum_congr rfl fun n _ => by ring
  have hcond_linear :
      P[processLimit A - nodeCInf (P := P) (𝓕 := 𝓕) s w A j | 𝓕 t0] =ᵐ[P]
        fun ω => ∑ n ∈ s j, w j n *
          (P[processLimit A - gridAInf 𝓕 P A n | 𝓕 t0]) ω := by
    have hterm_ae (n : ℕ) :
        P[fun ω => w j n * (processLimit A ω - gridAInf 𝓕 P A n ω) | 𝓕 t0] =ᵐ[P]
          fun ω => w j n * (P[processLimit A - gridAInf 𝓕 P A n | 𝓕 t0]) ω := by
      have hsm := condExp_smul (μ := P) (m := 𝓕 t0) (𝕜 := ℝ) (w j n)
        (processLimit A - gridAInf 𝓕 P A n)
      have hfun : (fun ω => w j n * (processLimit A ω - gridAInf 𝓕 P A n ω)) =
          w j n • (processLimit A - gridAInf 𝓕 P A n) := by
        funext ω
        simp [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [hfun]
      refine hsm.trans (Eventually.of_forall fun ω => ?_)
      rw [Pi.smul_apply, smul_eq_mul]
    have hterm_all : ∀ᵐ ω ∂P, ∀ n : ℕ,
        P[fun ω => w j n * (processLimit A ω - gridAInf 𝓕 P A n ω) | 𝓕 t0] ω =
          w j n * (P[processLimit A - gridAInf 𝓕 P A n | 𝓕 t0]) ω := by
      rw [ae_all_iff]
      intro n
      filter_upwards [hterm_ae n] with ω hω
      exact hω
    have hsum_cond :
        P[fun x => ∑ n ∈ s j, w j n * (processLimit A x - gridAInf 𝓕 P A n x) | 𝓕 t0] =ᵐ[P]
          fun ω => ∑ n ∈ s j,
            P[fun ω => w j n * (processLimit A ω - gridAInf 𝓕 P A n ω) | 𝓕 t0] ω := by
      have h := condExp_finsetSum (μ := P) (m := 𝓕 t0) (s := s j)
        (f := fun n ω => w j n * (processLimit A ω - gridAInf 𝓕 P A n ω))
        (fun n _ => (hlim_int.sub (hgrid_int n)).const_mul (w j n))
      have h1 : (∑ n ∈ s j, fun ω => w j n * (processLimit A ω - gridAInf 𝓕 P A n ω)) =
          fun x => ∑ n ∈ s j, w j n * (processLimit A x - gridAInf 𝓕 P A n x) := by
        funext x
        simp
      have h2 : (∑ n ∈ s j,
            P[fun ω => w j n * (processLimit A ω - gridAInf 𝓕 P A n ω) | 𝓕 t0]) =
          fun ω => ∑ n ∈ s j,
            P[fun ω => w j n * (processLimit A ω - gridAInf 𝓕 P A n ω) | 𝓕 t0] ω := by
        funext ω
        simp
      rw [h1, h2] at h
      exact h
    have hcongr := condExp_congr_ae (μ := P) (m := 𝓕 t0) hsum_decomp
    have hf_eq : (fun x : Ω => processLimit A x - nodeCInf (P := P) (𝓕 := 𝓕) s w A j x) =
        processLimit A - nodeCInf (P := P) (𝓕 := 𝓕) s w A j := by
      funext x
      rfl
    rw [hf_eq] at hcongr
    filter_upwards [hcongr, hsum_cond, hterm_all] with ω hωc hωs hωt
    rw [hωc, hωs]
    exact Finset.sum_congr rfl fun n _ => hωt n
  filter_upwards [hcond_all, hcond_linear] with ω hωall hωtarget
  have hC_point : nodeC (P := P) (𝓕 := 𝓕) s w A j t0 ω =
      ∑ n ∈ s j, w j n * gridAn 𝓕 P A n (k n) ω := by
    unfold nodeC
    exact Finset.sum_congr rfl fun n hn => by
      rw [hB_eq n (le_trans hj_ge (hj j n hn))]
  have hA_point :
      A t0 ω - ∑ n ∈ s j, w j n * gridAn 𝓕 P A n (k n) ω =
        ∑ n ∈ s j, w j n *
          (P[processLimit A - gridAInf 𝓕 P A n | 𝓕 t0]) ω := by
    calc
      A t0 ω - ∑ n ∈ s j, w j n * gridAn 𝓕 P A n (k n) ω
          = (∑ n ∈ s j, w j n) * A t0 ω -
              ∑ n ∈ s j, w j n * gridAn 𝓕 P A n (k n) ω := by
                rw [hw_sum j, one_mul]
      _ = ∑ n ∈ s j, w j n * A t0 ω -
            ∑ n ∈ s j, w j n * gridAn 𝓕 P A n (k n) ω := by
              rw [Finset.sum_mul]
      _ = ∑ n ∈ s j, (w j n * A t0 ω - w j n * gridAn 𝓕 P A n (k n) ω) := by
              rw [Finset.sum_sub_distrib]
      _ = ∑ n ∈ s j, w j n * (A t0 ω - gridAn 𝓕 P A n (k n) ω) :=
            Finset.sum_congr rfl fun n _ => by ring
      _ = ∑ n ∈ s j, w j n *
            (P[processLimit A - gridAInf 𝓕 P A n | 𝓕 t0]) ω := by
            refine Finset.sum_congr rfl fun n hn => ?_
            rw [hωall n (le_trans hj_ge (hj j n hn))]
  rw [hC_point, hA_point, ← hωtarget]

/-- At a fixed dyadic time, `nodeC` converges almost surely to `A_s`. -/
private lemma nodeC_dyadic_ae_tendsto {A : ℝ≥0 → Ω → ℝ} (hA : IsNatural 𝓕 P A)
    (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    (hj : ∀ j n, n ∈ s j → j ≤ n) (hw_sum : ∀ j, ∑ n ∈ s j, w j n = 1)
    (happrox : ∀ j, ∫ ω, |nodeCInf (P := P) (𝓕 := 𝓕) s w A j ω - processLimit A ω| ∂P ≤
      (2 : ℝ)⁻¹ ^ j)
    (n₀ k₀ : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun j => nodeC (P := P) (𝓕 := 𝓕) s w A j
      (dyadicTime n₀ k₀) ω) atTop (𝓝 (A (dyadicTime n₀ k₀) ω)) := by
  have hinc := hA.isIncreasingProcess
  have hsub : Submartingale A 𝓕 P := node_submartingale_of_isNatural hA
  have hmeas : ∀ t, Measurable (A t) := fun t =>
    (hinc.adapted t).mono (𝓕.le t) le_rfl
  have hnonneg := node_isIncreasingProcess_nonneg hinc
  have hfin := terminalValue_lt_top_ae_of_hasIntegrableLimit hinc.mono hmeas hA.hasIntegrableLimit
  have hlim_int : Integrable (processLimit A) P :=
    integrable_processLimit_of_hasIntegrableLimit hinc.mono hnonneg hmeas hA.hasIntegrableLimit
  have hAtend : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => A t ω) atTop (𝓝 (processLimit A ω)) :=
    tendsto_processLimit_ae hinc hfin
  have hA_int (t : ℝ≥0) : Integrable (A t) P := by
    -- from the submartingale
    exact hsub.2.2 t
  have hgrid_int : ∀ n : ℕ, Integrable (gridAInf 𝓕 P A n) P := fun n =>
    (gridAInf_integrable_and_integral hsub (uniformIntegrable_of_classD
      (node_isClassD_of_isNatural hA)) hlim_int hAtend n).1
  let t0 : ℝ≥0 := dyadicTime n₀ k₀
  let f : ℕ → Ω → ℝ := fun j ω =>
    if n₀ ≤ j then A t0 ω - nodeC (P := P) (𝓕 := 𝓕) s w A j t0 ω else 0
  have hf_int : ∀ j : ℕ, Integrable (f j) P := by
    intro j
    by_cases h : n₀ ≤ j
    · simp only [f, h, ite_true]
      exact (hA_int t0).sub (nodeC_at_time_integrable hsub s w j t0)
    · simp only [f, h, ite_false]
      exact integrable_const (μ := P) (0 : ℝ)
  have hf_bound : ∀ j : ℕ, ∫ ω, |f j ω| ∂P ≤ (2 : ℝ)⁻¹ ^ j := by
    intro j
    by_cases h : n₀ ≤ j
    · simp only [f, h, ite_true]
      have hce := nodeC_dyadic_eq_condExp (P := P) (𝓕 := 𝓕) hA s w hj hw_sum (n₀ := n₀)
        (k₀ := k₀) j h
      have hce' : (fun ω => A t0 ω - nodeC (P := P) (𝓕 := 𝓕) s w A j t0 ω) =ᵐ[P]
          P[processLimit A - nodeCInf (P := P) (𝓕 := 𝓕) s w A j | 𝓕 t0] := by
        simpa [t0] using hce
      calc
        ∫ ω, |A t0 ω - nodeC (P := P) (𝓕 := 𝓕) s w A j t0 ω| ∂P
            = ∫ ω, |(P[processLimit A - nodeCInf (P := P) (𝓕 := 𝓕) s w A j |
                𝓕 t0]) ω| ∂P := by
              refine integral_congr_ae ?_
              filter_upwards [hce'] with ω hω
              rw [hω]
        _ ≤ ∫ ω, |processLimit A ω - nodeCInf (P := P) (𝓕 := 𝓕) s w A j ω| ∂P :=
              integral_abs_condExp_le _
        _ = ∫ ω, |nodeCInf (P := P) (𝓕 := 𝓕) s w A j ω - processLimit A ω| ∂P := by
              exact integral_congr_ae (Eventually.of_forall fun ω => abs_sub_comm _ _)
        _ ≤ (2 : ℝ)⁻¹ ^ j := happrox j
    · simp only [f, h, ite_false, abs_zero]
      rw [integral_zero]
      positivity
  have hzero := node_ae_tendsto_zero_of_integral_bound hf_int hf_bound
  filter_upwards [hzero] with ω hω
  have hcongr : (fun j => f j ω) =ᶠ[atTop]
      (fun j => A t0 ω - nodeC (P := P) (𝓕 := 𝓕) s w A j t0 ω) :=
    eventually_atTop.2 ⟨n₀, fun j hj => by simp [f, hj]⟩
  have hzero' : Tendsto (fun j => A t0 ω -
      nodeC (P := P) (𝓕 := 𝓕) s w A j t0 ω) atTop (𝓝 0) :=
    hω.congr' hcongr
  have hsum := (tendsto_const_nhds (x := A t0 ω)).sub hzero'
  simpa using hsum

/-- Almost surely, `nodeC` converges to `A` at all dyadic times simultaneously. -/
private lemma nodeC_dyadic_ae_tendsto_all {A : ℝ≥0 → Ω → ℝ} (hA : IsNatural 𝓕 P A)
    (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    (hj : ∀ j n, n ∈ s j → j ≤ n) (hw_sum : ∀ j, ∑ n ∈ s j, w j n = 1)
    (happrox : ∀ j, ∫ ω, |nodeCInf (P := P) (𝓕 := 𝓕) s w A j ω - processLimit A ω| ∂P ≤
      (2 : ℝ)⁻¹ ^ j) :
    ∀ᵐ ω ∂P, ∀ (n₀ k₀ : ℕ),
      Tendsto (fun j => nodeC (P := P) (𝓕 := 𝓕) s w A j
        (dyadicTime n₀ k₀) ω) atTop (𝓝 (A (dyadicTime n₀ k₀) ω)) := by
  rw [ae_all_iff]
  intro n₀
  rw [ae_all_iff]
  intro k₀
  exact nodeC_dyadic_ae_tendsto hA s w hj hw_sum happrox n₀ k₀

/-- `1 / 2ⁿ → 0` in `ℝ≥0`. -/
private lemma node_tendsto_inv_two_pow :
    Tendsto (fun n : ℕ => (1 : ℝ≥0) / (2 ^ n : ℝ≥0)) atTop (𝓝 0) := by
  have h := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ≥0))
    (by norm_num : (1 / 2 : ℝ≥0) < 1)
  refine h.congr' (Eventually.of_forall fun n => ?_)
  rw [one_div, inv_pow]
  norm_num [one_div]

/-- There is a sequence of dyadic times above `t` tending to `t`. -/
private lemma node_dyadic_gt_tendsto (t : ℝ≥0) :
    ∃ u : ℕ → ℝ≥0, (∀ n, ∃ n' k, u n = dyadicTime n' k) ∧
      (∀ n, t < u n) ∧ Tendsto u atTop (𝓝 t) := by
  let u : ℕ → ℝ≥0 := fun n => dyadicTime n (⌊(2 ^ n : ℝ≥0) * t⌋₊ + 1)
  have hdy : ∀ n, ∃ n' k, u n = dyadicTime n' k := fun n => ⟨n, _, rfl⟩
  have hgt : ∀ n, t < u n := by
    intro n
    have hx : (2 ^ n : ℝ≥0) * t < ((⌊(2 ^ n : ℝ≥0) * t⌋₊ + 1 : ℕ) : ℝ≥0) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((2 ^ n : ℝ≥0) * t)
    unfold u dyadicTime
    rw [lt_div_iff₀ (by positivity)]
    simpa [mul_comm] using hx
  have hlim : Tendsto u atTop (𝓝 t) := by
    have hupper : Tendsto (fun n : ℕ => t + (1 : ℝ≥0) / (2 ^ n : ℝ≥0)) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).add node_tendsto_inv_two_pow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n => (hgt n).le) (fun n => ?_)
    have hfloor : ((⌊(2 ^ n : ℝ≥0) * t⌋₊ : ℕ) : ℝ≥0) ≤ (2 ^ n : ℝ≥0) * t :=
      Nat.floor_le (by positivity)
    have hle : ((⌊(2 ^ n : ℝ≥0) * t⌋₊ + 1 : ℕ) : ℝ≥0) ≤ (2 ^ n : ℝ≥0) * t + 1 := by
      simpa [Nat.cast_add, Nat.cast_one, add_comm] using add_le_add_right hfloor 1
    unfold u dyadicTime
    rw [div_le_iff₀ (by positivity)]
    calc
      ((⌊(2 ^ n : ℝ≥0) * t⌋₊ + 1 : ℕ) : ℝ≥0) ≤ (2 ^ n : ℝ≥0) * t + 1 := hle
      _ = (t + (1 : ℝ≥0) / (2 ^ n : ℝ≥0)) * (2 ^ n : ℝ≥0) := by
            have h2 : (2 ^ n : ℝ≥0) ≠ 0 := by positivity
            field_simp [h2]
  exact ⟨u, hdy, hgt, hlim⟩

/-- There is a sequence of dyadic times below `t > 0` tending to `t`. -/
private lemma node_dyadic_lt_tendsto (t : ℝ≥0) (ht : 0 < t) :
    ∃ u : ℕ → ℝ≥0, (∀ n, ∃ n' k, u n = dyadicTime n' k) ∧
      (∀ n, u n < t) ∧ Tendsto u atTop (𝓝 t) := by
  let u : ℕ → ℝ≥0 := fun n => dyadicTime n (⌈(2 ^ n : ℝ≥0) * t⌉₊ - 1)
  have hceil_pos (n : ℕ) : 0 < ⌈(2 ^ n : ℝ≥0) * t⌉₊ :=
    Nat.ceil_pos.mpr (mul_pos (by positivity) ht)
  have hdy : ∀ n, ∃ n' k, u n = dyadicTime n' k := fun n => ⟨n, _, rfl⟩
  have hlt (n : ℕ) : u n < t := by
    have h := (Nat.ceil_eq_iff (a := (2 ^ n : ℝ≥0) * t)
      (n := ⌈(2 ^ n : ℝ≥0) * t⌉₊) (Nat.ne_of_gt (hceil_pos n))).mp rfl
    unfold u dyadicTime
    rw [div_lt_iff₀ (by positivity)]
    simpa [mul_comm] using h.1
  have hlim : Tendsto u atTop (𝓝 t) := by
    have hlower : Tendsto (fun n : ℕ => t - (1 : ℝ≥0) / (2 ^ n : ℝ≥0)) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).sub node_tendsto_inv_two_pow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds
      (fun n => ?_) (fun n => (hlt n).le)
    have hkpos : 1 ≤ ⌈(2 ^ n : ℝ≥0) * t⌉₊ := Nat.succ_le_of_lt (hceil_pos n)
    have hcast : ((⌈(2 ^ n : ℝ≥0) * t⌉₊ : ℕ) : ℝ≥0) =
        ((⌈(2 ^ n : ℝ≥0) * t⌉₊ - 1 : ℕ) : ℝ≥0) + 1 := by
      calc
        ((⌈(2 ^ n : ℝ≥0) * t⌉₊ : ℕ) : ℝ≥0)
            = (((⌈(2 ^ n : ℝ≥0) * t⌉₊ - 1 : ℕ) + 1 : ℕ) : ℝ≥0) := by
              rw [Nat.sub_add_cancel hkpos]
        _ = ((⌈(2 ^ n : ℝ≥0) * t⌉₊ - 1 : ℕ) : ℝ≥0) + 1 := by
              push_cast
              rfl
    have hmul : (2 ^ n : ℝ≥0) * t ≤ (u n + (1 : ℝ≥0) / (2 ^ n : ℝ≥0)) * (2 ^ n : ℝ≥0) := by
      calc
        (2 ^ n : ℝ≥0) * t ≤ ((⌈(2 ^ n : ℝ≥0) * t⌉₊ : ℕ) : ℝ≥0) := Nat.le_ceil _
        _ = ((⌈(2 ^ n : ℝ≥0) * t⌉₊ - 1 : ℕ) : ℝ≥0) + 1 := hcast
        _ = (u n + (1 : ℝ≥0) / (2 ^ n : ℝ≥0)) * (2 ^ n : ℝ≥0) := by
              unfold u dyadicTime
              have h2 : (2 ^ n : ℝ≥0) ≠ 0 := by positivity
              field_simp [h2]
    have ht_le : t ≤ u n + (1 : ℝ≥0) / (2 ^ n : ℝ≥0) :=
      (mul_le_mul_iff_of_pos_right (by positivity : (0 : ℝ≥0) < (2 ^ n : ℝ≥0))).mp
        (by simpa [mul_comm] using hmul)
    exact (tsub_le_iff_right).mpr (by simpa [add_comm] using ht_le)
  exact ⟨u, hdy, hlt, hlim⟩

/-- The pointwise limsup of the convex combinations. -/
private noncomputable def nodeLimsup (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    (A : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  limsup (fun j => nodeC (P := P) (𝓕 := 𝓕) s w A j t ω) atTop

/-- The limsup process is predictable. -/
private lemma nodeLimsup_predictable (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    {A : ℝ≥0 → Ω → ℝ} :
    IsStronglyPredictable 𝓕 (nodeLimsup (P := P) (𝓕 := 𝓕) s w A) := by
  unfold IsStronglyPredictable
  have hmeas : Measurable[𝓕.predictable]
      (fun p : ℝ≥0 × Ω =>
        limsup (fun j : ℕ => Function.uncurry (nodeC (P := P) (𝓕 := 𝓕) s w A j) p) atTop) :=
    Measurable.limsup fun j => (nodeC_predictable (P := P) (𝓕 := 𝓕) s w j).measurable
  have hfun : Function.uncurry (nodeLimsup (P := P) (𝓕 := 𝓕) s w A) =
      fun p : ℝ≥0 × Ω =>
        limsup (fun j : ℕ => Function.uncurry (nodeC (P := P) (𝓕 := 𝓕) s w A j) p) atTop := by
    funext p
    rfl
  rw [hfun]
  exact hmeas.stronglyMeasurable

/-- Right bound in step 5: `B_t ≤ A_t`. -/
private lemma nodeLimsup_le_A {A : ℝ≥0 → Ω → ℝ} {s : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ}
    (ω : Ω) (t : ℝ≥0) (hA_rc : IsRightContinuous fun s => A s ω)
    (hBnonneg : ∀ j : ℕ, ∀ t : ℝ≥0, 0 ≤ nodeC (P := P) (𝓕 := 𝓕) s w A j t ω)
    (hBmono : ∀ j : ℕ, ∀ u v : ℝ≥0, u ≤ v →
      nodeC (P := P) (𝓕 := 𝓕) s w A j u ω ≤ nodeC (P := P) (𝓕 := 𝓕) s w A j v ω)
    (hCdyadic : ∀ (n₀ k₀ : ℕ),
      Tendsto (fun j => nodeC (P := P) (𝓕 := 𝓕) s w A j (dyadicTime n₀ k₀) ω) atTop
        (𝓝 (A (dyadicTime n₀ k₀) ω))) :
    nodeLimsup (P := P) (𝓕 := 𝓕) s w A t ω ≤ A t ω := by
  obtain ⟨u, hdy, hgt, hlim⟩ := node_dyadic_gt_tendsto t
  have hle_lim : ∀ n : ℕ,
      nodeLimsup (P := P) (𝓕 := 𝓕) s w A t ω ≤ A (u n) ω := by
    intro n
    obtain ⟨n', k', huk⟩ := hdy n
    have hlim_n : Tendsto (fun j => nodeC (P := P) (𝓕 := 𝓕) s w A j (u n) ω) atTop
        (𝓝 (A (u n) ω)) := by
      simpa [huk] using hCdyadic n' k'
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hbound_n : ∀ᶠ j in atTop,
        nodeC (P := P) (𝓕 := 𝓕) s w A j (u n) ω ≤ A (u n) ω + ε :=
      (hlim_n.eventually (Iio_mem_nhds (by linarith : A (u n) ω < A (u n) ω + ε))).mono
        fun j hj => hj.le
    have hbound_t : ∀ᶠ j in atTop,
        nodeC (P := P) (𝓕 := 𝓕) s w A j t ω ≤ A (u n) ω + ε := by
      filter_upwards [hbound_n] with j hj
      exact (hBmono j t (u n) (hgt n).le).trans hj
    have hcobdd : (atTop : Filter ℕ).IsCoboundedUnder (· ≤ ·)
        (fun j => nodeC (P := P) (𝓕 := 𝓕) s w A j t ω) :=
      isCoboundedUnder_le_of_le atTop (fun j => hBnonneg j t)
    have := limsup_le_of_le hcobdd hbound_t
    unfold nodeLimsup
    exact this
  have hA_tend : Tendsto (fun n : ℕ => A (u n) ω) atTop (𝓝 (A t ω)) :=
    (hA_rc t).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hgt⟩)
  exact ge_of_tendsto hA_tend (Eventually.of_forall hle_lim)

/-- Left bound in step 5: `A_{t-} ≤ B_t` for `t > 0`. -/
private lemma nodeLimsup_ge_leftLim {A : ℝ≥0 → Ω → ℝ} {s : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ}
    (ω : Ω) (t : ℝ≥0) (ht : 0 < t) (hA_mono : Monotone fun s => A s ω)
    (hBnonneg : ∀ j : ℕ, ∀ t : ℝ≥0, 0 ≤ nodeC (P := P) (𝓕 := 𝓕) s w A j t ω)
    (hBmono : ∀ j : ℕ, ∀ u v : ℝ≥0, u ≤ v →
      nodeC (P := P) (𝓕 := 𝓕) s w A j u ω ≤ nodeC (P := P) (𝓕 := 𝓕) s w A j v ω)
    (hBle_inf : ∀ j : ℕ, ∀ t : ℝ≥0,
      nodeC (P := P) (𝓕 := 𝓕) s w A j t ω ≤ nodeCInf (P := P) (𝓕 := 𝓕) s w A j ω)
    (hCInf_tend : Tendsto (fun j => nodeCInf (P := P) (𝓕 := 𝓕) s w A j ω) atTop
      (𝓝 (processLimit A ω)))
    (hCdyadic : ∀ (n₀ k₀ : ℕ),
      Tendsto (fun j => nodeC (P := P) (𝓕 := 𝓕) s w A j (dyadicTime n₀ k₀) ω) atTop
        (𝓝 (A (dyadicTime n₀ k₀) ω))) :
    Function.leftLim (fun s => A s ω) t ≤ nodeLimsup (P := P) (𝓕 := 𝓕) s w A t ω := by
  obtain ⟨u, hdy, hlt, hlim⟩ := node_dyadic_lt_tendsto t ht
  have hle_lim : ∀ n : ℕ,
      A (u n) ω ≤ nodeLimsup (P := P) (𝓕 := 𝓕) s w A t ω := by
    intro n
    obtain ⟨n', k', huk⟩ := hdy n
    have hlim_n : Tendsto (fun j => nodeC (P := P) (𝓕 := 𝓕) s w A j (u n) ω) atTop
        (𝓝 (A (u n) ω)) := by
      simpa [huk] using hCdyadic n' k'
    have hcobdd : (atTop : Filter ℕ).IsCoboundedUnder (· ≤ ·)
        (fun j => nodeC (P := P) (𝓕 := 𝓕) s w A j (u n) ω) :=
      isCoboundedUnder_le_of_le atTop (fun j => hBnonneg j (u n))
    have hbdd : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·)
        (fun j => nodeC (P := P) (𝓕 := 𝓕) s w A j t ω) :=
      hCInf_tend.isBoundedUnder_le.mono_le (Eventually.of_forall fun j => hBle_inf j t)
    have hle_limsup := Filter.limsup_le_limsup
      (Eventually.of_forall fun j => hBmono j (u n) t (hlt n).le) hcobdd hbdd
    exact hlim_n.limsup_eq.symm.trans_le hle_limsup
  have hA_tend : Tendsto (fun n : ℕ => A (u n) ω) atTop
      (𝓝 (Function.leftLim (fun s => A s ω) t)) :=
    (hA_mono.tendsto_leftLim t).comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hlt⟩)
  exact le_of_tendsto hA_tend (Eventually.of_forall hle_lim)

/-- For a stopping time, the book's σ-field at the stopping time is contained in the ambient
σ-field. -/
private lemma node_ambientSpace_le_m {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    hτ.ambientSpace ≤ m := fun _ hA => hA.1

/-- An adapted right-continuous real process is progressively measurable. -/
private lemma node_isProgressive_of_adapted_isRightContinuous {X : ℝ≥0 → Ω → ℝ}
    (hX : Adapted 𝓕 X) (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) :
    IsProgressive 𝓕 X := by
  intro t
  let mt : MeasurableSpace (Set.Iic t) := Subtype.instMeasurableSpace
  let mprod : MeasurableSpace (Set.Iic t × Ω) := Subtype.instMeasurableSpace.prod (𝓕 t)
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ → ℝ≥0,
      ∀ k n, c k n = min t (((n : ℝ≥0) + 1) / ((k : ℝ≥0) + 1)) :=
    ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨a, ham, ha⟩ : ∃ a : ℕ → ℝ≥0 → ℕ, (∀ k, Measurable (a k)) ∧
      ∀ k s, a k s = ⌊((k : ℝ≥0) + 1) * s⌋₊ :=
    ⟨fun k s ↦ ⌊((k : ℝ≥0) + 1) * s⌋₊,
      fun k ↦ Nat.measurable_floor.comp (measurable_id.const_mul _), fun _ _ ↦ rfl⟩
  have h1 (k : ℕ) : @Measurable (Set.Iic t × Ω) ℝ mprod inferInstance
      fun p : Set.Iic t × Ω ↦ X (c k (a k p.1)) p.2 := by
    have h : @Measurable (ℕ × Ω) ℝ (MeasurableSpace.prod inferInstance (𝓕 t)) inferInstance
        fun q : ℕ × Ω ↦ X (c k q.1) q.2 := by
      apply measurable_from_prod_countable_right
      intro n
      exact (hX (c k n)).mono (𝓕.mono ((hc k n).trans_le (min_le_left _ _))) le_rfl
    have h' : @Measurable (Set.Iic t × Ω) (ℕ × Ω) mprod
        (MeasurableSpace.prod inferInstance (𝓕 t))
        fun p : Set.Iic t × Ω ↦ (a k p.1, p.2) := by
      refine @Measurable.prodMk (Set.Iic t × Ω) mprod ℕ Ω inferInstance (𝓕 t)
        (fun p : Set.Iic t × Ω ↦ a k p.1) (fun p : Set.Iic t × Ω ↦ p.2) ?_ ?_
      · have hfst : @Measurable (Set.Iic t × Ω) (Set.Iic t) mprod mt Prod.fst :=
          @measurable_fst (Set.Iic t) Ω mt (𝓕 t)
        have hval : @Measurable (Set.Iic t) ℝ≥0 mt inferInstance Subtype.val :=
          measurable_subtype_coe
        exact (ham k).comp (hval.comp hfst)
      · exact @measurable_snd (Set.Iic t) Ω mt (𝓕 t)
    exact h.comp h'
  refine measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun p ↦ ?_)
  obtain ⟨⟨s, hs⟩, ω⟩ := p
  have hs' : s ≤ t := hs
  change Tendsto (fun k ↦ X (c k (a k s)) ω) atTop (𝓝 (X s ω))
  have h2 (k : ℕ) : s ≤ c k (a k s) := by
    rw [hc, ha]
    refine le_min hs' ((le_div_iff₀ (by positivity)).2 ?_)
    rw [mul_comm]
    exact (Nat.lt_floor_add_one _).le
  have h3 (k : ℕ) : c k (a k s) ≤ s + 1 / ((k : ℝ≥0) + 1) := by
    have hk : (k : ℝ≥0) + 1 ≠ 0 := by positivity
    rw [hc, ha]
    refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ (by positivity), add_mul s, one_div_mul_cancel hk, mul_comm s]
    exact add_le_add (Nat.floor_le zero_le) le_rfl
  have h4 : Tendsto (fun k ↦ c k (a k s)) atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ h2 h3
    simpa using (tendsto_const_nhds (x := s)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have h5 : ContinuousWithinAt (fun s : ℝ≥0 ↦ X s ω) (Set.Ici s) s :=
    continuousWithinAt_Ioi_iff_Ici.1 (hrc ω s)
  exact h5.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h4, Filter.Eventually.of_forall h2⟩)

/-- Optional stopping at a bounded optional time for a single grid level: the expectation of
`Bⁿ_σ` equals the expectation of `A` at the dyadic time `⌈2ⁿ σ⌉ / 2ⁿ`. -/
private lemma node_stoppedB_integrals {A : ℝ≥0 → Ω → ℝ} (hA : IsNatural 𝓕 P A)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hσT : ∀ ω, σ ω ≤ T) (n : ℕ) :
    Integrable (fun ω => nodeB (P := P) (𝓕 := 𝓕) A n (σ ω) ω) P ∧
      Integrable (fun ω => A (dyadicTime n (⌈(2 ^ n : ℝ≥0) * σ ω⌉₊)) ω) P ∧
      Integrable (fun ω => A (σ ω) ω) P ∧
      (∫ ω, nodeB (P := P) (𝓕 := 𝓕) A n (σ ω) ω ∂P) =
        ∫ ω, A (dyadicTime n (⌈(2 ^ n : ℝ≥0) * σ ω⌉₊)) ω ∂P ∧
      (∫ ω, A (σ ω) ω ∂P) ≤
        ∫ ω, nodeB (P := P) (𝓕 := 𝓕) A n (σ ω) ω ∂P := by
  have hinc := hA.isIncreasingProcess
  have hsub : Submartingale A 𝓕 P := node_submartingale_of_isNatural hA
  have hD : IsClassD 𝓕 P A := node_isClassD_of_isNatural hA
  have hAUI : UniformIntegrable (fun t : ℝ≥0 => A t) 1 P := uniformIntegrable_of_classD hD
  have hmeas : ∀ t, Measurable (A t) := fun t =>
    (hinc.adapted t).mono (𝓕.le t) le_rfl
  have hnonneg := node_isIncreasingProcess_nonneg hinc
  have hfin := terminalValue_lt_top_ae_of_hasIntegrableLimit hinc.mono hmeas hA.hasIntegrableLimit
  have hlim_int : Integrable (processLimit A) P :=
    integrable_processLimit_of_hasIntegrableLimit hinc.mono hnonneg hmeas hA.hasIntegrableLimit
  have hAtend : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => A t ω) atTop (𝓝 (processLimit A ω)) :=
    tendsto_processLimit_ae hinc hfin
  have hAle_of : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ A t ω ∧ A t ω ≤ processLimit A ω := by
    filter_upwards [hfin] with ω hfinω
    intro t
    refine ⟨hnonneg t ω, ?_⟩
    have ht : ENNReal.ofReal (A t ω) ≤ terminalValue A ω :=
      le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A s ω)) t
    exact (ENNReal.ofReal_le_iff_le_toReal hfinω.ne).1 ht
  have hA_prog : IsProgressive 𝓕 A :=
    node_isProgressive_of_adapted_isRightContinuous hinc.adapted hinc.isRightContinuous
  let κ : Ω → ℕ := fun ω => ⌈(2 ^ n : ℝ≥0) * σ ω⌉₊
  let F : Filtration ℕ m := dyadicFiltration 𝓕 n
  have hκ_stop : IsStoppingTime F (fun ω => (κ ω : WithTop ℕ)) := by
    intro k
    have hset : {ω | (κ ω : WithTop ℕ) ≤ (k : WithTop ℕ)} =
        {ω | (σ ω : WithTop ℝ≥0) ≤ (dyadicTime n k : WithTop ℝ≥0)} := by
      ext ω
      have h1 : ((κ ω : WithTop ℕ) ≤ (k : WithTop ℕ)) ↔ (κ ω : ℕ) ≤ k :=
        WithTop.coe_le_coe
      have h2 : ((σ ω : WithTop ℝ≥0) ≤ (dyadicTime n k : WithTop ℝ≥0)) ↔
          σ ω ≤ dyadicTime n k := WithTop.coe_le_coe
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h1, h2]
      change ⌈(2 ^ n : ℝ≥0) * σ ω⌉₊ ≤ k ↔ σ ω ≤ dyadicTime n k
      rw [dyadicTime, Nat.ceil_le, le_div_iff₀ (by positivity)]
      constructor <;> intro h
      · simpa [mul_comm] using h
      · simpa [mul_comm] using h
    change MeasurableSet[F k] {ω | (κ ω : WithTop ℕ) ≤ (k : WithTop ℕ)}
    rw [hset]
    exact hσ (dyadicTime n k)
  have hκ_bdd : IsAEBoundedTime P (fun ω => (κ ω : WithTop ℕ)) := by
    let K : ℕ := ⌈(2 ^ n : ℝ≥0) * T⌉₊
    refine ⟨K, Eventually.of_forall fun ω => ?_⟩
    exact WithTop.coe_le_coe.2 (Nat.ceil_le_ceil
      (mul_le_mul_of_nonneg_left (hσT ω) (by positivity)))
  have hM := gridMn_martingale hsub n
  have hIntEq := integral_eq_of_stoppingTime_bounded (P := P) (𝓕 := F)
    (M := gridMn 𝓕 P A n) hM hκ_stop (isStoppingTime_const F 0) hκ_bdd
    ⟨0, Eventually.of_forall fun _ => le_rfl⟩ (Set.to_countable _) (Set.to_countable _)
  have hIntMn : Integrable (fun ω => gridMn 𝓕 P A n (κ ω) ω) P := hIntEq.1
  have hIntEqMn : (∫ ω, gridMn 𝓕 P A n (κ ω) ω ∂P) =
      ∫ ω, gridMn 𝓕 P A n 0 ω ∂P := hIntEq.2.2
  have hMn0 : (fun ω => gridMn 𝓕 P A n 0 ω) = 0 := by
    funext ω
    have h := congrFun (congrFun (martingalePart_add_predictablePart (dyadicFiltration 𝓕 n) P
      (dyadicProcess A n)) 0) ω
    change gridMn 𝓕 P A n 0 ω + gridAn 𝓕 P A n 0 ω = dyadicProcess A n 0 ω at h
    rw [gridAn_zero, dyadicProcess, dyadicTime_zero, hinc.zero ω] at h
    simpa using h
  have hκ_time : IsStoppingTime 𝓕 (fun ω => (dyadicTime n (κ ω) : WithTop ℝ≥0)) := by
    intro t
    have hset : {ω | (dyadicTime n (κ ω) : WithTop ℝ≥0) ≤ t} =
        {ω | (κ ω : WithTop ℕ) ≤ (⌊(2 ^ n : ℝ≥0) * t⌋₊ : WithTop ℕ)} := by
      ext ω
      have h1 : ((dyadicTime n (κ ω) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)) ↔
          dyadicTime n (κ ω) ≤ t := WithTop.coe_le_coe
      have h2 : ((κ ω : WithTop ℕ) ≤ (⌊(2 ^ n : ℝ≥0) * t⌋₊ : WithTop ℕ)) ↔
          (κ ω : ℕ) ≤ ⌊(2 ^ n : ℝ≥0) * t⌋₊ := WithTop.coe_le_coe
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h1, h2]
      exact dyadicTime_le_iff n (κ ω) t
    rw [hset]
    have hm : dyadicTime n (⌊(2 ^ n : ℝ≥0) * t⌋₊) ≤ t :=
      (dyadicTime_le_iff n (⌊(2 ^ n : ℝ≥0) * t⌋₊) t).2 (Nat.le_refl _)
    exact (𝓕.mono hm) _ (hκ_stop (⌊(2 ^ n : ℝ≥0) * t⌋₊))
  have hAκ_meas : Measurable (fun ω => A (dyadicTime n (κ ω)) ω) :=
    (Kallenberg.measurable_eval_of_isProgressive hA_prog hκ_time).mono
      (node_ambientSpace_le_m hκ_time) le_rfl
  have hAκ_int : Integrable (fun ω => A (dyadicTime n (κ ω)) ω) P := by
    refine hlim_int.mono' hAκ_meas.aestronglyMeasurable ?_
    filter_upwards [hAle_of] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hω _).1]
    exact (hω _).2
  have hAσ_meas : Measurable (fun ω => A (σ ω) ω) :=
    (Kallenberg.measurable_eval_of_isProgressive hA_prog hσ).mono
      (node_ambientSpace_le_m hσ) le_rfl
  have hAσ_int : Integrable (fun ω => A (σ ω) ω) P := by
    refine hlim_int.mono' hAσ_meas.aestronglyMeasurable ?_
    filter_upwards [hAle_of] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hω _).1]
    exact (hω _).2
  have hdec : (fun ω => nodeB (P := P) (𝓕 := 𝓕) A n (σ ω) ω) =
      fun ω => A (dyadicTime n (κ ω)) ω - gridMn 𝓕 P A n (κ ω) ω := by
    funext ω
    have h := congrFun (congrFun (martingalePart_add_predictablePart (dyadicFiltration 𝓕 n) P
      (dyadicProcess A n)) (κ ω)) ω
    change gridMn 𝓕 P A n (κ ω) ω + gridAn 𝓕 P A n (κ ω) ω = dyadicProcess A n (κ ω) ω at h
    unfold dyadicProcess at h
    change gridMn 𝓕 P A n (κ ω) ω + gridAn 𝓕 P A n (κ ω) ω = A (dyadicTime n (κ ω)) ω at h
    change gridAn 𝓕 P A n (κ ω) ω = A (dyadicTime n (κ ω)) ω - gridMn 𝓕 P A n (κ ω) ω
    linarith
  have hIntB : Integrable (fun ω => nodeB (P := P) (𝓕 := 𝓕) A n (σ ω) ω) P := by
    rw [hdec]
    exact hAκ_int.sub hIntMn
  have hIntB_eq : (∫ ω, nodeB (P := P) (𝓕 := 𝓕) A n (σ ω) ω ∂P) =
      ∫ ω, A (dyadicTime n (κ ω)) ω ∂P := by
    calc
      (∫ ω, nodeB (P := P) (𝓕 := 𝓕) A n (σ ω) ω ∂P)
          = ∫ ω, (A (dyadicTime n (κ ω)) ω - gridMn 𝓕 P A n (κ ω) ω) ∂P :=
              integral_congr_ae (Eventually.of_forall fun ω => congrFun hdec ω)
      _ = (∫ ω, A (dyadicTime n (κ ω)) ω ∂P) - ∫ ω, gridMn 𝓕 P A n (κ ω) ω ∂P :=
              integral_sub hAκ_int hIntMn
      _ = (∫ ω, A (dyadicTime n (κ ω)) ω ∂P) - ∫ ω, gridMn 𝓕 P A n 0 ω ∂P := by
              rw [hIntEqMn]
      _ = (∫ ω, A (dyadicTime n (κ ω)) ω ∂P) - 0 := by
              rw [show (∫ ω, gridMn 𝓕 P A n 0 ω ∂P) = 0 by simp [hMn0]]
      _ = ∫ ω, A (dyadicTime n (κ ω)) ω ∂P := sub_zero _
  have hA_le : (∫ ω, A (σ ω) ω ∂P) ≤ ∫ ω, A (dyadicTime n (κ ω)) ω ∂P := by
    have hσ_le : ∀ ω, σ ω ≤ dyadicTime n (κ ω) := by
      intro ω
      have hle : (2 ^ n : ℝ≥0) * σ ω ≤ (κ ω : ℝ≥0) := Nat.le_ceil _
      have hle' : σ ω * (2 ^ n : ℝ≥0) ≤ (κ ω : ℝ≥0) := by
        simpa [mul_comm] using hle
      unfold dyadicTime
      rw [le_div_iff₀ (by positivity)]
      exact hle'
    exact integral_mono_ae hAσ_int hAκ_int
      (Eventually.of_forall fun ω => hinc.mono ω (hσ_le ω))
  refine ⟨hIntB, hAκ_int, hAσ_int, hIntB_eq, ?_⟩
  rw [hIntB_eq]
  exact hA_le

/-- If `u` converges to `a` and `v` is nonnegative, then `liminf (u - v) = a - limsup v`. -/
private lemma node_liminf_sub_eq {u v : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto u atTop (𝓝 a))
    (hv_bdd : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) v)
    (hv_ge : ∀ᶠ j in atTop, 0 ≤ v j) :
    liminf (fun j => u j - v j) atTop = a - limsup v atTop := by
  have hconv : Tendsto (fun j => u j - a) atTop (𝓝 0) := by
    have h := hu.sub (tendsto_const_nhds (x := a))
    simpa using h
  have hv_cobdd : (atTop : Filter ℕ).IsCoboundedUnder (· ≤ ·) v :=
    isCoboundedUnder_le_of_eventually_le atTop hv_ge
  have hw_liminf : liminf (fun j => a - v j) atTop = a - limsup v atTop :=
    liminf_const_sub atTop v a hv_bdd hv_cobdd
  have hu1_ge : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (fun j => u j - a) :=
    hconv.isBoundedUnder_ge
  have hu1_le : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (fun j => u j - a) :=
    hconv.isBoundedUnder_le
  have hv1_ge : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (fun j => a - v j) := by
    rcases hv_bdd with ⟨M, hM⟩
    rw [Filter.eventually_map] at hM
    exact ⟨a - M, hM.mono fun j hj => sub_le_sub_left hj a⟩
  have hv1_cobdd_ge : (atTop : Filter ℕ).IsCoboundedUnder (· ≥ ·) (fun j => a - v j) := by
    refine ⟨a, fun c hc => ?_⟩
    rw [Filter.eventually_map] at hc
    obtain ⟨j, hjc, hj0⟩ := (hc.and hv_ge).exists
    linarith
  have hsum_liminf : liminf (fun j => (u j - a) + (a - v j)) atTop =
      liminf (fun j => a - v j) atTop := by
    apply le_antisymm
    · have h := liminf_add_le (f := atTop) hu1_ge hu1_le hv1_ge hv1_cobdd_ge
      rw [hconv.limsup_eq, zero_add] at h
      exact h
    · have h := le_liminf_add (f := atTop) hu1_ge hu1_le hv1_ge hv1_cobdd_ge
      rw [hconv.liminf_eq, zero_add] at h
      exact h
  have hcongr : (fun j => u j - v j) = fun j => (u j - a) + (a - v j) := by
    funext j
    ring
  rw [hcongr, hsum_liminf, hw_liminf]

/-- `ENNReal.ofReal` commutes with `liminf` on a nonnegative eventually bounded sequence. -/
private lemma node_ofReal_liminf {u : ℕ → ℝ}
    (hbdd : ∃ M : ℝ, ∀ᶠ j in atTop, u j ≤ M)
    (hge : ∀ᶠ j in atTop, 0 ≤ u j) :
    ENNReal.ofReal (liminf u atTop) = liminf (fun j => ENNReal.ofReal (u j)) atTop := by
  have hbdd_ge : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) u := ⟨0, hge⟩
  obtain ⟨M, hM⟩ := hbdd
  have hcobdd_ge : (atTop : Filter ℕ).IsCoboundedUnder (· ≥ ·) u :=
    isCoboundedUnder_ge_of_eventually_le atTop hM
  exact Monotone.map_liminf_of_continuousAt (F := atTop) (f := ENNReal.ofReal)
    ENNReal.ofReal_mono u ENNReal.continuous_ofReal.continuousAt hcobdd_ge hbdd_ge

/-- For a nonnegative integrable function, `ENNReal.ofReal` of its integral is the lintegral of
`ENNReal.ofReal` of the function. -/
private lemma node_lintegral_eq_ofReal_integral {f : Ω → ℝ} (hf : Integrable f P)
    (hge : 0 ≤ᵐ[P] f) :
    ∫⁻ ω, ENNReal.ofReal (f ω) ∂P = ENNReal.ofReal (∫ ω, f ω ∂P) := by
  have h := ofReal_integral_norm_eq_lintegral_enorm hf
  have hint_norm : ∫ ω, ‖f ω‖ ∂P = ∫ ω, f ω ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hge] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg hω]
  have hmeas_eq : ∫⁻ ω, ‖f ω‖ₑ ∂P = ∫⁻ ω, ENNReal.ofReal (f ω) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hge] with ω hω
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hω]
  rw [hint_norm, hmeas_eq] at h
  exact h.symm

/-- Fatou's lemma for real integrable nonnegative random variables. -/
private lemma node_fatou_of_nonneg {Y : Ω → ℝ} {X : ℕ → Ω → ℝ}
    (hY_int : Integrable Y P) (hY_nonneg : 0 ≤ᵐ[P] Y)
    (hX_int : ∀ j : ℕ, Integrable (X j) P) (hX_nonneg : ∀ j : ℕ, 0 ≤ᵐ[P] X j)
    (hX_above : ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ᶠ j in atTop, X j ω ≤ M)
    (hInt_above : ∃ M : ℝ, ∀ᶠ j in atTop, ∫ ω, X j ω ∂P ≤ M)
    (hlim : ∀ᵐ ω ∂P, liminf (fun j => X j ω) atTop = Y ω) :
    ∫ ω, Y ω ∂P ≤ liminf (fun j => ∫ ω, X j ω ∂P) atTop := by
  have hX_nonneg_all : ∀ᵐ ω ∂P, ∀ j, 0 ≤ X j ω := ae_all_iff.2 hX_nonneg
  have h_ofReal_liminf_ae : ∀ᵐ ω ∂P,
      liminf (fun j => ENNReal.ofReal (X j ω)) atTop = ENNReal.ofReal (Y ω) := by
    filter_upwards [hlim, hX_nonneg_all, hX_above] with ω hlimω hnonneg hbdd
    rw [← node_ofReal_liminf hbdd (Eventually.of_forall fun j => hnonneg j), hlimω]
  have hFatou := lintegral_liminf_le' (μ := P) (u := atTop)
    (f := fun j ω => ENNReal.ofReal (X j ω))
    (fun j => (hX_int j).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
  have hLHS : ∫⁻ ω, liminf (fun j => ENNReal.ofReal (X j ω)) atTop ∂P =
      ENNReal.ofReal (∫ ω, Y ω ∂P) := by
    rw [lintegral_congr_ae h_ofReal_liminf_ae]
    exact node_lintegral_eq_ofReal_integral hY_int hY_nonneg
  have hRHS_each : ∀ j, ∫⁻ ω, ENNReal.ofReal (X j ω) ∂P =
      ENNReal.ofReal (∫ ω, X j ω ∂P) := fun j =>
    node_lintegral_eq_ofReal_integral (hX_int j) (hX_nonneg j)
  have hRHS : liminf (fun j => ∫⁻ ω, ENNReal.ofReal (X j ω) ∂P) atTop =
      ENNReal.ofReal (liminf (fun j => ∫ ω, X j ω ∂P) atTop) := by
    rw [show (fun j => ∫⁻ ω, ENNReal.ofReal (X j ω) ∂P) =
        fun j => ENNReal.ofReal (∫ ω, X j ω ∂P) from funext hRHS_each]
    have hge : ∀ᶠ j in atTop, 0 ≤ ∫ ω, X j ω ∂P :=
      Eventually.of_forall fun j => integral_nonneg_of_ae (hX_nonneg j)
    exact (node_ofReal_liminf hInt_above hge).symm
  rw [hLHS, hRHS] at hFatou
  have hliminf_nonneg : 0 ≤ liminf (fun j => ∫ ω, X j ω ∂P) atTop := by
    obtain ⟨M, hM⟩ := hInt_above
    have hcobdd : (atTop : Filter ℕ).IsCoboundedUnder (· ≥ ·)
        (fun j => ∫ ω, X j ω ∂P) :=
      isCoboundedUnder_ge_of_eventually_le atTop hM
    exact le_liminf_of_le hcobdd
      (Eventually.of_forall fun j => integral_nonneg_of_ae (hX_nonneg j))
  exact (ENNReal.ofReal_le_ofReal_iff hliminf_nonneg).mp hFatou

/-- Expectation of the convex combination at a bounded optional time is at least `E A_σ`. -/
private lemma nodeC_sigma_integral_ge {A : ℝ≥0 → Ω → ℝ} (hA : IsNatural 𝓕 P A)
    (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    (hw_nonneg : ∀ j n, 0 ≤ w j n) (hw_sum : ∀ j, ∑ n ∈ s j, w j n = 1)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hσT : ∀ ω, σ ω ≤ T) (j : ℕ) :
    Integrable (fun ω => nodeC (P := P) (𝓕 := 𝓕) s w A j (σ ω) ω) P ∧
      (∫ ω, A (σ ω) ω ∂P) ≤
        ∫ ω, nodeC (P := P) (𝓕 := 𝓕) s w A j (σ ω) ω ∂P := by
  have hstop : ∀ n : ℕ,
      Integrable (fun ω => nodeB (P := P) (𝓕 := 𝓕) A n (σ ω) ω) P ∧
      Integrable (fun ω => A (dyadicTime n (⌈(2 ^ n : ℝ≥0) * σ ω⌉₊)) ω) P ∧
      Integrable (fun ω => A (σ ω) ω) P ∧
      (∫ ω, nodeB (P := P) (𝓕 := 𝓕) A n (σ ω) ω ∂P) =
        ∫ ω, A (dyadicTime n (⌈(2 ^ n : ℝ≥0) * σ ω⌉₊)) ω ∂P ∧
      (∫ ω, A (σ ω) ω ∂P) ≤
        ∫ ω, nodeB (P := P) (𝓕 := 𝓕) A n (σ ω) ω ∂P :=
    fun n => node_stoppedB_integrals (P := P) (𝓕 := 𝓕) hA hσ T hσT n
  have hIntB : ∀ n ∈ s j,
      Integrable (fun ω => w j n * nodeB (P := P) (𝓕 := 𝓕) A n (σ ω) ω) P :=
    fun n _ => (hstop n).1.const_mul (w j n)
  have hC_int : Integrable (fun ω => nodeC (P := P) (𝓕 := 𝓕) s w A j (σ ω) ω) P := by
    change Integrable (fun ω => ∑ n ∈ s j,
      w j n * nodeB (P := P) (𝓕 := 𝓕) A n (σ ω) ω) P
    exact integrable_finsetSum (s j) hIntB
  have hint_eq : (∫ ω, nodeC (P := P) (𝓕 := 𝓕) s w A j (σ ω) ω ∂P) =
      ∑ n ∈ s j, w j n * ∫ ω, nodeB (P := P) (𝓕 := 𝓕) A n (σ ω) ω ∂P := by
    change (∫ ω, ∑ n ∈ s j,
      w j n * nodeB (P := P) (𝓕 := 𝓕) A n (σ ω) ω ∂P) = _
    rw [integral_finsetSum (s j) hIntB]
    exact Finset.sum_congr rfl fun n _ => integral_const_mul (w j n) _
  have hAσ_int : Integrable (fun ω => A (σ ω) ω) P := (hstop 0).2.2.1
  have hsum_ge : (∫ ω, A (σ ω) ω ∂P) ≤
      ∑ n ∈ s j, w j n * ∫ ω, nodeB (P := P) (𝓕 := 𝓕) A n (σ ω) ω ∂P := by
    calc
      (∫ ω, A (σ ω) ω ∂P)
          = (∑ n ∈ s j, w j n) * ∫ ω, A (σ ω) ω ∂P := by
              rw [hw_sum j, one_mul]
      _ = ∑ n ∈ s j, w j n * ∫ ω, A (σ ω) ω ∂P := by
              rw [Finset.sum_mul]
      _ ≤ ∑ n ∈ s j, w j n * ∫ ω, nodeB (P := P) (𝓕 := 𝓕) A n (σ ω) ω ∂P :=
            Finset.sum_le_sum fun n hn =>
              mul_le_mul_of_nonneg_left (hstop n).2.2.2.2 (hw_nonneg j n)
  refine ⟨hC_int, ?_⟩
  rw [hint_eq]
  exact hsum_ge

/-- All almost-sure facts needed for steps 5 and 6 hold simultaneously. -/
private lemma node_good_ae {A : ℝ≥0 → Ω → ℝ} (hA : IsNatural 𝓕 P A)
    (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    (hj : ∀ j n, n ∈ s j → j ≤ n) (hw_nonneg : ∀ j n, 0 ≤ w j n)
    (hw_sum : ∀ j, ∑ n ∈ s j, w j n = 1)
    (happrox : ∀ j, ∫ ω, |nodeCInf (P := P) (𝓕 := 𝓕) s w A j ω - processLimit A ω| ∂P ≤
      (2 : ℝ)⁻¹ ^ j) :
    ∀ᵐ ω ∂P,
      (∀ j : ℕ, ∀ t : ℝ≥0, 0 ≤ nodeC (P := P) (𝓕 := 𝓕) s w A j t ω) ∧
      (∀ j : ℕ, ∀ u v : ℝ≥0, u ≤ v →
        nodeC (P := P) (𝓕 := 𝓕) s w A j u ω ≤ nodeC (P := P) (𝓕 := 𝓕) s w A j v ω) ∧
      (∀ j : ℕ, ∀ t : ℝ≥0,
        nodeC (P := P) (𝓕 := 𝓕) s w A j t ω ≤ nodeCInf (P := P) (𝓕 := 𝓕) s w A j ω) ∧
      (∀ (n₀ k₀ : ℕ),
        Tendsto (fun j => nodeC (P := P) (𝓕 := 𝓕) s w A j (dyadicTime n₀ k₀) ω) atTop
          (𝓝 (A (dyadicTime n₀ k₀) ω))) ∧
      Tendsto (fun j => nodeCInf (P := P) (𝓕 := 𝓕) s w A j ω) atTop
        (𝓝 (processLimit A ω)) ∧
      (∀ t : ℝ≥0, 0 ≤ A t ω ∧ A t ω ≤ processLimit A ω) := by
  have hinc := hA.isIncreasingProcess
  have hsub : Submartingale A 𝓕 P := node_submartingale_of_isNatural hA
  have hD : IsClassD 𝓕 P A := node_isClassD_of_isNatural hA
  have hAUI : UniformIntegrable (fun t : ℝ≥0 => A t) 1 P := uniformIntegrable_of_classD hD
  have hmeas : ∀ t, Measurable (A t) := fun t =>
    (hinc.adapted t).mono (𝓕.le t) le_rfl
  have hnonneg := node_isIncreasingProcess_nonneg hinc
  have hfin := terminalValue_lt_top_ae_of_hasIntegrableLimit hinc.mono hmeas hA.hasIntegrableLimit
  have hlim_int : Integrable (processLimit A) P :=
    integrable_processLimit_of_hasIntegrableLimit hinc.mono hnonneg hmeas hA.hasIntegrableLimit
  have hAtend : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => A t ω) atTop (𝓝 (processLimit A ω)) :=
    tendsto_processLimit_ae hinc hfin
  have hAle_of : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ A t ω ∧ A t ω ≤ processLimit A ω := by
    filter_upwards [hfin] with ω hfinω
    intro t
    refine ⟨hnonneg t ω, ?_⟩
    have ht : ENNReal.ofReal (A t ω) ≤ terminalValue A ω :=
      le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A s ω)) t
    exact (ENNReal.ofReal_le_iff_le_toReal hfinω.ne).1 ht
  have hnonneg_all : ∀ᵐ ω ∂P, ∀ j : ℕ, ∀ t : ℝ≥0,
      0 ≤ nodeC (P := P) (𝓕 := 𝓕) s w A j t ω :=
    ae_all_iff.2 fun j => nodeC_nonneg hsub s w hw_nonneg j
  have hmono_all : ∀ᵐ ω ∂P, ∀ j : ℕ, ∀ u v : ℝ≥0, u ≤ v →
      nodeC (P := P) (𝓕 := 𝓕) s w A j u ω ≤ nodeC (P := P) (𝓕 := 𝓕) s w A j v ω :=
    ae_all_iff.2 fun j => nodeC_monotone hsub s w hw_nonneg j
  have hle_inf_all : ∀ᵐ ω ∂P, ∀ j : ℕ, ∀ t : ℝ≥0,
      nodeC (P := P) (𝓕 := 𝓕) s w A j t ω ≤ nodeCInf (P := P) (𝓕 := 𝓕) s w A j ω :=
    ae_all_iff.2 fun j => nodeC_le_CInf (hlim := hlim_int) hsub hAUI hAtend s w hw_nonneg j
  have hdyadic_all : ∀ᵐ ω ∂P, ∀ (n₀ k₀ : ℕ),
      Tendsto (fun j => nodeC (P := P) (𝓕 := 𝓕) s w A j (dyadicTime n₀ k₀) ω) atTop
        (𝓝 (A (dyadicTime n₀ k₀) ω)) :=
    nodeC_dyadic_ae_tendsto_all (P := P) (𝓕 := 𝓕) hA s w hj hw_sum happrox
  have hCInf_all : ∀ᵐ ω ∂P, Tendsto (fun j => nodeCInf (P := P) (𝓕 := 𝓕) s w A j ω) atTop
      (𝓝 (processLimit A ω)) :=
    nodeCInf_ae_tendsto (P := P) (𝓕 := 𝓕) hA s w happrox
  filter_upwards [hnonneg_all, hmono_all, hle_inf_all, hdyadic_all, hCInf_all, hAle_of]
    with ω h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- The left limit of a nonnegative monotone path is nonnegative. -/
private lemma node_leftLim_nonneg {f : ℝ≥0 → ℝ} (hf0 : f 0 = 0) (hmono : Monotone f)
    (t : ℝ≥0) : 0 ≤ Function.leftLim f t := by
  by_cases ht : t = 0
  · subst ht
    have h0 : Function.leftLim f 0 = f 0 :=
      leftLim_eq_of_eq_bot _ (by simp)
    rw [h0, hf0]
  · have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
    have hle := hmono.le_leftLim htpos
    rwa [hf0] at hle

/-- Step 5: almost surely, for all times, `A_{t-} ≤ B_t ≤ A_t`. -/
private lemma node_step5_ae {A : ℝ≥0 → Ω → ℝ} (hA : IsNatural 𝓕 P A)
    (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    (hj : ∀ j n, n ∈ s j → j ≤ n) (hw_nonneg : ∀ j n, 0 ≤ w j n)
    (hw_sum : ∀ j, ∑ n ∈ s j, w j n = 1)
    (happrox : ∀ j, ∫ ω, |nodeCInf (P := P) (𝓕 := 𝓕) s w A j ω - processLimit A ω| ∂P ≤
      (2 : ℝ)⁻¹ ^ j) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Function.leftLim (fun s : ℝ≥0 => A s ω) t ≤
        nodeLimsup (P := P) (𝓕 := 𝓕) s w A t ω ∧
      nodeLimsup (P := P) (𝓕 := 𝓕) s w A t ω ≤ A t ω := by
  filter_upwards [node_good_ae (P := P) (𝓕 := 𝓕) hA s w hj hw_nonneg hw_sum happrox]
    with ω hgood
  obtain ⟨hnonneg, hmono, hle_inf, hdyadic, hCInf, hAle⟩ := hgood
  intro t
  refine ⟨?_, nodeLimsup_le_A (P := P) (𝓕 := 𝓕) ω t
    (hA.isIncreasingProcess.isRightContinuous ω) hnonneg hmono hdyadic⟩
  by_cases ht : t = 0
  · subst ht
    have hleft0 : Function.leftLim (fun s : ℝ≥0 => A s ω) 0 = A 0 ω :=
      leftLim_eq_of_eq_bot _ (by simp)
    have hCzero (j : ℕ) : nodeC (P := P) (𝓕 := 𝓕) s w A j 0 ω = 0 := by
      unfold nodeC
      refine Finset.sum_eq_zero fun n _ => ?_
      have hB0 : nodeB (P := P) (𝓕 := 𝓕) A n 0 ω = 0 := by
        unfold nodeB
        have hceil0 : ⌈(2 ^ n : ℝ≥0) * (0 : ℝ≥0)⌉₊ = 0 := by simp
        rw [hceil0, gridAn_zero]
        rfl
      rw [hB0]
      ring
    have hB0 : nodeLimsup (P := P) (𝓕 := 𝓕) s w A 0 ω = 0 := by
      unfold nodeLimsup
      have hfun : (fun j : ℕ => nodeC (P := P) (𝓕 := 𝓕) s w A j 0 ω) = fun _ => 0 :=
        funext hCzero
      rw [hfun, Filter.limsup_const]
    rw [hleft0, hB0, hA.isIncreasingProcess.zero ω]
  · have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
    exact nodeLimsup_ge_leftLim (P := P) (𝓕 := 𝓕) ω t htpos
      (hA.isIncreasingProcess.mono ω) hnonneg hmono hle_inf hCInf hdyadic

/-- The expectations of the terminal compensators converge to `E A_∞`. -/
private lemma node_CInf_integral_tend {A : ℝ≥0 → Ω → ℝ} (hA : IsNatural 𝓕 P A)
    (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    (happrox : ∀ j, ∫ ω, |nodeCInf (P := P) (𝓕 := 𝓕) s w A j ω - processLimit A ω| ∂P ≤
      (2 : ℝ)⁻¹ ^ j) :
    Tendsto (fun j : ℕ => ∫ ω, nodeCInf (P := P) (𝓕 := 𝓕) s w A j ω ∂P) atTop
      (𝓝 (∫ ω, processLimit A ω ∂P)) := by
  have hinc := hA.isIncreasingProcess
  have hsub : Submartingale A 𝓕 P := node_submartingale_of_isNatural hA
  have hD : IsClassD 𝓕 P A := node_isClassD_of_isNatural hA
  have hAUI : UniformIntegrable (fun t : ℝ≥0 => A t) 1 P := uniformIntegrable_of_classD hD
  have hmeas : ∀ t, Measurable (A t) := fun t =>
    (hinc.adapted t).mono (𝓕.le t) le_rfl
  have hnonneg := node_isIncreasingProcess_nonneg hinc
  have hfin := terminalValue_lt_top_ae_of_hasIntegrableLimit hinc.mono hmeas hA.hasIntegrableLimit
  have hlim_int : Integrable (processLimit A) P :=
    integrable_processLimit_of_hasIntegrableLimit hinc.mono hnonneg hmeas hA.hasIntegrableLimit
  have hAtend : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => A t ω) atTop (𝓝 (processLimit A ω)) :=
    tendsto_processLimit_ae hinc hfin
  have hgrid_int : ∀ n : ℕ, Integrable (gridAInf 𝓕 P A n) P := fun n =>
    (gridAInf_integrable_and_integral hsub hAUI hlim_int hAtend n).1
  have hCInf_int : ∀ j : ℕ, Integrable (nodeCInf (P := P) (𝓕 := 𝓕) s w A j) P :=
    fun j => nodeCInf_integrable s w hgrid_int j
  have habs (j : ℕ) : |(∫ ω, nodeCInf (P := P) (𝓕 := 𝓕) s w A j ω ∂P) -
      ∫ ω, processLimit A ω ∂P| ≤ (2 : ℝ)⁻¹ ^ j := by
    rw [← integral_sub (hCInf_int j) hlim_int]
    calc
      |∫ ω, (nodeCInf (P := P) (𝓕 := 𝓕) s w A j ω - processLimit A ω) ∂P|
          ≤ ∫ ω, |nodeCInf (P := P) (𝓕 := 𝓕) s w A j ω - processLimit A ω| ∂P :=
            abs_integral_le_integral_abs
      _ ≤ (2 : ℝ)⁻¹ ^ j := happrox j
  have hgeom : Tendsto (fun j : ℕ => (2 : ℝ)⁻¹ ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(2 : ℝ)⁻¹| < 1)
  have hzero_abs : Tendsto (fun j : ℕ => |(∫ ω, nodeCInf (P := P) (𝓕 := 𝓕) s w A j ω ∂P) -
      ∫ ω, processLimit A ω ∂P|) atTop (𝓝 0) :=
    squeeze_zero (fun j => abs_nonneg _) habs hgeom
  have hdiff : Tendsto (fun j : ℕ => (∫ ω, nodeCInf (P := P) (𝓕 := 𝓕) s w A j ω ∂P) -
      ∫ ω, processLimit A ω ∂P) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hzero_abs)
  have hadd := hdiff.const_add (∫ ω, processLimit A ω ∂P)
  simpa [add_sub_cancel_left] using hadd

/-- Step 6: at every bounded optional time `σ`, `B_σ = A_σ` almost surely. -/
private lemma node_step6_ae {A : ℝ≥0 → Ω → ℝ} (hA : IsNatural 𝓕 P A)
    (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    (hj : ∀ j n, n ∈ s j → j ≤ n) (hw_nonneg : ∀ j n, 0 ≤ w j n)
    (hw_sum : ∀ j, ∑ n ∈ s j, w j n = 1)
    (happrox : ∀ j, ∫ ω, |nodeCInf (P := P) (𝓕 := 𝓕) s w A j ω - processLimit A ω| ∂P ≤
      (2 : ℝ)⁻¹ ^ j)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hσT : ∀ ω, σ ω ≤ T) :
    ∀ᵐ ω ∂P,
      nodeLimsup (P := P) (𝓕 := 𝓕) s w A (σ ω) ω = A (σ ω) ω := by
  have hinc := hA.isIncreasingProcess
  have hsub : Submartingale A 𝓕 P := node_submartingale_of_isNatural hA
  have hD : IsClassD 𝓕 P A := node_isClassD_of_isNatural hA
  have hAUI : UniformIntegrable (fun t : ℝ≥0 => A t) 1 P := uniformIntegrable_of_classD hD
  have hmeas : ∀ t, Measurable (A t) := fun t =>
    (hinc.adapted t).mono (𝓕.le t) le_rfl
  have hnonneg := node_isIncreasingProcess_nonneg hinc
  have hfin := terminalValue_lt_top_ae_of_hasIntegrableLimit hinc.mono hmeas hA.hasIntegrableLimit
  have hlim_int : Integrable (processLimit A) P :=
    integrable_processLimit_of_hasIntegrableLimit hinc.mono hnonneg hmeas hA.hasIntegrableLimit
  have hAtend : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => A t ω) atTop (𝓝 (processLimit A ω)) :=
    tendsto_processLimit_ae hinc hfin
  have hAle_of : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ A t ω ∧ A t ω ≤ processLimit A ω := by
    filter_upwards [hfin] with ω hfinω
    intro t
    refine ⟨hnonneg t ω, ?_⟩
    have ht : ENNReal.ofReal (A t ω) ≤ terminalValue A ω :=
      le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A s ω)) t
    exact (ENNReal.ofReal_le_iff_le_toReal hfinω.ne).1 ht
  have hgrid_int : ∀ n : ℕ, Integrable (gridAInf 𝓕 P A n) P := fun n =>
    (gridAInf_integrable_and_integral hsub hAUI hlim_int hAtend n).1
  have hCInf_int : ∀ j : ℕ, Integrable (nodeCInf (P := P) (𝓕 := 𝓕) s w A j) P :=
    fun j => nodeCInf_integrable s w hgrid_int j
  have hgood := node_good_ae (P := P) (𝓕 := 𝓕) hA s w hj hw_nonneg hw_sum happrox
  have hstep5 := node_step5_ae (P := P) (𝓕 := 𝓕) hA s w hj hw_nonneg hw_sum happrox
  let Bσ : Ω → ℝ := fun ω => nodeLimsup (P := P) (𝓕 := 𝓕) s w A (σ ω) ω
  let Aσ : Ω → ℝ := fun ω => A (σ ω) ω
  let Cσ : ℕ → Ω → ℝ := fun j ω => nodeC (P := P) (𝓕 := 𝓕) s w A j (σ ω) ω
  let Cinf : ℕ → Ω → ℝ := fun j ω => nodeCInf (P := P) (𝓕 := 𝓕) s w A j ω
  let X : ℕ → Ω → ℝ := fun j ω => Cinf j ω - Cσ j ω
  let Y : Ω → ℝ := fun ω => processLimit A ω - Bσ ω
  have hCσ_data : ∀ j : ℕ,
      Integrable (Cσ j) P ∧ (∫ ω, Aσ ω ∂P) ≤ ∫ ω, Cσ j ω ∂P :=
    fun j => nodeC_sigma_integral_ge (P := P) (𝓕 := 𝓕) hA s w hw_nonneg hw_sum hσ T hσT j
  have hCσ_int : ∀ j : ℕ, Integrable (Cσ j) P := fun j => (hCσ_data j).1
  have hCσ_ge : ∀ j : ℕ, (∫ ω, Aσ ω ∂P) ≤ ∫ ω, Cσ j ω ∂P := fun j => (hCσ_data j).2
  have hBσ_le_Aσ : ∀ᵐ ω ∂P, Bσ ω ≤ Aσ ω := by
    filter_upwards [hstep5] with ω hω
    exact (hω (σ ω)).2
  have hBσ_nonneg : ∀ᵐ ω ∂P, 0 ≤ Bσ ω := by
    filter_upwards [hstep5] with ω hω
    have hlim_nonneg := node_leftLim_nonneg (hinc.zero ω) (hinc.mono ω) (σ ω)
    exact hlim_nonneg.trans (hω (σ ω)).1
  have hBσ_le_Alim : ∀ᵐ ω ∂P, Bσ ω ≤ processLimit A ω := by
    filter_upwards [hBσ_le_Aσ, hAle_of] with ω h1 h2
    exact h1.trans (h2 (σ ω)).2
  have hAσ_int : Integrable Aσ P := (node_stoppedB_integrals (P := P) (𝓕 := 𝓕) hA hσ T hσT 0).2.2.1
  have hB_prog : IsProgressive 𝓕 (nodeLimsup (P := P) (𝓕 := 𝓕) s w A) :=
    isProgressive_of_measurable_predictable (nodeLimsup_predictable (P := P) (𝓕 := 𝓕) s w).measurable
  have hBσ_meas : Measurable Bσ :=
    (Kallenberg.measurable_eval_of_isProgressive hB_prog hσ).mono
      (node_ambientSpace_le_m hσ) le_rfl
  have hBσ_int : Integrable Bσ P := by
    refine hlim_int.mono' hBσ_meas.aestronglyMeasurable ?_
    filter_upwards [hBσ_nonneg, hBσ_le_Alim] with ω h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg h1]
    exact h2
  have hY_int : Integrable Y P := by
    dsimp only [Y]
    exact hlim_int.sub hBσ_int
  have hY_nonneg : 0 ≤ᵐ[P] Y := by
    filter_upwards [hBσ_le_Alim] with ω hω
    dsimp only [Y]
    change 0 ≤ processLimit A ω - Bσ ω
    linarith
  have hX_int : ∀ j : ℕ, Integrable (X j) P := by
    intro j
    dsimp only [X]
    exact (hCInf_int j).sub (hCσ_int j)
  have hX_nonneg : ∀ j : ℕ, 0 ≤ᵐ[P] X j := by
    intro j
    filter_upwards [hgood] with ω hω
    obtain ⟨hnonneg, hmono, hle_inf, hdyadic, hCInf, hAle⟩ := hω
    dsimp only [X, Cinf, Cσ]
    exact sub_nonneg.mpr (hle_inf j (σ ω))
  have hX_above : ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ᶠ j in atTop, X j ω ≤ M := by
    filter_upwards [hgood] with ω hω
    obtain ⟨hnonneg, hmono, hle_inf, hdyadic, hCInf, hAle⟩ := hω
    refine ⟨processLimit A ω + 1, ?_⟩
    have hbdd := hCInf.eventually
      (Iic_mem_nhds (by linarith : processLimit A ω < processLimit A ω + 1))
    filter_upwards [hbdd] with j hj
    have hCσ_nonneg : 0 ≤ Cσ j ω := hnonneg j (σ ω)
    have hX_le : X j ω ≤ Cinf j ω := by
      dsimp only [X]
      linarith
    exact hX_le.trans hj
  have hCInf_int_tend := node_CInf_integral_tend (P := P) (𝓕 := 𝓕) hA s w happrox
  have hX_le_Cinf : ∀ j : ℕ, X j ≤ᵐ[P] Cinf j := by
    intro j
    filter_upwards [hgood] with ω hω
    obtain ⟨hnonneg, hmono, hle_inf, hdyadic, hCInf, hAle⟩ := hω
    dsimp only [X]
    have hCσ_nonneg : 0 ≤ Cσ j ω := hnonneg j (σ ω)
    linarith
  have hInt_X_le_Cinf : ∀ j : ℕ, (∫ ω, X j ω ∂P) ≤ ∫ ω, Cinf j ω ∂P := fun j =>
    integral_mono_ae (hX_int j) (hCInf_int j) (hX_le_Cinf j)
  have hInt_above : ∃ M : ℝ, ∀ᶠ j in atTop, ∫ ω, X j ω ∂P ≤ M := by
    refine ⟨(∫ ω, processLimit A ω ∂P) + 1, ?_⟩
    have hbound := hCInf_int_tend.eventually
      (Iic_mem_nhds (by linarith : (∫ ω, processLimit A ω ∂P) <
        (∫ ω, processLimit A ω ∂P) + 1))
    filter_upwards [hbound] with j hj
    exact (hInt_X_le_Cinf j).trans hj
  have hlim_X : ∀ᵐ ω ∂P, liminf (fun j => X j ω) atTop = Y ω := by
    filter_upwards [hgood] with ω hω
    obtain ⟨hnonneg, hmono, hle_inf, hdyadic, hCInf, hAle⟩ := hω
    have hu : Tendsto (fun j => Cinf j ω) atTop (𝓝 (processLimit A ω)) := by
      simpa [Cinf] using hCInf
    have hv_bdd : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (fun j => Cσ j ω) :=
      hCInf.isBoundedUnder_le.mono_le (Eventually.of_forall fun j => hle_inf j (σ ω))
    have hv_ge : ∀ᶠ j in atTop, 0 ≤ Cσ j ω :=
      Eventually.of_forall fun j => hnonneg j (σ ω)
    have h := node_liminf_sub_eq hu hv_bdd hv_ge
    simpa [X, Y, Bσ, Cσ, Cinf, nodeLimsup] using h
  have hFatou := node_fatou_of_nonneg hY_int hY_nonneg hX_int hX_nonneg hX_above
    hInt_above hlim_X
  have hY_int_eq : (∫ ω, Y ω ∂P) = (∫ ω, processLimit A ω ∂P) - ∫ ω, Bσ ω ∂P := by
    dsimp only [Y]
    exact integral_sub hlim_int hBσ_int
  have hpointwise_X_le : ∀ j : ℕ, (∫ ω, X j ω ∂P) ≤
      (∫ ω, Cinf j ω ∂P) - ∫ ω, Aσ ω ∂P := by
    intro j
    have heq : (∫ ω, X j ω ∂P) = (∫ ω, Cinf j ω ∂P) - ∫ ω, Cσ j ω ∂P := by
      dsimp only [X]
      exact integral_sub (hCInf_int j) (hCσ_int j)
    rw [heq]
    exact sub_le_sub_left (hCσ_ge j) _
  have hconst_tend : Tendsto (fun j : ℕ => (∫ ω, Cinf j ω ∂P) - ∫ ω, Aσ ω ∂P)
      atTop (𝓝 ((∫ ω, processLimit A ω ∂P) - ∫ ω, Aσ ω ∂P)) :=
    hCInf_int_tend.sub tendsto_const_nhds
  have hX_bdd_ge : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (fun j => ∫ ω, X j ω ∂P) :=
    isBoundedUnder_of_eventually_ge (a := 0)
      (Eventually.of_forall fun j => integral_nonneg_of_ae (hX_nonneg j))
  have hconst_cobdd : (atTop : Filter ℕ).IsCoboundedUnder (· ≥ ·)
      (fun j : ℕ => (∫ ω, Cinf j ω ∂P) - ∫ ω, Aσ ω ∂P) := by
    obtain ⟨M, hM⟩ := hconst_tend.isBoundedUnder_le
    exact isCoboundedUnder_ge_of_eventually_le atTop hM
  have hliminf_le_g : liminf (fun j : ℕ => ∫ ω, X j ω ∂P) atTop ≤
      liminf (fun j : ℕ => (∫ ω, Cinf j ω ∂P) - ∫ ω, Aσ ω ∂P) atTop :=
    Filter.liminf_le_liminf (Eventually.of_forall fun j => hpointwise_X_le j)
      hX_bdd_ge hconst_cobdd
  have hliminf_le : liminf (fun j : ℕ => ∫ ω, X j ω ∂P) atTop ≤
      (∫ ω, processLimit A ω ∂P) - ∫ ω, Aσ ω ∂P := by
    rw [hconst_tend.liminf_eq] at hliminf_le_g
    exact hliminf_le_g
  have hY_le : (∫ ω, Y ω ∂P) ≤ (∫ ω, processLimit A ω ∂P) - ∫ ω, Aσ ω ∂P :=
    hFatou.trans hliminf_le
  have hE_Bσ_ge : (∫ ω, Aσ ω ∂P) ≤ ∫ ω, Bσ ω ∂P := by
    rw [hY_int_eq] at hY_le
    linarith
  have hE_Bσ_le : (∫ ω, Bσ ω ∂P) ≤ ∫ ω, Aσ ω ∂P :=
    integral_mono_ae hBσ_int hAσ_int hBσ_le_Aσ
  have hE_eq : (∫ ω, Bσ ω ∂P) = ∫ ω, Aσ ω ∂P := le_antisymm hE_Bσ_le hE_Bσ_ge
  have hdiff_nonneg : 0 ≤ᵐ[P] fun ω => Aσ ω - Bσ ω :=
    hBσ_le_Aσ.mono fun ω hω => sub_nonneg.mpr hω
  have hdiff_zero_int : (∫ ω, (Aσ ω - Bσ ω) ∂P) = 0 := by
    rw [integral_sub hAσ_int hBσ_int, hE_eq, sub_self]
  have hdiff_zero : (fun ω => Aσ ω - Bσ ω) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg (hAσ_int.sub hBσ_int)).1 hdiff_zero_int
  filter_upwards [hdiff_zero] with ω hω
  simpa [Bσ, Aσ] using (sub_eq_zero.mp hω).symm

/-- If `f` is right-continuous and nondecreasing and `g` satisfies `f_{t-} ≤ g_t ≤ f_t`, then the
infimum of the set where `ε ≤ f_t - g_t` is attained whenever it is finite. -/
private lemma node_debut_mem_of_step5 {f g : ℝ≥0 → Ω → ℝ} (ω : Ω)
    (hmono : Monotone fun t => f t ω) (hrc : IsRightContinuous fun t => f t ω)
    (hleft : ∀ t, Function.leftLim (fun s => f s ω) t ≤ g t ω)
    {ε : ℝ} (hε : 0 < ε) {D : Set (ℝ≥0 × Ω)}
    (hD : ∀ t : ℝ≥0, (t, ω) ∈ D ↔ ε ≤ f t ω - g t ω)
    (hfin : debut D ω < ⊤) :
    (((debut D ω).untopD (0 : ℝ≥0), ω) ∈ D) := by
  let t0 : ℝ≥0 := (debut D ω).untopD 0
  have ht0 : (t0 : WithTop ℝ≥0) = debut D ω := by
    cases h : debut D ω with
    | top => exact (ne_of_lt hfin h).elim
    | coe a =>
        dsimp only [t0]
        rw [h, WithTop.untopD_coe 0 a]
  let S : Set ℝ≥0 := {t | (t, ω) ∈ D}
  have hSne : S.Nonempty := by
    by_contra hne
    have hSempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have himg : ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' S) = ∅ := by
      rw [hSempty, Set.image_empty]
    have hdebut : debut D ω = ⊤ := by
      unfold debut
      rw [himg, sInf_empty]
    exact (ne_of_lt hfin) hdebut
  have hdebut_sInf : debut D ω = ((sInf S : ℝ≥0) : WithTop ℝ≥0) := by
    unfold debut
    exact (WithTop.coe_sInf' hSne (OrderBot.bddBelow S)).symm
  have ht0_eq : t0 = sInf S := WithTop.coe_inj.mp (ht0.trans hdebut_sInf)
  refine (hD t0).2 ?_
  by_contra hnot
  have ht0_not : (t0, ω) ∉ D := fun h => hnot ((hD t0).1 h)
  obtain ⟨u, -, hu_tend, hu_mem⟩ :=
    exists_seq_tendsto_sInf (S := S) hSne (OrderBot.bddBelow S)
  have hu_ge (n : ℕ) : t0 ≤ u n := by
    have hle : sInf S ≤ u n := csInf_le (OrderBot.bddBelow S) (hu_mem n)
    rwa [← ht0_eq] at hle
  have hu_gt (n : ℕ) : t0 < u n := by
    have hne : u n ≠ t0 := fun h => ht0_not (h ▸ hu_mem n)
    exact lt_of_le_of_ne (hu_ge n) (Ne.symm hne)
  have hu_tend' : Tendsto u atTop (𝓝 t0) := by
    simpa [ht0_eq] using hu_tend
  have hu_nhds : Tendsto u atTop (𝓝[>] t0) :=
    tendsto_nhdsWithin_iff.2 ⟨hu_tend', Eventually.of_forall hu_gt⟩
  have hf_tend : Tendsto (fun n => f (u n) ω) atTop (𝓝 (f t0 ω)) :=
    (hrc t0).tendsto.comp hu_nhds
  have hdiff_tend : Tendsto (fun n => f (u n) ω - f t0 ω) atTop (𝓝 0) := by
    have h := hf_tend.sub (tendsto_const_nhds (x := f t0 ω))
    simpa using h
  have hev : ∀ᶠ n in atTop, f (u n) ω - f t0 ω < ε :=
    hdiff_tend.eventually (Iio_mem_nhds hε)
  obtain ⟨n, hn⟩ := hev.exists
  have hDn : ε ≤ f (u n) ω - g (u n) ω := (hD (u n)).1 (hu_mem n)
  have hg_ge : f t0 ω ≤ g (u n) ω :=
    (hmono.le_leftLim (hu_gt n)).trans (hleft (u n))
  linarith

/-- [kallenberg2021], Lemma 10.10: a natural increasing process is predictable. -/
theorem isStronglyPredictable_of_isNatural (h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ}
    (hA : IsNatural 𝓕 P A) : IsStronglyPredictable 𝓕 A := by
  have hweak := node_weak_convergence_of_isNatural (P := P) (𝓕 := 𝓕) h𝓕 hA
  obtain ⟨s, w, hj, hw_nonneg, _hw_supp, hw_sum, happrox⟩ :=
    node_mazur_data (P := P) (𝓕 := 𝓕) hA hweak
  have hB_pred : IsStronglyPredictable 𝓕 (nodeLimsup (P := P) (𝓕 := 𝓕) s w A) :=
    nodeLimsup_predictable (P := P) (𝓕 := 𝓕) s w
  have hstep5 := node_step5_ae (P := P) (𝓕 := 𝓕) hA s w hj hw_nonneg hw_sum happrox
  have hA_prog : IsProgressive 𝓕 A :=
    node_isProgressive_of_adapted_isRightContinuous hA.isIncreasingProcess.adapted
      hA.isIncreasingProcess.isRightContinuous
  have hB_prog : IsProgressive 𝓕 (nodeLimsup (P := P) (𝓕 := 𝓕) s w A) :=
    isProgressive_of_measurable_predictable hB_pred.measurable
  have hDiff_prog : IsProgressive 𝓕
      (fun t ω => A t ω - nodeLimsup (P := P) (𝓕 := 𝓕) s w A t ω) :=
    hA_prog.sub hB_prog
  have hA_zero := hA.isIncreasingProcess.zero
  have hA_mono := hA.isIncreasingProcess.mono
  have hA_rc := hA.isIncreasingProcess.isRightContinuous
  have h_null_m : ∀ m : ℕ,
      P {ω | ∃ t : ℝ≥0, (1 : ℝ) / (m + 1) ≤
        A t ω - nodeLimsup (P := P) (𝓕 := 𝓕) s w A t ω} = 0 := by
    intro m
    let ε : ℝ := (1 : ℝ) / (m + 1)
    have hε : 0 < ε := by positivity
    let D : Set (ℝ≥0 × Ω) :=
      {p | ε ≤ A p.1 p.2 - nodeLimsup (P := P) (𝓕 := 𝓕) s w A p.1 p.2}
    have hD_prog : IsProgressive 𝓕 fun t ω =>
        D.indicator (fun _ : ℝ≥0 × Ω => (1 : ℝ)) (t, ω) := by
      intro t
      let mprod : MeasurableSpace (Set.Iic t × Ω) := Subtype.instMeasurableSpace.prod (𝓕 t)
      have hdiff : @Measurable (Set.Iic t × Ω) ℝ mprod inferInstance
          (fun p : Set.Iic t × Ω => A (p.1 : ℝ≥0) p.2 -
            nodeLimsup (P := P) (𝓕 := 𝓕) s w A (p.1 : ℝ≥0) p.2) :=
        hDiff_prog t
      have hset : @MeasurableSet (Set.Iic t × Ω) mprod
          {p : Set.Iic t × Ω | ε ≤ A (p.1 : ℝ≥0) p.2 -
            nodeLimsup (P := P) (𝓕 := 𝓕) s w A (p.1 : ℝ≥0) p.2} :=
        measurableSet_le measurable_const hdiff
      have hind : @Measurable (Set.Iic t × Ω) ℝ mprod inferInstance
          (({p : Set.Iic t × Ω | ε ≤ A (p.1 : ℝ≥0) p.2 -
            nodeLimsup (P := P) (𝓕 := 𝓕) s w A (p.1 : ℝ≥0) p.2}).indicator
              (fun _ => (1 : ℝ))) := measurable_const.indicator hset
      convert hind using 1
      funext p
      by_cases hp : ε ≤ A (p.1 : ℝ≥0) p.2 -
          nodeLimsup (P := P) (𝓕 := 𝓕) s w A (p.1 : ℝ≥0) p.2
      · simp [D, hp]
      · simp [D, hp]
    have hτ_st : IsStoppingTime 𝓕 (debut D) :=
      Kallenberg.isStoppingTime_debut h𝓕 hD_prog
    have hT_null : ∀ T : ℝ≥0, P {ω | (debut D) ω ≤ (T : WithTop ℝ≥0)} = 0 := by
      intro T
      let τT : Ω → WithTop ℝ≥0 := fun ω => min (debut D ω) (T : WithTop ℝ≥0)
      have hT_st : IsStoppingTime 𝓕 (fun _ : Ω => (T : WithTop ℝ≥0)) :=
        isStoppingTime_const 𝓕 T
      have hτT_st : IsStoppingTime 𝓕 τT :=
        (Kallenberg.isStoppingTime_max_and_min hτ_st hT_st).2
      let σ : Ω → ℝ≥0 := fun ω => (τT ω).untopD 0
      have hσ_coe : ∀ ω, (σ ω : WithTop ℝ≥0) = τT ω := by
        intro ω
        have hle : τT ω ≤ (T : WithTop ℝ≥0) := min_le_right _ _
        have hne : τT ω ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hle (WithTop.coe_lt_top T))
        cases h : τT ω with
        | top => exact (hne h).elim
        | coe a =>
            dsimp only [σ]
            rw [h, WithTop.untopD_coe 0 a]
      have hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0)) := by
        have hfun : (fun ω => (σ ω : WithTop ℝ≥0)) = τT := funext hσ_coe
        rw [hfun]
        exact hτT_st
      have hσT : ∀ ω, σ ω ≤ T := by
        intro ω
        have hle : (σ ω : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) := by
          rw [hσ_coe ω]
          exact min_le_right _ _
        exact WithTop.coe_le_coe.mp hle
      have hB_eq := node_step6_ae (P := P) (𝓕 := 𝓕) hA s w hj hw_nonneg hw_sum
        happrox hσ T hσT
      have hnull5 : P {ω | ¬ (∀ t : ℝ≥0, Function.leftLim (fun s : ℝ≥0 => A s ω) t ≤
          nodeLimsup (P := P) (𝓕 := 𝓕) s w A t ω ∧
          nodeLimsup (P := P) (𝓕 := 𝓕) s w A t ω ≤ A t ω)} = 0 := by
        rw [ae_iff] at hstep5
        exact hstep5
      have hnullB : P {ω | nodeLimsup (P := P) (𝓕 := 𝓕) s w A (σ ω) ω ≠
          A (σ ω) ω} = 0 := by
        rw [ae_iff] at hB_eq
        exact hB_eq
      have hsubset : {ω | (debut D) ω ≤ (T : WithTop ℝ≥0)} ⊆
          {ω | ¬ (∀ t : ℝ≥0, Function.leftLim (fun s : ℝ≥0 => A s ω) t ≤
              nodeLimsup (P := P) (𝓕 := 𝓕) s w A t ω ∧
            nodeLimsup (P := P) (𝓕 := 𝓕) s w A t ω ≤ A t ω)} ∪
          {ω | nodeLimsup (P := P) (𝓕 := 𝓕) s w A (σ ω) ω ≠ A (σ ω) ω} := by
        intro ω hω
        change (debut D) ω ≤ (T : WithTop ℝ≥0) at hω
        by_contra hnot
        rw [Set.mem_union, not_or] at hnot
        obtain ⟨hgood5_not, hBeq_not⟩ := hnot
        have hgood5 : ∀ t : ℝ≥0,
            Function.leftLim (fun s : ℝ≥0 => A s ω) t ≤
              nodeLimsup (P := P) (𝓕 := 𝓕) s w A t ω ∧
            nodeLimsup (P := P) (𝓕 := 𝓕) s w A t ω ≤ A t ω := by
          by_contra h
          exact hgood5_not h
        have hBeq : nodeLimsup (P := P) (𝓕 := 𝓕) s w A (σ ω) ω = A (σ ω) ω := by
          by_contra h
          exact hBeq_not h
        have hfin : (debut D) ω < ⊤ := lt_of_le_of_lt hω (WithTop.coe_lt_top T)
        have hτT_eq : τT ω = debut D ω := min_eq_left hω
        have hσ_eq : σ ω = (debut D ω).untopD 0 := by
          have h1 : (σ ω : WithTop ℝ≥0) = debut D ω := by
            rw [hσ_coe ω, hτT_eq]
          have h2 : (((debut D ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) = debut D ω := by
            cases h : debut D ω with
            | top => exact (ne_of_lt hfin h).elim
            | coe a => rw [WithTop.untopD_coe 0 a]
          exact WithTop.coe_inj.mp (h1.trans h2.symm)
        have hDeq : ∀ t : ℝ≥0, (t, ω) ∈ D ↔
            ε ≤ A t ω - nodeLimsup (P := P) (𝓕 := 𝓕) s w A t ω := fun t => Iff.rfl
        have hDmem : (((debut D ω).untopD 0, ω) ∈ D) :=
          node_debut_mem_of_step5 (f := fun t ω => A t ω)
            (g := fun t ω => nodeLimsup (P := P) (𝓕 := 𝓕) s w A t ω) ω
            (hA_mono ω) (hA_rc ω) (fun t => (hgood5 t).1) hε hDeq hfin
        have hεineq : ε ≤ A (σ ω) ω -
            nodeLimsup (P := P) (𝓕 := 𝓕) s w A (σ ω) ω := by
          rw [hσ_eq]
          exact hDmem
        rw [hBeq, sub_self] at hεineq
        linarith
      exact measure_mono_null hsubset (measure_union_null hnull5 hnullB)
    have hdebut_fin_null : P {ω | (debut D) ω < ⊤} = 0 := by
      have hUnion : {ω | (debut D) ω < ⊤} =
          ⋃ n : ℕ, {ω | (debut D) ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
        ext ω
        constructor
        · intro hfin
          change (debut D) ω < ⊤ at hfin
          obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
          obtain ⟨n, hn⟩ := exists_nat_ge t
          refine Set.mem_iUnion.mpr ⟨n, ?_⟩
          change (debut D ω) ≤ ((n : ℝ≥0) : WithTop ℝ≥0)
          rw [← ht]
          exact WithTop.coe_le_coe.mpr hn
        · intro hmem
          obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
          change (debut D ω) ≤ ((n : ℝ≥0) : WithTop ℝ≥0) at hn
          exact lt_of_le_of_lt hn (WithTop.coe_lt_top (n : ℝ≥0))
      rw [hUnion]
      exact measure_iUnion_null fun n => hT_null (n : ℝ≥0)
    have hiff : {ω | (debut D) ω < ⊤} =
        {ω | ∃ t : ℝ≥0, (t, ω) ∈ D} := by
      ext ω
      constructor
      · intro hfin
        by_contra hne
        have hne' : ∀ t : ℝ≥0, (t, ω) ∉ D := by
          intro t ht
          exact hne ⟨t, ht⟩
        have himg : ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t | (t, ω) ∈ D}) = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro x hx
          rcases hx with ⟨t, ht, rfl⟩
          exact hne' t ht
        have hdebut : debut D ω = ⊤ := by
          unfold debut
          rw [himg, sInf_empty]
        exact (ne_of_lt hfin) hdebut
      · rintro ⟨t, ht⟩
        have hmem : ((t : WithTop ℝ≥0)) ∈
            ((fun s : ℝ≥0 => (s : WithTop ℝ≥0)) '' {s | (s, ω) ∈ D}) := ⟨t, ht, rfl⟩
        have hle : debut D ω ≤ (t : WithTop ℝ≥0) := by
          unfold debut
          exact sInf_le hmem
        exact lt_of_le_of_lt hle (WithTop.coe_lt_top t)
    rw [hiff] at hdebut_fin_null
    have hDset : {ω | ∃ t : ℝ≥0, (t, ω) ∈ D} =
        {ω | ∃ t : ℝ≥0, ε ≤ A t ω - nodeLimsup (P := P) (𝓕 := 𝓕) s w A t ω} := by
      ext ω
      simp [D]
    rwa [hDset] at hdebut_fin_null
  have h_allm : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ t : ℝ≥0,
      ¬ ((1 : ℝ) / (m + 1) ≤ A t ω - nodeLimsup (P := P) (𝓕 := 𝓕) s w A t ω) := by
    rw [ae_all_iff]
    intro m
    have hm_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        ¬ ((1 : ℝ) / (m + 1) ≤ A t ω - nodeLimsup (P := P) (𝓕 := 𝓕) s w A t ω) := by
      have h : ∀ᵐ ω ∂P, ¬ ∃ t : ℝ≥0,
          (1 : ℝ) / (m + 1) ≤ A t ω - nodeLimsup (P := P) (𝓕 := 𝓕) s w A t ω := by
        rw [ae_iff]
        simpa using h_null_m m
      filter_upwards [h] with ω hω t ht
      exact hω ⟨t, ht⟩
    exact hm_ae
  have h_indist : Indistinguishable P A (nodeLimsup (P := P) (𝓕 := 𝓕) s w A) := by
    filter_upwards [h_allm, hstep5] with ω hm h5
    intro t
    have hA_le_B : A t ω ≤ nodeLimsup (P := P) (𝓕 := 𝓕) s w A t ω := by
      by_contra hnot
      have hdpos : 0 < A t ω - nodeLimsup (P := P) (𝓕 := 𝓕) s w A t ω :=
        sub_pos.mpr (lt_of_not_ge hnot)
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (A t ω - nodeLimsup (P := P) (𝓕 := 𝓕) s w A t ω))
      have hnpos : (0 : ℝ) < (n : ℝ) := by
        have h1 : 0 < 1 / (A t ω - nodeLimsup (P := P) (𝓕 := 𝓕) s w A t ω) := by positivity
        linarith
      have hmul : (1 : ℝ) < (n : ℝ) *
          (A t ω - nodeLimsup (P := P) (𝓕 := 𝓕) s w A t ω) := by
        have h := (div_lt_iff₀ hdpos).mp hn
        simpa [mul_comm] using h
      have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤
          A t ω - nodeLimsup (P := P) (𝓕 := 𝓕) s w A t ω := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have hpos := mul_pos hnpos hdpos
        nlinarith
      exact hm n t hle
    exact le_antisymm hA_le_B (h5 t).2
  exact isStronglyPredictable_of_indistinguishable h𝓕 hB_pred h_indist hA_rc

end NodeC10Natural

end Kallenberg.Internal.Compensator
