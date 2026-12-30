/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.Markov.Groups
public import Kallenberg.Internal.Brownian.FutureIncrements

/-! # Independence and stationarity of increments

Criteria for independent increments, passage to right limits of filtrations, symmetrization and
versions of Lévy processes. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-- A process whose increments are independent of the past of the process has independent
increments. -/
theorem hasIndepIncrements_of_indep_past {ι Ω S : Type*} [LinearOrder ι] [OrderBot ι] {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [AddCommGroup S] [MeasurableSpace S]
    [MeasurableAdd₂ S] [MeasurableNeg S] {Z : ι → Ω → S} (hZm : ∀ t, Measurable (Z t))
    (hp2 : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ Z t ω - Z s ω) inferInstance)
        (Filtration.induced Z hZm s) P) : HasIndepIncrements Z P := by
  let _ : MeasurableSpace (Multiplicative S) := ‹MeasurableSpace S›
  have : MeasurableMul₂ (Multiplicative S) :=
    ⟨(measurable_add : Measurable fun p : S × S ↦ p.1 + p.2)⟩
  have : MeasurableInv (Multiplicative S) :=
    ⟨(measurable_neg : Measurable fun x : S ↦ -x)⟩
  let Zm : ι → Ω → Multiplicative S := fun t ω ↦ Multiplicative.ofAdd (Z t ω)
  have hZmm : ∀ t, Measurable (Zm t) := hZm
  have hf : HasFilteredIndepIncrements Zm (Filtration.induced Zm hZmm) P := by
    refine ⟨(Kallenberg.Internal.Markov.Filtration_induced_le_iff hZmm).1 le_rfl, ?_⟩
    intro s t hst
    simp only [Zm, ← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub]
    change Indep (MeasurableSpace.comap (fun ω ↦ Z t ω - Z s ω) inferInstance)
      (Filtration.induced Z hZm s) P
    exact hp2 s t hst
  intro n t ht
  have hi := ((Kallenberg.Internal.Markov.hasFilteredIndepIncrements_induced_iff hZmm).1 hf n t ht).1
  change iIndepFun (fun (i : Fin n) ω ↦
    Multiplicative.ofAdd (Z (t i.succ) ω - Z (t i.castSucc) ω)) P
  simpa only [Zm, ← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub] using hi

/-- If each increment after `s` is independent of a σ-field `𝓖 s` for which the values up to time
`s` are measurable, then the process has independent increments. -/
theorem hasIndepIncrements_of_forall_indep {Ω E : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSub₂ E] {X : ℝ≥0 → Ω → E} (𝓖 : ℝ≥0 → MeasurableSpace Ω)
    (had : ∀ s t, s ≤ t → Measurable[𝓖 t] (X s))
    (h : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance) (𝓖 s) P) :
    HasIndepIncrements X P := by
  classical
  intro n t ht
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have haS : a ∉ S := fun h ↦ lt_irrefl a (ha a h)
    rw [Finset.set_biInter_insert, Finset.prod_insert haS,
      ← ih fun i hi ↦ hsets i (Finset.mem_insert_of_mem hi)]
    refine (Indep_iff _ _ _).1 (h _ _ (ht a.castSucc_le_succ)) _ _
      ⟨sets a, hsets a (Finset.mem_insert_self a S), rfl⟩ ?_
    refine @Finset.measurableSet_biInter _ _ (𝓖 (t a.castSucc)) _ S fun i hi ↦ ?_
    have h1 : t i.succ ≤ t a.castSucc := ht (Fin.succ_le_castSucc_iff.2 (ha i hi))
    have h2 : t i.castSucc ≤ t a.castSucc := (ht i.castSucc_le_succ).trans h1
    have h3 : Measurable[𝓖 (t a.castSucc)] fun ω ↦ X (t i.succ) ω - X (t i.castSucc) ω :=
      Measurable.sub (had _ _ h1) (had _ _ h2)
    exact h3 (hsets i (Finset.mem_insert_of_mem hi))

/-- An adapted process whose increments after `s` are independent of `𝓕 s` has independent
increments. -/
theorem hasIndepIncrements_of_indep_filtration {Ω E : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSub₂ E]
    {X : ℝ≥0 → Ω → E} {𝓕 : Filtration ℝ≥0 m} (hadapt : Adapted 𝓕 X)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance) (𝓕 s) P) :
    HasIndepIncrements X P :=
  hasIndepIncrements_of_forall_indep (fun t ↦ 𝓕 t) (fun s _ hst ↦ (hadapt s).mono (𝓕.mono hst) le_rfl) hind

section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- Independence of a fixed event passes to almost sure limits of random vectors. -/
lemma measure_inter_of_tendsto_ae {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {Y : ℕ → Ω → E} {Z : Ω → E} (hY : ∀ n, Measurable (Y n)) (hZ : Measurable Z)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Z ω))) {B : Set Ω}
    (hind : ∀ n C, MeasurableSet C → P (Y n ⁻¹' C ∩ B) = P (Y n ⁻¹' C) * P B)
    {C : Set E} (hC : MeasurableSet C) : P (Z ⁻¹' C ∩ B) = P (Z ⁻¹' C) * P B := by
  have hn (n : ℕ) : (P.restrict B).map (Y n) = P B • P.map (Y n) := by
    ext D hD
    rw [Measure.map_apply (hY n) hD, Measure.restrict_apply (hY n hD), Measure.smul_apply,
      Measure.map_apply (hY n) hD, hind n D hD, smul_eq_mul, mul_comm]
  have hfin : IsFiniteMeasure (P B • P.map Z) := Measure.smul_finite _ (measure_ne_top P B)
  have key : (P.restrict B).map Z = P B • P.map Z := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    have hconv (μ : Measure Ω) [IsFiniteMeasure μ] (hμ : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Z ω))) :
        Tendsto (fun n ↦ ∫ ω, f (Y n ω) ∂μ) atTop (𝓝 (∫ ω, f (Z ω) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
        (fun n ↦ (f.continuous.measurable.comp (hY n)).aestronglyMeasurable) (integrable_const _)
        (fun n ↦ ae_of_all _ fun ω ↦ f.norm_coe_le_norm _) ?_
      filter_upwards [hμ] with ω hω using (f.continuous.tendsto _).comp hω
    have h1 := hconv (P.restrict B) (ae_restrict_of_ae hlim)
    have h2 := (hconv P hlim).const_mul (P B).toReal
    have h3 (n : ℕ) : ∫ ω, f (Y n ω) ∂(P.restrict B) = (P B).toReal * ∫ ω, f (Y n ω) ∂P := by
      rw [← integral_map (hY n).aemeasurable f.continuous.aestronglyMeasurable, hn n, integral_smul_measure,
        integral_map (hY n).aemeasurable f.continuous.aestronglyMeasurable, smul_eq_mul]
    simp only [h3] at h1
    rw [integral_map hZ.aemeasurable f.continuous.aestronglyMeasurable, integral_smul_measure,
      integral_map hZ.aemeasurable f.continuous.aestronglyMeasurable, smul_eq_mul]
    exact tendsto_nhds_unique h1 h2
  have h := congrArg (fun μ : Measure E ↦ μ C) key
  simp only [Measure.smul_apply, smul_eq_mul] at h
  rwa [Measure.map_apply hZ hC, Measure.restrict_apply (hZ hC), Measure.map_apply hZ hC, mul_comm] at h

/-- For a right-continuous process, independence of the future increments passes from a filtration
to its right-continuous enlargement. -/
theorem hasIndepFutureIncrements_rightCont {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {𝓗 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → E}
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) (h : HasIndepFutureIncrements X 𝓗 P) :
    HasIndepFutureIncrements X 𝓗.rightCont P := by
  obtain ⟨had, hinc⟩ := Kallenberg.Internal.Brownian.hasIndepFutureIncrements_iff_forall_le.1 h
  have hm (t : ℝ≥0) : Measurable (X t) := (had t).mono (𝓗.le t) le_rfl
  refine (Kallenberg.Internal.Brownian.hasIndepFutureIncrements_iff_forall_le).2 ⟨?_, ?_⟩
  · intro t
    exact (had t).mono (𝓗.le_rightCont t) le_rfl
  · intro s t hst
    refine (Indep_iff _ _ _).2 ?_
    rintro _ B ⟨C, hC, rfl⟩ hB
    have hB' (u : ℝ≥0) (hu : s < u) : MeasurableSet[𝓗 u] B := by
      have hle : 𝓗.rightCont s ≤ 𝓗 u := by
        rw [Filtration.rightCont_eq]
        exact iInf₂_le u hu
      exact hle B hB
    obtain ⟨v, -, hv, hv0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ≥0)
    refine measure_inter_of_tendsto_ae (Y := fun n ω ↦ X (t + v n) ω - X (s + v n) ω)
      (fun n ↦ (hm _).sub (hm _)) ((hm t).sub (hm s)) ?_ (fun n D hD ↦ ?_) hC
    · filter_upwards [hrc] with ω hω
      have h1 (r : ℝ≥0) : Tendsto (fun n ↦ X (r + v n) ω) atTop (𝓝 (X r ω)) := by
        refine (hω r).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · simpa using hv0.const_add r
        · exact Eventually.of_forall fun n ↦ lt_add_of_pos_right r (hv n)
      exact (h1 t).sub (h1 s)
    · exact (Indep_iff _ _ _).1 (hinc (s + v n) (t + v n) (by gcongr)) _ B ⟨D, hD, rfl⟩
        (hB' _ (lt_add_of_pos_right s (hv n)))

/-- The symmetrizations of independent random variables are independent. -/
lemma iIndepFun_sub_prod {ι E : Type*} [Fintype ι] [AddGroup E] [MeasurableSpace E]
    [MeasurableSub₂ E] {f : ι → Ω → E} (hf : ∀ i, AEMeasurable (f i) P)
    (hind : iIndepFun f P) :
    iIndepFun (fun i (p : Ω × Ω) => f i p.1 - f i p.2) (P.prod P) := by
  have hQ : ∀ i, AEMeasurable (fun p : Ω × Ω => f i p.1 - f i p.2) (P.prod P) := fun i =>
    ((hf i).comp_fst).sub ((hf i).comp_snd)
  refine (iIndepFun_iff_map_fun_eq_pi_map (μ := P.prod P) hQ).2 ?_
  let μ : ι → Measure E := fun i => P.map (f i)
  let F : Ω → (ι → E) := fun ω i => f i ω
  have hFm : AEMeasurable F P := AEMeasurable.of_eval hf
  have hF : P.map F = Measure.pi μ := hind.map_fun_eq_pi_map hf
  let S : (ι → E) × (ι → E) → (ι → E) := fun p i => p.1 i - p.2 i
  have hSm : Measurable S := by
    rw [measurable_pi_iff]
    intro i
    exact (measurable_pi_apply i).comp measurable_fst |>.sub
      ((measurable_pi_apply i).comp measurable_snd)
  let sub2 : E × E → E := fun z => z.1 - z.2
  have hsub2m : Measurable sub2 := by fun_prop
  let g : (ι → E × E) → (ι → E) := fun z i => sub2 (z i)
  have hgm : Measurable g := by
    rw [measurable_pi_iff]
    intro i
    exact hsub2m.comp (measurable_pi_apply i)
  have hpair : AEMeasurable (fun p : Ω × Ω => (F p.1, F p.2)) (P.prod P) := by
    refine AEMeasurable.prodMk ?_ ?_
    · exact hFm.comp_fst
    · exact hFm.comp_snd
  let e := MeasurableEquiv.arrowProdEquivProdArrow E E ι
  have hSe : S = g ∘ e.symm := by
    ext p i
    rfl
  have hstep1 : (P.prod P).map (fun p : Ω × Ω => (F p.1, F p.2)) =
      (Measure.pi μ).prod (Measure.pi μ) := by
    change Measure.map (Prod.map F F) (P.prod P) = _
    rw [← Measure.map_prod_map_of_aemeasurable P P hFm hFm, hF]
  have hmp := measurePreserving_arrowProdEquivProdArrow E E ι μ μ
  have hEmap : Measure.map e.symm ((Measure.pi μ).prod (Measure.pi μ)) =
      Measure.pi (fun i => (μ i).prod (μ i)) := hmp.symm.map_eq
  have hstep2 : Measure.map S ((Measure.pi μ).prod (Measure.pi μ)) =
      Measure.pi (fun i => Measure.map sub2 ((μ i).prod (μ i))) := by
    rw [hSe]
    calc
      Measure.map (g ∘ (e.symm : (ι → E) × (ι → E) → (ι → E × E)))
          ((Measure.pi μ).prod (Measure.pi μ))
          = Measure.map g (Measure.map (e.symm : (ι → E) × (ι → E) → (ι → E × E))
              ((Measure.pi μ).prod (Measure.pi μ))) :=
            (AEMeasurable.map_map_of_aemeasurable (g := g)
              (f := (e.symm : (ι → E) × (ι → E) → (ι → E × E)))
              hgm.aemeasurable e.symm.measurable.aemeasurable).symm
      _ = Measure.map g (Measure.pi (fun i => (μ i).prod (μ i))) := by rw [hEmap]
      _ = Measure.pi (fun i => Measure.map sub2 ((μ i).prod (μ i))) :=
            Measure.pi_map_pi (μ := fun i => (μ i).prod (μ i)) (f := fun _ => sub2)
              (fun _ => hsub2m.aemeasurable)
  have hrhs : ∀ i, (P.prod P).map (fun p : Ω × Ω => f i p.1 - f i p.2) =
      Measure.map sub2 ((μ i).prod (μ i)) := by
    intro i
    have hcomp : (fun p : Ω × Ω => f i p.1 - f i p.2) = sub2 ∘ Prod.map (f i) (f i) := rfl
    rw [hcomp]
    calc
      Measure.map (sub2 ∘ Prod.map (f i) (f i)) (P.prod P)
          = Measure.map sub2 (Measure.map (Prod.map (f i) (f i)) (P.prod P)) :=
            (AEMeasurable.map_map_of_aemeasurable (g := sub2)
              (f := Prod.map (f i) (f i)) hsub2m.aemeasurable
              (AEMeasurable.prodMk ((hf i).comp_fst) ((hf i).comp_snd))).symm
      _ = Measure.map sub2 ((P.map (f i)).prod (P.map (f i))) := by
            rw [Measure.map_prod_map_of_aemeasurable P P (hf i) (hf i)]
      _ = Measure.map sub2 ((μ i).prod (μ i)) := rfl
  calc
    (P.prod P).map (fun (p : Ω × Ω) (i : ι) => f i p.1 - f i p.2)
        = Measure.map S ((P.prod P).map (fun p : Ω × Ω => (F p.1, F p.2))) := by
          rw [AEMeasurable.map_map_of_aemeasurable hSm.aemeasurable hpair]
          rfl
    _ = Measure.map S ((Measure.pi μ).prod (Measure.pi μ)) := by rw [hstep1]
    _ = Measure.pi (fun i => Measure.map sub2 ((μ i).prod (μ i))) := hstep2
    _ = Measure.pi (fun i => (P.prod P).map (fun p : Ω × Ω => f i p.1 - f i p.2)) := by
          congr
          funext i
          exact (hrhs i).symm

/-- The symmetrization of a process with independent increments has independent increments. -/
lemma hasIndepIncrements_sub_prod {E : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableSub₂ E]
    {X : ℝ≥0 → Ω → E} (hXm : ∀ t, AEMeasurable (X t) P) (hindep : HasIndepIncrements X P) :
    HasIndepIncrements (fun t (p : Ω × Ω) ↦ X t p.1 - X t p.2) (P.prod P) := by
  intro n t ht
  refine (iIndepFun_sub_prod (fun i : Fin n ↦ (hXm (t i.succ)).sub (hXm (t i.castSucc))) (hindep n t ht)).congr
    fun i ↦ ?_
  filter_upwards with p
  simp only [Pi.sub_apply]
  abel

end

/-- A version of a process with stationary increments has stationary increments. -/
theorem hasStationaryIncrements_of_isVersion {Ω E : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E] [MeasurableSpace E]
    {X Y : ℝ≥0 → Ω → E} (hX : HasStationaryIncrements X P) (hXY : IsVersion P X Y) :
    HasStationaryIncrements Y P := by
  intro s t h
  have hstat := hX s t h
  have hs : (fun ω ↦ Y (s + h) ω - Y s ω) =ᵐ[P]
      (fun ω ↦ X (s + h) ω - X s ω) := ((hXY _).sub (hXY _)).symm
  have ht : (fun ω ↦ Y (t + h) ω - Y t ω) =ᵐ[P]
      (fun ω ↦ X (t + h) ω - X t ω) := ((hXY _).sub (hXY _)).symm
  exact (IdentDistrib.of_ae_eq hstat.aemeasurable_fst hs.symm).symm.trans
    (hstat.trans (IdentDistrib.of_ae_eq hstat.aemeasurable_snd ht.symm))

/-- A version of a process with independent increments has independent increments. -/
theorem hasIndepIncrements_of_isVersion {Ω E : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E] [MeasurableSpace E]
    {X Y : ℝ≥0 → Ω → E} (hX : HasIndepIncrements X P) (hXY : IsVersion P X Y) :
    HasIndepIncrements Y P :=
  fun n t ht ↦ (hX n t ht).congr fun _ ↦ (hXY _).sub (hXY _)

/-- A version of a Lévy process is a Lévy process. -/
theorem isLevyProcess_of_isVersion {Ω E : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E] [MeasurableSpace E]
    {X Y : ℝ≥0 → Ω → E} (hX : IsLevyProcess X P) (hXY : IsVersion P X Y) :
    IsLevyProcess Y P where
  zero := by
    filter_upwards [hX.zero, hXY 0] with ω h0 hω
    rw [← hω, h0]
  hasStationaryIncrements := hasStationaryIncrements_of_isVersion hX.hasStationaryIncrements hXY
  hasIndepIncrements := hasIndepIncrements_of_isVersion hX.hasIndepIncrements hXY
  tendstoInMeasure := by
    intro t
    exact (hX.tendstoInMeasure t).congr (fun s ↦ hXY s) (hXY t)

/-- A process indistinguishable from a subordinator is a subordinator. -/
lemma isSubordinator_congr {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsSubordinator X P) (hXm : ∀ t, AEMeasurable (X t) P)
    (h : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) : IsSubordinator Y P := by
  have h' (t : ℝ≥0) : X t =ᵐ[P] Y t := h.mono fun ω hω ↦ hω t
  have hsub (s t : ℝ≥0) : IdentDistrib (fun ω ↦ X t ω - X s ω) (fun ω ↦ Y t ω - Y s ω) P P :=
    IdentDistrib.of_ae_eq ((hXm t).sub (hXm s)) (h.mono fun ω hω ↦ by simp only [hω])
  refine ⟨⟨?_, fun s t u ↦ ?_, fun n t ht ↦ ?_, fun t ↦ ?_⟩, fun t ↦ ?_⟩
  · filter_upwards [hX.zero, h] with ω h1 h2
    rw [← h2, h1]
  · exact ((hsub _ _).symm.trans (hX.hasStationaryIncrements s t u)).trans (hsub _ _)
  · exact (hX.hasIndepIncrements n t ht).congr fun i ↦ h.mono fun ω hω ↦ by simp only [hω]
  · exact (hX.tendstoInMeasure t).congr' (Eventually.of_forall h') (h' t)
  · filter_upwards [hX.nonneg t, h' t] with ω h1 h2
    rwa [← h2]

/-- The law at time `s + t` of a process with stationary independent increments is the convolution
of the laws at `s` and `t`. -/
lemma map_add_eq_conv_of_stationary_indep
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ t, AEMeasurable (X t) P) (hzero : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hstat : HasStationaryIncrements X P) (hindep : HasIndepIncrements X P) (s t : ℝ≥0) :
    P.map (X (s + t)) = (P.map (X s)).conv (P.map (X t)) := by
  have hstat' : IdentDistrib (fun ω ↦ X (s + t) ω - X s ω)
      (fun ω ↦ X (0 + t) ω - X 0 ω) P P := hstat s 0 t
  have h0 : (fun ω ↦ X (0 + t) ω - X 0 ω) =ᵐ[P] X t := by
    filter_upwards [hzero] with ω hω
    simp [hω]
  have hinc : P.map (fun ω ↦ X (s + t) ω - X s ω) = P.map (X t) := by
    rw [hstat'.map_eq, Measure.map_congr h0]
  have hindep' : (X s) ⟂ᵢ[P] (fun ω ↦ X (s + t) ω - X s ω) :=
    hindep.indepFun_eval_sub (r := 0) (s := s) (t := s + t)
      zero_le (le_add_of_nonneg_right zero_le) hzero
  have hmap := hindep'.map_add_eq_map_conv_map₀ (hXm s) hstat'.aemeasurable_fst
  rw [hinc] at hmap
  have hpt : (X s + fun ω ↦ X (s + t) ω - X s ω) = X (s + t) := by
    funext ω
    exact add_sub_cancel _ _
  rwa [hpt] at hmap

/-- The law at time `k s` of a process with stationary independent increments is the `k`-th
convolution power of the law at `s`. -/
lemma convPower_map_eval_of_stationary_indep
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ t, AEMeasurable (X t) P) (hzero : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hstat : HasStationaryIncrements X P) (hindep : HasIndepIncrements X P) (k : ℕ) (s : ℝ≥0) :
    (P.map (X s)).convPower k = P.map (X ((k : ℝ≥0) * s)) := by
  induction k with
  | zero =>
      rw [Measure.convPower, Nat.cast_zero, zero_mul]
      have h0 : X (0 : ℝ≥0) =ᵐ[P] (fun _ ↦ (0 : EuclideanSpace ℝ (Fin d))) := by
        filter_upwards [hzero] with ω hω
        exact hω
      rw [Measure.map_congr h0, Measure.map_const]
      simp
  | succ k ih =>
      rw [Measure.convPower, ih, ← map_add_eq_conv_of_stationary_indep hXm hzero hstat hindep
        ((k : ℝ≥0) * s) s]
      congr 1
      push_cast
      ring_nf

end Kallenberg.Internal.LevyProcesses
