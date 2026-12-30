/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Internal.BrownianCalculus.ConditionalLawChecks
public import Kallenberg.Internal.LimitTheorems.Attraction
public import Kallenberg.Internal.FunctionalConvergence.Independence

/-! # Mixed Lévy processes: checks of the definitions

The property of being a Lévy process depends only on the law of the paths. Checks of
`IsConditionallyLevyProcess` for the trivial σ-field, and of `IsMixedLevyProcess` for a general
parameter space and for the processes `t Z` with a random slope `Z`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Exchangeability

private lemma isLevyProcess_congr {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [MeasurableSpace E] {X Y : ℝ≥0 → Ω → E}
    (h : ∀ t, X t =ᵐ[P] Y t) : IsLevyProcess X P ↔ IsLevyProcess Y P := by
  have step : ∀ {X Y : ℝ≥0 → Ω → E}, (∀ t, X t =ᵐ[P] Y t) → IsLevyProcess X P → IsLevyProcess Y P := by
    intro X Y hXY hX
    refine ⟨?_, ?_, ?_, ?_⟩
    · filter_upwards [hX.zero, hXY 0] with ω h0 h1
      simpa [h1] using h0
    · intro s t a
      have hf : (fun ω ↦ X (s + a) ω - X s ω) =ᵐ[P] fun ω ↦ Y (s + a) ω - Y s ω :=
        (hXY (s + a)).sub (hXY s)
      have hg : (fun ω ↦ X (t + a) ω - X t ω) =ᵐ[P] fun ω ↦ Y (t + a) ω - Y t ω :=
        (hXY (t + a)).sub (hXY t)
      have hst := hX.hasStationaryIncrements s t a
      have haf : AEMeasurable (fun ω ↦ Y (s + a) ω - Y s ω) P :=
        hst.aemeasurable_fst.congr hf
      exact ((IdentDistrib.of_ae_eq haf hf.symm).trans hst).trans
        (IdentDistrib.of_ae_eq hst.aemeasurable_snd hg)
    · intro n τ hτ
      have hcongr : ∀ i : Fin n, (fun ω ↦ X (τ i.succ) ω - X (τ i.castSucc) ω) =ᵐ[P]
          fun ω ↦ Y (τ i.succ) ω - Y (τ i.castSucc) ω := fun i ↦
        (hXY (τ i.succ)).sub (hXY (τ i.castSucc))
      exact (iIndepFun_congr hcongr).1 (hX.hasIndepIncrements n τ hτ)
    · intro t
      exact (hX.tendstoInMeasure t).congr (fun s ↦ hXY s) (hXY t)
  exact ⟨step h, step (fun t ↦ (h t).symm)⟩

private lemma isLevyProcess_const_mul {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (c : ℝ) :
    IsLevyProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ) * c) P where
  zero := by simp
  hasStationaryIncrements := by
    intro s t a
    have hfun : (fun _ : Ω ↦ ((s + a : ℝ≥0) : ℝ) * c - (s : ℝ) * c) =
        fun _ : Ω ↦ ((t + a : ℝ≥0) : ℝ) * c - (t : ℝ) * c := by
      funext ω
      push_cast
      ring
    rw [hfun]
    exact IdentDistrib.refl measurable_const.aemeasurable
  hasIndepIncrements := by
    intro n τ _
    exact Kallenberg.Internal.FunctionalConvergence.iIndepFun_of_const (fun i : Fin n ↦
      ((τ i.succ : ℝ≥0) : ℝ) * c - ((τ i.castSucc : ℝ≥0) : ℝ) * c)
  tendstoInMeasure := by
    intro t ε hε
    have hcont : Continuous (fun s : ℝ≥0 ↦ (s : ℝ) * c) :=
      continuous_subtype_val.mul continuous_const
    have hlim : Tendsto (fun s : ℝ≥0 ↦ edist ((s : ℝ) * c) ((t : ℝ) * c)) (𝓝 t) (𝓝 0) := by
      have hpair : Continuous fun s : ℝ≥0 ↦ (((s : ℝ) * c), ((t : ℝ) * c)) :=
        hcont.prodMk continuous_const
      have hcont2 : Continuous fun s : ℝ≥0 ↦ edist ((s : ℝ) * c) ((t : ℝ) * c) :=
        continuous_edist.comp hpair
      simpa using hcont2.tendsto t
    have hev : ∀ᶠ (s : ℝ≥0) in 𝓝 t, edist ((s : ℝ) * c) ((t : ℝ) * c) < ε :=
      hlim.eventually (Iio_mem_nhds hε)
    have hzero : (fun s : ℝ≥0 ↦ P {ω : Ω | ε ≤
        edist (((fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ) * c) s) ω)
          (((fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ) * c) t) ω)}) =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [hev] with s hs
      have hempty : {ω : Ω | ε ≤ edist ((s : ℝ) * c) ((t : ℝ) * c)} = ∅ := by
        ext ω
        simp [not_le.mpr hs]
      rw [hempty, measure_empty]
    exact tendsto_const_nhds.congr' hzero.symm

/-- The property of being a Lévy process depends only on the law of the paths. -/
theorem isLevyProcess_of_identDistrib {Ω Ω' E : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω}
    {P' : Measure Ω'} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {X : ℝ≥0 → Ω → E}
    {Y : ℝ≥0 → Ω' → E} (h : IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P P') (hY : IsLevyProcess Y P') : IsLevyProcess X P := by
  have hinc (s t : ℝ≥0) : IdentDistrib (fun ω ↦ X t ω - X s ω) (fun ω ↦ Y t ω - Y s ω) P P' :=
    h.comp ((measurable_pi_apply t).sub (measurable_pi_apply s))
  refine ⟨?_, fun s t a ↦ ?_, fun n t ht ↦ ?_, fun t ε hε ↦ ?_⟩
  · exact (h.comp (measurable_pi_apply (0 : ℝ≥0))).symm.ae_snd (p := fun x ↦ x = 0) (measurableSet_singleton 0) hY.zero
  · exact (hinc s (s + a)).trans ((hY.hasStationaryIncrements s t a).trans (hinc t (t + a)).symm)
  · have hP' : IsProbabilityMeasure P' := (hY.hasIndepIncrements n t ht).isProbabilityMeasure
    have hP : IsProbabilityMeasure P :=
      (Measure.isProbabilityMeasure_map_iff h.aemeasurable_fst).1 (h.map_eq ▸ (Measure.isProbabilityMeasure_map_iff h.aemeasurable_snd).2 hP')
    have hg : Measurable fun (x : ℝ≥0 → E) (i : Fin n) ↦ x (t i.succ) - x (t i.castSucc) :=
      measurable_pi_iff.2 fun i ↦ (measurable_pi_apply _).sub (measurable_pi_apply _)
    refine (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hinc _ _).aemeasurable_fst).2 ((h.comp hg).map_eq.trans ?_)
    refine ((iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hinc _ _).aemeasurable_snd).1 (hY.hasIndepIncrements n t ht)).trans ?_
    congr 1
    funext i
    exact (hinc _ _).map_eq.symm
  · refine (hY.tendstoInMeasure t ε hε).congr fun s ↦ ?_
    exact (h.measure_mem_eq (s := {x | ε ≤ edist (x s) (x t)})
      (measurableSet_le measurable_const ((measurable_pi_apply s).edist (measurable_pi_apply t)))).symm

/-- A process is a Lévy process iff its coordinate process on the product path space is a Lévy
process under the law of its paths. -/
theorem isLevyProcess_coordinate_iff {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : ℝ≥0 → Ω → E} (hX : ∀ t, Measurable (X t)) :
    IsLevyProcess X P ↔
      IsLevyProcess (fun (t : ℝ≥0) (x : ℝ≥0 → E) ↦ x t) (P.map fun ω t ↦ X t ω) := by
  have h : IdentDistrib (fun ω t ↦ X t ω) (fun (x : ℝ≥0 → E) (t : ℝ≥0) ↦ x t) P (P.map fun ω t ↦ X t ω) :=
    ⟨(measurable_pi_iff.2 hX).aemeasurable, measurable_id.aemeasurable, Measure.map_id.symm⟩
  exact ⟨isLevyProcess_of_identDistrib h.symm, isLevyProcess_of_identDistrib h⟩

/-- Check of `IsConditionallyLevyProcess`: given the trivial σ-field, it says that `X` is a Lévy
process. -/
theorem isConditionallyLevyProcess_bot_iff {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {X : ℝ≥0 → Ω → E} (hX : ∀ t, Measurable (X t)) :
    IsConditionallyLevyProcess ⊥ X P ↔ IsLevyProcess X P := by
  let φ : Ω → (ℝ≥0 → E) := fun ω t ↦ X t ω
  have hφ : Measurable φ := measurable_pi_iff.2 hX
  constructor
  · intro h
    obtain ⟨κ, hκm, hκL, hlaw⟩ := h.exists_law
    have hΩ : Nonempty Ω := by
      obtain ⟨ω, -⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := P) (s := Set.univ) (by
        rw [measure_univ]
        exact one_ne_zero)
      exact ⟨ω⟩
    let ω₀ : Ω := Classical.choice hΩ
    have hκ_const : ∀ ω, κ ω = κ ω₀ := by
      intro ω
      refine Measure.ext fun B hB ↦ ?_
      let g : Ω → ℝ≥0∞ := fun ω ↦ κ ω B
      have hg : Measurable[⊥] g := (Measure.measurable_coe hB).comp hκm
      have hset : MeasurableSet[⊥] {ω : Ω | g ω = g ω₀} :=
        hg (measurableSet_singleton (g ω₀))
      have hmem : ω₀ ∈ {ω : Ω | g ω = g ω₀} := rfl
      have huniv : {ω : Ω | g ω = g ω₀} = Set.univ := by
        rcases MeasurableSpace.measurableSet_bot_iff.1 hset with h0 | h0
        · rw [h0] at hmem
          simp at hmem
        · exact h0
      have hω : ω ∈ {ω : Ω | g ω = g ω₀} := by rw [huniv]; trivial
      exact hω
    let μ : Measure (ℝ≥0 → E) := κ ω₀
    have hL : IsLevyProcess (fun (t : ℝ≥0) (x : ℝ≥0 → E) ↦ x t) μ := hκL ω₀
    have hμ : IsProbabilityMeasure μ :=
      (hL.hasIndepIncrements 0 (fun _ ↦ (0 : ℝ≥0)) (fun _ _ _ ↦ le_rfl)).isProbabilityMeasure
    have hκeq : κ = fun _ ↦ μ := funext hκ_const
    have hlaw' : HasConditionalLaw ⊥ φ (fun _ ↦ μ) P := by
      simpa [φ, hκeq] using hlaw
    have hHasLaw : HasLaw φ μ P :=
      (Kallenberg.Internal.BrownianCalculus.hasConditionalLaw_bot_iff).1 hlaw'
    rw [isLevyProcess_coordinate_iff hX]
    rw [hHasLaw.map_eq]
    exact hL
  · intro h
    refine ⟨bot_le, ?_⟩
    let μ : Measure (ℝ≥0 → E) := P.map φ
    have hμ : IsProbabilityMeasure μ := inferInstance
    have hL : IsLevyProcess (fun (t : ℝ≥0) (x : ℝ≥0 → E) ↦ x t) μ :=
      (isLevyProcess_coordinate_iff hX).1 h
    refine ⟨fun _ ↦ μ, measurable_const, fun _ ↦ hL, ?_⟩
    have hLaw : HasLaw φ μ P := ProbabilityTheory.hasLaw_map hφ.aemeasurable
    exact (Kallenberg.Internal.BrownianCalculus.hasConditionalLaw_bot_iff).2 hLaw

/-- Check of `IsMixedLevyProcess`: the parameter space `Λ` of the mixture can be any probability
space, in any universe. -/
theorem isMixedLevyProcess_of_kernel {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {Λ : Type*} [MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {κ : Kernel Λ (ℝ≥0 → EuclideanSpace ℝ (Fin d))} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hκ : ∀ a, IsLevyProcess (fun (t : ℝ≥0) (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) ↦ x t) (κ a))
    (hXm : AEMeasurable (fun ω t ↦ X t ω) P) (hX : P.map (fun ω t ↦ X t ω) = Q.bind κ) :
    IsMixedLevyProcess X P := by
  let W := ℝ≥0 → EuclideanSpace ℝ (Fin d)
  let Λ' := {μ : Measure W // IsLevyProcess (fun (t : ℝ≥0) (x : W) ↦ x t) μ}
  let κ' : Kernel Λ' W := ⟨fun μ ↦ (μ : Measure W), measurable_subtype_coe⟩
  let Φ : Λ → Λ' := fun a ↦ ⟨κ a, hκ a⟩
  have hΦ : Measurable Φ := κ.measurable.subtype_mk (h := hκ)
  let Q' : Measure Λ' := Q.map Φ
  have hQ' : IsProbabilityMeasure Q' := inferInstance
  have hbind : Q'.bind κ' = Q.bind κ := by
    change (Q.map Φ).bind κ' = Q.bind κ
    rw [Measure.bind_map (m := Q) (f := Φ) (g := fun μ : Λ' ↦ (κ' μ : Measure W))
      hΦ.aemeasurable (Kernel.aemeasurable κ')]
    rfl
  refine ⟨hXm, Λ', inferInstance, Q', κ', hQ', ?_, ?_⟩
  · intro μ
    exact μ.2
  · rw [hX, hbind]

/-- Check of `IsMixedLevyProcess`: the process `t Z`, with a random slope `Z`, is always a mixed
Lévy process, and it is a Lévy process only if `Z` is almost surely constant. -/
theorem isMixedLevyProcess_mul_and_isLevyProcess_iff {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) :
    IsMixedLevyProcess (fun (t : ℝ≥0) ω ↦ (t : ℝ) * Z ω) P ∧
      (IsLevyProcess (fun (t : ℝ≥0) ω ↦ (t : ℝ) * Z ω) P ↔ ∃ c : ℝ, Z =ᵐ[P] fun _ ↦ c) := by
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ (t : ℝ) * Z ω
  have hXm : Measurable fun ω t ↦ X t ω := by
    refine measurable_pi_iff.2 fun t ↦ ?_
    exact measurable_const.mul hZ
  let path : ℝ → (ℝ≥0 → ℝ) := fun c t ↦ (t : ℝ) * c
  have hpath : Measurable path := by
    refine measurable_pi_iff.2 fun t ↦ ?_
    exact measurable_const.mul measurable_id
  have hκm : Measurable (fun c : ℝ ↦ Measure.dirac (path c)) :=
    Measure.measurable_dirac.comp hpath
  let κ : Kernel ℝ (ℝ≥0 → ℝ) := ⟨fun c ↦ Measure.dirac (path c), hκm⟩
  have hκLevy : ∀ c, IsLevyProcess (fun (t : ℝ≥0) (x : ℝ≥0 → ℝ) ↦ x t) (κ c) := by
    intro c
    have hcongr : ∀ t : ℝ≥0, (fun (y : ℝ≥0 → ℝ) ↦ y t) =ᵐ[Measure.dirac (path c)]
        fun _ ↦ (t : ℝ) * c := by
      intro t
      rw [Filter.EventuallyEq]
      rw [ae_dirac_iff (measurableSet_eq_fun (measurable_pi_apply t) measurable_const)]
    exact (isLevyProcess_congr (P := Measure.dirac (path c)) hcongr).2
      (isLevyProcess_const_mul (Ω := ℝ≥0 → ℝ) c)
  have hQbind : P.map (fun ω t ↦ X t ω) = (P.map Z).bind κ := by
    have hcomp : (fun ω t ↦ X t ω) = path ∘ Z := rfl
    rw [hcomp, ← Measure.map_map hpath hZ]
    change (P.map Z).map path = (P.map Z).bind (fun c ↦ Measure.dirac (path c))
    exact (Measure.bind_dirac_eq_map (P.map Z) hpath).symm
  have hMixed : IsMixedLevyProcess X P := by
    have hQprob : IsProbabilityMeasure (P.map Z) := inferInstance
    refine ⟨hXm.aemeasurable, ℝ, inferInstance, P.map Z, κ, hQprob, hκLevy, hQbind⟩
  refine ⟨hMixed, ?_⟩
  constructor
  · intro hX
    let τ : Fin 3 → ℝ≥0 := fun i ↦ ((i : ℕ) : ℝ≥0)
    have hτ : Monotone τ := by
      intro i j hij
      exact Nat.cast_le.2 (Fin.le_iff_val_le_val.1 hij)
    have hind := hX.hasIndepIncrements 2 τ hτ
    have hpair := hind.indepFun (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
    have hf0 : (fun ω ↦ X (τ (0 : Fin 2).succ) ω - X (τ (0 : Fin 2).castSucc) ω) = Z := by
      funext ω
      simp [X, τ]
    have hf1 : (fun ω ↦ X (τ (1 : Fin 2).succ) ω - X (τ (1 : Fin 2).castSucc) ω) = Z := by
      funext ω
      simp [X, τ]
      ring
    rw [hf0, hf1] at hpair
    exact Kallenberg.Internal.LimitTheorems.exists_ae_eq_const_of_indep hZ hpair (IdentDistrib.refl hZ.aemeasurable) (ae_of_all _ fun _ ↦ rfl)
  · rintro ⟨c, hc⟩
    have hcongr : ∀ t : ℝ≥0, X t =ᵐ[P] fun _ ↦ (t : ℝ) * c := by
      intro t
      filter_upwards [hc] with ω hω
      simp [X, hω]
    exact (isLevyProcess_congr hcongr).2 (isLevyProcess_const_mul c)

end Kallenberg.Internal.Exchangeability
