/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.MotionLaws
public import Kallenberg.ParticleSystems.FlatGeometry
public import Kallenberg.Internal.ParticleSystems.SectionRecurrence
public import Kallenberg.Internal.ParticleSystems.GaussianFrames
public import Kallenberg.Internal.ParticleSystems.FlatShifts
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Auxiliary results: Stationary values along parallel flats

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.StationaryFlats`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology symmDiff Pointwise

namespace Kallenberg.Internal.ParticleSystems

open AffineSubspace Submodule

namespace ParallelValues

variable {d k : ℕ} {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {u : Submodule ℝ (EuclideanSpace ℝ (Fin d))}

/-- The probability that the values of `X` at two flats lie on opposite sides of `C`. -/
noncomputable def cost (P : Measure Ω) (X : Flat (EuclideanSpace ℝ (Fin d)) k → Ω → T) (C : Set T)
    (a b : Flat (EuclideanSpace ℝ (Fin d)) k) : ℝ≥0∞ :=
  P ({ω | X a ω ∈ C} ∆ {ω | X b ω ∈ C})

omit [IsProbabilityMeasure P] in
/-- A shift in `u` leaves the cost invariant, by stationarity of the process. -/
lemma cost_shift {X : Flat (EuclideanSpace ℝ (Fin d)) k → Ω → T}
    (hstat : IsStationaryProcessAlong u X P) {C : Set T} (hC : MeasurableSet C)
    {h : EuclideanSpace ℝ (Fin d)} (hh : h ∈ u) (a b : Flat (EuclideanSpace ℝ (Fin d)) k) :
    cost P X C (h +ᵥ a) (h +ᵥ b) = cost P X C a b := by
  let Φ : (Flat (EuclideanSpace ℝ (Fin d)) k → T) → T × T := fun f => (f a, f b)
  have hΦ : Measurable Φ := (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  have hdist := (hstat h hh).comp hΦ
  let D : Set (T × T) := (C ×ˢ Cᶜ) ∪ (Cᶜ ×ˢ C)
  have hD : MeasurableSet D := (hC.prod hC.compl).union (hC.compl.prod hC)
  have hmem := hdist.measure_mem_eq hD
  have hf : (Φ ∘ fun ω a => X (h +ᵥ a) ω) ⁻¹' D =
      {ω | X (h +ᵥ a) ω ∈ C} ∆ {ω | X (h +ᵥ b) ω ∈ C} := by
    ext ω
    simp [Φ, D, Set.mem_symmDiff, and_comm]
  have hg : (Φ ∘ fun ω a => X a ω) ⁻¹' D =
      {ω | X a ω ∈ C} ∆ {ω | X b ω ∈ C} := by
    ext ω
    simp [Φ, D, Set.mem_symmDiff, and_comm]
  rw [hf, hg] at hmem
  exact hmem

omit [IsProbabilityMeasure P] in
/-- The cost is subadditive along shifts in `u`. -/
lemma cost_add_le {X : Flat (EuclideanSpace ℝ (Fin d)) k → Ω → T}
    (hstat : IsStationaryProcessAlong u X P) {C : Set T} (hC : MeasurableSet C)
    {h₁ h₂ : EuclideanSpace ℝ (Fin d)} (hh₁ : h₁ ∈ u)
    (a : Flat (EuclideanSpace ℝ (Fin d)) k) :
    cost P X C a ((h₁ + h₂) +ᵥ a) ≤
      cost P X C a (h₁ +ᵥ a) + cost P X C a (h₂ +ᵥ a) := by
  rw [add_vadd]
  calc cost P X C a (h₁ +ᵥ (h₂ +ᵥ a))
      ≤ cost P X C a (h₁ +ᵥ a) + cost P X C (h₁ +ᵥ a) (h₁ +ᵥ (h₂ +ᵥ a)) :=
        measure_symmDiff_le _ _ _
    _ = cost P X C a (h₁ +ᵥ a) + cost P X C a (h₂ +ᵥ a) := by
        rw [cost_shift hstat hC hh₁ a (h₂ +ᵥ a)]

omit [IsProbabilityMeasure P] in
/-- An element of `s ⊓ u` fixes `origin s` and therefore has cost at most `2ε` when `s` has cost
at most `ε`. -/
lemma cost_shift_le_of_mem_inf {X : Flat (EuclideanSpace ℝ (Fin d)) k → Ω → T}
    (hstat : IsStationaryProcessAlong u X P) {C : Set T} (hC : MeasurableSet C)
    {ε : ℝ} (hε : 0 < ε) {a : Flat (EuclideanSpace ℝ (Fin d)) k}
    {s : Submodule.Grassmannian (EuclideanSpace ℝ (Fin d)) k}
    (hcost : cost P X C a (FlatShifts.origin s) < ENNReal.ofReal ε)
    {h : EuclideanSpace ℝ (Fin d)} (hh : h ∈ s.toSubmodule ⊓ u) :
    cost P X C a (h +ᵥ a) ≤ ENNReal.ofReal (2 * ε) := by
  have hfix : h +ᵥ FlatShifts.origin s = FlatShifts.origin s := by
    rw [FlatShifts.fix_iff]
    have hdir : (FlatShifts.origin s).direction.toSubmodule = s.toSubmodule :=
      congrArg Subtype.val (FlatShifts.origin_spec s).1
    rw [hdir]
    exact hh.1
  have hshift : cost P X C (h +ᵥ FlatShifts.origin s) (h +ᵥ a) =
      cost P X C (FlatShifts.origin s) a :=
    cost_shift hstat hC hh.2 (FlatShifts.origin s) a
  have h1 : cost P X C (FlatShifts.origin s) (h +ᵥ a) =
      cost P X C a (FlatShifts.origin s) := by
    calc cost P X C (FlatShifts.origin s) (h +ᵥ a)
        = cost P X C (h +ᵥ FlatShifts.origin s) (h +ᵥ a) := by rw [hfix]
      _ = cost P X C (FlatShifts.origin s) a := hshift
      _ = cost P X C a (FlatShifts.origin s) := by simp [cost, symmDiff_comm]
  have hlt : cost P X C a (h +ᵥ a) < ENNReal.ofReal (2 * ε) := by
    calc cost P X C a (h +ᵥ a)
        ≤ cost P X C a (FlatShifts.origin s) +
            cost P X C (FlatShifts.origin s) (h +ᵥ a) :=
          measure_symmDiff_le _ _ _
      _ = cost P X C a (FlatShifts.origin s) + cost P X C a (FlatShifts.origin s) := by rw [h1]
      _ < ENNReal.ofReal ε + ENNReal.ofReal ε := ENNReal.add_lt_add hcost hcost
      _ = ENNReal.ofReal (2 * ε) := by
          rw [← ENNReal.ofReal_add (le_of_lt hε) (le_of_lt hε)]
          congr 1
          ring
  exact hlt.le

/-- If `t` meets `H ≤ u` trivially and `dim H + k = d`, then `t` and `u` span `ℝ^d`. -/
private lemma sup_eq_top_of_disjoint {H : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hu : Module.finrank ℝ u + k = d + 1) (hHle : H ≤ u)
    (hHfin : Module.finrank ℝ H + k = d)
    {t : Submodule.Grassmannian (EuclideanSpace ℝ (Fin d)) k}
    (hdisj : Disjoint t.toSubmodule H) : t.toSubmodule ⊔ u = ⊤ := by
  have hdisj_bot : t.toSubmodule ⊓ H = ⊥ :=
    le_bot_iff.mp (disjoint_iff_inf_le.mp hdisj)
  have hinf : (t.toSubmodule ⊓ u) ⊓ H = ⊥ := by
    calc (t.toSubmodule ⊓ u) ⊓ H = t.toSubmodule ⊓ (u ⊓ H) := by rw [inf_assoc]
      _ = t.toSubmodule ⊓ H := by rw [inf_eq_right.mpr hHle]
      _ = ⊥ := hdisj_bot
  have hrank_inf : Module.finrank ℝ ↥(t.toSubmodule ⊓ u) + Module.finrank ℝ H =
      Module.finrank ℝ ↥((t.toSubmodule ⊓ u) ⊔ H) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (t.toSubmodule ⊓ u) H
    rw [hinf, finrank_bot, add_zero] at h
    exact h.symm
  have hle_u : Module.finrank ℝ ↥((t.toSubmodule ⊓ u) ⊔ H) ≤ Module.finrank ℝ u :=
    Submodule.finrank_mono (sup_le inf_le_right hHle)
  have hfin_inf_le : Module.finrank ℝ ↥(t.toSubmodule ⊓ u) ≤ 1 := by omega
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq t.toSubmodule u
  have ht_fin : Module.finrank ℝ t.toSubmodule = k := t.2
  have htop_le : Module.finrank ℝ ↥(t.toSubmodule ⊔ u) ≤ d := by
    have := Submodule.finrank_le (t.toSubmodule ⊔ u)
    rwa [finrank_euclideanSpace_fin] at this
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_euclideanSpace_fin]
  omega

/-- Every flat of direction `t` is a shift of `origin t` by an element of `u`, whenever `t` and
`u` span `ℝ^d`. -/
private lemma exists_mem_vadd_origin_eq
    {t : Submodule.Grassmannian (EuclideanSpace ℝ (Fin d)) k}
    (ht : t.toSubmodule ⊔ u = ⊤) {a : Flat (EuclideanSpace ℝ (Fin d)) k}
    (ha : a.direction = t) :
    ∃ h ∈ u, a = h +ᵥ FlatShifts.origin t := by
  obtain ⟨y, hy⟩ := a.2.1
  have hmem : y ∈ t.toSubmodule ⊔ u := by rw [ht]; exact Submodule.mem_top
  obtain ⟨yt, hyt, h, hh, hy_eq⟩ := Submodule.mem_sup.mp hmem
  refine ⟨h, hh, ?_⟩
  apply Subtype.ext
  apply AffineSubspace.ext_of_direction_eq
  · have h1 : (h +ᵥ FlatShifts.origin t).direction = (FlatShifts.origin t).direction :=
      (vadd_flat_spec.1 h (FlatShifts.origin t)).1
    have h2 : (FlatShifts.origin t).direction = a.direction := by
      rw [(FlatShifts.origin_spec t).1, ← ha]
    exact (congrArg Subtype.val (h1.trans h2)).symm
  · refine ⟨y, hy, ?_⟩
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ (FlatShifts.origin t).1 :=
      AffineSubspace.self_mem_mk' 0 t.1
    have hyt_dir : yt ∈ (FlatShifts.origin t).1.direction := by
      have hdir : (FlatShifts.origin t).1.direction = t.toSubmodule :=
        congrArg Subtype.val (FlatShifts.origin_spec t).1
      rw [hdir]
      exact hyt
    have hyt_mem : yt ∈ (FlatShifts.origin t).1 := by
      have := AffineSubspace.vadd_mem_of_mem_direction hyt_dir h0
      simpa using this
    have hy_mem : h +ᵥ yt ∈ h +ᵥ (FlatShifts.origin t).1 :=
      AffineSubspace.vadd_mem_pointwise_vadd_iff.mpr hyt_mem
    have hvec : h +ᵥ yt = y := by
      rw [← hy_eq, vadd_eq_add, add_comm]
    rwa [hvec] at hy_mem

/-- For a direction `t` satisfying the recurrence property for `C`, the cost of every shift of
`origin t` by an element of `u` is `0`. -/
private lemma cost_shift_eq_zero {X : Flat (EuclideanSpace ℝ (Fin d)) k → Ω → T}
    (hu : Module.finrank ℝ u + k = d + 1)
    (hstat : IsStationaryProcessAlong u X P) {C : Set T} (hC : MeasurableSet C)
    (t : Submodule.Grassmannian (EuclideanSpace ℝ (Fin d)) k)
    (hrec : ∀ ε : ℝ, 0 < ε →
      0 < (Submodule.Grassmannian.uniformMeasure (EuclideanSpace ℝ (Fin d)) k)
        {s | cost P X C (FlatShifts.origin t) (FlatShifts.origin s) < ENNReal.ofReal ε})
    {h : EuclideanSpace ℝ (Fin d)} (hh : h ∈ u) :
    cost P X C (FlatShifts.origin t) (h +ᵥ FlatShifts.origin t) = 0 := by
  let a₀ := FlatShifts.origin t
  let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun h => cost P X C a₀ (h +ᵥ a₀)
  have hf0 : f 0 = 0 := by
    simp [f, a₀, cost]
  have hbound : ∀ ε : ℝ, 0 < ε → ∀ h ∈ u,
      f h ≤ ENNReal.ofReal (2 * (Module.finrank ℝ u : ℝ) * ε) := by
    intro ε hε
    let good : Set (Submodule ℝ (EuclideanSpace ℝ (Fin d))) :=
      {W | W ≤ u ∧ ∀ h ∈ W, f h ≤ ENNReal.ofReal (2 * (Module.finrank ℝ W : ℝ) * ε)}
    have hbot : (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) ∈ good := by
      refine ⟨bot_le, ?_⟩
      intro h hh
      rw [Submodule.mem_bot] at hh
      subst hh
      rw [hf0]
      simp
    let goodRank : Set ℕ :=
      (fun W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) => Module.finrank ℝ ↥W) '' good
    have hbdd : BddAbove goodRank := by
      refine ⟨d, ?_⟩
      rintro _ ⟨W, -, rfl⟩
      have := Submodule.finrank_le W
      rwa [finrank_euclideanSpace_fin] at this
    have hne : goodRank.Nonempty :=
      ⟨Module.finrank ℝ ↥(⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))), ⊥, hbot, rfl⟩
    obtain ⟨W, hWgood, hWr⟩ := Nat.sSup_mem hne hbdd
    have hWr' : Module.finrank ℝ ↥W = sSup goodRank := hWr
    have hmax : ∀ W' ∈ good, Module.finrank ℝ W' ≤ Module.finrank ℝ W := by
      intro W' hW'
      rw [hWr']
      exact le_csSup hbdd ⟨W', hW', rfl⟩
    have hW_eq : W = u := by
      by_contra hWu
      have hWlt : W < u := lt_of_le_of_ne hWgood.1 hWu
      have hfin_lt : Module.finrank ℝ W < Module.finrank ℝ u :=
        Submodule.finrank_lt_finrank_of_lt hWlt
      have hfinW_le : Module.finrank ℝ W + k ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
        rw [finrank_euclideanSpace_fin]
        omega
      have haeW : ∀ᵐ s ∂(Submodule.Grassmannian.uniformMeasure (EuclideanSpace ℝ (Fin d)) k),
          Disjoint s.toSubmodule W :=
        GaussianFrames.transverse W hfinW_le
      obtain ⟨s, hcosts, hdisjW⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
        (ne_of_gt (hrec ε hε)) (ae_restrict_of_ae haeW)
      let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := W ⊔ (s.toSubmodule ⊓ u)
      have hVle : V ≤ u := sup_le hWgood.1 inf_le_right
      have hinf0 : W ⊓ s.toSubmodule = ⊥ := by
        rw [inf_comm]
        exact le_bot_iff.mp (disjoint_iff_inf_le.mp hdisjW)
      have hVinf : W ⊓ (s.toSubmodule ⊓ u) = ⊥ := by
        rw [← inf_assoc, hinf0, bot_inf_eq]
      have hVfin : Module.finrank ℝ V =
          Module.finrank ℝ W + Module.finrank ℝ ↥(s.toSubmodule ⊓ u) := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq W (s.toSubmodule ⊓ u)
        rw [hVinf, finrank_bot, add_zero] at h
        exact h
      have hsu_ge : 1 ≤ Module.finrank ℝ ↥(s.toSubmodule ⊓ u) := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq s.toSubmodule u
        have hsu_le : Module.finrank ℝ ↥(s.toSubmodule ⊔ u) ≤ d := by
          have := Submodule.finrank_le (s.toSubmodule ⊔ u)
          rwa [finrank_euclideanSpace_fin] at this
        have hsfin : Module.finrank ℝ s.toSubmodule = k := s.2
        omega
      have hVgood : V ∈ good := by
        refine ⟨hVle, ?_⟩
        intro h hhV
        obtain ⟨w, hwW, v, hv, rfl⟩ := Submodule.mem_sup.mp hhV
        have hsub : f (w + v) ≤ f w + f v :=
          cost_add_le hstat hC (hWgood.1 hwW) a₀
        have hwbound : f w ≤ ENNReal.ofReal (2 * (Module.finrank ℝ W : ℝ) * ε) :=
          hWgood.2 w hwW
        have hvbound : f v ≤ ENNReal.ofReal (2 * ε) :=
          cost_shift_le_of_mem_inf hstat hC hε hcosts hv
        calc f (w + v)
            ≤ f w + f v := hsub
          _ ≤ ENNReal.ofReal (2 * (Module.finrank ℝ W : ℝ) * ε) + ENNReal.ofReal (2 * ε) :=
              add_le_add hwbound hvbound
          _ = ENNReal.ofReal (2 * (Module.finrank ℝ W : ℝ) * ε + 2 * ε) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          _ ≤ ENNReal.ofReal (2 * (Module.finrank ℝ V : ℝ) * ε) := by
              apply ENNReal.ofReal_le_ofReal
              have hVgt : Module.finrank ℝ W + 1 ≤ Module.finrank ℝ V := by omega
              have hVgt' : (Module.finrank ℝ W : ℝ) + 1 ≤ (Module.finrank ℝ V : ℝ) := by
                exact_mod_cast hVgt
              nlinarith [hε]
      have hVgt : Module.finrank ℝ W < Module.finrank ℝ V := by omega
      exact absurd (hmax V hVgood) (not_le_of_gt hVgt)
    intro h hh
    have hhW : h ∈ W := by rw [hW_eq]; exact hh
    have hb := hWgood.2 h hhW
    rw [hW_eq] at hb
    exact hb
  have hp : ∀ δ : ℝ, 0 < δ → f h ≤ ENNReal.ofReal δ := by
    intro δ hδ
    have hpos : 0 < (2 * (Module.finrank ℝ u : ℝ) + 2) := by positivity
    have hδ' : 0 < δ / (2 * (Module.finrank ℝ u : ℝ) + 2) := div_pos hδ hpos
    have h1 := hbound (δ / (2 * (Module.finrank ℝ u : ℝ) + 2)) hδ' h hh
    have hle : 2 * (Module.finrank ℝ u : ℝ) * (δ / (2 * (Module.finrank ℝ u : ℝ) + 2)) ≤ δ := by
      rw [mul_div_assoc']
      rw [div_le_iff₀ hpos]
      nlinarith [hδ]
    exact h1.trans (ENNReal.ofReal_le_ofReal hle)
  have hfin : f h ≠ ∞ := by
    have hltop : f h ≤ P Set.univ := measure_mono (Set.subset_univ _)
    rw [measure_univ] at hltop
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hltop
  have hreal : ENNReal.toReal (f h) ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have h1 := hp δ hδ
    have h2 : ENNReal.toReal (f h) ≤ δ := by
      have := ENNReal.toReal_mono (ENNReal.ofReal_ne_top (r := δ)) h1
      rwa [ENNReal.toReal_ofReal hδ.le] at this
    linarith
  have hzero : ENNReal.toReal (f h) = 0 := le_antisymm hreal (by positivity)
  rcases (ENNReal.toReal_eq_zero_iff (f h)).mp hzero with h0 | htop
  · exact h0
  · exact absurd htop hfin

end ParallelValues

section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d k : ℕ}
variable {u : Submodule ℝ (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Lemma 30.19. Let `u` be a linear subspace of `ℝ^d` with `dim u + k = d + 1`,
and let `X` be a `u`-stationary process on the space of the `k`-flats of `ℝ^d`, jointly measurable
in the flat and `ω`. For `λ_k`-almost every direction `t` and every pair of flats `a`, `b` of
direction `t`, one has `X_a = X_b` almost surely. The null event may depend on `a` and `b`. The
values lie in a measurable space where countably many measurable sets separate points, such as `ℝ`
or `[0, ∞]`. It is not needed that `k < d`, since there is at most one `k`-flat when `k ≥ d`. -/
theorem ae_forall_ae_eq_of_isStationaryProcessAlong (hu : Module.finrank ℝ u + k = d + 1) {T : Type*} [MeasurableSpace T]
    [MeasurableSpace.CountablySeparated T] {X : Flat (EuclideanSpace ℝ (Fin d)) k → Ω → T}
    (hX : Measurable fun p : Flat (EuclideanSpace ℝ (Fin d)) k × Ω ↦ X p.1 p.2) (hstat : IsStationaryProcessAlong u X P) :
    ∀ᵐ t ∂(Submodule.Grassmannian.uniformMeasure (EuclideanSpace ℝ (Fin d)) k), ∀ a b : Flat (EuclideanSpace ℝ (Fin d)) k,
      a.direction = t → b.direction = t → X a =ᵐ[P] X b := by
  by_cases hk : k ≤ d
  · have hfin_u_le : Module.finrank ℝ u ≤ d := by
      have := Submodule.finrank_le u
      rwa [finrank_euclideanSpace_fin] at this
    have hle : d - k ≤ Module.finrank ℝ u := by omega
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := ℝ) (M := u) (n := d - k) hle
    have hv' : LinearIndependent ℝ (u.subtype ∘ v) :=
      hv.map' u.subtype (Submodule.ker_subtype u)
    let H : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.span ℝ (Set.range (u.subtype ∘ v))
    have hHle : H ≤ u := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (v i).2
    have hHfin : Module.finrank ℝ H = d - k := by
      rw [finrank_span_eq_card hv']
      simp
    have hHk : Module.finrank ℝ H + k = d := by omega
    have htrans : ∀ᵐ t ∂(Submodule.Grassmannian.uniformMeasure (EuclideanSpace ℝ (Fin d)) k),
        t.toSubmodule ⊔ u = ⊤ := by
      have hHk_le : Module.finrank ℝ H + k ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
        rw [finrank_euclideanSpace_fin]; omega
      filter_upwards [GaussianFrames.transverse H hHk_le] with t ht
      exact ParallelValues.sup_eq_top_of_disjoint hu hHle hHk ht
    obtain ⟨𝒞, h𝒞meas, h𝒞sep⟩ :=
      exists_seq_separating T (MeasurableSet.empty : MeasurableSet (∅ : Set T)) Set.univ
    let A : ℕ → Set (Submodule.Grassmannian (EuclideanSpace ℝ (Fin d)) k × Ω) :=
      fun n => {p | X (FlatShifts.origin p.1) p.2 ∈ 𝒞 n}
    have hA : ∀ n, MeasurableSet (A n) := by
      intro n
      have hmeas_orig : Measurable fun p : Submodule.Grassmannian (EuclideanSpace ℝ (Fin d)) k × Ω =>
          (FlatShifts.origin p.1, p.2) :=
        (FlatShifts.continuous_origin.measurable.comp measurable_fst).prodMk measurable_snd
      have hset : MeasurableSet {q : Flat (EuclideanSpace ℝ (Fin d)) k × Ω | X q.1 q.2 ∈ 𝒞 n} :=
        hX (h𝒞meas n)
      exact hset.preimage hmeas_orig
    have hrecAll : ∀ᵐ t ∂(Submodule.Grassmannian.uniformMeasure (EuclideanSpace ℝ (Fin d)) k),
        ∀ C : ℕ, ∀ ε : ℝ, 0 < ε →
          0 < (Submodule.Grassmannian.uniformMeasure (EuclideanSpace ℝ (Fin d)) k)
            {s | ParallelValues.cost P X (𝒞 C) (FlatShifts.origin t) (FlatShifts.origin s) <
              ENNReal.ofReal ε} := by
      refine ae_all_iff.mpr fun C => ?_
      have hrecC := SectionRecurrence.recurrent (P := P)
        (Submodule.Grassmannian.uniformMeasure (EuclideanSpace ℝ (Fin d)) k) (hA C)
      filter_upwards [hrecC] with t ht ε hε
      convert ht ε hε using 2
      ext s
      rfl
    filter_upwards [htrans, hrecAll] with t ht hrec
    have hshift_eq_zero : ∀ h ∈ u,
        X (FlatShifts.origin t) =ᵐ[P] X (h +ᵥ FlatShifts.origin t) := by
      intro h hh
      have hcost0 : ∀ C : ℕ,
          ParallelValues.cost P X (𝒞 C) (FlatShifts.origin t) (h +ᵥ FlatShifts.origin t) = 0 := by
        intro C
        exact ParallelValues.cost_shift_eq_zero hu hstat (h𝒞meas C) t (hrec C) hh
      have hli : ∀ C : ℕ, ∀ᵐ ω ∂P,
          (X (FlatShifts.origin t) ω ∈ 𝒞 C ↔ X (h +ᵥ FlatShifts.origin t) ω ∈ 𝒞 C) := by
        intro C
        rw [ae_iff]
        have hset : {ω | ¬ (X (FlatShifts.origin t) ω ∈ 𝒞 C ↔
              X (h +ᵥ FlatShifts.origin t) ω ∈ 𝒞 C)} =
            {ω | X (FlatShifts.origin t) ω ∈ 𝒞 C} ∆
              {ω | X (h +ᵥ FlatShifts.origin t) ω ∈ 𝒞 C} := by
          ext ω
          by_cases h1 : X (FlatShifts.origin t) ω ∈ 𝒞 C <;>
            by_cases h2 : X (h +ᵥ FlatShifts.origin t) ω ∈ 𝒞 C <;>
            simp [Set.mem_symmDiff, h1, h2]
        rw [hset]
        exact hcost0 C
      have hall := ae_all_iff.mpr hli
      filter_upwards [hall] with ω hω
      exact h𝒞sep _ (Set.mem_univ _) _ (Set.mem_univ _) fun n => hω n
    intro a b ha hb
    obtain ⟨ha₁, hha₁, haeq⟩ := ParallelValues.exists_mem_vadd_origin_eq ht ha
    obtain ⟨hb₁, hhb₁, hbeq⟩ := ParallelValues.exists_mem_vadd_origin_eq ht hb
    have hae_a : X a =ᵐ[P] X (ha₁ +ᵥ FlatShifts.origin t) := by rw [haeq]
    have hae_b : X b =ᵐ[P] X (hb₁ +ᵥ FlatShifts.origin t) := by rw [hbeq]
    have h1 : X (FlatShifts.origin t) =ᵐ[P] X (ha₁ +ᵥ FlatShifts.origin t) :=
      hshift_eq_zero ha₁ hha₁
    have h2 : X (FlatShifts.origin t) =ᵐ[P] X (hb₁ +ᵥ FlatShifts.origin t) :=
      hshift_eq_zero hb₁ hhb₁
    exact hae_a.trans (h1.symm.trans (h2.trans hae_b.symm))
  · refine Filter.Eventually.of_forall fun t a b _ _ => ?_
    exfalso
    have h1 : Module.finrank ℝ a.direction.toSubmodule = k := a.direction.2
    have h2 : Module.finrank ℝ a.direction.toSubmodule ≤ d := by
      have := Submodule.finrank_le a.direction.toSubmodule
      rwa [finrank_euclideanSpace_fin] at this
    omega

end

end Kallenberg.Internal.ParticleSystems
