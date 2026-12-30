/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Internal.Feller.SmoothCompactSupport
public import Kallenberg.Internal.Feller.TaylorPolynomial
public import Kallenberg.Internal.Feller.MaximumPrinciple
public import Kallenberg.Internal.Feller.LocalOperatorChecks

/-! # Auxiliary results ([kallenberg2021], 17.24: the local maximum principle and the elliptic form)

Lemmas for the proofs of the statements of `Kallenberg.Feller.Diffusion`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty ContDiff

namespace Kallenberg.Internal.Feller

/-- [kallenberg2021], before Theorem 17.24, the local positive-maximum principle: let the generator
`A` of a Feller semigroup on `ℝ^d` be local on `Ĉ^∞`, with `Ĉ^∞` in its domain. If `f ∈ Ĉ^∞` has a
local maximum at `x`, with `f(x) ≥ 0`, then `A f(x) ≤ 0`. -/
theorem generator_apply_nonpos_of_isLocalMax {d : ℕ}
    {T : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ)}
    (hT : IsFellerSemigroup T)
    (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ (semigroupGenerator T).domain)
    (hloc : (semigroupGenerator T).IsLocalOnSmooth)
    (f : smoothCompactSupport (EuclideanSpace ℝ (Fin d)))
    {x : EuclideanSpace ℝ (Fin d)} (hmax : IsLocalMax f.1 x) (hx : 0 ≤ f.1 x) :
    semigroupGenerator T ⟨f, hD f.2⟩ x ≤ 0 := by
  obtain ⟨V, hVsub, hVopen, hxV⟩ := mem_nhds_iff.mp hmax
  obtain ⟨χ, hχ_smooth, hχ_cs, hχ_nonneg, hχ_le_one, hχ_supp, hχ_one⟩ :=
    exists_smooth_bump_subset (E := EuclideanSpace ℝ (Fin d)) hVopen hxV
  let g : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) :=
    mulSmooth f χ hχ_smooth
  have hg_eq : g.1 =ᶠ[𝓝 x] f.1 := by
    filter_upwards [hχ_one] with y hy
    simp [g, mulSmooth, smoothCompactSupportOfContDiff, hy]
  have hχx : χ x = 1 := hχ_one.self_of_nhds
  have hgx : g.1 x = f.1 x := by
    simp [g, mulSmooth, smoothCompactSupportOfContDiff, hχx]
  have hgle : ∀ y, g.1 y ≤ g.1 x := by
    intro y
    rw [hgx]
    by_cases hyV : y ∈ V
    · have hfy : f.1 y ≤ f.1 x := hVsub hyV
      by_cases hsign : 0 ≤ f.1 y
      · calc g.1 y = f.1 y * χ y := rfl
          _ ≤ f.1 y * 1 := by gcongr; exact hχ_le_one y
          _ = f.1 y := mul_one _
          _ ≤ f.1 x := hfy
      · have hneg : f.1 y ≤ 0 := le_of_not_ge hsign
        calc g.1 y = f.1 y * χ y := rfl
          _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg (hχ_nonneg y)
          _ ≤ f.1 x := hx
    · have hy_supp : y ∉ tsupport χ := fun h => hyV (hχ_supp h)
      have hy0 : χ y = 0 := by
        by_contra hne
        exact hy_supp (subset_tsupport χ (Function.mem_support.mpr hne))
      calc g.1 y = f.1 y * χ y := rfl
        _ = 0 := by rw [hy0, mul_zero]
        _ ≤ f.1 x := hx
  have hPMP := positiveMaximumPrinciple_semigroupGenerator hT ⟨g, hD g.2⟩ x (by rw [hgx]; exact hx) hgle
  have hloc_eq : semigroupGenerator T ⟨f, hD f.2⟩ x = semigroupGenerator T ⟨g, hD g.2⟩ x :=
    (isLocalOnSmooth_iff hD).mp hloc f g x hg_eq.symm
  rw [hloc_eq]
  exact hPMP

/-- Restrict a linear partial operator on `C₀(E)` containing `Ĉ^∞` in its domain to `Ĉ^∞`. -/
private noncomputable def restrictedGenerator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)) (hD : smoothCompactSupport E ≤ A.domain) :
    smoothCompactSupport E →ₗ[ℝ] C₀(E, ℝ) where
  toFun f := A ⟨f, hD f.2⟩
  map_add' f g := by
    have hfg : (⟨((f + g : smoothCompactSupport E) : C₀(E, ℝ)), hD (f + g).2⟩ : A.domain) =
        (⟨(f : C₀(E, ℝ)), hD f.2⟩ : A.domain) + (⟨(g : C₀(E, ℝ)), hD g.2⟩ : A.domain) := by
      apply Subtype.ext
      simp
    rw [hfg, LinearPMap.map_add]
  map_smul' c f := by
    have hcf : (⟨((c • f : smoothCompactSupport E) : C₀(E, ℝ)), hD (c • f).2⟩ : A.domain) =
        c • (⟨(f : C₀(E, ℝ)), hD f.2⟩ : A.domain) := by
      apply Subtype.ext
      simp
    rw [hcf, LinearPMap.map_smul]
    simp

private noncomputable def localGeneratorValue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)) (hD : smoothCompactSupport E ≤ A.domain)
    (cut : ℕ → smoothCompactSupport E) (p : E → ℝ) (hp : ContDiff ℝ ∞ p) (x : E) : ℝ :=
  restrictedGenerator A hD (mulSmooth (cut (Nat.floor ‖x‖ + 1)) p hp) x

private lemma localGeneratorValue_eq_mulSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)) (hD : smoothCompactSupport E ≤ A.domain)
    (hloc : A.IsLocalOnSmooth) {cut : ℕ → smoothCompactSupport E}
    (hcut : ∀ n : ℕ, ∀ x : E, ‖x‖ < (n : ℝ) → (cut n).1 =ᶠ[𝓝 x] 1)
    (p : E → ℝ) (hp : ContDiff ℝ ∞ p) {x : E} {χ : smoothCompactSupport E}
    (hχ : χ.1 =ᶠ[𝓝 x] 1) :
    localGeneratorValue A hD cut p hp x = restrictedGenerator A hD (mulSmooth χ p hp) x := by
  have hcutn : (cut (Nat.floor ‖x‖ + 1)).1 =ᶠ[𝓝 x] 1 :=
    hcut _ x (by
      push_cast
      exact Nat.lt_floor_add_one ‖x‖)
  have hfg : ∀ᶠ y in 𝓝 x,
      (mulSmooth (cut (Nat.floor ‖x‖ + 1)) p hp).1 y = (mulSmooth χ p hp).1 y := by
    filter_upwards [hcutn, hχ] with y hy1 hy2
    simp [mulSmooth, smoothCompactSupportOfContDiff, hy1, hy2]
  have hloc_eq := (isLocalOnSmooth_iff hD).mp hloc
    (mulSmooth (cut (Nat.floor ‖x‖ + 1)) p hp) (mulSmooth χ p hp) x hfg
  simpa [localGeneratorValue, restrictedGenerator] using hloc_eq

private lemma continuous_localGeneratorValue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)) (hD : smoothCompactSupport E ≤ A.domain)
    (hloc : A.IsLocalOnSmooth) {cut : ℕ → smoothCompactSupport E}
    (hcut : ∀ n : ℕ, ∀ x : E, ‖x‖ < (n : ℝ) → (cut n).1 =ᶠ[𝓝 x] 1)
    (p : E → ℝ) (hp : ContDiff ℝ ∞ p) :
    Continuous (localGeneratorValue A hD cut p hp) := by
  rw [continuous_iff_continuousAt]
  intro x
  let n : ℕ := Nat.floor ‖x‖ + 1
  have hxn : ‖x‖ < (n : ℝ) := by simpa [n] using Nat.lt_floor_add_one ‖x‖
  let ρ : ℝ := (n : ℝ) - ‖x‖
  have hρ : 0 < ρ := sub_pos.mpr hxn
  have hev : ∀ᶠ y in 𝓝 x, ‖y‖ < (n : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds x hρ] with y hy
    have hdist : dist y x < ρ := by simpa using hy
    rw [dist_eq_norm] at hdist
    have h1 : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
      have := norm_add_le (y - x) x
      simpa [sub_add_cancel] using this
    linarith
  have hfixed_cont : Continuous (fun y : E =>
      restrictedGenerator A hD (mulSmooth (cut n) p hp) y) :=
    (restrictedGenerator A hD (mulSmooth (cut n) p hp)).continuous
  refine hfixed_cont.continuousAt.congr ?_
  filter_upwards [hev] with y hy
  exact (localGeneratorValue_eq_mulSmooth A hD hloc hcut p hp (x := y) (χ := cut n)
    (hcut n y hy)).symm

private lemma contDiff_coord {d : ℕ} (i : Fin d) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) => y i) := by
  simpa using (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private noncomputable def localCoeffC {d : ℕ}
    (A : C₀(EuclideanSpace ℝ (Fin d), ℝ) →ₗ.[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ))
    (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ A.domain)
    (cut : ℕ → smoothCompactSupport (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -localGeneratorValue A hD cut (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) contDiff_const x

private noncomputable def localCoeffB {d : ℕ}
    (A : C₀(EuclideanSpace ℝ (Fin d), ℝ) →ₗ.[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ))
    (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ A.domain)
    (cut : ℕ → smoothCompactSupport (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℝ :=
  localGeneratorValue A hD cut (fun y : EuclideanSpace ℝ (Fin d) => y i) (contDiff_coord i) x -
    x i * localGeneratorValue A hD cut (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ))
      contDiff_const x

private noncomputable def localCoeffA {d : ℕ}
    (A : C₀(EuclideanSpace ℝ (Fin d), ℝ) →ₗ.[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ))
    (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ A.domain)
    (cut : ℕ → smoothCompactSupport (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) : ℝ :=
  localGeneratorValue A hD cut (fun y : EuclideanSpace ℝ (Fin d) => y i * y j)
      ((contDiff_coord i).mul (contDiff_coord j)) x -
    x i * localGeneratorValue A hD cut (fun y : EuclideanSpace ℝ (Fin d) => y j)
      (contDiff_coord j) x -
    x j * localGeneratorValue A hD cut (fun y : EuclideanSpace ℝ (Fin d) => y i)
      (contDiff_coord i) x +
    x i * x j * localGeneratorValue A hD cut (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ))
      contDiff_const x

private lemma continuous_localCoeffC {d : ℕ}
    (A : C₀(EuclideanSpace ℝ (Fin d), ℝ) →ₗ.[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ))
    (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ A.domain)
    (hloc : A.IsLocalOnSmooth) {cut : ℕ → smoothCompactSupport (EuclideanSpace ℝ (Fin d))}
    (hcut : ∀ n : ℕ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ < (n : ℝ) → (cut n).1 =ᶠ[𝓝 x] 1) :
    Continuous (localCoeffC A hD cut) := by
  unfold localCoeffC
  exact (continuous_localGeneratorValue A hD hloc hcut _ contDiff_const).neg

private lemma continuous_localCoeffB {d : ℕ}
    (A : C₀(EuclideanSpace ℝ (Fin d), ℝ) →ₗ.[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ))
    (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ A.domain)
    (hloc : A.IsLocalOnSmooth) {cut : ℕ → smoothCompactSupport (EuclideanSpace ℝ (Fin d))}
    (hcut : ∀ n : ℕ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ < (n : ℝ) → (cut n).1 =ᶠ[𝓝 x] 1)
    (i : Fin d) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) => localCoeffB A hD cut x i) := by
  unfold localCoeffB
  have hLi : Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
      localGeneratorValue A hD cut (fun y : EuclideanSpace ℝ (Fin d) => y i)
        (contDiff_coord i) x) :=
    continuous_localGeneratorValue A hD hloc hcut _ (contDiff_coord i)
  have hL1 : Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
      localGeneratorValue A hD cut (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ))
        contDiff_const x) :=
    continuous_localGeneratorValue A hD hloc hcut _ contDiff_const
  exact hLi.sub ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul hL1)

private lemma continuous_localCoeffA {d : ℕ}
    (A : C₀(EuclideanSpace ℝ (Fin d), ℝ) →ₗ.[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ))
    (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ A.domain)
    (hloc : A.IsLocalOnSmooth) {cut : ℕ → smoothCompactSupport (EuclideanSpace ℝ (Fin d))}
    (hcut : ∀ n : ℕ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ < (n : ℝ) → (cut n).1 =ᶠ[𝓝 x] 1)
    (i j : Fin d) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) => localCoeffA A hD cut x i j) := by
  unfold localCoeffA
  have hLij : Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
      localGeneratorValue A hD cut (fun y : EuclideanSpace ℝ (Fin d) => y i * y j)
        ((contDiff_coord i).mul (contDiff_coord j)) x) :=
    continuous_localGeneratorValue A hD hloc hcut _ ((contDiff_coord i).mul (contDiff_coord j))
  have hLj : Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
      localGeneratorValue A hD cut (fun y : EuclideanSpace ℝ (Fin d) => y j)
        (contDiff_coord j) x) :=
    continuous_localGeneratorValue A hD hloc hcut _ (contDiff_coord j)
  have hLi : Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
      localGeneratorValue A hD cut (fun y : EuclideanSpace ℝ (Fin d) => y i)
        (contDiff_coord i) x) :=
    continuous_localGeneratorValue A hD hloc hcut _ (contDiff_coord i)
  have hL1 : Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
      localGeneratorValue A hD cut (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ))
        contDiff_const x) :=
    continuous_localGeneratorValue A hD hloc hcut _ contDiff_const
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin d) => x i *
      localGeneratorValue A hD cut (fun y : EuclideanSpace ℝ (Fin d) => y j)
        (contDiff_coord j) x) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul hLj
  have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin d) => x j *
      localGeneratorValue A hD cut (fun y : EuclideanSpace ℝ (Fin d) => y i)
        (contDiff_coord i) x) := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.mul hLi
  have h3 : Continuous (fun x : EuclideanSpace ℝ (Fin d) => x i * x j *
      localGeneratorValue A hD cut (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ))
        contDiff_const x) := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).mul hL1
  exact ((hLij.sub h1).sub h2).add h3

private def evalAddMonoidHom {E : Type*} [TopologicalSpace E] (x : E) :
    C₀(E, ℝ) →+ ℝ where
  toFun g := g x
  map_zero' := rfl
  map_add' f g := by
    simp

private lemma eval_sum_univ {E : Type*} [TopologicalSpace E] {ι : Type*} [Fintype ι] (x : E)
    (f : ι → C₀(E, ℝ)) :
    (∑ i, f i) x = ∑ i, f i x := by
  change (Finset.univ.sum f) x = Finset.univ.sum (fun i => f i x)
  exact map_sum (evalAddMonoidHom x) f Finset.univ

private lemma mulSmooth_quadratic_combination {d : ℕ}
    (χ : smoothCompactSupport (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    mulSmooth χ (fun y : EuclideanSpace ℝ (Fin d) => y i * y j)
        ((contDiff_coord i).mul (contDiff_coord j)) -
      x i • mulSmooth χ (fun y : EuclideanSpace ℝ (Fin d) => y j) (contDiff_coord j) -
      x j • mulSmooth χ (fun y : EuclideanSpace ℝ (Fin d) => y i) (contDiff_coord i) +
      (x i * x j) • mulSmooth χ (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) contDiff_const =
    mulSmooth χ (fun y : EuclideanSpace ℝ (Fin d) => (y i - x i) * (y j - x j))
      (((contDiff_coord i).sub contDiff_const).mul ((contDiff_coord j).sub contDiff_const)) := by
  apply Subtype.ext
  ext y
  simp [mulSmooth, smoothCompactSupportOfContDiff]
  ring

private lemma localCoeffC_eq_apply {d : ℕ}
    (A : C₀(EuclideanSpace ℝ (Fin d), ℝ) →ₗ.[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ))
    (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ A.domain)
    (hloc : A.IsLocalOnSmooth) {cut : ℕ → smoothCompactSupport (EuclideanSpace ℝ (Fin d))}
    (hcut : ∀ n : ℕ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ < (n : ℝ) → (cut n).1 =ᶠ[𝓝 x] 1)
    {x : EuclideanSpace ℝ (Fin d)} {χ : smoothCompactSupport (EuclideanSpace ℝ (Fin d))}
    (hχ : χ.1 =ᶠ[𝓝 x] 1) :
    localCoeffC A hD cut x = -restrictedGenerator A hD χ x := by
  unfold localCoeffC
  have h1 := localGeneratorValue_eq_mulSmooth A hD hloc hcut
    (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) contDiff_const hχ
  rw [h1, mulSmooth_one]

private lemma localCoeffB_eq_apply {d : ℕ}
    (A : C₀(EuclideanSpace ℝ (Fin d), ℝ) →ₗ.[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ))
    (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ A.domain)
    (hloc : A.IsLocalOnSmooth) {cut : ℕ → smoothCompactSupport (EuclideanSpace ℝ (Fin d))}
    (hcut : ∀ n : ℕ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ < (n : ℝ) → (cut n).1 =ᶠ[𝓝 x] 1)
    (i : Fin d) {x : EuclideanSpace ℝ (Fin d)}
    {χ : smoothCompactSupport (EuclideanSpace ℝ (Fin d))} (hχ : χ.1 =ᶠ[𝓝 x] 1) :
    localCoeffB A hD cut x i =
      restrictedGenerator A hD
        (mulSmooth χ (fun y : EuclideanSpace ℝ (Fin d) => y i - x i)
          ((contDiff_coord i).sub contDiff_const)) x := by
  unfold localCoeffB
  have hLi := localGeneratorValue_eq_mulSmooth A hD hloc hcut
    (fun y : EuclideanSpace ℝ (Fin d) => y i) (contDiff_coord i) hχ
  have hL1 := localGeneratorValue_eq_mulSmooth A hD hloc hcut
    (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) contDiff_const hχ
  rw [hLi, hL1, mulSmooth_one]
  let R := restrictedGenerator A hD
  let ui := mulSmooth χ (fun y : EuclideanSpace ℝ (Fin d) => y i) (contDiff_coord i)
  let w := mulSmooth χ (fun y : EuclideanSpace ℝ (Fin d) => y i - x i)
    ((contDiff_coord i).sub contDiff_const)
  have hcomb : ui - (x i) • χ = w := by
    have h := mulSmooth_sub_smul χ (fun y : EuclideanSpace ℝ (Fin d) => y i)
      (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) (contDiff_coord i) contDiff_const (x i)
    rw [mulSmooth_one] at h
    simpa [ui, w] using h
  calc R ui x - x i * R χ x
      = (R (ui - (x i) • χ)) x := by
        rw [map_sub, map_smul]
        simp
    _ = R w x := by rw [hcomb]

private lemma localCoeffA_eq_apply {d : ℕ}
    (A : C₀(EuclideanSpace ℝ (Fin d), ℝ) →ₗ.[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ))
    (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ A.domain)
    (hloc : A.IsLocalOnSmooth) {cut : ℕ → smoothCompactSupport (EuclideanSpace ℝ (Fin d))}
    (hcut : ∀ n : ℕ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ < (n : ℝ) → (cut n).1 =ᶠ[𝓝 x] 1)
    (i j : Fin d) {x : EuclideanSpace ℝ (Fin d)}
    {χ : smoothCompactSupport (EuclideanSpace ℝ (Fin d))} (hχ : χ.1 =ᶠ[𝓝 x] 1) :
    localCoeffA A hD cut x i j =
      restrictedGenerator A hD
        (mulSmooth χ (fun y : EuclideanSpace ℝ (Fin d) => (y i - x i) * (y j - x j))
          (((contDiff_coord i).sub contDiff_const).mul ((contDiff_coord j).sub contDiff_const))) x := by
  unfold localCoeffA
  have hLij := localGeneratorValue_eq_mulSmooth A hD hloc hcut
    (fun y : EuclideanSpace ℝ (Fin d) => y i * y j)
    ((contDiff_coord i).mul (contDiff_coord j)) hχ
  have hLj := localGeneratorValue_eq_mulSmooth A hD hloc hcut
    (fun y : EuclideanSpace ℝ (Fin d) => y j) (contDiff_coord j) hχ
  have hLi := localGeneratorValue_eq_mulSmooth A hD hloc hcut
    (fun y : EuclideanSpace ℝ (Fin d) => y i) (contDiff_coord i) hχ
  have hL1 := localGeneratorValue_eq_mulSmooth A hD hloc hcut
    (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) contDiff_const hχ
  rw [hLij, hLj, hLi, hL1, mulSmooth_one]
  let R := restrictedGenerator A hD
  let uij := mulSmooth χ (fun y : EuclideanSpace ℝ (Fin d) => y i * y j)
    ((contDiff_coord i).mul (contDiff_coord j))
  let uj := mulSmooth χ (fun y : EuclideanSpace ℝ (Fin d) => y j) (contDiff_coord j)
  let ui := mulSmooth χ (fun y : EuclideanSpace ℝ (Fin d) => y i) (contDiff_coord i)
  let w := mulSmooth χ (fun y : EuclideanSpace ℝ (Fin d) => (y i - x i) * (y j - x j))
    (((contDiff_coord i).sub contDiff_const).mul ((contDiff_coord j).sub contDiff_const))
  have hcomb : uij - (x i) • uj - (x j) • ui + (x i * x j) • χ = w := by
    have h := mulSmooth_quadratic_combination χ x i j
    rw [mulSmooth_one] at h
    simpa [uij, uj, ui, w] using h
  calc R uij x - x i * R uj x - x j * R ui x + x i * x j * R χ x
      = (R (uij - (x i) • uj - (x j) • ui + (x i * x j) • χ)) x := by
        simp [map_sub, map_add, map_smul]
    _ = R w x := by rw [hcomb]

private lemma localCoeffC_nonneg {d : ℕ}
    {T : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ)}
    (hT : IsFellerSemigroup T)
    (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ (semigroupGenerator T).domain)
    (hloc : (semigroupGenerator T).IsLocalOnSmooth)
    {cut : ℕ → smoothCompactSupport (EuclideanSpace ℝ (Fin d))}
    (hcut : ∀ n : ℕ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ < (n : ℝ) → (cut n).1 =ᶠ[𝓝 x] 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ localCoeffC (semigroupGenerator T) hD cut x := by
  obtain ⟨χ, hnonneg, hle, hχ1⟩ := exists_smoothCompactSupport_bump x
  have hCeq := localCoeffC_eq_apply (semigroupGenerator T) hD hloc hcut hχ1
  have hχx : χ.1 x = 1 := by simpa using hχ1.self_of_nhds
  have hmax : IsLocalMax χ.1 x := by
    filter_upwards [hχ1] with y hy
    rw [hχx]
    simpa using hy.le
  have hPMP := generator_apply_nonpos_of_isLocalMax hT hD hloc χ hmax (by rw [hχx]; norm_num)
  rw [hCeq]
  simp only [neg_nonneg]
  exact hPMP

private lemma localCoeffA_symm {d : ℕ}
    (A : C₀(EuclideanSpace ℝ (Fin d), ℝ) →ₗ.[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ))
    (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ A.domain)
    (hloc : A.IsLocalOnSmooth) {cut : ℕ → smoothCompactSupport (EuclideanSpace ℝ (Fin d))}
    (hcut : ∀ n : ℕ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ < (n : ℝ) → (cut n).1 =ᶠ[𝓝 x] 1)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    localCoeffA A hD cut x i j = localCoeffA A hD cut x j i := by
  obtain ⟨χ, _hnonneg, _hle, hχ1⟩ := exists_smoothCompactSupport_bump x
  rw [localCoeffA_eq_apply A hD hloc hcut i j hχ1,
      localCoeffA_eq_apply A hD hloc hcut j i hχ1]
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) => (y i - x i) * (y j - x j)) =
      fun y : EuclideanSpace ℝ (Fin d) => (y j - x j) * (y i - x i) := by
    funext y
    ring
  rw [mulSmooth_congr χ
    (((contDiff_coord i).sub contDiff_const).mul ((contDiff_coord j).sub contDiff_const))
    (((contDiff_coord j).sub contDiff_const).mul ((contDiff_coord i).sub contDiff_const)) hfun]

private noncomputable def coordLinearForm {d : ℕ} (u : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, u i * (y i - x i)

private lemma contDiff_coordLinearForm {d : ℕ} (u : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ∞ (coordLinearForm u x) := by
  unfold coordLinearForm
  exact ContDiff.sum fun i _ => contDiff_const.mul ((contDiff_coord i).sub contDiff_const)

private lemma sum_dotProduct_localCoeffA {d : ℕ}
    (A : C₀(EuclideanSpace ℝ (Fin d), ℝ) →ₗ.[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ))
    (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ A.domain)
    (hloc : A.IsLocalOnSmooth) {cut : ℕ → smoothCompactSupport (EuclideanSpace ℝ (Fin d))}
    (hcut : ∀ n : ℕ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ < (n : ℝ) → (cut n).1 =ᶠ[𝓝 x] 1)
    (x : EuclideanSpace ℝ (Fin d)) (u : Fin d → ℝ)
    {χ : smoothCompactSupport (EuclideanSpace ℝ (Fin d))} (hχ1 : χ.1 =ᶠ[𝓝 x] 1) :
    (∑ i, ∑ j, u i * u j * localCoeffA A hD cut x i j) =
      restrictedGenerator A hD
        (mulSmooth χ
          (fun y : EuclideanSpace ℝ (Fin d) =>
            coordLinearForm u x y * coordLinearForm u x y)
          ((contDiff_coordLinearForm u x).mul (contDiff_coordLinearForm u x))) x := by
  let R := restrictedGenerator A hD
  let Sfun := coordLinearForm u x
  have hS_smooth : ContDiff ℝ ∞ Sfun := contDiff_coordLinearForm u x
  have hcomb : mulSmooth χ (fun y : EuclideanSpace ℝ (Fin d) => Sfun y * Sfun y)
        (hS_smooth.mul hS_smooth) =
      ∑ i, ∑ j, (u i * u j) • mulSmooth χ
        (fun y : EuclideanSpace ℝ (Fin d) => (y i - x i) * (y j - x j))
        (((contDiff_coord i).sub contDiff_const).mul ((contDiff_coord j).sub contDiff_const)) := by
    apply Subtype.ext
    apply ZeroAtInftyContinuousMap.ext
    intro y
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    rw [eval_sum_univ y]
    simp_rw [eval_sum_univ y]
    simp only [ZeroAtInftyContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, mulSmooth_apply,
      Sfun, coordLinearForm]
    have hsq : (∑ i, u i * (y i - x i)) * (∑ i, u i * (y i - x i)) =
        ∑ i, ∑ j, u i * u j * ((y i - x i) * (y j - x j)) := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsq]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hElem : R (mulSmooth χ (fun y : EuclideanSpace ℝ (Fin d) => Sfun y * Sfun y)
        (hS_smooth.mul hS_smooth)) =
      ∑ i, ∑ j, (u i * u j) • R (mulSmooth χ
        (fun y : EuclideanSpace ℝ (Fin d) => (y i - x i) * (y j - x j))
        (((contDiff_coord i).sub contDiff_const).mul ((contDiff_coord j).sub contDiff_const))) := by
    rw [hcomb]
    simp only [map_sum, map_smul]
  have hCoeff : ∀ i j : Fin d,
      R (mulSmooth χ (fun y : EuclideanSpace ℝ (Fin d) => (y i - x i) * (y j - x j))
        (((contDiff_coord i).sub contDiff_const).mul ((contDiff_coord j).sub contDiff_const))) x =
      localCoeffA A hD cut x i j := by
    intro i j
    exact (localCoeffA_eq_apply A hD hloc hcut i j hχ1).symm
  have hVal := congrArg (fun g : C₀(EuclideanSpace ℝ (Fin d), ℝ) => g x) hElem
  rw [eval_sum_univ x] at hVal
  simp_rw [eval_sum_univ x, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul, hCoeff] at hVal
  exact hVal.symm

private lemma localCoeffA_posSemidef {d : ℕ}
    {T : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ)}
    (hT : IsFellerSemigroup T)
    (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ (semigroupGenerator T).domain)
    (hloc : (semigroupGenerator T).IsLocalOnSmooth)
    {cut : ℕ → smoothCompactSupport (EuclideanSpace ℝ (Fin d))}
    (hcut : ∀ n : ℕ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ < (n : ℝ) → (cut n).1 =ᶠ[𝓝 x] 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    (Matrix.of (fun i j : Fin d => localCoeffA (semigroupGenerator T) hD cut x i j)).PosSemidef := by
  let A := semigroupGenerator T
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun i j : Fin d => localCoeffA A hD cut x i j)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · refine Matrix.IsHermitian.ext ?_
    intro i j
    simp only [star_trivial, Matrix.of_apply]
    simpa [A] using localCoeffA_symm A hD hloc hcut x j i
  · intro u
    obtain ⟨χ, hnonneg, _hle, hχ1⟩ := exists_smoothCompactSupport_bump x
    let R := restrictedGenerator A hD
    let Sfun := coordLinearForm u x
    have hS_smooth : ContDiff ℝ ∞ Sfun := contDiff_coordLinearForm u x
    let q := mulSmooth χ (fun y : EuclideanSpace ℝ (Fin d) => Sfun y * Sfun y)
      (hS_smooth.mul hS_smooth)
    have hq_nonneg : ∀ y, 0 ≤ q.1 y := by
      intro y
      change 0 ≤ χ.1 y * (Sfun y * Sfun y)
      exact mul_nonneg (hnonneg y) (mul_self_nonneg (Sfun y))
    have hSx : Sfun x = 0 := by
      simp [Sfun, coordLinearForm]
    have hχx : χ.1 x = 1 := by simpa using hχ1.self_of_nhds
    have hqx : q.1 x = 0 := by
      change χ.1 x * (Sfun x * Sfun x) = 0
      simp [hχx, hSx]
    have hnegmax : IsLocalMax (-q).1 x := by
      refine Filter.Eventually.of_forall ?_
      intro y
      have hy := hq_nonneg y
      change -q.1 y ≤ -q.1 x
      rw [hqx]
      linarith
    have hPMP := generator_apply_nonpos_of_isLocalMax hT hD hloc (-q) hnegmax (by simp [hqx])
    have hR_neg : R (-q) x ≤ 0 := by
      simpa [R, restrictedGenerator, A] using hPMP
    have hRq_nonneg : 0 ≤ R q x := by
      have hneg : R (-q) x = -(R q x) := by
        rw [map_neg]
        simp
      linarith
    have hdot : star u ⬝ᵥ (M.mulVec u) =
        ∑ i, ∑ j, u i * u j * localCoeffA A hD cut x i j := by
      simp [dotProduct, Matrix.mulVec, M, Matrix.of_apply, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hsum := sum_dotProduct_localCoeffA A hD hloc hcut x u hχ1
    rw [hdot, hsum]
    exact hRq_nonneg

private lemma le_zero_of_forall_pos_le_mul {a b : ℝ} (h : ∀ ε > 0, a ≤ ε * b) : a ≤ 0 := by
  have hcont : Continuous (fun ε : ℝ => ε * b) := by fun_prop
  have hlim : Tendsto (fun ε : ℝ => ε * b) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := hcont.tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), a ≤ ε * b := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact h ε hε
  exact ge_of_tendsto hlim hev

private lemma generator_apply_eq_zero_of_isLittleO_sq {d : ℕ}
    {T : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ)}
    (hT : IsFellerSemigroup T)
    (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ (semigroupGenerator T).domain)
    (hloc : (semigroupGenerator T).IsLocalOnSmooth)
    {x : EuclideanSpace ℝ (Fin d)}
    {χ : smoothCompactSupport (EuclideanSpace ℝ (Fin d))} (hχ1 : χ.1 =ᶠ[𝓝 x] 1)
    (r : smoothCompactSupport (EuclideanSpace ℝ (Fin d)))
    (hrx : r.1 x = 0)
    (hlittle : r.1 =o[𝓝 x] fun y => ‖y - x‖ ^ 2) :
    semigroupGenerator T ⟨r, hD r.2⟩ x = 0 := by
  let A := semigroupGenerator T
  let q := mulSmooth χ (fun y : EuclideanSpace ℝ (Fin d) => ‖y - x‖ ^ 2)
    ((contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ))
  have hχx : χ.1 x = 1 := by simpa using hχ1.self_of_nhds
  have hqx : q.1 x = 0 := by
    change χ.1 x * ‖x - x‖ ^ 2 = 0
    simp
  have hAq_val : (A ⟨q, hD q.2⟩) x = ((restrictedGenerator A hD) q) x := rfl
  have hupper : ∀ ε > 0, (A ⟨r, hD r.2⟩) x ≤ ε * ((A ⟨q, hD q.2⟩) x) := by
    intro ε hε
    let φ : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) := r - ε • q
    have hbound : ∀ᶠ y in 𝓝 x, |r.1 y| ≤ ε * ‖y - x‖ ^ 2 := by
      have h1 := (Asymptotics.isLittleO_iff.mp hlittle) hε
      filter_upwards [h1] with y hy
      have hy' : ‖r.1 y‖ ≤ ε * ‖(‖y - x‖ ^ 2 : ℝ)‖ := hy
      simpa [Real.norm_eq_abs] using hy'
    have hφx : φ.1 x = 0 := by
      change r.1 x - ε * (χ.1 x * ‖x - x‖ ^ 2) = 0
      simp [hrx, hχx]
    have hmax : IsLocalMax φ.1 x := by
      filter_upwards [hχ1, hbound] with y hyχ hyb
      have hχy : χ.1 y = 1 := by simpa using hyχ
      have hyb' : r.1 y ≤ ε * ‖y - x‖ ^ 2 := (le_abs_self _).trans hyb
      rw [hφx]
      change r.1 y - ε * (χ.1 y * ‖y - x‖ ^ 2) ≤ 0
      rw [hχy, one_mul]
      linarith
    have hPMP := generator_apply_nonpos_of_isLocalMax hT hD hloc φ hmax (by rw [hφx])
    have hlin : (semigroupGenerator T ⟨φ, hD φ.2⟩) x =
        (semigroupGenerator T ⟨r, hD r.2⟩) x - ε * (semigroupGenerator T ⟨q, hD q.2⟩) x := by
      change ((restrictedGenerator A hD) (r - ε • q)) x =
        ((restrictedGenerator A hD) r) x - ε * ((restrictedGenerator A hD) q) x
      rw [map_sub, map_smul]
      simp
    rw [hlin] at hPMP
    linarith
  have hlower : ∀ ε > 0, -(A ⟨r, hD r.2⟩) x ≤ ε * ((A ⟨q, hD q.2⟩) x) := by
    intro ε hε
    let ψ : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) := (-r) - ε • q
    have hbound : ∀ᶠ y in 𝓝 x, |r.1 y| ≤ ε * ‖y - x‖ ^ 2 := by
      have h1 := (Asymptotics.isLittleO_iff.mp hlittle) hε
      filter_upwards [h1] with y hy
      have hy' : ‖r.1 y‖ ≤ ε * ‖(‖y - x‖ ^ 2 : ℝ)‖ := hy
      simpa [Real.norm_eq_abs] using hy'
    have hψx : ψ.1 x = 0 := by
      change -r.1 x - ε * (χ.1 x * ‖x - x‖ ^ 2) = 0
      simp [hrx, hχx]
    have hmax : IsLocalMax ψ.1 x := by
      filter_upwards [hχ1, hbound] with y hyχ hyb
      have hχy : χ.1 y = 1 := by simpa using hyχ
      have hyb' : -r.1 y ≤ ε * ‖y - x‖ ^ 2 := (neg_le_abs _).trans hyb
      rw [hψx]
      change -r.1 y - ε * (χ.1 y * ‖y - x‖ ^ 2) ≤ 0
      rw [hχy, one_mul]
      linarith
    have hPMP := generator_apply_nonpos_of_isLocalMax hT hD hloc ψ hmax (by rw [hψx])
    have hlin : (semigroupGenerator T ⟨ψ, hD ψ.2⟩) x =
        -((semigroupGenerator T ⟨r, hD r.2⟩) x) - ε * (semigroupGenerator T ⟨q, hD q.2⟩) x := by
      change ((restrictedGenerator A hD) (-r - ε • q)) x =
        -((restrictedGenerator A hD) r) x - ε * ((restrictedGenerator A hD) q) x
      rw [map_sub, map_neg, map_smul]
      simp
    rw [hlin] at hPMP
    linarith
  have hAle : (A ⟨r, hD r.2⟩) x ≤ 0 := le_zero_of_forall_pos_le_mul hupper
  have hAge : 0 ≤ (A ⟨r, hD r.2⟩) x := by
    have := le_zero_of_forall_pos_le_mul hlower
    linarith
  exact le_antisymm hAle hAge

private noncomputable def taylorRemainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : smoothCompactSupport E) (x : E) (χ : smoothCompactSupport E) :
    smoothCompactSupport E :=
  f - mulSmooth χ (taylorPolynomial f.1 x) (contDiff_taylorPolynomial f.1 x)

private lemma taylorRemainder_derivs_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : smoothCompactSupport E) (x : E) {χ : smoothCompactSupport E}
    (hχ : χ.1 =ᶠ[𝓝 x] 1) :
    (taylorRemainder f x χ).1 x = 0 ∧
      fderiv ℝ (taylorRemainder f x χ).1 x = 0 ∧
      fderiv ℝ (fderiv ℝ (taylorRemainder f x χ).1) x = 0 := by
  let p : E → ℝ := taylorPolynomial f.1 x
  let hp : ContDiff ℝ ∞ p := contDiff_taylorPolynomial f.1 x
  let test : smoothCompactSupport E := mulSmooth χ p hp
  have hf_smooth : ContDiff ℝ ∞ f.1 := f.2.1
  have htest_eq : ∀ᶠ y in 𝓝 x, test.1 y = p y := by
    filter_upwards [hχ] with y hy
    have hχy : χ.1 y = 1 := by simpa using hy
    change (mulSmooth χ p hp).1 y = p y
    rw [mulSmooth_apply, hχy, one_mul]
  have hr_eq : (taylorRemainder f x χ).1 =ᶠ[𝓝 x] fun y => f.1 y - p y := by
    filter_upwards [htest_eq] with y hy
    change f.1 y - test.1 y = f.1 y - p y
    rw [hy]
  have hp_x : p x = f.1 x := by
    simp [p, taylorPolynomial]
  have hr_x : (taylorRemainder f x χ).1 x = 0 := by
    have h := hr_eq.self_of_nhds
    change (taylorRemainder f x χ).1 x = f.1 x - p x at h
    rw [h, hp_x, sub_self]
  have hfderiv_p : fderiv ℝ p x = fderiv ℝ f.1 x :=
    (hasFDerivAt_taylorPolynomial f.1 x).fderiv
  have hderiv_r : fderiv ℝ (taylorRemainder f x χ).1 x = 0 := by
    have h1 : fderiv ℝ (taylorRemainder f x χ).1 x =
        fderiv ℝ (fun y => f.1 y - p y) x := hr_eq.fderiv_eq
    rw [h1, fderiv_fun_sub (hf_smooth.contDiffAt.differentiableAt (by simp))
      (hp.contDiffAt.differentiableAt (by simp)), hfderiv_p, sub_self]
  have hfderiv_smooth : ContDiff ℝ ∞ (fderiv ℝ f.1) :=
    hf_smooth.fderiv_right (m := ∞) (by simp)
  have hpderiv_smooth : ContDiff ℝ ∞ (fderiv ℝ p) :=
    hp.fderiv_right (m := ∞) (by simp)
  have hdr_eq : fderiv ℝ (taylorRemainder f x χ).1 =ᶠ[𝓝 x]
      fun y => fderiv ℝ f.1 y - fderiv ℝ p y := by
    filter_upwards [Filter.EventuallyEq.fderiv (𝕜 := ℝ) hr_eq] with y hy
    rw [hy]
    exact fderiv_fun_sub (hf_smooth.contDiffAt.differentiableAt (by simp))
      (hp.contDiffAt.differentiableAt (by simp))
  have hsecond_eq : fderiv ℝ (fderiv ℝ p) x = fderiv ℝ (fderiv ℝ f.1) x :=
    (hasFDerivAt_fderiv_taylorPolynomial f.1 x hf_smooth).fderiv
  have hsecond_r : fderiv ℝ (fderiv ℝ (taylorRemainder f x χ).1) x = 0 := by
    calc fderiv ℝ (fderiv ℝ (taylorRemainder f x χ).1) x
        = fderiv ℝ (fun y => fderiv ℝ f.1 y - fderiv ℝ p y) x :=
          Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hdr_eq
      _ = fderiv ℝ (fderiv ℝ f.1) x - fderiv ℝ (fderiv ℝ p) x :=
        fderiv_fun_sub (hfderiv_smooth.contDiffAt.differentiableAt (by simp))
          (hpderiv_smooth.contDiffAt.differentiableAt (by simp))
      _ = 0 := by rw [hsecond_eq, sub_self]
  exact ⟨hr_x, hderiv_r, hsecond_r⟩

private lemma taylorRemainder_isLittleO_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : smoothCompactSupport E) (x : E) {χ : smoothCompactSupport E}
    (hχ : χ.1 =ᶠ[𝓝 x] 1) :
    (taylorRemainder f x χ).1 =o[𝓝 x] fun y => ‖y - x‖ ^ 2 := by
  obtain ⟨hrx, hdr, hddr⟩ := taylorRemainder_derivs_zero f x hχ
  exact isLittleO_sq_of_smooth_fderiv_eq_zero (taylorRemainder f x χ).2.1 hrx hdr hddr

private lemma mulSmooth_taylorPolynomial_combination {d : ℕ}
    (f : smoothCompactSupport (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d))
    (χ : smoothCompactSupport (EuclideanSpace ℝ (Fin d))) :
    mulSmooth χ (taylorPolynomial f.1 x) (contDiff_taylorPolynomial f.1 x) =
      (f.1 x) • mulSmooth χ (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) contDiff_const +
        (∑ i : Fin d, fderiv ℝ f.1 x (EuclideanSpace.single i 1) •
          mulSmooth χ (fun y : EuclideanSpace ℝ (Fin d) => y i - x i)
            ((contDiff_coord i).sub contDiff_const)) +
        (1 / 2 : ℝ) • (∑ i : Fin d, ∑ j : Fin d,
          iteratedFDeriv ℝ 2 f.1 x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] •
            mulSmooth χ
              (fun y : EuclideanSpace ℝ (Fin d) => (y i - x i) * (y j - x j))
              (((contDiff_coord i).sub contDiff_const).mul
                ((contDiff_coord j).sub contDiff_const))) := by
  let pcoord : EuclideanSpace ℝ (Fin d) → ℝ := fun y =>
    f.1 x + (∑ i, fderiv ℝ f.1 x (EuclideanSpace.single i 1) * (y i - x i)) +
      (1 / 2 : ℝ) * ∑ i, ∑ j,
        iteratedFDeriv ℝ 2 f.1 x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] *
          ((y i - x i) * (y j - x j))
  have hpcoord : ContDiff ℝ ∞ pcoord := by
    rw [show pcoord = taylorPolynomial f.1 x from (taylorPolynomial_eq_coord f.1 x).symm]
    exact contDiff_taylorPolynomial f.1 x
  rw [mulSmooth_congr χ (contDiff_taylorPolynomial f.1 x) hpcoord
    (taylorPolynomial_eq_coord f.1 x)]
  apply Subtype.ext
  apply ZeroAtInftyContinuousMap.ext
  intro y
  simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum,
    ZeroAtInftyContinuousMap.add_apply, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul]
  rw [eval_sum_univ y]
  simp_rw [eval_sum_univ y]
  simp only [ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul, mulSmooth_apply, pcoord]
  have hDist1 : χ.1 y * (∑ i, fderiv ℝ f.1 x (EuclideanSpace.single i 1) * (y i - x i)) =
      ∑ i, fderiv ℝ f.1 x (EuclideanSpace.single i 1) * (χ.1 y * (y i - x i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hDist2base : χ.1 y * (∑ i, ∑ j,
        iteratedFDeriv ℝ 2 f.1 x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] *
          ((y i - x i) * (y j - x j))) =
      ∑ i, ∑ j, iteratedFDeriv ℝ 2 f.1 x
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] *
        (χ.1 y * ((y i - x i) * (y j - x j))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hDist2 : χ.1 y * ((1 / 2 : ℝ) * ∑ i, ∑ j,
        iteratedFDeriv ℝ 2 f.1 x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] *
          ((y i - x i) * (y j - x j))) =
      (1 / 2 : ℝ) * ∑ i, ∑ j, iteratedFDeriv ℝ 2 f.1 x
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] *
        (χ.1 y * ((y i - x i) * (y j - x j))) := by
    calc χ.1 y * ((1 / 2 : ℝ) * ∑ i, ∑ j,
          iteratedFDeriv ℝ 2 f.1 x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] *
            ((y i - x i) * (y j - x j)))
        = (1 / 2 : ℝ) * (χ.1 y * (∑ i, ∑ j,
            iteratedFDeriv ℝ 2 f.1 x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] *
              ((y i - x i) * (y j - x j)))) := by ring
      _ = (1 / 2 : ℝ) * ∑ i, ∑ j, iteratedFDeriv ℝ 2 f.1 x
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] *
          (χ.1 y * ((y i - x i) * (y j - x j))) := by rw [hDist2base]
  rw [mul_add, mul_add, hDist1, hDist2]
  ring

/-- [kallenberg2021], Theorem 17.24, formula (17): if the generator `A` of a Feller semigroup on
`ℝ^d` is local on `Ĉ^∞`, with `Ĉ^∞` in its domain, then there are continuous functions `a^{ij}`,
`b^i` and `c` on `ℝ^d`, with `c ≥ 0` and with `(a^{ij}(x))` symmetric and nonnegative definite for
every `x`, such that `A f(x) = ½ ∑ a^{ij}(x) ∂²_{ij} f(x) + ∑ b^i(x) ∂_i f(x) - c(x) f(x)` for all
`f ∈ Ĉ^∞` and all `x ∈ ℝ^d`. The book prints `x ∈ ℝ₊`, a misprint. -/
theorem exists_ellipticOperator_eq_generator {d : ℕ}
    {T : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ)}
    (hT : IsFellerSemigroup T)
    (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ (semigroupGenerator T).domain)
    (hloc : (semigroupGenerator T).IsLocalOnSmooth) :
    ∃ (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
      (c : EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ i j, Continuous fun x ↦ a x i j) ∧ (∀ i, Continuous fun x ↦ b x i) ∧ Continuous c ∧ (∀ x, 0 ≤ c x) ∧
        (∀ x, (a x).PosSemidef) ∧
        ∀ (f : smoothCompactSupport (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)),
          semigroupGenerator T ⟨f, hD f.2⟩ x = ellipticOperator a b c f.1 x := by
  have hsel : ∀ n : ℕ, ∃ χ : smoothCompactSupport (EuclideanSpace ℝ (Fin d)),
      ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ < (n : ℝ) → χ.1 =ᶠ[𝓝 x] 1 := by
    intro n
    obtain ⟨χ, -, -, hχ⟩ := exists_smoothCompactSupport_ball_cutoff (E := EuclideanSpace ℝ (Fin d)) n
    exact ⟨χ, hχ⟩
  choose cut hcut using hsel
  let A : C₀(EuclideanSpace ℝ (Fin d), ℝ) →ₗ.[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ) :=
    semigroupGenerator T
  let a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun x => Matrix.of (fun i j => localCoeffA A hD cut x i j)
  let b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ := fun x i => localCoeffB A hD cut x i
  let c : EuclideanSpace ℝ (Fin d) → ℝ := fun x => localCoeffC A hD cut x
  refine ⟨a, b, c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    simpa [a] using continuous_localCoeffA A hD hloc hcut i j
  · intro i
    simpa [b] using continuous_localCoeffB A hD hloc hcut i
  · simpa [c] using continuous_localCoeffC A hD hloc hcut
  · intro x
    simpa [c, A] using localCoeffC_nonneg hT hD hloc hcut x
  · intro x
    simpa [a, A] using localCoeffA_posSemidef hT hD hloc hcut x
  · intro f x
    obtain ⟨χ, hχ_nonneg, hχ_le, hχ1⟩ := exists_smoothCompactSupport_bump x
    let p : EuclideanSpace ℝ (Fin d) → ℝ := taylorPolynomial f.1 x
    let hp : ContDiff ℝ ∞ p := contDiff_taylorPolynomial f.1 x
    let test : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) := mulSmooth χ p hp
    let r : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) := taylorRemainder f x χ
    let R := restrictedGenerator A hD
    have hsplit : test + r = f := by
      change mulSmooth χ p hp + (f - mulSmooth χ p hp) = f
      abel
    have hArem : (semigroupGenerator T ⟨r, hD r.2⟩) x = 0 := by
      exact generator_apply_eq_zero_of_isLittleO_sq hT hD hloc hχ1 r
        (taylorRemainder_derivs_zero f x hχ1).1 (taylorRemainder_isLittleO_sq f x hχ1)
    have hAf : (semigroupGenerator T ⟨f, hD f.2⟩) x = R test x := by
      have hlin : R f = R test + R r := by
        rw [← hsplit, map_add]
      have hval := congrArg (fun g : C₀(EuclideanSpace ℝ (Fin d), ℝ) => g x) hlin
      simp only [ZeroAtInftyContinuousMap.add_apply] at hval
      change ((restrictedGenerator A hD) f) x = ((restrictedGenerator A hD) test) x
      rw [hval]
      have hArem' : ((restrictedGenerator A hD) r) x = 0 := by simpa [R, restrictedGenerator, A] using hArem
      rw [hArem', add_zero]
    have hCtest : R (mulSmooth χ (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) contDiff_const) x = -c x := by
      have h1 := localCoeffC_eq_apply A hD hloc hcut (x := x) (χ := χ) hχ1
      have h2 : R (mulSmooth χ (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) contDiff_const) = R χ := by
        rw [mulSmooth_one]
      rw [h2]
      change (R χ) x = -localCoeffC A hD cut x
      rw [h1]
      ring
    have hBtest : ∀ i : Fin d,
        R (mulSmooth χ (fun y : EuclideanSpace ℝ (Fin d) => y i - x i)
          ((contDiff_coord i).sub contDiff_const)) x = b x i := by
      intro i
      exact (localCoeffB_eq_apply A hD hloc hcut i (x := x) (χ := χ) hχ1).symm
    have hAtest : ∀ i j : Fin d,
        R (mulSmooth χ (fun y : EuclideanSpace ℝ (Fin d) => (y i - x i) * (y j - x j))
          (((contDiff_coord i).sub contDiff_const).mul ((contDiff_coord j).sub contDiff_const))) x = a x i j := by
      intro i j
      exact (localCoeffA_eq_apply A hD hloc hcut i j (x := x) (χ := χ) hχ1).symm
    have hcomb := mulSmooth_taylorPolynomial_combination f x χ
    have hRtest : R test x =
        f.1 x * (R (mulSmooth χ (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) contDiff_const) x) +
          (∑ i : Fin d, fderiv ℝ f.1 x (EuclideanSpace.single i 1) *
            (R (mulSmooth χ (fun y : EuclideanSpace ℝ (Fin d) => y i - x i)
              ((contDiff_coord i).sub contDiff_const)) x)) +
          (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
            iteratedFDeriv ℝ 2 f.1 x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] *
              (R (mulSmooth χ (fun y : EuclideanSpace ℝ (Fin d) => (y i - x i) * (y j - x j))
                (((contDiff_coord i).sub contDiff_const).mul
                  ((contDiff_coord j).sub contDiff_const))) x)) := by
      rw [show test = _ from hcomb]
      simp only [map_add, map_sum, map_smul, ZeroAtInftyContinuousMap.add_apply,
        ZeroAtInftyContinuousMap.smul_apply]
      rw [eval_sum_univ x]
      simp_rw [eval_sum_univ x]
      simp only [ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul]
    rw [hAf, hRtest, hCtest]
    simp_rw [hBtest, hAtest]
    rw [ellipticOperator]
    have hBsum : (∑ i : Fin d, fderiv ℝ f.1 x (EuclideanSpace.single i 1) * b x i) =
        ∑ i : Fin d, b x i * fderiv ℝ f.1 x (EuclideanSpace.single i 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hAsum : (∑ i : Fin d, ∑ j : Fin d,
          iteratedFDeriv ℝ 2 f.1 x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] * a x i j) =
        ∑ i : Fin d, ∑ j : Fin d,
          a x i j * iteratedFDeriv ℝ 2 f.1 x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hBsum, hAsum]
    ring

end Kallenberg.Internal.Feller
