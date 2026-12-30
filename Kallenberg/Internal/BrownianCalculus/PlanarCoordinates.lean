/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionsBrownian

/-! # Planar and complex coordinates -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The map from `ℝ²` to `ℂ` is continuous. -/
theorem continuous_planeToComplex : Continuous planeToComplex := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
  have h2 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => ((x 0, x 1) : ℝ × ℝ) :=
    h0.prodMk h1
  have h3 : Continuous (Complex.equivRealProdCLM.symm : ℝ × ℝ → ℂ) :=
    Complex.equivRealProdCLM.symm.continuous
  convert h3.comp h2 using 1
  ext x
  rfl

/-- The inverse of `planeToComplex`: a complex number is sent to its real and imaginary
coordinates in `ℝ²`. -/
noncomputable def complexToPlane (w : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then w.re else w.im)

/-- `planeToComplex` is a left inverse of `complexToPlane`. -/
theorem planeToComplex_complexToPlane (w : ℂ) : planeToComplex (complexToPlane w) = w := by
  apply Complex.ext
  · simp [planeToComplex, complexToPlane]
  · simp [planeToComplex, complexToPlane]

/-- `complexToPlane` is a left inverse of `planeToComplex`. -/
theorem complexToPlane_planeToComplex (x : EuclideanSpace ℝ (Fin 2)) :
    complexToPlane (planeToComplex x) = x := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [planeToComplex, complexToPlane]

/-- `planeToComplex 0 = 0`. -/
theorem planeToComplex_zero : planeToComplex 0 = 0 := by
  apply Complex.ext <;> simp [planeToComplex]

/-- `complexToPlane 0 = 0`. -/
theorem complexToPlane_zero : complexToPlane 0 = 0 := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [complexToPlane]

/-- `complexToPlane` maps every nonzero complex number to a nonzero vector. -/
theorem complexToPlane_ne_zero {w : ℂ} (hw : w ≠ 0) : complexToPlane w ≠ 0 := by
  intro h
  have h0 : planeToComplex 0 = 0 := by
    apply Complex.ext <;> simp [planeToComplex]
  have := congrArg planeToComplex h
  rw [planeToComplex_complexToPlane, h0] at this
  exact hw this

/-- `planeToComplex`, as a continuous linear map. -/
noncomputable def planeToComplexCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ where
  toLinearMap :=
    { toFun := planeToComplex
      map_add' := by
        intro x y
        apply Complex.ext <;> simp [planeToComplex]
      map_smul' := by
        intro c x
        apply Complex.ext <;> simp [planeToComplex] }
  cont := continuous_planeToComplex

end Kallenberg.Internal.BrownianCalculus
