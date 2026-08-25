import Mathlib

/-!
# The area form via `sin` of the oriented angle

Mathlib has `Orientation.inner_eq_norm_mul_norm_mul_cos_oangle`:
  `⟪x, y⟫ = ‖x‖ * ‖y‖ * (o.oangle x y).cos`.
This file provides the missing `sin` counterpart for the area form,
  `o.areaForm x y = ‖x‖ * ‖y‖ * (o.oangle x y).sin`,
together with the resulting characterisations of degeneracy:
`areaForm = 0 ↔ oangle ∈ {0, π} ↔ not linearly independent ↔ collinear`.

Intended location: next to `inner_eq_norm_mul_norm_mul_cos_oangle`
(`Mathlib/Geometry/Euclidean/Angle/Oriented/Basic.lean`), with the point
version in the affine oriented-angle file.  Extracted and generalised from
the Erdős 504 project (`im_conj_mul` / `not_collinear_of_im_ne_zero`).
-/

open Real

namespace Orientation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [Fact (Module.finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2))

/-- **The area form is `‖x‖ * ‖y‖` times the sine of the oriented angle.**
The `sin` counterpart of `inner_eq_norm_mul_norm_mul_cos_oangle`. -/
theorem areaForm_eq_norm_mul_norm_mul_sin_oangle (x y : V) :
    o.areaForm x y = ‖x‖ * ‖y‖ * (o.oangle x y).sin := by
  have him : o.areaForm x y = (o.kahler x y).im := by
    simp [Orientation.kahler_apply_apply]
  have hsin : (o.oangle x y).sin = Real.sin (Complex.arg (o.kahler x y)) := by
    simp only [Orientation.oangle, Real.Angle.sin_coe]
  rw [him, hsin, ← o.norm_kahler x y, Complex.norm_mul_sin_arg]

/-- The area form vanishes iff the oriented angle is `0` or `π`. -/
theorem areaForm_eq_zero_iff_oangle_eq_zero_or_eq_pi (x y : V) :
    o.areaForm x y = 0 ↔ o.oangle x y = 0 ∨ o.oangle x y = (π : Real.Angle) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [o.oangle_zero_left]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [o.oangle_zero_right]
  rw [o.areaForm_eq_norm_mul_norm_mul_sin_oangle, mul_eq_zero, mul_eq_zero,
    norm_eq_zero, norm_eq_zero, ← Real.Angle.sin_eq_zero_iff]
  simp [hx, hy]

/-- The area form vanishes iff the two vectors are linearly dependent. -/
theorem areaForm_eq_zero_iff_not_linearIndependent (x y : V) :
    o.areaForm x y = 0 ↔ ¬ LinearIndependent ℝ ![x, y] := by
  rw [o.areaForm_eq_zero_iff_oangle_eq_zero_or_eq_pi,
    o.oangle_eq_zero_or_eq_pi_iff_not_linearIndependent]

/-- The area form is nonzero iff the two vectors are linearly independent. -/
theorem areaForm_ne_zero_iff_linearIndependent (x y : V) :
    o.areaForm x y ≠ 0 ↔ LinearIndependent ℝ ![x, y] := by
  rw [ne_eq, o.areaForm_eq_zero_iff_not_linearIndependent, not_not]

end Orientation

namespace EuclideanGeometry

open Orientation

variable {V : Type*} {P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [MetricSpace P] [NormedAddTorsor V P]
variable [hd2 : Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)]

/-- **Three points in the oriented plane are collinear iff the area form of
their difference vectors vanishes.** -/
theorem collinear_iff_areaForm_vsub_eq_zero (p₁ p₂ p₃ : P) :
    Collinear ℝ ({p₁, p₂, p₃} : Set P) ↔
      (Module.Oriented.positiveOrientation :
        Orientation ℝ V (Fin 2)).areaForm (p₁ -ᵥ p₂) (p₃ -ᵥ p₂) = 0 := by
  rw [← EuclideanGeometry.oangle_eq_zero_or_eq_pi_iff_collinear,
    Orientation.areaForm_eq_zero_iff_oangle_eq_zero_or_eq_pi]
  simp only [EuclideanGeometry.oangle]

/-- Nonvanishing of the area form certifies non-collinearity. -/
theorem not_collinear_of_areaForm_vsub_ne_zero {p₁ p₂ p₃ : P}
    (h : (Module.Oriented.positiveOrientation :
        Orientation ℝ V (Fin 2)).areaForm (p₁ -ᵥ p₂) (p₃ -ᵥ p₂) ≠ 0) :
    ¬ Collinear ℝ ({p₁, p₂, p₃} : Set P) := by
  rw [collinear_iff_areaForm_vsub_eq_zero]
  exact h

end EuclideanGeometry
#print axioms Orientation.areaForm_eq_norm_mul_norm_mul_sin_oangle
#print axioms Orientation.areaForm_eq_zero_iff_not_linearIndependent
#print axioms EuclideanGeometry.collinear_iff_areaForm_vsub_eq_zero
