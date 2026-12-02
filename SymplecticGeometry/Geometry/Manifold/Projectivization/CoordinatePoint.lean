/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.ProjectiveLine

/-!
# The coordinate points of the complex projective line

The complex projective line `ℙ ℂ (Fin 2 → ℂ)` has two coordinate points, `[0 : 1]` and `[1 : 0]`,
the lines spanned by the standard basis vectors of `ℂ²`. They are the points where one homogeneous
coordinate vanishes, and the origins of the two affine coordinates
`TauCeti.ProjectiveLine.affineParam`.

## Main definitions

* `SymplecticGeometry.ProjectiveLine.zeroOne`: the point `[0 : 1]`.
* `SymplecticGeometry.ProjectiveLine.oneZero`: the point `[1 : 0]`.

## Main results

* `SymplecticGeometry.ProjectiveLine.mk_eq_zeroOne_iff`,
  `SymplecticGeometry.ProjectiveLine.mk_eq_oneZero_iff`: `[v₀ : v₁]` is `[0 : 1]` exactly when
  `v₀ = 0`, and `[1 : 0]` exactly when `v₁ = 0`.
* `SymplecticGeometry.ProjectiveLine.affineParam_one_zero`,
  `SymplecticGeometry.ProjectiveLine.affineParam_zero_zero`: the two points are the origins of the
  affine coordinates `t ↦ [t : 1]` and `s ↦ [1 : s]`.

## References

* [P. Griffiths and J. Harris, *Principles of Algebraic Geometry*][GriffithsHarris1978]
-/

public section

open Projectivization
open scoped LinearAlgebra.Projectivization

namespace SymplecticGeometry

namespace ProjectiveLine

/-- The coordinate point `[0 : 1]` of the complex projective line: the line spanned by the second
standard basis vector of `ℂ²`. -/
noncomputable def zeroOne : ℙ ℂ (Fin 2 → ℂ) :=
  mk ℂ ![0, 1] fun h ↦ one_ne_zero (congrFun h 1)

theorem zeroOne_def : zeroOne = mk ℂ ![0, 1] fun h ↦ one_ne_zero (congrFun h 1) :=
  (rfl)

/-- The coordinate point `[1 : 0]` of the complex projective line: the line spanned by the first
standard basis vector of `ℂ²`. -/
noncomputable def oneZero : ℙ ℂ (Fin 2 → ℂ) :=
  mk ℂ ![1, 0] fun h ↦ one_ne_zero (congrFun h 0)

theorem oneZero_def : oneZero = mk ℂ ![1, 0] fun h ↦ one_ne_zero (congrFun h 0) :=
  (rfl)

/-- A point `[v₀ : v₁]` of the projective line is `[0 : 1]` exactly when `v₀ = 0`. -/
theorem mk_eq_zeroOne_iff {v : Fin 2 → ℂ} (hv : v ≠ 0) : mk ℂ v hv = zeroOne ↔ v 0 = 0 := by
  rw [zeroOne_def, mk_eq_mk_iff']
  refine ⟨fun ⟨a, ha⟩ ↦ by simp [← ha], fun h ↦ ⟨v 1, ?_⟩⟩
  ext i
  fin_cases i <;> simp [h]

/-- A point `[v₀ : v₁]` of the projective line is `[1 : 0]` exactly when `v₁ = 0`. -/
theorem mk_eq_oneZero_iff {v : Fin 2 → ℂ} (hv : v ≠ 0) : mk ℂ v hv = oneZero ↔ v 1 = 0 := by
  rw [oneZero_def, mk_eq_mk_iff']
  refine ⟨fun ⟨a, ha⟩ ↦ by simp [← ha], fun h ↦ ⟨v 0, ?_⟩⟩
  ext i
  fin_cases i <;> simp [h]

/-- The two coordinate points of the projective line are distinct. -/
theorem zeroOne_ne_oneZero : zeroOne ≠ oneZero := by
  rw [zeroOne_def, Ne, mk_eq_oneZero_iff]
  simp

/-- The point `[0 : 1]` is the origin of the affine coordinate `t ↦ [t : 1]`. -/
theorem affineParam_one_zero : TauCeti.ProjectiveLine.affineParam 1 0 = zeroOne := by
  rw [TauCeti.ProjectiveLine.affineParam_eq, mk_eq_zeroOne_iff]
  simp

/-- The point `[1 : 0]` is the origin of the affine coordinate `s ↦ [1 : s]`. -/
theorem affineParam_zero_zero : TauCeti.ProjectiveLine.affineParam 0 0 = oneZero := by
  rw [TauCeti.ProjectiveLine.affineParam_eq, mk_eq_oneZero_iff]
  simp

end ProjectiveLine

end SymplecticGeometry

end
