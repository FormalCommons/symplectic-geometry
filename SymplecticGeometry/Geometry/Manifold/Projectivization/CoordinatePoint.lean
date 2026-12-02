/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.ProjectiveLine
public import TauCeti.LinearAlgebra.Projectivization.AffineChart

/-!
# The coordinate points of the complex projective line

The complex projective line `ℙ ℂ (Fin 2 → ℂ)` has two coordinate points `[e₀] = [1 : 0]` and
`[e₁] = [0 : 1]`, the lines spanned by the standard basis vectors of `ℂ²`. The point `[eₖ]` is the
one where every homogeneous coordinate other than the `k`-th vanishes, the only point of the
standard affine open `affineOpen k` outside the other one, the centre of the affine chart
`affineChart k`, and the origin of the affine coordinate `TauCeti.ProjectiveLine.affineParam k`.

## Main definitions

* `SymplecticGeometry.ProjectiveLine.coordinatePoint k`: the point `[eₖ]`.

## Main results

* `SymplecticGeometry.ProjectiveLine.coordinatePoint_zero`,
  `SymplecticGeometry.ProjectiveLine.coordinatePoint_one`: `[e₀] = [1 : 0]` and `[e₁] = [0 : 1]`.
* `SymplecticGeometry.ProjectiveLine.coordinatePoint_injective`: the two points are distinct.
* `SymplecticGeometry.ProjectiveLine.mk_eq_coordinatePoint_iff`: `[v] = [eₖ]` exactly when `v`
  vanishes off `k`.
* `SymplecticGeometry.ProjectiveLine.coordinatePoint_mem_affineOpen_iff`,
  `SymplecticGeometry.ProjectiveLine.affineChart_coordinatePoint`: `[eₖ]` lies in `affineOpen i`
  exactly when `i = k`, and `affineChart k` sends it to `0`.
* `SymplecticGeometry.ProjectiveLine.affineParam_zero`: `[eₖ]` is the origin of the affine
  coordinate `TauCeti.ProjectiveLine.affineParam k`.

## References

* [P. Griffiths and J. Harris, *Principles of Algebraic Geometry*][GriffithsHarris1978]
-/

public section

open Function Projectivization
open scoped LinearAlgebra.Projectivization

namespace SymplecticGeometry

namespace ProjectiveLine

/-- The coordinate point `[eₖ]` of the complex projective line, the line spanned by the `k`-th
standard basis vector of `ℂ²`: `[1 : 0]` for `k = 0` and `[0 : 1]` for `k = 1`. -/
noncomputable def coordinatePoint (k : Fin 2) : ℙ ℂ (Fin 2 → ℂ) :=
  mk ℂ (Pi.single k 1) (by simp)

theorem coordinatePoint_def (k : Fin 2) :
    coordinatePoint k = mk ℂ (Pi.single k 1) (by simp) :=
  (rfl)

/-- The coordinate point `[e₀]` is `[1 : 0]`. -/
theorem coordinatePoint_zero :
    coordinatePoint 0 = mk ℂ ![1, 0] fun h ↦ one_ne_zero (congrFun h 0) := by
  rw [coordinatePoint_def]
  congr 1
  ext i
  fin_cases i <;> simp

/-- The coordinate point `[e₁]` is `[0 : 1]`. -/
theorem coordinatePoint_one :
    coordinatePoint 1 = mk ℂ ![0, 1] fun h ↦ one_ne_zero (congrFun h 1) := by
  rw [coordinatePoint_def]
  congr 1
  ext i
  fin_cases i <;> simp

/-- The two coordinate points of the projective line are distinct. -/
theorem coordinatePoint_injective : Injective coordinatePoint := fun k k' h ↦
  mk_single_injective (by simpa only [coordinatePoint_def] using h)

/-- The coordinate point `[eₖ]` lies in the standard affine open of `i` exactly when `i = k`. -/
@[simp]
theorem coordinatePoint_mem_affineOpen_iff (k i : Fin 2) :
    coordinatePoint k ∈ affineOpen i ↔ i = k := by
  rw [coordinatePoint_def, mk_single_mem_affineOpen_iff]

/-- The standard affine chart of `k` sends the coordinate point `[eₖ]` to its centre `0`. -/
@[simp]
theorem affineChart_coordinatePoint (k : Fin 2) : affineChart k (coordinatePoint k) = 0 := by
  rw [coordinatePoint_def, affineChart_mk_single]

/-- A point `[v]` of the projective line is the coordinate point `[eₖ]` exactly when the
coordinate of `v` other than the `k`-th vanishes. -/
theorem mk_eq_coordinatePoint_iff {v : Fin 2 → ℂ} (hv : v ≠ 0) (k : Fin 2) :
    mk ℂ v hv = coordinatePoint k ↔ ∀ i, i ≠ k → v i = 0 := by
  rw [coordinatePoint_def, mk_eq_mk_iff']
  refine ⟨fun ⟨a, ha⟩ i hi ↦ by simp [← ha, Pi.single_eq_of_ne hi], fun h ↦ ⟨v k, ?_⟩⟩
  ext i
  by_cases hi : i = k
  · subst hi
    simp
  · simp [Pi.single_eq_of_ne hi, h i hi]

/-- The coordinate point `[eₖ]` is the origin of the affine coordinate `affineParam k`. -/
@[simp]
theorem affineParam_zero (k : Fin 2) :
    TauCeti.ProjectiveLine.affineParam k 0 = coordinatePoint k := by
  rw [TauCeti.ProjectiveLine.affineParam_eq, mk_eq_coordinatePoint_iff]
  intro i hi
  fin_cases k <;> fin_cases i <;> simp_all

end ProjectiveLine

end SymplecticGeometry

end
