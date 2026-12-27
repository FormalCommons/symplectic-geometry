/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.LocalAtTarget
public import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
public import SymplecticGeometry.Topology.Homotopy.Cube.UnitSquare

/-!
# The collapse of the cube is an open embedding on the interior

Tau Ceti's `TauCeti.cubeToSphere n : I^n → Sⁿ` collapses the boundary of the cube to the north
pole and is injective elsewhere. Since the cube is compact and the sphere Hausdorff, it is a closed
map, and its restriction to the preimage of the complement of the north pole, which is the
complement of the boundary, is a homeomorphism onto that complement. So the collapse restricted to
the complement of the boundary is an open embedding into the sphere
(`TauCeti.isOpenEmbedding_cubeToSphere_comp_subtypeVal`).

In dimension `2` the complement of the boundary of the square is read in `ℂ`: the open square
`SymplecticGeometry.openSquare` of the points `z` with `0 < re z < 1` and `0 < im z < 1` is
homeomorphic to it through `z ↦ (re z, im z)`, the clamp `SymplecticGeometry.projUnitSquare`
restricted to the open square (`SymplecticGeometry.openSquareHomeomorph`), and the
composite `SymplecticGeometry.openSquareToSphere` is an open embedding of the open square into
`S²`.

## Main definitions

* `SymplecticGeometry.openSquareHomeomorph`: the open square is the complement of the boundary of
  `I^2`.
* `SymplecticGeometry.openSquareToSphere`: the collapse of the square, read on the open square.

## Main results

* `TauCeti.isOpenEmbedding_cubeToSphere_comp_subtypeVal`: the collapse is an open embedding on
  the complement of the boundary of the cube.
* `SymplecticGeometry.isOpenEmbedding_openSquareToSphere`: the same for the open square of `ℂ`.

## Implementation notes

The proof of `TauCeti.isOpenEmbedding_cubeToSphere_comp_subtypeVal` adapts that of Tau Ceti's
`isOpenEmbedding_diskToSphere_domRestrict`, with `bijOn_diskToSphere`, in
`TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere`, from the collapse of the disc to that of the
cube: the collapse is a bijection from the preimage of the complement of the north pole onto that
complement, and a closed map since its source is compact, so it is a homeomorphism there.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 4.1, where `πₙ(X, x₀)` is
  described by maps out of `Iⁿ / ∂Iⁿ = Sⁿ`.
-/

public section

noncomputable section

open Metric Set Topology Topology.Homotopy
open scoped unitInterval

namespace TauCeti

/-- **The collapse of the cube is an open embedding on the interior.** The map
`TauCeti.cubeToSphere n : I^n → Sⁿ`, restricted to the complement of the boundary of the cube, is
an open embedding. -/
theorem isOpenEmbedding_cubeToSphere_comp_subtypeVal (n : ℕ) :
    IsOpenEmbedding (cubeToSphere n ∘
      ((↑) : ((Cube.boundary (Fin n))ᶜ : Set (I^(Fin n))) → I^(Fin n))) := by
  set f := cubeToSphere n
  set V : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := {sphereNorthPole n}ᶜ
  have hpre : f ⁻¹' V = (Cube.boundary (Fin n))ᶜ := by
    ext y
    simp [f, V, cubeToSphere_eq_sphereNorthPole_iff]
  have hinj : Function.Injective (V.restrictPreimage f) := by
    rintro ⟨y, hy⟩ ⟨z, _⟩ h
    rcases cubeToSphere_eq_cubeToSphere_iff.1 (congrArg Subtype.val h) with h' | ⟨h', -⟩
    · exact Subtype.ext h'
    · rw [hpre] at hy
      exact absurd h' hy
  have hsurj : Function.Surjective (V.restrictPreimage f) := by
    rintro ⟨s, hs⟩
    obtain ⟨y, rfl⟩ := exists_cubeToSphere_eq_of_ne hs
    exact ⟨⟨y, hs⟩, rfl⟩
  -- The cube is compact and the sphere Hausdorff, so the restriction to the preimage of `V` is a
  -- closed map, hence a homeomorphism onto `V`.
  have hh : IsHomeomorph (V.restrictPreimage f) :=
    isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨f.continuous.restrictPreimage,
      f.continuous.isClosedMap.restrictPreimage V, hinj, hsurj⟩
  rw [← hpre]
  exact isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp hh.isOpenEmbedding

end TauCeti

namespace SymplecticGeometry

open Complex

/-- The open square of `ℂ` is the complement of the boundary of `I^2`, through
`z ↦ (re z, im z)`. -/
def openSquareHomeomorph : openSquare ≃ₜ ((Cube.boundary (Fin 2))ᶜ : Set (I^(Fin 2))) where
  toFun z := ⟨projUnitSquare z, projUnitSquare_notMem_boundary z.prop⟩
  invFun y := ⟨(y.val 0 : ℝ) + (y.val 1 : ℝ) * Complex.I, by
    have h := Cube.notMem_boundary_iff.1 y.prop
    simpa using ⟨h 0, h 1⟩⟩
  left_inv z := Subtype.ext <| ofReal_projUnitSquare_add_ofReal_projUnitSquare_mul_I <|
    coe_openSquare_subset_reProdIm_Icc z.prop
  right_inv y := Subtype.ext (projUnitSquare_ofReal_add_ofReal_mul_I y.val)
  continuous_toFun := (continuous_projUnitSquare.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have h (i : Fin 2) : Continuous fun y : ((Cube.boundary (Fin 2))ᶜ : Set (I^(Fin 2))) ↦
        ((y.val i : ℝ) : ℂ) :=
      continuous_ofReal.comp (continuous_subtypeVal.comp
        ((continuous_apply i).comp continuous_subtypeVal))
    exact (h 0).add ((h 1).mul continuous_const)

/-- On the open square, the homeomorphism `SymplecticGeometry.openSquareHomeomorph` onto the
complement of the boundary of `I^2` is the clamp onto the closed square. -/
theorem projUnitSquare_eq_openSquareHomeomorph (z : openSquare) :
    projUnitSquare z = openSquareHomeomorph z :=
  (rfl)

@[simp]
theorem coe_openSquareHomeomorph_apply_zero (z : openSquare) :
    ((openSquareHomeomorph z : I^(Fin 2)) 0 : ℝ) = (z : ℂ).re := by
  have h := mem_openSquare_iff.1 z.prop
  rw [← projUnitSquare_eq_openSquareHomeomorph,
    coe_projUnitSquare_apply_zero ⟨h.1.1.le, h.1.2.le⟩]

@[simp]
theorem coe_openSquareHomeomorph_apply_one (z : openSquare) :
    ((openSquareHomeomorph z : I^(Fin 2)) 1 : ℝ) = (z : ℂ).im := by
  have h := mem_openSquare_iff.1 z.prop
  rw [← projUnitSquare_eq_openSquareHomeomorph,
    coe_projUnitSquare_apply_one ⟨h.2.1.le, h.2.2.le⟩]

@[simp]
theorem coe_openSquareHomeomorph_symm_apply (y : ((Cube.boundary (Fin 2))ᶜ : Set (I^(Fin 2)))) :
    (openSquareHomeomorph.symm y : ℂ) = (y.val 0 : ℝ) + (y.val 1 : ℝ) * Complex.I :=
  (rfl)

/-- The collapse `TauCeti.cubeToSphere 2` of the square onto `S²`, read on the open square of
`ℂ` through `z ↦ (re z, im z)`. -/
def openSquareToSphere (z : openSquare) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  TauCeti.cubeToSphere 2 (openSquareHomeomorph z)

theorem openSquareToSphere_def (z : openSquare) :
    openSquareToSphere z = TauCeti.cubeToSphere 2 (openSquareHomeomorph z) :=
  (rfl)

/-- The collapse of the square, read on the open square of `ℂ`, is an open embedding into `S²`. -/
theorem isOpenEmbedding_openSquareToSphere : IsOpenEmbedding openSquareToSphere :=
  (TauCeti.isOpenEmbedding_cubeToSphere_comp_subtypeVal 2).comp
    openSquareHomeomorph.isOpenEmbedding

end SymplecticGeometry

end
