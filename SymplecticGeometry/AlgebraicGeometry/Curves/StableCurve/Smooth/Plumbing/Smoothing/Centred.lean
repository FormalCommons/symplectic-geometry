/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Neck

/-!
# Coordinates centred at the flag points of a tree of spheres

The smoothing `TreeCurve.smoothing` of `Smoothing/Basic.lean` takes invertible coordinate
matrices `Z e` at the branches, vectors `y p` of homogeneous coordinates of the special points
with `y (.inl e) = Z e *ᵥ ![0, 1]`, of which two on one component are dependent only if they are
equal, and radii that fit the necks. This file gives one canonical such choice, read off the
positions of the special points.

For a point `z` of the projective line, `OnePoint.centredMatrix z` is the matrix of the Möbius
coordinate centred at `z`: for `z = a ∈ K` the translation `u ↦ u + a`, so that the coordinate is
`z - a`, and for `z = ∞` the inversion `u ↦ 1 / u`, so that the coordinate is `1 / z`. It sends
`![0, 1]` to the homogeneous coordinates `OnePoint.toHomogeneous z`
(`OnePoint.centredMatrix_mulVec_zero_one`), and its determinant is `1` or `-1`.

For a tree of spheres `C`, `TreeCurve.centredCoord C e` is the matrix centred at the flag point of
the branch `e`, and `TreeCurve.specialVector C p` the homogeneous coordinates of the special point
`p`. Two special points of one component have dependent vectors only if they are equal
(`TreeCurve.eq_of_det_specialVector_eq_zero`), since the special points of a component are
distinct; so some radii fit all gluing parameters near `0`
(`TreeCurve.exists_eventually_neckDiscs_centredCoord`, from
`TreeCurve.exists_eventually_neckDiscs`). In these coordinates the plumbing at a node with flag
points `a` and `a'` in `K` identifies the points with `(z - a) * (z' - a') = τ f`, as in Pardon's
§C.1.

## Main definitions

* `OnePoint.centredMatrix`: the Möbius coordinate centred at a point of the projective line.
* `SymplecticGeometry.StableCurve.TreeCurve.centredCoord`: the coordinates centred at the flag
  points of a tree of spheres.
* `SymplecticGeometry.StableCurve.TreeCurve.specialVector`: the homogeneous coordinates of its
  special points.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.eq_of_det_specialVector_eq_zero`: the hypothesis `hy`
  of `TreeCurve.smoothing` for these vectors.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_eventually_neckDiscs_centredCoord`: radii
  that fit the necks of all small gluing parameters in these coordinates.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public noncomputable section

open Filter Topology TauCeti NodalGluing
open scoped Matrix

namespace OnePoint

variable {K : Type*} [Field K]

/-- **The Möbius coordinate centred at a point of the projective line.** The matrix of the map
`u ↦ u + a` for `z = a ∈ K` and of `u ↦ 1 / u` for `z = ∞`: it sends `0` to `z`, and the
coordinate that it gives near `z` is `z - a`, or `1 / z` at `∞`. -/
def centredMatrix (z : OnePoint K) : Matrix (Fin 2) (Fin 2) K :=
  z.elim !![0, 1; 1, 0] fun a ↦ !![1, a; 0, 1]

theorem centredMatrix_def (z : OnePoint K) :
    centredMatrix z = z.elim !![0, 1; 1, 0] fun a ↦ !![1, a; 0, 1] :=
  (rfl)

@[simp]
theorem centredMatrix_coe (a : K) : centredMatrix (a : OnePoint K) = !![1, a; 0, 1] := by
  rw [centredMatrix_def, elim_some]

@[simp]
theorem centredMatrix_infty : centredMatrix (∞ : OnePoint K) = !![0, 1; 1, 0] := by
  rw [centredMatrix_def, elim_infty]

/-- The centred matrix sends `![0, 1]`, the point `0`, to the homogeneous coordinates of its
centre. -/
theorem centredMatrix_mulVec_zero_one (z : OnePoint K) :
    centredMatrix z *ᵥ ![0, 1] = toHomogeneous z := by
  induction z using OnePoint.rec with
  | infty => ext i; fin_cases i <;> simp
  | coe a => ext i; fin_cases i <;> simp

/-- The centred matrix is invertible. -/
theorem det_centredMatrix_ne_zero (z : OnePoint K) : (centredMatrix z).det ≠ 0 := by
  induction z using OnePoint.rec with
  | infty => simp
  | coe a => simp

end OnePoint

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L : Type*} (C : TreeCurve L)

/-- **The coordinates centred at the flag points.** The matrix of the branch `e` is the Möbius
coordinate centred at the flag point of `e` on the component of its source. -/
def centredCoord (e : (serreGraph C.data).E) : Matrix (Fin 2) (Fin 2) ℂ :=
  OnePoint.centredMatrix (flagPoint C.data e).2

theorem centredCoord_def (e : (serreGraph C.data).E) :
    C.centredCoord e = OnePoint.centredMatrix (flagPoint C.data e).2 :=
  (rfl)

/-- The homogeneous coordinates `OnePoint.toHomogeneous` of the position of a special point. -/
def specialVector (p : C.Flag × Bool ⊕ L) : Fin 2 → ℂ :=
  OnePoint.toHomogeneous (C.marking.specialPoint p).2

theorem specialVector_def (p : C.Flag × Bool ⊕ L) :
    C.specialVector p = OnePoint.toHomogeneous (C.marking.specialPoint p).2 :=
  (rfl)

/-- The centred coordinates are invertible. -/
theorem det_centredCoord_ne_zero (e : (serreGraph C.data).E) : (C.centredCoord e).det ≠ 0 := by
  rw [centredCoord_def]
  exact OnePoint.det_centredMatrix_ne_zero _

/-- The vector of a flag point is its centred coordinate applied to `![0, 1]`. -/
theorem specialVector_inl (e : (serreGraph C.data).E) :
    C.specialVector (.inl e) = C.centredCoord e *ᵥ ![0, 1] := by
  rw [specialVector_def, centredCoord_def, OnePoint.centredMatrix_mulVec_zero_one]
  exact congrArg (fun x ↦ OnePoint.toHomogeneous x.2) (C.marking.specialPoint_inl e)

/-- **Special points with dependent vectors are equal.** Two special points of one component
whose vectors `TreeCurve.specialVector` are linearly dependent are equal. -/
theorem eq_of_det_specialVector_eq_zero (p q : C.Flag × Bool ⊕ L)
    (hpq : (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1)
    (h : (Matrix.of ![C.specialVector p, C.specialVector q]).det = 0) : p = q := by
  rw [specialVector_def, specialVector_def,
    ← OnePoint.ofHomogeneous_eq_ofHomogeneous_iff (OnePoint.toHomogeneous_ne_zero _)
      (OnePoint.toHomogeneous_ne_zero _),
    OnePoint.ofHomogeneous_toHomogeneous, OnePoint.ofHomogeneous_toHomogeneous] at h
  exact C.marking.specialPoint_injective (Sigma.ext hpq (heq_of_eq h))

/-- **Radii for small gluing parameters in centred coordinates.** Some radii fit the coordinates
centred at the flag points, the homogeneous coordinates of the special points, and every gluing
parameter near `0`. -/
theorem exists_eventually_neckDiscs_centredCoord [Finite L] :
    ∃ r : C.Flag → ℝ, ∀ᶠ τ in 𝓝 (0 : C.Flag → ℂ),
      C.NeckDiscs C.centredCoord C.specialVector τ r :=
  C.exists_eventually_neckDiscs C.det_centredCoord_ne_zero C.specialVector
    C.eq_of_det_specialVector_eq_zero C.specialVector_inl

end TreeCurve

end SymplecticGeometry.StableCurve

end
