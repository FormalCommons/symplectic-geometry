/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.RiemannSphere
public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Basic
import Mathlib.Algebra.BigOperators.Finprod
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

/-!
# Spheres in the path component of a loop act on its classes of cylinders

The classes of cylinders `SymplecticGeometry.CylinderClass x y` from a loop `x` to a loop `y` form
a torsor under the torus classes `SymplecticGeometry.torusClasses (ZerothHomotopy.mk x)` of the
class of `x`. This file shows that the spherical class of a map from the Riemann sphere whose image
meets the path component of the base point `x 0` is such a torus class, and so is a finite sum of
spherical classes of such spheres. So a sphere, or a tree of spheres, attached to a cylinder from
`x` to `y` changes its class of cylinders by `+ᵥ`.

## Main results

* `SymplecticGeometry.sphericalClass_mem_torusClasses`: if a point of the sphere
  `v : C(OnePoint ℂ, X)` is joined to `x 0` by a path, then `sphericalClass v` lies in
  `torusClasses (ZerothHomotopy.mk x)`. The Riemann sphere is path connected, so `v ∞` is joined
  to `x 0`, and the spherical class is a Hurewicz class at `v ∞`
  (`SymplecticGeometry.coe_sphericalClass`), which
  `SymplecticGeometry.range_hurewiczIntHom_le_torusClasses` places among the torus classes.
* `SymplecticGeometry.coe_finsum_mem_torusClasses`: a `finsum` of spherical classes, each of which
  is a torus class of `c`, is a torus class of `c`. Applied once to each binder, it handles the
  nested `finsum` over the spheres attached to one cylinder of a pre-trajectory.
* `SymplecticGeometry.coe_finsum_sphericalClass_mem_torusClasses`: the `finsum` of the spherical
  classes of a family of spheres, each meeting the path component of `x 0`, lies in
  `torusClasses (ZerothHomotopy.mk x)`.

## References

* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1
-/

public section

open TauCeti

namespace SymplecticGeometry

variable {X : Type} [TopologicalSpace X] {x : C(AddCircle (1 : ℝ), X)}

/-- The spherical class of a sphere `v : C(OnePoint ℂ, X)` that has a point `v z` joined by a path
to the base point `x 0` of the loop `x` is a torus class of the class of `x`, so it acts on the
classes of cylinders from `x`. -/
theorem sphericalClass_mem_torusClasses {v : C(OnePoint ℂ, X)} {z : OnePoint ℂ}
    (hz : Joined (v z) (x 0)) :
    ↑(sphericalClass v) ∈ torusClasses (ZerothHomotopy.mk x) := by
  rw [coe_sphericalClass]
  exact range_hurewiczIntHom_le_torusClasses
    (((PathConnectedSpace.joined _ z).map v.continuous).trans hz) ⟨_, rfl⟩

/-- A `finsum` of spherical classes that are all torus classes of the class `c` of loops is a
torus class of `c`. The index may be a proposition, so that the lemma applies to each binder of a
nested `finsum`. -/
theorem coe_finsum_mem_torusClasses {ι : Sort*} {c : ZerothHomotopy C(AddCircle (1 : ℝ), X)}
    {f : ι → sphericalClasses X 1} (h : ∀ i, ↑(f i) ∈ torusClasses c) :
    ↑(∑ᶠ i, f i) ∈ torusClasses c :=
  finsum_induction (fun a : sphericalClasses X 1 ↦ ↑a ∈ torusClasses c)
    (zero_mem _) (fun _ _ ha hb ↦ add_mem ha hb) h

/-- The `finsum` of the spherical classes of a family of spheres, each of which has a point joined
by a path to the base point `x 0` of the loop `x`, is a torus class of the class of `x`. -/
theorem coe_finsum_sphericalClass_mem_torusClasses {ι : Sort*} {v : ι → C(OnePoint ℂ, X)}
    (h : ∀ i, ∃ z, Joined (v i z) (x 0)) :
    ↑(∑ᶠ i, sphericalClass (v i)) ∈ torusClasses (ZerothHomotopy.mk x) :=
  coe_finsum_mem_torusClasses fun i ↦
    let ⟨_, hz⟩ := h i
    sphericalClass_mem_torusClasses hz

end SymplecticGeometry

end
