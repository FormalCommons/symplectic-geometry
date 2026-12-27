/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.RiemannSphere
import SymplecticGeometry.Analysis.Complex.RiemannSurface.HomologicalDegree

/-!
# The spherical class under biholomorphisms of the Riemann sphere

Precomposing a map `v` from the Riemann sphere with an injective holomorphic self-map `g` of the
sphere, such as a Möbius transformation, does not change its spherical class. This covers the
reparametrizations of the spheres in a sequence of pseudoholomorphic spheres: a diffeomorphism of
`OnePoint ℂ` that is pseudoholomorphic for the complex structure on both sides is holomorphic
(`TauCeti.isPseudoholomorphic_ofComplexManifold_iff`) and injective.

The proof combines `SymplecticGeometry.sphericalClass_comp_eq_degree_smul` with
`TauCeti.RiemannSurface.degree_complexHomologicalOrientation_eq_one_of_injective`: such a `g` has
degree `1` for the complex orientation.

## Main results

* `SymplecticGeometry.sphericalClass_comp_of_mdifferentiable_of_injective`: precomposing with an
  injective holomorphic self-map of the Riemann sphere does not change the spherical class.

## References

* [O. Forster, *Lectures on Riemann Surfaces*][Forster1981], §4 (the degree of a holomorphic map).
-/

public section

open Function
open scoped Manifold

namespace SymplecticGeometry

variable {X : Type} [TopologicalSpace X]

/-- **Invariance under biholomorphisms of the Riemann sphere**: precomposing a map `v` from the
Riemann sphere with an injective holomorphic self-map `g` of the sphere does not change its
spherical class. -/
theorem sphericalClass_comp_of_mdifferentiable_of_injective {g : C(OnePoint ℂ, OnePoint ℂ)}
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (hinj : Injective g) (v : C(OnePoint ℂ, X)) :
    sphericalClass (v.comp g) = sphericalClass v := by
  rw [sphericalClass_comp_eq_degree_smul,
    TauCeti.RiemannSurface.degree_complexHomologicalOrientation_eq_one_of_injective hg hinj,
    one_smul]

end SymplecticGeometry

end
