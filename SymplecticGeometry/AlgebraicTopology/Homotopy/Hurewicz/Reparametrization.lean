/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.RiemannSphere
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
import TauCeti.Analysis.Complex.RiemannSurface.FundamentalClass

/-!
# The spherical class under reparametrization of the Riemann sphere

Precomposing a map `v` from the Riemann sphere with a continuous self-map `f` of the sphere
multiplies its spherical class by the degree of `f` for the complex orientation:
`sphericalClass (v ∘ f) = deg f • sphericalClass v`. A biholomorphism of the Riemann sphere, such
as a Möbius transformation, has degree `1`, so it does not change the spherical class of a map
precomposed with it. This covers the reparametrizations of the spheres in a sequence of
pseudoholomorphic spheres: a diffeomorphism of `OnePoint ℂ` that is pseudoholomorphic for the
complex structure on both sides is holomorphic (`TauCeti.isPseudoholomorphic_ofComplexManifold_iff`)
and injective.

The proofs read the spherical class as `v_*[S²]` for the complex orientation
(`SymplecticGeometry.coe_sphericalClass_eq_mapFundamentalClass`) and use Tau Ceti's
`TauCeti.HomologicalOrientation.mapFundamentalClass_comp_eq_degree_smul`, its identification of
the degree of a holomorphic map with its analytic degree
(`TauCeti.RiemannSurface.FiniteHolomorphicMap.degree_complexHomologicalOrientation`), and
`TauCeti.RiemannSurface.degree_eq_one_of_injOn`.

## Main results

* `SymplecticGeometry.sphericalClass_comp_eq_degree_smul`: precomposing with a self-map of the
  sphere multiplies the spherical class by its degree.
* `SymplecticGeometry.sphericalClass_comp_of_mdifferentiable_of_injective`: precomposing with an
  injective holomorphic self-map of the Riemann sphere does not change the spherical class.

## References

* [O. Forster, *Lectures on Riemann Surfaces*][Forster1981], §4 (the degree of a holomorphic map).
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.3 (fundamental classes and degree).
-/

public section

noncomputable section

open Function OnePoint TauCeti TauCeti.RiemannSurface
open scoped Manifold

namespace SymplecticGeometry

variable {X : Type} [TopologicalSpace X]

/-- **Precomposition multiplies the spherical class by the degree**: for a continuous self-map `f`
of the Riemann sphere, the spherical class of `v ∘ f` is the degree of `f`, for the complex
orientation, times the spherical class of `v`. -/
theorem sphericalClass_comp_eq_degree_smul (v : C(OnePoint ℂ, X))
    (f : C(OnePoint ℂ, OnePoint ℂ)) :
    sphericalClass (v.comp f) =
      (complexHomologicalOrientation (OnePoint ℂ)).degree
        (complexHomologicalOrientation (OnePoint ℂ)) Complex.finrank_real_complex f •
        sphericalClass v := by
  ext1
  rw [AddSubgroup.coe_zsmul, coe_sphericalClass_eq_mapFundamentalClass,
    coe_sphericalClass_eq_mapFundamentalClass,
    HomologicalOrientation.mapFundamentalClass_comp_eq_degree_smul _ _ _
      Complex.finrank_real_complex, map_zsmul]

/-- **Invariance under biholomorphisms of the Riemann sphere**: precomposing a map `v` from the
Riemann sphere with an injective holomorphic self-map `g` of the sphere does not change its
spherical class. -/
theorem sphericalClass_comp_of_mdifferentiable_of_injective {g : C(OnePoint ℂ, OnePoint ℂ)}
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (hinj : Injective g) (v : C(OnePoint ℂ, X)) :
    sphericalClass (v.comp g) = sphericalClass v := by
  have hne : ∃ x x', g x ≠ g x' := ⟨∞, ((0 : ℂ) : OnePoint ℂ), hinj.ne (infty_ne_coe 0)⟩
  set f := FiniteHolomorphicMap.ofMDifferentiable hg hne
  have hf : (⟨f, f.holomorphic.continuous⟩ : C(OnePoint ℂ, OnePoint ℂ)) = g :=
    ContinuousMap.ext fun x ↦ by simp [f]
  have h1 : degree f = 1 :=
    degree_eq_one_of_injOn f (x := ∞) (t := Set.univ) Filter.univ_mem
      (fun _ _ _ _ h ↦ hinj (by simpa [f] using h)) fun _ h ↦ hinj (by simpa [f] using h)
  rw [sphericalClass_comp_eq_degree_smul, ← hf,
    FiniteHolomorphicMap.degree_complexHomologicalOrientation, h1, Nat.cast_one, one_smul]

end SymplecticGeometry

end
