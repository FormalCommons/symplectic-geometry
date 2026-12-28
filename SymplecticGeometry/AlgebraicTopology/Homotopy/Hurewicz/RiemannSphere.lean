/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.Spherical
public import TauCeti.Geometry.Manifold.Instances.OnePoint.FundamentalClass
import SymplecticGeometry.AlgebraicTopology.Singular.EqOnCover

/-!
# The spherical class of a map from the Riemann sphere

A continuous map `v : OnePoint ℂ → X` has a class `SymplecticGeometry.sphericalClass v` in the
group `TauCeti.sphericalClasses X 1 ⊆ H₂(X; ℤ)` of spherical classes: the Hurewicz class of the
sphere `v_*[riemannSphereSquare] ∈ π₂(X, v ∞)`, where `TauCeti.riemannSphereSquare` is Tau Ceti's
standard sphere `I² / ∂I² → OnePoint ℂ`.

**Orientation.** The class is taken for the complex orientation of the Riemann sphere: by Tau
Ceti's `TauCeti.uliftIntIso_mapFundamentalClass_eq` it is the class `v_*[S²]` of the fundamental
class of `complexHomologicalOrientation (OnePoint ℂ)`
(`SymplecticGeometry.coe_sphericalClass_eq_mapFundamentalClass`). This is the orientation with
which Tau Ceti forms the classes of maps from compact Riemann surfaces (such as
`TauCeti.normalizationClass`), and for which a sphere that is holomorphic for a tame almost
complex structure has nonnegative symplectic area. So the class carries no sign of its own; a
sign enters only where a sphere is glued to another surface:

* In `SymplecticGeometry.Floer.DiscClass` a pair `(D, h)` stands for the disc class `D - h`, and a
  spherical class `h'` acts by `(D, h) ↦ (D, h + h')`
  (`SymplecticGeometry.InducedAddTorsor.vadd_mk`). So the disc obtained by gluing the sphere `v`
  to a disc of class `q` has class `-sphericalClass v +ᵥ q`.
* Tau Ceti's `TauCeti.Floer.insertSphere a` glues the loop of loops `-a` along a cylinder or pair
  of pants `P`: the Floer surface is `P` with the opposite orientation, so the sphere enters that
  surface with the class of `a`. This agrees with the sign of `sphericalClass`.
* In `SymplecticGeometry.Floer.PreTrajectory` the sphere `v`, with its complex orientation, is
  glued to a cylinder with its complex orientation, and changes the class of cylinders by
  `-sphericalClass v` (`SymplecticGeometry.Floer.PreTrajectory.val_vsub_chain_cylinderClass`).

## Main definitions

* `SymplecticGeometry.sphericalClass v`: the spherical class of `v : C(OnePoint ℂ, X)`.
* `SymplecticGeometry.sphericalClassFun v`: the same for a map `v : OnePoint ℂ → X`, extended by
  `0` to the maps that are not continuous.

## Main results

* `SymplecticGeometry.sphericalClass_def`: it is the image of `v_*[riemannSphereSquare]` under the
  Hurewicz homomorphism `SymplecticGeometry.hurewiczSphericalHom (v ∞) 1`.
* `SymplecticGeometry.coe_sphericalClass_eq_mapFundamentalClass`: in `H₂(X; ℤ)` it is the class
  `v_*[S²]` for the complex orientation.
* `SymplecticGeometry.sphericalClass_const`: a constant map has class `0`; so does
  `sphericalClassFun` (`SymplecticGeometry.sphericalClassFun_const`).
* `SymplecticGeometry.sphericalClass_comp`: naturality under continuous maps `X → Y`.
* `SymplecticGeometry.sphericalClass_eq_of_homotopic`: freely homotopic maps have the same class.
* `SymplecticGeometry.sphericalClass_comp_of_homotopic_id`: precomposing with a self-map of the
  sphere that is homotopic to the identity leaves the class unchanged.
* `SymplecticGeometry.sphericalClass_add_eq_of_eqOn_swap`: if maps `f₁ f₂ g₁ g₂` satisfy
  `f₁ = g₁`, `f₂ = g₂` on an open set `U` and `f₁ = g₂`, `f₂ = g₁` on an open set `V`, with
  `U ∪ V` the whole sphere, then `[f₁] + [f₂] = [g₁] + [g₂]`.
* `SymplecticGeometry.sphericalClass_comp_eq_degree_smul`: precomposing with a self-map of the
  sphere multiplies the class by the degree of the self-map for the complex orientation.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.1 (Proposition 2.21, small chains,
  for `sphericalClass_add_eq_of_eqOn_swap`), Section 3.3 (fundamental classes) and Section 4.2
  (the Hurewicz map).
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory HomotopyGroup OnePoint TauCeti
open scoped Topology Topology.Homotopy

namespace SymplecticGeometry

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The **spherical class** of a continuous map `v` from the Riemann sphere: the Hurewicz class in
`TauCeti.sphericalClasses X 1` of the sphere `v_*[riemannSphereSquare] ∈ π₂(X, v ∞)`. It is the
class `v_*[S²]` for the complex orientation of `OnePoint ℂ`
(`SymplecticGeometry.coe_sphericalClass_eq_mapFundamentalClass`). -/
def sphericalClass (v : C(OnePoint ℂ, X)) : sphericalClasses X 1 :=
  hurewiczSphericalHom (v ∞) 1
    (Additive.ofMul (map v rfl (⟦riemannSphereSquare⟧ : π_ 2 (OnePoint ℂ) ∞)))

/-- The spherical class of `v` is the image of `v_*[riemannSphereSquare]` under the Hurewicz
homomorphism into the spherical classes at `v ∞`. -/
theorem sphericalClass_def (v : C(OnePoint ℂ, X)) :
    sphericalClass v = hurewiczSphericalHom (v ∞) 1
      (Additive.ofMul (map v rfl (⟦riemannSphereSquare⟧ : π_ 2 (OnePoint ℂ) ∞))) :=
  (rfl)

/-- In `H₂(X; ℤ)`, the spherical class of `v` is the integral Hurewicz class of
`v_*[riemannSphereSquare]`. -/
@[simp]
theorem coe_sphericalClass (v : C(OnePoint ℂ, X)) :
    (sphericalClass v : _) = hurewiczIntHom X (v ∞) 1
      (Additive.ofMul (map v rfl (⟦riemannSphereSquare⟧ : π_ 2 (OnePoint ℂ) ∞))) := by
  rw [sphericalClass_def, coe_hurewiczSphericalHom]

/-- **The spherical class of `v` is `v_*[S²]`**: in `H₂(X; ℤ)`, the spherical class of `v` is the
image under `v` of the fundamental class of the complex orientation of the Riemann sphere, read
with coefficients `ℤ`. -/
theorem coe_sphericalClass_eq_mapFundamentalClass (v : C(OnePoint ℂ, X)) :
    (sphericalClass v : _) =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).app (TopCat.of X)).hom
        ((complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
          Complex.finrank_real_complex v) := by
  rw [coe_sphericalClass, uliftIntIso_mapFundamentalClass_eq]

/-- A constant map from the Riemann sphere has spherical class `0`. -/
@[simp]
theorem sphericalClass_const (x : X) : sphericalClass (ContinuousMap.const (OnePoint ℂ) x) = 0 := by
  ext1
  rw [coe_sphericalClass, AddSubgroup.coe_zero]
  exact (congrArg (fun a ↦ hurewiczIntHom X x 1 (Additive.ofMul a))
    (map_continuousMap_const_apply_eq_one x rfl _)).trans (map_zero _)

open Classical in
/-- The spherical class of a map `v : OnePoint ℂ → X` that is not assumed continuous: its
`sphericalClass` if it is continuous, and `0` otherwise. This lets the class be summed, like any
function of maps, over families of maps whose continuity is known only term by term. -/
def sphericalClassFun (v : OnePoint ℂ → X) : sphericalClasses X 1 :=
  if hv : Continuous v then sphericalClass ⟨v, hv⟩ else 0

open Classical in
/-- The definition of `sphericalClassFun`. -/
theorem sphericalClassFun_def (v : OnePoint ℂ → X) :
    sphericalClassFun v = if hv : Continuous v then sphericalClass ⟨v, hv⟩ else 0 :=
  (rfl)

/-- On a continuous map, `sphericalClassFun` is its spherical class. -/
theorem sphericalClassFun_of_continuous {v : OnePoint ℂ → X} (hv : Continuous v) :
    sphericalClassFun v = sphericalClass ⟨v, hv⟩ := by
  simp only [sphericalClassFun_def, hv, dite_true]

/-- On a map that is not continuous, `sphericalClassFun` is `0`. -/
theorem sphericalClassFun_of_not_continuous {v : OnePoint ℂ → X} (hv : ¬Continuous v) :
    sphericalClassFun v = 0 := by
  simp only [sphericalClassFun_def, hv, dite_false]

/-- On a bundled continuous map, `sphericalClassFun` is its spherical class. -/
@[simp]
theorem sphericalClassFun_coe (v : C(OnePoint ℂ, X)) : sphericalClassFun v = sphericalClass v :=
  sphericalClassFun_of_continuous v.continuous

/-- A constant map has `sphericalClassFun` equal to `0`. -/
@[simp]
theorem sphericalClassFun_const (x : X) : sphericalClassFun (fun _ : OnePoint ℂ ↦ x) = 0 :=
  (sphericalClassFun_of_continuous continuous_const).trans (sphericalClass_const x)

/-- **Naturality of the spherical class**: the spherical class of `f ∘ v` is the image of that of
`v` under the map `f_*` of spherical classes. -/
theorem sphericalClass_comp (f : C(X, Y)) (v : C(OnePoint ℂ, X)) :
    sphericalClass (f.comp v) = sphericalClassesMap f 1 (sphericalClass v) := by
  ext1
  rw [coe_sphericalClass, coe_sphericalClassesMap, coe_sphericalClass]
  exact (congrArg (fun a ↦ hurewiczIntHom Y (f (v ∞)) 1 (Additive.ofMul a))
    (map_comp_apply f rfl v rfl _)).symm.trans (hurewiczIntHom_map f rfl _)

/-- **Homotopy invariance of the spherical class**: freely homotopic maps from the Riemann sphere,
with no base point fixed along the homotopy, have the same spherical class. -/
theorem sphericalClass_eq_of_homotopic {v w : C(OnePoint ℂ, X)} (h : v.Homotopic w) :
    sphericalClass v = sphericalClass w := by
  ext1
  rw [coe_sphericalClass_eq_mapFundamentalClass, coe_sphericalClass_eq_mapFundamentalClass,
    HomologicalOrientation.mapFundamentalClass_eq_of_homotopic _ _ h]

/-- Precomposing with a self-map of the Riemann sphere that is homotopic to the identity does not
change the spherical class. -/
theorem sphericalClass_comp_of_homotopic_id (v : C(OnePoint ℂ, X))
    {g : C(OnePoint ℂ, OnePoint ℂ)} (hg : g.Homotopic (ContinuousMap.id _)) :
    sphericalClass (v.comp g) = sphericalClass v := by
  simpa using sphericalClass_eq_of_homotopic ((ContinuousMap.Homotopic.refl v).comp hg)

/-- **Spherical classes of maps that agree crosswise on an open cover.** Let the Riemann sphere be
the union of open sets `U` and `V`, and let `f₁ f₂ g₁ g₂ : C(OnePoint ℂ, X)` satisfy `f₁ = g₁`,
`f₂ = g₂` on `U` and `f₁ = g₂`, `f₂ = g₁` on `V`. Then the spherical classes satisfy
`[f₁] + [f₂] = [g₁] + [g₂]`. -/
theorem sphericalClass_add_eq_of_eqOn_swap {U V : Set (OnePoint ℂ)} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : U ∪ V = Set.univ) {f₁ f₂ g₁ g₂ : C(OnePoint ℂ, X)}
    (h₁U : Set.EqOn f₁ g₁ U) (h₂U : Set.EqOn f₂ g₂ U) (h₁V : Set.EqOn f₁ g₂ V)
    (h₂V : Set.EqOn f₂ g₁ V) :
    sphericalClass f₁ + sphericalClass f₂ = sphericalClass g₁ + sphericalClass g₂ := by
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))
  have H : F.map (TopCat.ofHom f₁) + F.map (TopCat.ofHom f₂) =
      F.map (TopCat.ofHom g₁) + F.map (TopCat.ofHom g₂) := by
    simp only [F, TauCeti.singularHomologyFunctor_obj_map]
    exact ContinuousMap.homologyMap_add_eq_of_eqOn_swap _ hU hV hUV h₁U h₂U h₁V h₂V 2
  ext1
  simp only [AddSubgroup.coe_add, coe_sphericalClass_eq_mapFundamentalClass, ← map_add,
    TauCeti.HomologicalOrientation.mapFundamentalClass_def]
  congr 1
  -- The fundamental class is typed in `SSet.homology`, which `LinearMap.add_apply` does not see
  -- through, so the sum of the two maps is applied by `exact`.
  exact congrArg (fun φ ↦ φ.hom
    ((TauCeti.complexHomologicalOrientation (OnePoint ℂ)).fundamentalClass
      Complex.finrank_real_complex)) H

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

end SymplecticGeometry

end
