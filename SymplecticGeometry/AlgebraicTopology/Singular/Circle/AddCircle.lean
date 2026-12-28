/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.AddCircle
public import TauCeti.AlgebraicTopology.Singular.Circle
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.Geometry.Sphere.Circle
import SymplecticGeometry.AlgebraicTopology.Singular.Circle.Basic
import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.One

/-!
# The singular homology of `ℝ / pℤ` with coefficients in a ring

For `p ≠ 0` and a ring `k : Type`, this file computes the singular homology of the additive
circle `ℝ / pℤ` (`AddCircle p`) with coefficients `ModuleCat.of k k`, by carrying Tau Ceti's
results on `TopCat.sphere 1` along the homeomorphism `AddCircle.homeomorphSphere`. With
`k = ULift ℤ` and `p = 1` these are the coefficients of orientation modules and the model circle.

* In degree `1`, the class `AddCircle.singularHomologyGenerator p k` is the image of Tau Ceti's
  standard generator `TauCeti.singularHomologyTopCatSphereGenerator k 0` under the inverse of
  `AddCircle.homeomorphSphere` (`AddCircle.singularHomologyGenerator_def`). Its coordinate
  `AddCircle.singularHomologyGeneratorCoord p k : H₁(ℝ / pℤ; k) ≃ₗ[k] k` sends it to `1`, so every
  class is `m • g` for a unique `m : k`
  (`AddCircle.existsUnique_eq_smul_singularHomologyGenerator`).
* The map `AddCircle.toCircle : ℝ / pℤ → Circle` carries the generator to the generator
  `(Circle.singularHomologyOneIso _).inv 1` of `H₁(Circle; k)`
  (`AddCircle.map_toCircle_singularHomologyGenerator`). It carries the circuit `t ↦ [t p]` to the
  loop `t ↦ exp(2πit)` of `Circle`, whose class the library's `Circle.ιHomology₁_simplex₁_expLoop`
  computes as minus that generator, with coefficients in any `ℤ`-module
  (`AddCircle.ιHomology₁_circuitSimplex_comp_map_toCircle`).
* Hence, with integer coefficients, the generator is **minus** Tau Ceti's circuit class
  `AddCircle.fundamentalClass p`, the class of the loop `t ↦ [t p]`, for every `p ≠ 0`
  (`AddCircle.singularHomologyGenerator_int_eq_neg_fundamentalClass`).
* In degree `0`, every class is a multiple of the class of a point: this is Tau Ceti's
  `TauCeti.singularHomology₀_eq_smul_singularHomology₀Section`, which applies to `AddCircle p` as
  it is path-connected.
* In degrees `q ≥ 2` the homology vanishes, with coefficients in any object of an abelian
  category (`AddCircle.isZero_singularHomology_of_two_le`).
* With coefficients in any free `k`-module, the homology is free in every degree
  (`AddCircle.free_singularHomology`), and so projective, as the Künneth theorem for a factor with
  projective homology asks. This is Tau Ceti's `ModuleCat.free_singularHomology_sphere` carried
  along the homeomorphism, as Tau Ceti's `ModuleCat.free_singularHomology_pi_addCircle` does for
  a torus.

The generator section adapts Tau Ceti's `TopCatSphereGenerator` section of
`Singular/Sphere.lean`: the proofs of
`AddCircle.singularHomologyGeneratorCoord_singularHomologyGenerator` and
`AddCircle.existsUnique_eq_smul_singularHomologyGenerator` follow those of
`TauCeti.singularHomologyTopCatSphereGeneratorCoord_singularHomologyTopCatSphereGenerator` and
`TauCeti.exists_eq_smul_singularHomologyTopCatSphereGenerator`. The proof of
`AddCircle.isZero_singularHomology_of_two_le` follows that of
`TauCeti.isZero_singularHomology_circle_of_two_le`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1: Proposition 2.7
  (`H₀` of a path-connected space) and Corollary 2.14 (the homology of spheres).
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti AlgebraicTopology

namespace AddCircle

universe u v

variable (p : ℝ) [NeZero p]

/-- The homeomorphism `AddCircle.homeomorphCircle`, as an isomorphism of `TopCat`, is the map
`AddCircle.toCircle`. -/
theorem isoOfHomeo_homeomorphCircle_hom :
    (TopCat.isoOfHomeo (X := TopCat.of (AddCircle p)) (Y := TopCat.of Circle)
      (homeomorphCircle (NeZero.ne p))).hom = TopCat.ofHom ⟨toCircle, continuous_toCircle⟩ := by
  ext x
  simp [homeomorphCircle_apply]

section Generator

variable (k : Type) [Ring k]

/-- **The generator of `H₁(ℝ / pℤ; k)`**: Tau Ceti's standard generator of
`H₁(TopCat.sphere 1; k)`, carried to `ℝ / pℤ` by the inverse of the homeomorphism
`AddCircle.homeomorphSphere`. -/
def singularHomologyGenerator :
    ((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).obj
      (TopCat.of (AddCircle p)) :=
  ((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).map
    (TopCat.isoOfHomeo (homeomorphSphere.{0} (NeZero.ne p))).inv
    (singularHomologyTopCatSphereGenerator k 0)

theorem singularHomologyGenerator_def :
    singularHomologyGenerator p k =
      ((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).map
        (TopCat.isoOfHomeo (homeomorphSphere.{0} (NeZero.ne p))).inv
        (singularHomologyTopCatSphereGenerator k 0) :=
  (rfl)

/-- **The coordinate along the generator of `H₁(ℝ / pℤ; k)`**: the linear equivalence
`H₁(ℝ / pℤ; k) ≃ₗ[k] k` that the homeomorphism `AddCircle.homeomorphSphere` and Tau Ceti's
coordinate `TauCeti.singularHomologyTopCatSphereGeneratorCoord` on `TopCat.sphere 1` give. It
sends `AddCircle.singularHomologyGenerator p k` to `1`. -/
def singularHomologyGeneratorCoord :
    ((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).obj
      (TopCat.of (AddCircle p)) ≃ₗ[k] k :=
  (((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).mapIso
      (TopCat.isoOfHomeo (homeomorphSphere.{0} (NeZero.ne p)))).toLinearEquiv.trans
    (singularHomologyTopCatSphereGeneratorCoord k 0)

/-- The inverse of the coordinate sends `1` to the generator. -/
@[simp]
theorem singularHomologyGeneratorCoord_symm_one :
    (singularHomologyGeneratorCoord p k).symm 1 = singularHomologyGenerator p k := by
  simp [singularHomologyGeneratorCoord, singularHomologyGenerator_def]

/-- The coordinate of the generator is `1`. -/
@[simp]
theorem singularHomologyGeneratorCoord_singularHomologyGenerator :
    singularHomologyGeneratorCoord p k (singularHomologyGenerator p k) = 1 := by
  rw [← singularHomologyGeneratorCoord_symm_one, LinearEquiv.apply_symm_apply]

/-- A class of `H₁(ℝ / pℤ; k)` is its coordinate times the generator. -/
theorem eq_singularHomologyGeneratorCoord_smul_singularHomologyGenerator
    (x : ((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).obj
      (TopCat.of (AddCircle p))) :
    x = singularHomologyGeneratorCoord p k x • singularHomologyGenerator p k := by
  rw [← singularHomologyGeneratorCoord_symm_one, ← LinearEquiv.map_smul, smul_eq_mul, mul_one,
    LinearEquiv.symm_apply_apply]

/-- **Every class of `H₁(ℝ / pℤ; k)` is a unique multiple of the generator.** -/
theorem existsUnique_eq_smul_singularHomologyGenerator
    (x : ((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).obj
      (TopCat.of (AddCircle p))) :
    ∃! m : k, x = m • singularHomologyGenerator p k := by
  refine ⟨_, eq_singularHomologyGeneratorCoord_smul_singularHomologyGenerator p k x, ?_⟩
  rintro m rfl
  rw [map_smul, singularHomologyGeneratorCoord_singularHomologyGenerator, smul_eq_mul, mul_one]

/-- **The generator of `H₁(ℝ / pℤ; k)` is carried to that of `Circle`.** The map
`AddCircle.toCircle : ℝ / pℤ → Circle` sends `AddCircle.singularHomologyGenerator p k` to the
generator `(Circle.singularHomologyOneIso _).inv 1` of `H₁(Circle; k)`. -/
theorem map_toCircle_singularHomologyGenerator :
    ((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).map
        (TopCat.ofHom ⟨toCircle, continuous_toCircle⟩) (singularHomologyGenerator p k) =
      (Circle.singularHomologyOneIso (ModuleCat.of k k)).inv 1 := by
  have he : (TopCat.isoOfHomeo (homeomorphSphere.{0} (NeZero.ne p))).inv ≫
      TopCat.ofHom ⟨toCircle, continuous_toCircle⟩ = sphereOneIsoCircleUnlifted.hom := by
    rw [← isoOfHomeo_homeomorphCircle_hom]
    ext x
    rw [ConcreteCategory.comp_apply, sphereOneIsoCircleUnlifted_hom_apply]
    simp
  rw [singularHomologyGenerator_def, ← ConcreteCategory.comp_apply, ← Functor.map_comp, he,
    Circle.singularHomologyOneIso_inv, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    singularHomologyTopCatSphereGenerator_def]

end Generator

/-- **The circuit of `ℝ / pℤ`, carried to the circle, has class minus the generator.** The class
of the circuit `t ↦ [t p]` of `ℝ / pℤ`, carried to `Circle` by `AddCircle.toCircle`, is
`-(Circle.singularHomologyOneIso A).inv`: its image is the loop `Circle.expLoop`, whose class is
minus the generator. -/
theorem ιHomology₁_circuitSimplex_comp_map_toCircle (A : ModuleCat.{0} ℤ) :
    SSet.ιHomology₁ A _ (circuitSimplex p) (δ_zero_circuitSimplex_eq_δ_one p) ≫
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj A).map
        (TopCat.ofHom ⟨toCircle, continuous_toCircle⟩) =
      -(Circle.singularHomologyOneIso A).inv := by
  refine (SSet.ιHomology₁_homologyMap _ _ _ _).trans ?_
  rw [← Circle.ιHomology₁_simplex₁_expLoop]
  congr 1
  rw [circuitSimplex_def, TopCat.toSSet_map_app_simplex₁]
  congr 1
  refine ContinuousMap.ext fun t ↦ ?_
  have hp := NeZero.ne p
  simp only [ContinuousMap.comp_apply, TopCat.hom_ofHom, ContinuousMap.coe_mk,
    Path.coe_toContinuousMap, zsmulLoop_zero_apply_eq_coe, Int.cast_one, one_mul,
    toCircle_apply_mk, Circle.expLoop_apply]
  congr 1
  field_simp

/-- **The generator of `H₁(ℝ / pℤ; ℤ)` is minus the circuit class.** With integer coefficients,
`AddCircle.singularHomologyGenerator p ℤ` is `-AddCircle.fundamentalClass p`, the negative of Tau
Ceti's class of the loop `t ↦ [t p]`; this holds for every `p ≠ 0`, of either sign. -/
theorem singularHomologyGenerator_int_eq_neg_fundamentalClass :
    singularHomologyGenerator p ℤ = -fundamentalClass p := by
  have : IsIso (TopCat.ofHom ⟨toCircle, continuous_toCircle⟩ :
      TopCat.of (AddCircle p) ⟶ TopCat.of Circle) :=
    isoOfHomeo_homeomorphCircle_hom p ▸ inferInstance
  set H := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)
  -- `fundamentalClass p` lies in the homology of `singularChains ℤ`, which is the degree-`1`
  -- object of `H` only after unfolding, so the steps below are stated as terms of `H`.
  have hr : H.map (TopCat.ofHom ⟨toCircle, continuous_toCircle⟩) (fundamentalClass p) =
      -(Circle.singularHomologyOneIso (ModuleCat.of ℤ ℤ)).inv 1 := by
    rw [← ιHomology₁_circuitSimplex]
    exact congr(($(ιHomology₁_circuitSimplex_comp_map_toCircle p (ModuleCat.of ℤ ℤ))).hom 1)
  have hn : H.map (TopCat.ofHom ⟨toCircle, continuous_toCircle⟩) (-fundamentalClass p) =
      -H.map (TopCat.ofHom ⟨toCircle, continuous_toCircle⟩) (fundamentalClass p) := map_neg _ _
  apply (ConcreteCategory.bijective_of_isIso
    (H.map (TopCat.ofHom ⟨toCircle, continuous_toCircle⟩))).injective
  rw [map_toCircle_singularHomologyGenerator, hn, hr, neg_neg]

/-- **The homology of `ℝ / pℤ` vanishes in degrees `q ≥ 2`**, with coefficients in any object of
an abelian category with coproducts. -/
theorem isZero_singularHomology_of_two_le {C : Type u} [Category.{v} C] [HasCoproducts.{0} C]
    [Abelian C] (R : C) {q : ℕ} (hq : 2 ≤ q) :
    IsZero (((singularHomologyFunctor C q).obj R).obj (TopCat.of (AddCircle p))) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hq
  exact (isZero_singularHomologyFunctor_topCatSphere_of_ne.{0} R (n := 1) (q := q + 1)
    (by lia)).of_iso (((singularHomologyFunctor C (q + 2)).obj R).mapIso
      (TopCat.isoOfHomeo (homeomorphSphere.{0} (NeZero.ne p))))

/-- **The homology of `ℝ / pℤ` with coefficients in a free module is free in every degree**:
Tau Ceti's `ModuleCat.free_singularHomology_sphere`, carried along the homeomorphism
`AddCircle.homeomorphSphere`. In particular it is projective. -/
instance free_singularHomology {k : Type} [Ring k] (M : ModuleCat.{0} k) [Module.Free k M]
    (q : ℕ) :
    Module.Free k (((singularHomologyFunctor (ModuleCat.{0} k) q).obj M).obj
      (TopCat.of (AddCircle p))) :=
  .of_equiv (((singularHomologyFunctor (ModuleCat.{0} k) q).obj M).mapIso
    (TopCat.isoOfHomeo (homeomorphSphere.{0} (NeZero.ne p)))).toLinearEquiv.symm

end AddCircle

end

end
