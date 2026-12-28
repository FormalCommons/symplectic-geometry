/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.AddCircle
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
* With integer coefficients the generator is **minus** Tau Ceti's circuit class
  `AddCircle.fundamentalClass p`, the class of the loop `t ↦ [t p]`, for every `p ≠ 0`
  (`AddCircle.singularHomologyGenerator_int_eq_neg_fundamentalClass`). The homeomorphism
  `AddCircle.homeomorphCircle` carries the circuit to the loop `t ↦ exp(2πit)` of `Circle` and the
  generator to the generator of `Circle.singularHomologyOneIso`, and the library's
  `Circle.ιHomology₁_simplex₁_expLoop` says that the class of that loop is minus that generator.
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

end Generator

/-- **The generator of `H₁(ℝ / pℤ; ℤ)` is minus the circuit class.** With integer coefficients,
`AddCircle.singularHomologyGenerator p ℤ` is `-AddCircle.fundamentalClass p`, the negative of Tau
Ceti's class of the loop `t ↦ [t p]`; this holds for every `p ≠ 0`, of either sign. -/
theorem singularHomologyGenerator_int_eq_neg_fundamentalClass :
    singularHomologyGenerator p ℤ = -fundamentalClass p := by
  set H := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)
  let e := TopCat.isoOfHomeo (X := TopCat.of (AddCircle p)) (Y := TopCat.of Circle)
    (homeomorphCircle (NeZero.ne p))
  have he : (TopCat.isoOfHomeo (homeomorphSphere.{0} (NeZero.ne p))).inv ≫ e.hom =
      sphereOneIsoCircleUnlifted.hom := by
    ext x
    rw [ConcreteCategory.comp_apply, sphereOneIsoCircleUnlifted_hom_apply]
    simp [e]
  have hl : H.map e.hom (singularHomologyGenerator p ℤ) =
      (Circle.singularHomologyOneIso (ModuleCat.of ℤ ℤ)).inv 1 := by
    rw [singularHomologyGenerator_def, ← ConcreteCategory.comp_apply, ← H.map_comp, he,
      Circle.singularHomologyOneIso_inv, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      singularHomologyTopCatSphereGenerator_def]
  have hs : (TopCat.toSSet.map e.hom).app _ (circuitSimplex p) =
      TopCat.simplex₁ Circle.expLoop.toContinuousMap := by
    rw [circuitSimplex_def, TopCat.toSSet_map_app_simplex₁]
    congr 1
    ext t
    have hp := NeZero.ne p
    simp only [e, TopCat.isoOfHomeo_hom, TopCat.hom_ofHom, ContinuousMap.comp_apply,
      Homeomorph.coe_toContinuousMap, Path.coe_toContinuousMap, zsmulLoop_zero_apply_eq_coe,
      Int.cast_one, one_mul, homeomorphCircle_apply, toCircle_apply_mk, Circle.coe_exp,
      Circle.expLoop_apply]
    congr 1
    field_simp
  have h := congr(($(SSet.ιHomology₁_homologyMap (ModuleCat.of ℤ ℤ) (TopCat.toSSet.map e.hom)
    (circuitSimplex p) (δ_zero_circuitSimplex_eq_δ_one p))).hom 1)
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ιHomology₁_circuitSimplex] at h
  have hr : H.map e.hom (fundamentalClass p) =
      -(Circle.singularHomologyOneIso (ModuleCat.of ℤ ℤ)).inv 1 := by
    refine h.trans ?_
    rw [← LinearMap.neg_apply, ← ModuleCat.hom_neg, ← Circle.ιHomology₁_simplex₁_expLoop]
    congr 3
  apply (ConcreteCategory.bijective_of_isIso (H.map e.hom)).injective
  have hn : H.map e.hom (-fundamentalClass p) = -H.map e.hom (fundamentalClass p) := map_neg _ _
  rw [hl, hn, hr, neg_neg]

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
