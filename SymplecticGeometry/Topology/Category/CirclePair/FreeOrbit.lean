/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import SymplecticGeometry.Topology.Category.CirclePair
public import TauCeti.Topology.Algebra.MulAction.ULift

/-!
# The free orbit circle pair and orbit morphisms

The free orbit circle pair `CirclePair.freeOrbit` is the circle pair $(S^1, \emptyset)$ of
`Circle` acting on itself by left multiplication, with empty subspace. Its ambient space is
`Circle` lifted to the universe of `CirclePair.{u}`, on which `Circle` acts through the lift
(Mathlib's `ULift.mulAction'`), and its unit point is `CirclePair.freeOrbitOne`.

For a point $x$ of the ambient space of a circle pair `P`, the orbit map $u \mapsto u \cdot x$ is
a morphism `CirclePair.orbitMap P x` from the free orbit pair to `P`, by `CirclePair.ofSpaceLift`.
It sends the unit point to $x$, is natural in `P` (`CirclePair.orbitMap_comp`), and every morphism
from the free orbit pair is the orbit map of the image of the unit point: the free orbit pair
represents the functor of points of the ambient space (`CirclePair.freeOrbitHomEquiv`).

## Main definitions

* `SymplecticGeometry.CirclePair.freeOrbit`: the free orbit circle pair $(S^1, \emptyset)$.
* `SymplecticGeometry.CirclePair.freeOrbitOne`: its unit point.
* `SymplecticGeometry.CirclePair.orbitMap`: the orbit map of a point, as a morphism of circle
  pairs from the free orbit pair.
* `SymplecticGeometry.CirclePair.freeOrbitHomEquiv`: the morphisms `freeOrbit ⟶ P` correspond to
  the points of the ambient space of `P`.

## Main results

* `SymplecticGeometry.CirclePair.orbitMap_comp`: naturality of orbit maps.
* `SymplecticGeometry.CirclePair.pathConnectedSpace_forget_obj_freeOrbit_fst`: the ambient space
  of the free orbit pair is path connected.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.1][Pardon2016]
-/

public noncomputable section

open CategoryTheory

universe u

namespace SymplecticGeometry

namespace CirclePair

/-- The free orbit circle pair $(S^1, \emptyset)$: `Circle`, lifted to the universe `u`, on which
`Circle` acts by left multiplication, with empty subspace. -/
abbrev freeOrbit : CirclePair.{u} :=
  ofSpace (TopCat.of (ULift.{u} Circle))

/-- In the free orbit pair, an element `g` of `Circle` acts on a point `u` of its ambient space by
left multiplication. -/
lemma freeOrbit_act_fst_apply (g : Circle) (u : (forget.obj freeOrbit.{u}).fst) :
    (ofSpaceHomeomorph _ (TopPair.Hom.fst (act freeOrbit.{u} g) u)).down =
      g * (ofSpaceHomeomorph _ u).down := by
  rw [ofSpace_act_fst_apply', Homeomorph.apply_symm_apply, ULift.smul_down, smul_eq_mul]

/-- The ambient space of the free orbit pair, `Circle` lifted to the universe `u`, is path
connected. -/
instance pathConnectedSpace_forget_obj_freeOrbit_fst :
    PathConnectedSpace (forget.obj freeOrbit.{u}).fst :=
  ((ofSpaceHomeomorph (TopCat.of (ULift.{u} Circle))).trans
    Homeomorph.ulift).symm.pathConnectedSpace

/-- The unit point of the free orbit pair: the unit of `Circle`, as a point of its ambient
space. -/
def freeOrbitOne : (forget.obj freeOrbit.{u}).fst :=
  (ofSpaceHomeomorph (TopCat.of (ULift.{u} Circle))).symm (ULift.up 1)

lemma freeOrbitOne_def :
    freeOrbitOne.{u} = (ofSpaceHomeomorph (TopCat.of (ULift.{u} Circle))).symm (ULift.up 1) :=
  (rfl)

-- The coercion is stated at `_ ≃ₜ ULift Circle`, the form in which `simp` meets it, as said in
-- the module docstring of `SymplecticGeometry.Topology.Category.CirclePair`.
/-- Read in `Circle`, the unit point of the free orbit pair is `1`. -/
@[simp]
lemma ofSpaceHomeomorph_freeOrbitOne :
    DFunLike.coe (F := _ ≃ₜ ULift.{u} Circle) (ofSpaceHomeomorph (TopCat.of (ULift.{u} Circle)))
      freeOrbitOne = ULift.up 1 := by
  rw [freeOrbitOne_def, Homeomorph.apply_symm_apply]

/-- Every point `u` of the free orbit pair is the image of the unit point under the action of
`u`, read in `Circle`. -/
lemma freeOrbit_act_fst_freeOrbitOne (u : (forget.obj freeOrbit.{u}).fst) :
    TopPair.Hom.fst (act freeOrbit.{u} (ofSpaceHomeomorph _ u).down) freeOrbitOne = u := by
  apply (ofSpaceHomeomorph (TopCat.of (ULift.{u} Circle))).injective
  apply ULift.ext
  rw [freeOrbit_act_fst_apply, ofSpaceHomeomorph_freeOrbitOne, mul_one]

variable (P : CirclePair.{u}) (x : (forget.obj P).fst)

/-- The orbit map $u \mapsto u \cdot x$ of a point $x$ of the ambient space of a circle pair `P`,
as a morphism of circle pairs from the free orbit pair to `P`. -/
def orbitMap : freeOrbit.{u} ⟶ P :=
  ofSpaceLift
    (TopCat.ofHom ⟨fun u : ULift.{u} Circle ↦ TopPair.Hom.fst (act P u.down) x,
      (continuous_act P).comp (continuous_uliftDown.prodMk continuous_const)⟩)
    fun g u ↦ by simp only [TopCat.hom_ofHom, ContinuousMap.coe_mk, ULift.smul_down, smul_eq_mul,
      act_mul_apply]

/-- On ambient spaces, the orbit morphism of `x` sends `u` to `u • x`. -/
@[simp]
lemma forget_map_orbitMap_fst_apply (u : (forget.obj freeOrbit.{u}).fst) :
    TopPair.Hom.fst (forget.map (orbitMap P x)) u =
      TopPair.Hom.fst (act P (ofSpaceHomeomorph _ u).down) x :=
  forget_map_ofSpaceLift_fst_apply' _ _ u

-- Not `@[simp]`: `simp` proves it by `forget_map_orbitMap_fst_apply`,
-- `ofSpaceHomeomorph_freeOrbitOne` and `act_one`.
/-- The orbit morphism of `x` sends the unit point of the free orbit pair to `x`. -/
lemma forget_map_orbitMap_fst_one :
    TopPair.Hom.fst (forget.map (orbitMap P x)) freeOrbitOne = x := by
  rw [forget_map_orbitMap_fst_apply, ofSpaceHomeomorph_freeOrbitOne, act_one_apply]

variable {P} in
/-- **Naturality of orbit maps**: the orbit morphism of `x` followed by a morphism `f : P ⟶ Q`
is the orbit morphism of the image of `x` under `f`. -/
@[reassoc]
lemma orbitMap_comp {Q : CirclePair.{u}} (f : P ⟶ Q) :
    orbitMap P x ≫ f = orbitMap Q (TopPair.Hom.fst (forget.map f) x) := by
  ext u
  simp

/-- The orbit morphism of the unit point of the free orbit pair is the identity. -/
@[simp]
lemma orbitMap_freeOrbitOne : orbitMap freeOrbit.{u} freeOrbitOne = 𝟙 freeOrbit := by
  ext u
  rw [forget_map_orbitMap_fst_apply, freeOrbit_act_fst_freeOrbitOne, CategoryTheory.Functor.map_id,
    TopPair.Hom.fst_id, TopCat.id_app]

/-- Every morphism `φ` from the free orbit pair is the orbit morphism of the image of the unit
point under `φ`. -/
@[simp]
lemma orbitMap_forget_map_fst_freeOrbitOne (φ : freeOrbit.{u} ⟶ P) :
    orbitMap P (TopPair.Hom.fst (forget.map φ) freeOrbitOne) = φ := by
  rw [← orbitMap_comp, orbitMap_freeOrbitOne, Category.id_comp]

/-- **The universal property of the free orbit pair**: the morphisms of circle pairs
`freeOrbit ⟶ P` correspond to the points of the ambient space of `P`, by evaluation at the unit
point, with inverse `orbitMap P`. -/
def freeOrbitHomEquiv : (freeOrbit.{u} ⟶ P) ≃ (forget.obj P).fst where
  toFun φ := TopPair.Hom.fst (forget.map φ) freeOrbitOne
  invFun := orbitMap P
  left_inv := orbitMap_forget_map_fst_freeOrbitOne P
  right_inv := forget_map_orbitMap_fst_one P

@[simp]
lemma freeOrbitHomEquiv_apply (φ : freeOrbit.{u} ⟶ P) :
    freeOrbitHomEquiv P φ = TopPair.Hom.fst (forget.map φ) freeOrbitOne :=
  (rfl)

@[simp]
lemma freeOrbitHomEquiv_symm_apply : (freeOrbitHomEquiv P).symm x = orbitMap P x :=
  (rfl)

end CirclePair

end SymplecticGeometry

end
