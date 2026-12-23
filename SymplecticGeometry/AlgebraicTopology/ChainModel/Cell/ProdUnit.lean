/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoProd

/-!
# The point as a unit for products of cells

The standard `0`-simplex `SymplecticGeometry.PLCell.simplex 0`, in any universe, has one point
and one stratum. Its product with a cell `X`, on either side, is isomorphic to `X` by the
projection to `X` (`SymplecticGeometry.PLCell.simplexZeroProd`,
`SymplecticGeometry.PLCell.prodSimplexZero`): on points it is Mathlib's
`Homeomorph.uniqueProd` and `Homeomorph.prodUnique`, piecewise linear since the projections from
a product of cells are, and on the indices of the strata it is `OrderIso.uniqueProd` and
`OrderIso.prodUnique`, which send `(⊤, s)` and `(s, ⊤)` to `s`.

These unitors are natural in isomorphisms of cells, and satisfy the identities to which the unit
laws of a symmetric monoidal category reduce for the product of cells: the triangle identity with
the associator `SymplecticGeometry.PLCell.prodAssoc`, the compatibility of the two unitors with
the symmetry `SymplecticGeometry.PLCell.prodComm`, the compatibility of each unitor with the
associator, and the agreement of the two unitors at the point. Their faces at `(⊤, s)` and at
`(s, ⊤)`, read through `SymplecticGeometry.PLCell.faceProdIso` and the identification
`SymplecticGeometry.PLCell.simplexFaceIso 0 ⊤` of the only face of the point with the point, are
the unitors of the face of `X` at `s`. As in `ChainModel/IsoProd.lean`, each identity is stated
in the groupoid of cells and proved by `CategoryTheory.ConcreteCategory.hom_ext` from the maps of
points. These are the unit laws that the product of MF-sets needs [Pardon2016, §8.7.1].

## Main definitions

* `SymplecticGeometry.PLCell.simplexZeroProd X`: the isomorphism `(simplex 0).prod X ⟶ X`.
* `SymplecticGeometry.PLCell.prodSimplexZero X`: the isomorphism `X.prod (simplex 0) ⟶ X`.

## Main results

* `SymplecticGeometry.PLCell.prodAssoc_comp_refl_prod_simplexZeroProd`: the triangle identity.
* `SymplecticGeometry.PLCell.prodComm_comp_prodSimplexZero`,
  `SymplecticGeometry.PLCell.prodComm_comp_simplexZeroProd`: the unitors and the symmetry.
* `SymplecticGeometry.PLCell.prodAssoc_comp_simplexZeroProd`,
  `SymplecticGeometry.PLCell.prodAssoc_comp_refl_prod_prodSimplexZero`: the unitors and the
  associator.
* `SymplecticGeometry.PLCell.simplexZeroProd_face_comp_eqToHom`,
  `SymplecticGeometry.PLCell.prodSimplexZero_face_comp_eqToHom`: the faces of the unitors.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

universe u

namespace PLCell

/-! ### The point -/

/-- The standard `0`-simplex has exactly one point. -/
instance : Unique (simplex.{u} 0) :=
  inferInstanceAs (Unique (Convexity.StdSimplex ℝ (ULift.{u} (Fin 1))))

/-- A cell with at most one point has at most one stratum, since every stratum is
nonempty. -/
theorem subsingleton_idx (X : PLCell.{u}) [Subsingleton X] : Subsingleton X.Idx :=
  X.stratum_surjective.subsingleton

/-- The standard `0`-simplex has exactly one stratum, its greatest one. -/
instance : Unique (simplex.{u} 0).Idx :=
  have := subsingleton_idx (simplex.{u} 0)
  uniqueOfSubsingleton ⊤

/-! ### The unitors -/

variable (X : PLCell.{u})

/-- The **left unitor** of the product of cells: the projection `(simplex 0).prod X ⟶ X`, as an
isomorphism of cells. On points it is `Homeomorph.uniqueProd`, and on the indices of the strata it
is `OrderIso.uniqueProd`, which sends `(⊤, s)` to `s`. -/
def simplexZeroProd : (simplex.{u} 0).prod X ⟶ X where
  toPLHomeomorph :=
    { toHomeomorph := Homeomorph.uniqueProd (simplex.{u} 0) X
      isPLMap := isPLMap_prod_snd }
  idxIso := OrderIso.uniqueProd X.Idx (simplex.{u} 0).Idx
  stratum_apply' _ := (rfl)

/-- The **right unitor** of the product of cells: the projection `X.prod (simplex 0) ⟶ X`, as an
isomorphism of cells. On points it is `Homeomorph.prodUnique`, and on the indices of the strata it
is `OrderIso.prodUnique`, which sends `(s, ⊤)` to `s`. -/
def prodSimplexZero : X.prod (simplex.{u} 0) ⟶ X where
  toPLHomeomorph :=
    { toHomeomorph := Homeomorph.prodUnique X (simplex.{u} 0)
      isPLMap := isPLMap_prod_fst }
  idxIso := OrderIso.prodUnique X.Idx (simplex.{u} 0).Idx
  stratum_apply' _ := (rfl)

/-- The left unitor of cells is the second projection on points. -/
@[simp]
theorem coe_simplexZeroProd : ⇑(simplexZeroProd X) = (Prod.snd : simplex.{u} 0 × X → X) :=
  (rfl)

/-- The right unitor of cells is the first projection on points. -/
@[simp]
theorem coe_prodSimplexZero : ⇑(prodSimplexZero X) = (Prod.fst : X × simplex.{u} 0 → X) :=
  (rfl)

/-- The inverse of the left unitor of cells sends a point `x` to the pair of the point of the
standard `0`-simplex and `x`. -/
@[simp]
theorem inv_simplexZeroProd_apply (x : X) :
    inv (simplexZeroProd X) x = ((default, x) : simplex.{u} 0 × X) := by
  rw [← (ConcreteCategory.bijective_of_isIso (simplexZeroProd X)).1.eq_iff,
    IsIso.inv_hom_id_apply, coe_simplexZeroProd]

/-- The inverse of the right unitor of cells sends a point `x` to the pair of `x` and the point
of the standard `0`-simplex. -/
@[simp]
theorem inv_prodSimplexZero_apply (x : X) :
    inv (prodSimplexZero X) x = ((x, default) : X × simplex.{u} 0) := by
  rw [← (ConcreteCategory.bijective_of_isIso (prodSimplexZero X)).1.eq_iff,
    IsIso.inv_hom_id_apply, coe_prodSimplexZero]

/-- The left unitor of cells sends the stratum `(⊤, s)` to `s`. -/
@[simp]
theorem simplexZeroProd_idxIso_apply (s : ((simplex.{u} 0).prod X).Idx) :
    (simplexZeroProd X).idxIso s = (s : (simplex.{u} 0).Idx × X.Idx).2 :=
  (rfl)

/-- The right unitor of cells sends the stratum `(s, ⊤)` to `s`. -/
@[simp]
theorem prodSimplexZero_idxIso_apply (s : (X.prod (simplex.{u} 0)).Idx) :
    (prodSimplexZero X).idxIso s = (s : X.Idx × (simplex.{u} 0).Idx).1 :=
  (rfl)

/-- The inverse of the map of strata of the left unitor of cells sends `s` to `(⊤, s)`. -/
@[simp]
theorem simplexZeroProd_idxIso_symm_apply (s : X.Idx) :
    (simplexZeroProd X).idxIso.symm s = ((⊤, s) : ((simplex.{u} 0).prod X).Idx) :=
  Prod.ext (Subsingleton.elim _ _) (rfl)

/-- The inverse of the map of strata of the right unitor of cells sends `s` to `(s, ⊤)`. -/
@[simp]
theorem prodSimplexZero_idxIso_symm_apply (s : X.Idx) :
    (prodSimplexZero X).idxIso.symm s = ((s, ⊤) : (X.prod (simplex.{u} 0)).Idx) :=
  Prod.ext (rfl) (Subsingleton.elim _ _)

/-! ### Naturality -/

variable {X} {Y : PLCell.{u}}

/-- **Naturality of the left unitor** of cells in isomorphisms of cells. -/
@[reassoc]
theorem refl_prod_comp_simplexZeroProd (f : X ⟶ Y) :
    Iso.prod (𝟙 (simplex.{u} 0)) f ≫ simplexZeroProd Y = simplexZeroProd X ≫ f := by
  refine ConcreteCategory.hom_ext _ _ fun p => ?_
  simp [hom_def (Iso.prod _ _), hom_def f]

/-- **Naturality of the right unitor** of cells in isomorphisms of cells. -/
@[reassoc]
theorem prod_refl_comp_prodSimplexZero (f : X ⟶ Y) :
    Iso.prod f (𝟙 (simplex.{u} 0)) ≫ prodSimplexZero Y = prodSimplexZero X ≫ f := by
  refine ConcreteCategory.hom_ext _ _ fun p => ?_
  simp [hom_def (Iso.prod _ _), hom_def f]

/-! ### The unit identities

In the docstrings below, `pt` stands for the point `simplex 0`. -/

variable (X Y)

/-- **The triangle identity** for the product of cells: the associator
`(X × pt) × Y ⟶ X × (pt × Y)` followed by the left unitor on the second factor is the right
unitor on the first factor. -/
@[reassoc]
theorem prodAssoc_comp_refl_prod_simplexZeroProd :
    prodAssoc X (simplex.{u} 0) Y ≫ Iso.prod (𝟙 X) (simplexZeroProd Y) =
      Iso.prod (prodSimplexZero X) (𝟙 Y) := by
  refine ConcreteCategory.hom_ext _ _ fun p => Prod.ext ?_ ?_ <;>
    simp only [comp_apply, hom_def (Iso.prod _ _), Iso.fst_prod_apply, Iso.snd_prod_apply]
  -- `hom_def` read the products as isomorphisms of cells, whose coordinates are the factors
  -- applied as isomorphisms of cells; `coe_prodSimplexZero` is stated for them as morphisms.
  · rw [← hom_def (prodSimplexZero X)]
    simp
  · rw [← hom_def (simplexZeroProd Y)]
    simp

/-- The symmetry `pt × X ⟶ X × pt` followed by the right unitor is the left unitor. -/
@[reassoc]
theorem prodComm_comp_prodSimplexZero :
    prodComm (simplex.{u} 0) X ≫ prodSimplexZero X = simplexZeroProd X := by
  refine ConcreteCategory.hom_ext _ _ fun p => ?_
  simp

/-- The symmetry `X × pt ⟶ pt × X` followed by the left unitor is the right unitor. -/
@[reassoc]
theorem prodComm_comp_simplexZeroProd :
    prodComm X (simplex.{u} 0) ≫ simplexZeroProd X = prodSimplexZero X := by
  refine ConcreteCategory.hom_ext _ _ fun p => ?_
  simp

/-- The associator `(pt × X) × Y ⟶ pt × (X × Y)` followed by the left unitor is the left unitor
on the first factor. -/
@[reassoc]
theorem prodAssoc_comp_simplexZeroProd :
    prodAssoc (simplex.{u} 0) X Y ≫ simplexZeroProd (X.prod Y) =
      Iso.prod (simplexZeroProd X) (𝟙 Y) := by
  refine ConcreteCategory.hom_ext _ _ fun p => Prod.ext ?_ ?_ <;>
    simp only [comp_apply, hom_def (Iso.prod _ _), Iso.fst_prod_apply, Iso.snd_prod_apply]
  -- As in `prodAssoc_comp_refl_prod_simplexZeroProd`, the factor is read back as a morphism.
  · rw [← hom_def (simplexZeroProd X)]
    simp
  · simp

/-- The associator `(X × Y) × pt ⟶ X × (Y × pt)` followed by the right unitor on the second
factor is the right unitor. -/
@[reassoc]
theorem prodAssoc_comp_refl_prod_prodSimplexZero :
    prodAssoc X Y (simplex.{u} 0) ≫ Iso.prod (𝟙 X) (prodSimplexZero Y) =
      prodSimplexZero (X.prod Y) := by
  refine ConcreteCategory.hom_ext _ _ fun p => Prod.ext ?_ ?_ <;>
    simp only [comp_apply, hom_def (Iso.prod _ _), Iso.fst_prod_apply, Iso.snd_prod_apply]
  -- As in `prodAssoc_comp_refl_prod_simplexZeroProd`, the factor is read back as a morphism.
  · simp
  · rw [← hom_def (prodSimplexZero Y)]
    simp

/-- At the point, the left and the right unitors of cells agree. -/
theorem simplexZeroProd_simplex_zero : simplexZeroProd (simplex.{u} 0) = prodSimplexZero _ :=
  ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim _ _

/-! ### Faces of the unitors -/

/-- **The face of the left unitor** of cells at `(⊤, s)`, after the isomorphism `eqToHom`
between the faces of `X` at its image and at `s`, is `faceProdIso` followed by the identification
`simplexFaceIso 0 ⊤` of the only face of the point with the point (and the isomorphism `eqToHom`
between standard simplices of dimensions `univ.card - 1` and `0`), on the first factor, and by
the left unitor of the face of `X` at `s`. -/
theorem simplexZeroProd_face_comp_eqToHom (s : X.Idx) :
    (simplexZeroProd X).face ((⊤, s) : ((simplex.{u} 0).prod X).Idx) ≫
        eqToHom (congrArg X.face (simplexZeroProd_idxIso_apply X _)) =
      faceProdIso (simplex.{u} 0) X ⊤ s ≫
        Iso.prod (simplexFaceIso 0 ⊤ ≫ eqToHom (congrArg simplex simplex_dim_top))
          (𝟙 (X.face s)) ≫
        simplexZeroProd (X.face s) := by
  refine ConcreteCategory.hom_ext _ _ fun p => Subtype.ext ?_
  simp [hom_def (Iso.prod _ _)]

/-- **The face of the right unitor** of cells at `(s, ⊤)`, after the isomorphism `eqToHom`
between the faces of `X` at its image and at `s`, is `faceProdIso` followed by the identification
`simplexFaceIso 0 ⊤` of the only face of the point with the point (and the isomorphism `eqToHom`
between standard simplices of dimensions `univ.card - 1` and `0`), on the second factor, and by
the right unitor of the face of `X` at `s`. -/
theorem prodSimplexZero_face_comp_eqToHom (s : X.Idx) :
    (prodSimplexZero X).face ((s, ⊤) : (X.prod (simplex.{u} 0)).Idx) ≫
        eqToHom (congrArg X.face (prodSimplexZero_idxIso_apply X _)) =
      faceProdIso X (simplex.{u} 0) s ⊤ ≫
        Iso.prod (𝟙 (X.face s))
          (simplexFaceIso 0 ⊤ ≫ eqToHom (congrArg simplex simplex_dim_top)) ≫
        prodSimplexZero (X.face s) := by
  refine ConcreteCategory.hom_ext _ _ fun p => Subtype.ext ?_
  simp [hom_def (Iso.prod _ _)]

end PLCell

end SymplecticGeometry

end
