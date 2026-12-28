/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.ChangeSpace
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Saturated

/-!
# Extending morphisms into a saturated circle MF-set

The saturation of a circle MF-set `Y` (`SymplecticGeometry.CircleMFSet.IsSaturated`) extends a
morphism `boundary _ X ⟶ Y` over `faces _ X` for a circle cell `X` into `Y.space` and a morphism
whose map of spaces is the identity. This file removes that restriction: for a circle cell
`X : CircleCell E` with collared base into any space `E` with a principal orbit bundle, every
morphism `b : boundary hE X ⟶ Y` extends over `faces hE X`
(`SymplecticGeometry.CircleMFSet.IsSaturated.exists_extension_of_spaceMap`).

The proof changes the space of the faces and of the boundary of `X` along the map of spaces `φ`
of `b` (`SymplecticGeometry.CircleMFSet.changeSpace`): this gives the faces and the boundary of the
circle cell `X.postcomp φ` into `Y.space`
(`SymplecticGeometry.CircleMFSet.changeSpace_faces`,
`SymplecticGeometry.CircleMFSet.changeSpace_boundary`), compatibly with the inclusions of the
boundaries (`SymplecticGeometry.CircleMFSet.boundaryι_comp_toChangeSpace`). The morphism `b`
factors through the change of space by a morphism with the identity as map of spaces
(`SymplecticGeometry.CircleMFSet.toChangeSpace_comp_fromChangeSpace`), to which the saturation of
`Y` applies.

This is the form of the extension property of saturated $S^1$-MF-sets in which Pardon uses it to
build morphisms into them [Pardon2016, §8.7].

## Main results

* `SymplecticGeometry.CircleMFSet.changeSpace_faces`,
  `SymplecticGeometry.CircleMFSet.changeSpace_boundary`,
  `SymplecticGeometry.CircleMFSet.boundaryι_comp_toChangeSpace`: faces and boundaries of circle
  cells under a change of space.
* `SymplecticGeometry.CircleMFSet.IsSaturated.exists_extension_of_spaceMap`: in a saturated
  circle MF-set, morphisms from the boundary of a circle cell with collared base, with any map of
  spaces, extend over its faces.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

namespace CircleMFSet

universe v

variable {E F : Type v} [TopologicalSpace E] [MulAction Circle E] [ContinuousSMul Circle E]
  [TopologicalSpace F] [MulAction Circle F] [ContinuousSMul Circle F]
  (hE : HasPrincipalOrbitBundle Circle E) (X : CircleCell E) (φ : C(E, F))
  (hφ : ∀ (g : Circle) (x : E), φ (g • x) = g • φ x) (hF : HasPrincipalOrbitBundle Circle F)

/-- Changing the space of the circle MF-set of faces of a circle cell `X` along `φ` gives the
circle MF-set of faces of `X.postcomp φ`. -/
theorem changeSpace_faces : (faces hE X).changeSpace φ hφ hF = faces hF (X.postcomp φ) :=
  (rfl)

/-- Changing the space of the circle MF-set of the boundary of a circle cell `X` along `φ` gives
the circle MF-set of the boundary of `X.postcomp φ`. -/
theorem changeSpace_boundary : (boundary hE X).changeSpace φ hφ hF = boundary hF (X.postcomp φ) :=
  (rfl)

/-- The inclusion of the boundary of a circle cell `X` into its faces, followed by the change of
space along `φ`, is the change of space of the boundary followed by the inclusion of the boundary
of `X.postcomp φ` into its faces, read through `changeSpace_faces` and `changeSpace_boundary`. -/
theorem boundaryι_comp_toChangeSpace :
    boundaryι hE X ≫ (faces hE X).toChangeSpace φ hφ hF =
      (boundary hE X).toChangeSpace φ hφ hF ≫ eqToHom (changeSpace_boundary hE X φ hφ hF) ≫
        boundaryι hF (X.postcomp φ) ≫ eqToHom (changeSpace_faces hE X φ hφ hF).symm := by
  refine hom_ext ?_ ?_
  · simp only [comp_spaceMap, toChangeSpace_spaceMap, boundaryι_spaceMap, eqToHom_refl,
      id_spaceMap]
    ext x
    rfl
  · simp only [comp_base, toChangeSpace_base, boundaryι_base, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    -- The base of `X.postcomp φ` is `X.base` by definition (`CircleCell.postcomp_base`); `rw`
    -- cannot use that lemma here, since the type of `MFSet.boundaryι` depends on the cell.
    rfl

variable {Y : CircleMFSet.{v}}

/-- In a saturated circle MF-set `Y`, every morphism `b` to `Y` from the boundary of a circle cell
`X` with collared base, into any space `E` with a principal orbit bundle and with any map of
spaces, extends over the faces of `X`: there is `f : faces hE X ⟶ Y` with
`boundaryι hE X ≫ f = b`. The map of spaces of `f` is then that of `b`, since that of
`boundaryι hE X` is the identity. -/
theorem IsSaturated.exists_extension_of_spaceMap (hY : Y.IsSaturated) {X : CircleCell E}
    (hX : X.base.IsCollared) (b : boundary hE X ⟶ Y) :
    ∃ f : faces hE X ⟶ Y, boundaryι hE X ≫ f = b := by
  obtain ⟨g, hg⟩ := hY.exists_extension (X := X.postcomp (Hom.spaceMap b)) hX
    (eqToHom (changeSpace_boundary hE X _ _ _).symm ≫ fromChangeSpace b) (by
      rw [comp_spaceMap, fromChangeSpace_spaceMap, eqToHom_refl, id_spaceMap]
      exact ContinuousMap.id_comp _)
  refine ⟨(faces hE X).toChangeSpace _ (Hom.spaceMap_smul b) Y.hasPrincipalOrbitBundle ≫
    eqToHom (changeSpace_faces hE X _ _ _) ≫ g, ?_⟩
  rw [← Category.assoc, boundaryι_comp_toChangeSpace]
  simp only [Category.assoc, eqToHom_refl, Category.id_comp, hg, toChangeSpace_comp_fromChangeSpace]

end CircleMFSet

end SymplecticGeometry

end
