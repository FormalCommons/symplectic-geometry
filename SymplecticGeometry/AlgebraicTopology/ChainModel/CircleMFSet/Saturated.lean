/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Attach
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Collared
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Prod.Collar

/-!
# Saturated circle MF-sets

A circle MF-set `Y` (`SymplecticGeometry.CircleMFSet`) is **saturated**,
`SymplecticGeometry.CircleMFSet.IsSaturated Y`, when

* its space `Y.space`, Pardon's $(ES^1)_\mathcal Y$, is contractible;
* the cells of its MF-set of bases `Y.base` are collared
  (`SymplecticGeometry.MFSet.HasCollaredCells`);
* for every circle cell `X : CircleCell Y.space` whose base is collared, every morphism
  `b : boundary _ X ⟶ Y` from the circle MF-set of its proper faces
  (`SymplecticGeometry.CircleMFSet.boundary`) whose map of spaces is the identity extends over the
  circle MF-set of all its faces (`SymplecticGeometry.CircleMFSet.faces`): there is
  `f : faces _ X ⟶ Y` with `boundaryι _ X ≫ f = b`.

The last condition says that a circle cell over a collared base, into `Y.space`, whose proper faces
are circle cells of `Y` compatibly with the face identifications and shifts, is itself, up to a
shift, the circle cell of an index of `Y`. This is the form of the saturation of
`SymplecticGeometry.MFSet.IsSaturated` (`ChainModel/MFSet/Saturated.lean`), and of Pardon's
saturated $S^1$-MF-sets [Pardon2016, §8.7.1], with two differences from Pardon that `ERRATA.md`
records: the bases are the collared cells `PLCell` of this library, and the circle cells are
trivial circle bundles, the product of the base with the model circle `PLCell.circle`.

The total cells of a saturated circle MF-set, the cells of its MF-set `Y.toMFSet`, are then
collared (`SymplecticGeometry.CircleMFSet.IsSaturated.hasCollaredCells_toMFSet`): each is the
product of a collared base with the model circle, which is collared since it has a single stratum
(`SymplecticGeometry.PLCell.isCollared_circle`), and products of collared cells are collared
(`SymplecticGeometry.PLCell.IsCollared.prod`).

The extension property for a circle cell depends on it only up to isomorphism of circle cells,
through `SymplecticGeometry.CircleMFSet.facesMap` and `SymplecticGeometry.CircleMFSet.boundaryMap`,
so saturation can be tested on any family of circle cells that contains every circle cell with
collared base up to isomorphism. These two statements, and their proofs, follow
`SymplecticGeometry.MFSet.exists_extension_of_iso` and
`SymplecticGeometry.MFSet.isSaturated_iff_of_forall_nonempty_iso`.

## Main definitions

* `SymplecticGeometry.CircleMFSet.IsSaturated`: a circle MF-set is saturated.

## Main results

* `SymplecticGeometry.CircleMFSet.IsSaturated.contractibleSpace`,
  `SymplecticGeometry.CircleMFSet.IsSaturated.hasCollaredCells`,
  `SymplecticGeometry.CircleMFSet.IsSaturated.exists_extension`: the three conditions of
  saturation.
* `SymplecticGeometry.CircleCell.isCollared_total`,
  `SymplecticGeometry.CircleMFSet.hasCollaredCells_toMFSet`,
  `SymplecticGeometry.CircleMFSet.IsSaturated.hasCollaredCells_toMFSet`: the total cell of a circle
  cell with collared base is collared, so the total cells of a saturated circle MF-set are.
* `SymplecticGeometry.CircleMFSet.exists_extension_of_iso`,
  `SymplecticGeometry.CircleMFSet.isSaturated_iff_of_forall_nonempty_iso`: the extension property
  is invariant under isomorphism of circle cells, and saturation is tested on a family of circle
  cells that represents every circle cell with collared base up to isomorphism.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1 (numbered as
  in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

universe v

/-! ### Collared total cells -/

namespace CircleCell

variable {E : Type v} [TopologicalSpace E]

/-- The total cell of a circle cell whose base is collared is collared: it is the product of the
base with the model circle, which is collared. -/
theorem isCollared_total {X : CircleCell E} (h : X.base.IsCollared) : X.total.IsCollared := by
  rw [total_def]
  exact h.prod PLCell.isCollared_circle

end CircleCell

namespace CircleMFSet

variable {Y : CircleMFSet.{v}}

/-- If the cells of the MF-set of bases of a circle MF-set are collared, so are its total cells,
the cells of its MF-set `Y.toMFSet`. -/
theorem hasCollaredCells_toMFSet (h : Y.base.HasCollaredCells) : Y.toMFSet.HasCollaredCells :=
  MFSet.hasCollaredCells_iff.mpr fun i => by
    rw [toMFSet_cell]
    exact CircleCell.isCollared_total (h.isCollared_cell i)

/-! ### Saturation -/

/-- A circle MF-set `Y` is **saturated** when its space is contractible, the cells of its MF-set
of bases are collared, and for every circle cell `X` into `Y.space` with collared base, every
morphism `b` from the circle MF-set of the boundary of `X` to `Y` whose map of spaces is the
identity extends over the circle MF-set of the faces of `X`: there is a morphism `f` from the faces
whose restriction `boundaryι _ X ≫ f` to the boundary is `b`. -/
def IsSaturated (Y : CircleMFSet.{v}) : Prop :=
  ContractibleSpace Y.space ∧ Y.base.HasCollaredCells ∧
    ∀ X : CircleCell Y.space, X.base.IsCollared →
      ∀ b : boundary Y.hasPrincipalOrbitBundle X ⟶ Y,
        Hom.spaceMap b = ContinuousMap.id Y.space →
          ∃ f : faces Y.hasPrincipalOrbitBundle X ⟶ Y, boundaryι _ X ≫ f = b

theorem isSaturated_iff :
    Y.IsSaturated ↔ ContractibleSpace Y.space ∧ Y.base.HasCollaredCells ∧
      ∀ X : CircleCell Y.space, X.base.IsCollared →
        ∀ b : boundary Y.hasPrincipalOrbitBundle X ⟶ Y,
          Hom.spaceMap b = ContinuousMap.id Y.space →
            ∃ f : faces Y.hasPrincipalOrbitBundle X ⟶ Y, boundaryι _ X ≫ f = b :=
  Iff.rfl

/-- The space of a saturated circle MF-set is contractible. -/
theorem IsSaturated.contractibleSpace (hY : Y.IsSaturated) : ContractibleSpace Y.space :=
  hY.1

/-- The cells of the MF-set of bases of a saturated circle MF-set are collared. -/
theorem IsSaturated.hasCollaredCells (hY : Y.IsSaturated) : Y.base.HasCollaredCells :=
  hY.2.1

/-- In a saturated circle MF-set `Y`, a morphism to `Y` from the boundary of a circle cell with
collared base, whose map of spaces is the identity, extends over the faces of the circle cell. -/
theorem IsSaturated.exists_extension (hY : Y.IsSaturated) {X : CircleCell Y.space}
    (hX : X.base.IsCollared) (b : boundary Y.hasPrincipalOrbitBundle X ⟶ Y)
    (hb : Hom.spaceMap b = ContinuousMap.id Y.space) :
    ∃ f : faces Y.hasPrincipalOrbitBundle X ⟶ Y, boundaryι _ X ≫ f = b :=
  hY.2.2 X hX b hb

/-- The total cells of a saturated circle MF-set, the cells of its MF-set `Y.toMFSet`, are
collared. -/
theorem IsSaturated.hasCollaredCells_toMFSet (hY : Y.IsSaturated) : Y.toMFSet.HasCollaredCells :=
  CircleMFSet.hasCollaredCells_toMFSet hY.hasCollaredCells

/-- Extending morphisms from the boundary over the faces is invariant under isomorphism of circle
cells: if every morphism `boundary _ X' ⟶ Y` whose map of spaces is the identity extends over
`faces _ X'`, and `f : X ⟶ X'` is a morphism of circle cells, then every morphism
`boundary _ X ⟶ Y` whose map of spaces is the identity extends over `faces _ X`. The extension of
`b` is that of `boundaryMap _ (inv f) ≫ b`, composed with `facesMap _ f`. -/
theorem exists_extension_of_iso {X X' : CircleCell Y.space} (f : X ⟶ X')
    (h : ∀ b : boundary Y.hasPrincipalOrbitBundle X' ⟶ Y,
      Hom.spaceMap b = ContinuousMap.id Y.space →
        ∃ g : faces Y.hasPrincipalOrbitBundle X' ⟶ Y, boundaryι _ X' ≫ g = b)
    (b : boundary Y.hasPrincipalOrbitBundle X ⟶ Y)
    (hb : Hom.spaceMap b = ContinuousMap.id Y.space) :
    ∃ g : faces Y.hasPrincipalOrbitBundle X ⟶ Y, boundaryι _ X ≫ g = b := by
  obtain ⟨g, hg⟩ := h (boundaryMap _ (inv f) ≫ b) (by
    rw [comp_spaceMap, boundaryMap_spaceMap, hb]
    exact ContinuousMap.id_comp _)
  refine ⟨facesMap _ f ≫ g, ?_⟩
  simp [← boundaryMap_comp_boundaryι_assoc, hg]

/-- Saturation can be tested on a family of circle cells `R` that contains every circle cell with
collared base up to isomorphism: `Y` is saturated if and only if its space is contractible, the
cells of its MF-set of bases are collared, and every morphism `boundary _ (R s) ⟶ Y` whose map of
spaces is the identity extends over `faces _ (R s)` whenever the base of `R s` is collared. -/
theorem isSaturated_iff_of_forall_nonempty_iso {σ : Sort*} (R : σ → CircleCell Y.space)
    (hR : ∀ X : CircleCell Y.space, X.base.IsCollared → ∃ s, Nonempty (X ≅ R s)) :
    Y.IsSaturated ↔ ContractibleSpace Y.space ∧ Y.base.HasCollaredCells ∧
      ∀ s, (R s).base.IsCollared →
        ∀ b : boundary Y.hasPrincipalOrbitBundle (R s) ⟶ Y,
          Hom.spaceMap b = ContinuousMap.id Y.space →
            ∃ g : faces Y.hasPrincipalOrbitBundle (R s) ⟶ Y, boundaryι _ (R s) ≫ g = b := by
  refine ⟨fun hY => ⟨hY.1, hY.2.1, fun s hs b hb => hY.exists_extension hs b hb⟩,
    fun h => ⟨h.1, h.2.1, fun X hX b hb => ?_⟩⟩
  obtain ⟨s, ⟨e⟩⟩ := hR X hX
  exact exists_extension_of_iso e.hom
    (h.2.2 s (hX.of_iso (CircleCell.Hom.baseIso e.hom))) b hb

end CircleMFSet

end SymplecticGeometry

end
