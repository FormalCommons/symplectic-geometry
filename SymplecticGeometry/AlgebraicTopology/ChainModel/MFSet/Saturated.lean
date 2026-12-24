/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Attach
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Representative
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.FilteredColimit

/-!
# Saturated MF-sets

An MF-set `Y` is **saturated**, `SymplecticGeometry.MFSet.IsSaturated Y`, when every cell whose
proper faces are already cells of `Y`, compatibly with the face identifications, is itself a cell
of `Y` with these faces. In the language of `ChainModel/MFSet/Attach.lean`: for every cell
`C : PLCell` and every morphism `b : boundary C ⟶ Y` from the MF-set of its proper faces, there is
a morphism `f : faces C ⟶ Y` from the MF-set of all its faces with `boundaryι C ≫ f = b`. The index
`f.map ⊤` is then the required index of `Y`, and `f.iso ⊤`, after `PLCell.faceTopIso`, is an
isomorphism of its cell with `C` that respects the given face identifications. This has the form
of Pardon's definition of a saturated MF-set [Pardon2016, §8.7.1], with the cells `PLCell` of this
library in place of his PL manifolds with cells. It is not Pardon's notion: `PLCell` is a wider
class of cells, and by `MFSet.IsSaturated.exists_nonempty_iso_of_subsingleton` a saturated MF-set
here has a cell isomorphic to every `PLCell` with a single stratum, also to one that is not a
manifold, so it is none of Pardon's MF-sets (`ERRATA.md`, *Cells of MF-sets are wider than
Pardon's PL manifolds with cells*). In particular every morphism from the boundary of a
standard simplex, or of a cylinder `PLCell.cylinder`, to a saturated MF-set extends over its
faces; these are the cells that Pardon's proof of his Lemma 8.7.7 asks for.

The extension property for a cell depends on the cell only up to isomorphism, through
`SymplecticGeometry.MFSet.facesMap` and `SymplecticGeometry.MFSet.boundaryMap`, so saturation can
be tested on any family of cells that contains every cell up to isomorphism.

Saturation passes to retracts, so `IsSaturated` is an `ObjectProperty` of MF-sets that is
stable under retracts, hence closed under isomorphisms; and a saturated MF-set has a cell
isomorphic to each cell with a single stratum, such as the standard `0`-simplex; in particular it
has an index.

Every MF-set `Y` embeds into a saturated one, by a morphism injective on indices
(`SymplecticGeometry.MFSet.exists_saturated_embedding`). As in Pardon's proof of his
Lemma 8.7.7, the saturated MF-set is the colimit of a sequence `Y = Y 0 ⟶ Y 1 ⟶ ⋯` of morphisms
injective on indices (`SymplecticGeometry.MFSet.filteredColimit`), in which `Y (n + 1)` is `Y n`
with a cell attached along each morphism from the boundary of a cell to `Y n`
(`SymplecticGeometry.MFSet.attachCells`). All cells are attached at each step, rather than
dimension by dimension. Since the cells of a universe do not form a type of that universe, the
cells attached are those of the family `SymplecticGeometry.PLCell.representative`, one cell of
each isomorphism class, which is enough by
`SymplecticGeometry.MFSet.isSaturated_iff_of_forall_nonempty_iso`. A morphism from the boundary
of a cell to the colimit factors through some `Y n`, since the boundary has finitely many indices
(`SymplecticGeometry.MFSet.exists_comp_filteredColimitι_ofSequence_eq`), and so extends over the
faces of the cell in `Y (n + 1)`.

## Main definitions

* `SymplecticGeometry.MFSet.IsSaturated`: an MF-set is saturated.

## Main results

* `SymplecticGeometry.MFSet.IsSaturated.exists_extension`: in a saturated MF-set, a morphism from
  the boundary of a cell extends over the faces of the cell.
* `SymplecticGeometry.MFSet.exists_extension_of_iso`,
  `SymplecticGeometry.MFSet.isSaturated_iff_of_forall_nonempty_iso`: the extension property is
  invariant under isomorphism of cells, and saturation is tested on a family of cells that
  represents every cell up to isomorphism.
* `SymplecticGeometry.MFSet.IsSaturated.of_retract`: a retract of a saturated MF-set is
  saturated. The instance `CategoryTheory.ObjectProperty.IsStableUnderRetracts` that it gives
  makes Mathlib's `CategoryTheory.ObjectProperty.prop_of_iso` and
  `CategoryTheory.ObjectProperty.prop_iff_of_iso` apply: saturation is invariant under
  isomorphism.
* `SymplecticGeometry.MFSet.IsSaturated.exists_nonempty_iso_of_subsingleton`,
  `SymplecticGeometry.MFSet.IsSaturated.nonempty_ι`: a saturated MF-set has a cell isomorphic to
  each cell with a single stratum, and is not empty.
* `SymplecticGeometry.MFSet.exists_saturated_embedding`: every MF-set has a morphism injective on
  indices into a saturated MF-set.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

namespace MFSet

universe u

variable {Y Z : MFSet.{u}}

/-- An MF-set `Y` is **saturated** when every morphism `b : boundary C ⟶ Y` from the boundary of a
cell `C` extends over the faces of `C`: there is a morphism `f : faces C ⟶ Y` whose restriction
`boundaryι C ≫ f` to the boundary is `b`. So every cell whose proper faces are identified with
cells of `Y`, compatibly, is the cell of an index of `Y`, with these face identifications. -/
def IsSaturated (Y : MFSet.{u}) : Prop :=
  ∀ (C : PLCell.{u}) (b : boundary C ⟶ Y), ∃ f : faces C ⟶ Y, boundaryι C ≫ f = b

theorem isSaturated_iff :
    Y.IsSaturated ↔
      ∀ (C : PLCell.{u}) (b : boundary C ⟶ Y), ∃ f : faces C ⟶ Y, boundaryι C ≫ f = b :=
  Iff.rfl

/-- In a saturated MF-set, a morphism from the boundary of a cell extends over its faces. -/
theorem IsSaturated.exists_extension (hY : Y.IsSaturated) {C : PLCell.{u}}
    (b : boundary C ⟶ Y) : ∃ f : faces C ⟶ Y, boundaryι C ≫ f = b :=
  hY C b

/-- Extending morphisms from the boundary over the faces is invariant under isomorphism of cells:
if every morphism `boundary C' ⟶ Y` extends over `faces C'`, and `f : C ⟶ C'` is an isomorphism
of cells, then every morphism `boundary C ⟶ Y` extends over `faces C`. The extension of `b` is
that of `boundaryMap (inv f) ≫ b`, composed with `facesMap f`. -/
theorem exists_extension_of_iso {C C' : PLCell.{u}} (f : C ⟶ C')
    (h : ∀ b : boundary C' ⟶ Y, ∃ g : faces C' ⟶ Y, boundaryι C' ≫ g = b)
    (b : boundary C ⟶ Y) : ∃ g : faces C ⟶ Y, boundaryι C ≫ g = b := by
  obtain ⟨g, hg⟩ := h (boundaryMap (inv f) ≫ b)
  refine ⟨facesMap f ≫ g, ?_⟩
  simp [← boundaryMap_comp_boundaryι_assoc, hg]

/-- Saturation can be tested on a family of cells `R` that contains every cell up to
isomorphism: `Y` is saturated if and only if every morphism `boundary (R s) ⟶ Y` extends over
`faces (R s)`. -/
theorem isSaturated_iff_of_forall_nonempty_iso {σ : Sort*} (R : σ → PLCell.{u})
    (hR : ∀ C : PLCell.{u}, ∃ s, Nonempty (C ≅ R s)) :
    Y.IsSaturated ↔
      ∀ (s : σ) (b : boundary (R s) ⟶ Y), ∃ g : faces (R s) ⟶ Y, boundaryι (R s) ≫ g = b := by
  refine ⟨fun hY s b => hY.exists_extension b, fun h C b => ?_⟩
  obtain ⟨s, ⟨e⟩⟩ := hR C
  exact exists_extension_of_iso e.hom (h s) b

/-- A retract of a saturated MF-set is saturated: a morphism from a boundary to the retract is
extended through the saturated MF-set and brought back by the retraction. -/
theorem IsSaturated.of_retract (h : Retract Z Y) (hY : Y.IsSaturated) : Z.IsSaturated := by
  intro C b
  obtain ⟨f, hf⟩ := hY.exists_extension (b ≫ h.i)
  exact ⟨f ≫ h.r, by rw [← Category.assoc, hf, Category.assoc, h.retract, Category.comp_id]⟩

/-- Saturation is stable under retracts, so Mathlib's API for such properties applies to it. -/
instance : ObjectProperty.IsStableUnderRetracts IsSaturated.{u} where
  of_retract h hY := hY.of_retract h

/-- A saturated MF-set has an index whose cell is isomorphic to a given cell with a single
stratum: the boundary of such a cell has no index, so it maps to any MF-set, by
`SymplecticGeometry.MFSet.homOfIsEmpty`. -/
theorem IsSaturated.exists_nonempty_iso_of_subsingleton (hY : Y.IsSaturated) (C : PLCell.{u})
    [Subsingleton C.Idx] : ∃ i, Nonempty (Y.cell i ≅ C) := by
  obtain ⟨f, -⟩ := hY.exists_extension (homOfIsEmpty (boundary C) Y)
  exact ⟨f.map ⊤, ⟨(asIso (f.iso ⊤)).symm ≪≫ asIso C.faceTopIso⟩⟩

/-- A saturated MF-set has an index. -/
theorem IsSaturated.nonempty_ι (hY : Y.IsSaturated) : Nonempty Y.ι :=
  ⟨(hY.exists_nonempty_iso_of_subsingleton (PLCell.simplex.{u} 0)).choose⟩

/-! ### Embedding an MF-set into a saturated one -/

section Embedding

/-- One step of the construction of a saturated MF-set containing `Y`: `Y` with a cell attached
along each morphism from the boundary of a member of the family `PLCell.representative` to `Y`. -/
private def saturationStep (Y : MFSet.{u}) : MFSet.{u} :=
  attachCells (C := fun p : Σ s, boundary (PLCell.representative.{u} s) ⟶ Y =>
    PLCell.representative p.1) Sigma.snd

/-- The morphism from `Y` to the next step of the construction. -/
private def toSaturationStep (Y : MFSet.{u}) : Y ⟶ saturationStep Y :=
  toAttachCells _

private theorem toSaturationStep_injective (Y : MFSet.{u}) :
    Function.Injective (toSaturationStep Y).map :=
  toAttachCells_injective _

/-- Every morphism from the boundary of a member of the representing family to `Y` extends over
its faces after the morphism to the next step. -/
private theorem exists_extension_toSaturationStep {s : PLCell.Representative.{u}}
    (b : boundary (PLCell.representative s) ⟶ Y) :
    ∃ g : faces (PLCell.representative s) ⟶ saturationStep Y,
      boundaryι _ ≫ g = b ≫ toSaturationStep Y :=
  ⟨_, boundaryι_sigmaι_facesToAttachCells (C := fun p : Σ s,
    boundary (PLCell.representative.{u} s) ⟶ Y => PLCell.representative p.1) Sigma.snd ⟨s, b⟩⟩

/-- The sequence of steps of the construction, starting at `Y`. -/
private def saturationSeq (Y : MFSet.{u}) : ℕ → MFSet.{u}
  | 0 => Y
  | n + 1 => saturationStep (saturationSeq Y n)

/-- The diagram of the sequence of steps, indexed by `ULift ℕ`. -/
private abbrev saturationDiagram (Y : MFSet.{u}) : ULift.{u} ℕ ⥤ MFSet.{u} :=
  ULift.orderIso.{u, 0}.equivalence.functor ⋙
    Functor.ofSequence fun n => toSaturationStep (saturationSeq Y n)

/-- The colimit of the sequence of steps is saturated: a morphism from the boundary of a cell
factors through a step, since the boundary has finitely many indices, and extends over the faces
in the next step. -/
private theorem isSaturated_filteredColimit_saturationDiagram (Y : MFSet.{u}) :
    (filteredColimit (saturationDiagram Y)).IsSaturated := by
  rw [isSaturated_iff_of_forall_nonempty_iso _ PLCell.exists_nonempty_iso_representative]
  intro s b
  obtain ⟨n, g, rfl⟩ := exists_comp_filteredColimitι_ofSequence_eq _
    (fun n => toSaturationStep_injective (saturationSeq Y n)) b
  obtain ⟨h, hh⟩ := exists_extension_toSaturationStep g
  exact ⟨h ≫ filteredColimitι (saturationDiagram Y) ⟨n + 1⟩,
    -- The terms of the sequence are the steps of the construction only up to unfolding, so the
    -- equalities are composed as terms rather than rewritten.
    (Category.assoc _ _ _).symm.trans <| (hh =≫ _).trans <| (Category.assoc _ _ _).trans <|
      g ≫= comp_filteredColimitι_ofSequence_succ _ n⟩

/-- Every MF-set `Y` embeds into a saturated MF-set: there is a morphism `Y ⟶ Z`, injective on
indices, into a saturated MF-set `Z`. This is the embedding that Pardon's proof of his Lemma 8.7.7
uses [Pardon2016, §8.7], for the cells `PLCell` of this library and the saturation
`SymplecticGeometry.MFSet.IsSaturated` that they give, which are not Pardon's. -/
theorem exists_saturated_embedding (Y : MFSet.{u}) :
    ∃ (Z : MFSet.{u}) (f : Y ⟶ Z), Function.Injective f.map ∧ Z.IsSaturated :=
  ⟨_, filteredColimitι (saturationDiagram Y) ⟨0⟩,
    filteredColimitι_ofSequence_map_injective _
      (fun n => toSaturationStep_injective (saturationSeq Y n)) 0,
    isSaturated_filteredColimit_saturationDiagram Y⟩

end Embedding

end MFSet

end SymplecticGeometry

end
