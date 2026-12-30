/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Map

/-!
# Sections of a family over an MF-set

A **section** of a family `F` over an MF-set `Y` (`SymplecticGeometry.MFSet.Family.Section`) is
an element `val i : F.obj i` for every index `i` of `Y` such that restricting the element over `i`
to the face at a stratum `t` of the cell of `i` gives the element over the index of that face,
`F.res i t (val i) = val (Y.faceIdx i t)`. Both sides are elements of `F.obj (Y.faceIdx i t)`, so
no cast is needed. A morphism of families carries sections to sections
(`SymplecticGeometry.MFSet.Family.Section.map`).

A section of the family of equivariant maps of a circle MF-set to a space `F` lets one pair the
equivariant maps to a space `X` with it, giving equivariant maps to `X × F`; this is
`SymplecticGeometry.CircleMFSet.pairSection`, in
`SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Section`.

## Main definitions

* `SymplecticGeometry.MFSet.Family.Section`: a section of a family over an MF-set.
* `SymplecticGeometry.MFSet.Family.Section.map`: the image of a section under a morphism of
  families.

## Main results

* `SymplecticGeometry.MFSet.Family.Section.ext`: sections are equal when their elements agree.
* `SymplecticGeometry.MFSet.Family.Section.res_val`: the elements of a section are compatible with
  the restrictions to faces.
* `SymplecticGeometry.MFSet.Family.Section.map_id`,
  `SymplecticGeometry.MFSet.Family.Section.map_map`: the image under the identity is the section,
  and the image of the image is the image under the composite.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

open CategoryTheory

namespace SymplecticGeometry

universe u v v' v''

namespace MFSet

namespace Family

variable {Y : MFSet.{u}}

/-- A **section** of a family `F` over an MF-set `Y`: an element `val i` of `F.obj i` for every
index `i` of `Y`, whose restriction to the face at each stratum `t` of the cell of `i` is the
element over the index of that face, `Y.faceIdx i t`. -/
structure Section (F : Family.{u, v} Y) where
  /-- The element over an index. -/
  val : ∀ i : Y.ι, F.obj i
  /-- The restriction of the element over `i` to the face at a stratum `t` of the cell of `i` is
  the element over the index of that face. -/
  res_val : ∀ (i : Y.ι) (t : (Y.cell i).Idx), F.res i t (val i) = val (Y.faceIdx i t)

namespace Section

variable {F : Family.{u, v} Y} {G : Family.{u, v'} Y} {H : Family.{u, v''} Y}

attribute [simp] res_val

/-- Two sections of a family are equal when their elements agree over every index. -/
@[ext]
theorem ext {e e' : F.Section} (h : ∀ i, e.val i = e'.val i) : e = e' := by
  obtain ⟨e, _⟩ := e
  obtain ⟨e', _⟩ := e'
  obtain rfl : e = e' := funext h
  rfl

/-- The **image of a section** `e` of `F` under a morphism of families `φ : F.Hom G`: the section
of `G` whose element over each index is the image under `φ` of the element of `e`. -/
def map (e : F.Section) (φ : F.Hom G) : G.Section where
  val i := φ.app i (e.val i)
  res_val i t := by rw [← φ.app_res, e.res_val]

/-- The element over an index of the image of a section under a morphism of families is the image
of the element of the section. -/
@[simp]
theorem map_val (e : F.Section) (φ : F.Hom G) (i : Y.ι) : (e.map φ).val i = φ.app i (e.val i) :=
  (rfl)

/-- The image of a section under the identity morphism is the section. -/
@[simp]
theorem map_id (e : F.Section) : e.map (Hom.id F) = e :=
  Section.ext fun i => by rw [map_val, Hom.id_app]

/-- The image under `ψ` of the image under `φ` of a section is its image under `φ.comp ψ`. -/
@[simp]
theorem map_map (e : F.Section) (φ : F.Hom G) (ψ : G.Hom H) :
    (e.map φ).map ψ = e.map (φ.comp ψ) :=
  Section.ext fun i => by rw [map_val, map_val, map_val, Hom.comp_app]

end Section

section Morphisms

variable {F G H : Family.{u, v} Y}

namespace Section

/-- The image of a section under the identity morphism of the category of families is the
section: `SymplecticGeometry.MFSet.Family.Section.map_id` for `𝟙 F`. -/
@[simp]
theorem map_categoryId (e : F.Section) : e.map (𝟙 F) = e := by
  rw [id_eq_homId, map_id]

/-- The image of a section under a composite `φ ≫ ψ` in the category of families is its image
under `φ.comp ψ`, the form to which `SymplecticGeometry.MFSet.Family.Section.map_map` rewrites
`(e.map φ).map ψ`. -/
@[simp]
theorem map_categoryComp (e : F.Section) (φ : F ⟶ G) (ψ : G ⟶ H) :
    e.map (φ ≫ ψ) = e.map (φ.comp ψ) := by
  rw [comp_eq_homComp]

end Section

end Morphisms

end Family

end MFSet

end SymplecticGeometry

end
