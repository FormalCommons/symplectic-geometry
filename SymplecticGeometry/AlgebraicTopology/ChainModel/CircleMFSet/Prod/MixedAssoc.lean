/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Prod.Base
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Prod.CellAssoc

/-!
# The mixed associator of circle MF-sets on bases

For circle MF-sets `Y`, `Y'` and an MF-set `M`, the circle MF-sets `(Y.prod Y').prodMFSet M` and
`Y.prod (Y'.prodMFSet M)` (`SymplecticGeometry.CircleMFSet.prod`,
`SymplecticGeometry.CircleMFSet.prodMFSet`) have the MF-sets of bases `(Y.prodBase Y').prod M`
and `Y.prodBase (Y'.prodMFSet M)`. This file builds the isomorphism
`SymplecticGeometry.CircleMFSet.prodBaseProdAssoc` between them, on which the mixed associator
of circle MF-sets is built. It reassociates the indices, `((i, i'), m) ↦ (i, (i', m))`, and at
each index it is the isomorphism of bases `SymplecticGeometry.CircleCell.prodCellAssocBaseIso`,
`((n, n', u), q) ↦ ((n, (n', q)), u)`, of the mixed associator of circle cells.

It is compatible with the face identifications because both ways send a point
`((n, n', u), q)` of a face to `((φ n, (φ' n', ψ q)), a n - a' n' + u)`, where `φ`, `φ'`, `ψ` are
the face identifications of `Y.base`, `Y'.base` and `M`, and `a`, `a'` the face shifts of `Y` and
`Y'`: the face shift of `Y'.prodMFSet M` is that of `Y'` on the first factor. This follows from
the faces of `SymplecticGeometry.CircleCell.prodCellAssocBaseIso`
(`SymplecticGeometry.CircleCell.prodCellAssocBaseIso_face_comp_faceProdIso`), once the face
identifications of the two `prodBase`s are written through the decompositions of their faces
(`SymplecticGeometry.CircleMFSet.prodBase_faceIso_mk_top`) and the shear of the target is moved
past them (`SymplecticGeometry.PLCell.circleShear_comp_prod`). The construction and the proof
follow those of `SymplecticGeometry.CircleMFSet.prodBaseAssoc` in `CircleMFSet/Prod/Base.lean`;
here no circle coordinate is exchanged, so only one shear occurs on each side.

The isomorphism is natural in `Y`, `Y'` and `M`
(`SymplecticGeometry.CircleMFSet.prodMap_prodBaseMap_comp_prodBaseProdAssoc_hom`).

At each index this is the associator that mixes the product of two $S^1$-MF-sets with the product
of an $S^1$-MF-set and an MF-set in Pardon [Pardon2016, §8.7], on bases, for the trivial circle
cells of `CircleMFSet/Basic.lean`.

## Main definitions

* `SymplecticGeometry.CircleMFSet.prodBaseProdAssoc`: the isomorphism of MF-sets
  `(Y.prodBase Y').prod M ≅ Y.prodBase (Y'.prodMFSet M)`.

## Main results

* `SymplecticGeometry.CircleMFSet.prodBaseProdAssoc_hom_iso_apply`,
  `SymplecticGeometry.CircleMFSet.prodBaseProdAssoc_inv_iso_apply`: the isomorphism and its
  inverse on points of cells.
* `SymplecticGeometry.CircleMFSet.prodMap_prodBaseMap_comp_prodBaseProdAssoc_hom`: its
  naturality.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

open OrderedTriangulation

namespace CircleMFSet

universe v v'

variable (Y : CircleMFSet.{v}) (Y' : CircleMFSet.{v'}) (M : MFSet.{0})

/-- The reassociation of indices sends face indices to face indices: `prodCellAssocBaseIso` keeps
the strata of the cells of the two bases and of `M`
(`CircleCell.prodCellAssocBaseIso_idxIso_apply_mk`). -/
private theorem prodBaseProdAssoc_map_faceIdx (p : (Y.base.ι × Y'.base.ι) × M.ι)
    (s : (((Y.prodBase Y').prod M).cell p).Idx) :
    ((((Y.prodBase Y').prod M).faceIdx p s).1.1,
        ((((Y.prodBase Y').prod M).faceIdx p s).1.2,
          (((Y.prodBase Y').prod M).faceIdx p s).2)) =
      (Y.prodBase (Y'.prodMFSet M)).faceIdx (p.1.1, (p.1.2, p.2))
        ((CircleCell.prodCellAssocBaseIso (Y.circleCell p.1.1) (Y'.circleCell p.1.2)
          (M.cell p.2)).idxIso s) := by
  obtain ⟨⟨⟨s₁, s₂⟩, r⟩, t⟩ := s
  -- After the rewrite, both sides are
  -- `(Y.base.faceIdx p.1.1 s₁, (Y'.base.faceIdx p.1.2 s₂, M.faceIdx p.2 t))` by the definitions
  -- of `prodBase`, `MFSet.prod` and `prodMFSet`.
  rw [CircleCell.prodCellAssocBaseIso_idxIso_apply_mk]
  rfl

/-- The isomorphisms `prodCellAssocBaseIso` are compatible with the face identifications: both
ways send a point `((n, n', u), q)` of the face at `s` to `((φ n, (φ' n', ψ q)), a n - a' n' + u)`,
where `φ`, `φ'`, `ψ` are the face identifications of `Y.base`, `Y'.base` and `M`, and `a`, `a'`
the face shifts of `Y` and `Y'`. The face identifications of the two `prodBase`s are written
through the decompositions of their faces (`prodBase_faceIso_mk_top`); the shear of the target,
whose shift is `a n - a' n'` read through `PLCell.faceProdIso` since the face shift of
`Y'.prodMFSet M` is that of `Y'` on the first factor, is moved past that decomposition
(`PLCell.circleShear_comp_prod`, with `PLCell.circleShear_congr`); and the face of
`prodCellAssocBaseIso` is read through the decompositions
(`CircleCell.prodCellAssocBaseIso_face_comp_faceProdIso`). What is left is checked at each
point. -/
private theorem prodBaseProdAssoc_faceIso_comp_iso (p : (Y.base.ι × Y'.base.ι) × M.ι)
    (s : (((Y.prodBase Y').prod M).cell p).Idx) :
    ((Y.prodBase Y').prod M).faceIso p s ≫
        CircleCell.prodCellAssocBaseIso
          (Y.circleCell (((Y.prodBase Y').prod M).faceIdx p s).1.1)
          (Y'.circleCell (((Y.prodBase Y').prod M).faceIdx p s).1.2)
          (M.cell (((Y.prodBase Y').prod M).faceIdx p s).2) =
      PLCell.Iso.face (CircleCell.prodCellAssocBaseIso (Y.circleCell p.1.1)
          (Y'.circleCell p.1.2) (M.cell p.2)) s ≫
        (Y.prodBase (Y'.prodMFSet M)).faceIso (p.1.1, (p.1.2, p.2))
          ((CircleCell.prodCellAssocBaseIso (Y.circleCell p.1.1) (Y'.circleCell p.1.2)
            (M.cell p.2)).idxIso s) ≫
        eqToHom (congrArg (Y.prodBase (Y'.prodMFSet M)).cell
          (prodBaseProdAssoc_map_faceIdx Y Y' M p s).symm) := by
  obtain ⟨⟨⟨s₁, s₂⟩, r⟩, t⟩ := s
  obtain rfl : r = ⊤ := Subsingleton.elim _ _
  rw [dcongr_arg ((Y.prodBase (Y'.prodMFSet M)).faceIso (p.1.1, (p.1.2, p.2)))
    (CircleCell.prodCellAssocBaseIso_idxIso_apply_mk (Y.circleCell p.1.1) (Y'.circleCell p.1.2)
      (M.cell p.2) s₁ s₂ ⊤ t)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, MFSet.prod_faceIso]
  rw [prodBase_faceIso_mk_top, prodBase_faceIso_mk_top Y (Y'.prodMFSet M) (p.1.1, (p.1.2, p.2))
    s₁ ((s₂, t) : ((Y'.base.cell p.1.2).prod (M.cell p.2)).Idx)]
  -- `erw`: the MF-set of bases of `Y'.prodMFSet M` is `Y'.base.prod M` by definition.
  erw [MFSet.prod_faceIso]
  simp only [PLCell.Iso.prod_comp_right, PLCell.Iso.prod_comp_left, Category.assoc]
  -- The shift `(n, (n', q)) ↦ a n - a' n'` of the shear on the product of the three faces.
  have hF := ((Y.isPLMap_faceShift p.1.1 s₁).comp PLCell.isPLMap_prod_fst).addCircle_sub
    ((Y'.isPLMap_faceShift p.1.2 s₂).comp ((PLCell.isPLMap_prod_fst
      (Y := (M.cell p.2).face t)).comp
        (PLCell.isPLMap_prod_snd (X := (Y.base.cell p.1.1).face s₁))))
  -- The shear of the target moves past the decomposition of the face of `Y'.base.prod M`. Its
  -- cell is given as it appears in the goal, which `rw` matches only syntactically.
  rw [PLCell.circleShear_congr
    (N := ((Y.base.cell p.1.1).face s₁).prod
      (((Y'.prodMFSet M).base.cell (p.1.2, p.2)).face (s₂, t)))
    (((Y.isPLMap_faceShift p.1.1 s₁).comp PLCell.isPLMap_prod_fst).addCircle_sub
      (((Y'.prodMFSet M).isPLMap_faceShift (p.1.2, p.2) (s₂, t)).comp PLCell.isPLMap_prod_snd))
    (hF.comp (PLCell.Iso.isPLMap (PLCell.Iso.prod (𝟙 ((Y.base.cell p.1.1).face s₁))
      (PLCell.faceProdIso (Y'.base.cell p.1.2) (M.cell p.2) s₂ t))))
    (funext fun x => by
      simp only [Function.comp_apply, PLCell.Iso.hom_prod_apply, id_apply,
        prodMFSet_faceShift_apply]),
    PLCell.circleShear_comp_prod_assoc
      (N' := ((Y.base.cell p.1.1).face s₁).prod
        (((Y'.prodMFSet M).base.cell (p.1.2, p.2)).face (s₂, t)))
      hF]
  -- The face of `prodCellAssocBaseIso`, read through the decompositions of the faces. `erw`: the
  -- cells of the bases are the bases of the circle cells by definition.
  have key := CircleCell.prodCellAssocBaseIso_face_comp_faceProdIso (Y.circleCell p.1.1)
    (Y'.circleCell p.1.2) (M.cell p.2) s₁ s₂ t
  simp only [PLCell.Iso.prod_comp_left, Category.assoc] at key
  erw [reassoc_of% key]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  -- What is left is an equality of isomorphisms out of the product of the faces, which both send
  -- `((n, n', u), q)` to `((φ n, (φ' n', ψ q)), a n - a' n' + u)`, checked at each point.
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  simp only [CategoryTheory.comp_apply]
  rw [CircleCell.prodCellAssocBaseIso_apply ((Y.circleCell p.1.1).face s₁)
    ((Y'.circleCell p.1.2).face s₂) ((M.cell p.2).face t),
    CircleCell.prodCellAssocBaseIso_apply (Y.circleCell _) (Y'.circleCell _) (M.cell _)]
  -- One rewrite for each product of isomorphisms applied to a point. As in
  -- `prodBaseAssoc_faceIso_comp_iso`, `simp` cannot do them: the objects of these maps are the
  -- cells of the MF-sets at the face indices, which are products of faces only by definition.
  rw [PLCell.Iso.hom_prod_apply, PLCell.Iso.hom_prod_apply, PLCell.Iso.hom_prod_apply,
    PLCell.Iso.hom_prod_apply, PLCell.Iso.hom_prod_apply, PLCell.Iso.hom_prod_apply]
  simp only [Function.comp_apply, PLCell.circleShear_apply, id_apply]
  rw [PLCell.Iso.hom_prod_apply]

/-- The **isomorphism of MF-sets of bases of the mixed associator** of circle MF-sets `Y`, `Y'`
and an MF-set `M`, `(Y.prodBase Y').prod M ≅ Y.prodBase (Y'.prodMFSet M)`: it acts on indices by
`((i, i'), m) ↦ (i, (i', m))`, and at the index `((i, i'), m)` by the isomorphism of bases
`CircleCell.prodCellAssocBaseIso`, `((n, n', u), q) ↦ ((n, (n', q)), u)`, of the circle cells
of `i` and `i'` and the cell of `m`. Its inverse is given by `MFSet.isoOfEquiv`. -/
-- Exposed and `implicit_reducible`, as `prodBaseAssoc`, so that the isomorphisms of cells at an
-- index unfold to `CircleCell.prodCellAssocBaseIso` and its inverse when implicit arguments are
-- unified.
@[expose, implicit_reducible]
def prodBaseProdAssoc : (Y.prodBase Y').prod M ≅ Y.prodBase (Y'.prodMFSet M) :=
  MFSet.isoOfEquiv
    { map p := (p.1.1, (p.1.2, p.2))
      iso p := CircleCell.prodCellAssocBaseIso (Y.circleCell p.1.1) (Y'.circleCell p.1.2)
        (M.cell p.2)
      map_faceIdx := by exact prodBaseProdAssoc_map_faceIdx Y Y' M
      faceIso_comp_iso := by exact prodBaseProdAssoc_faceIso_comp_iso Y Y' M }
    -- The reassociation of indices, written out as in `prodBaseAssoc`: its inverse then reduces
    -- when implicit arguments are unified, so that `simp` sees the index of the composite of the
    -- inverse and the morphism.
    { toFun p := (p.1.1, (p.1.2, p.2))
      invFun q := ((q.1, q.2.1), q.2.2) } fun _ => rfl

/-- The isomorphism of MF-sets of bases of the mixed associator acts on indices by
`((i, i'), m) ↦ (i, (i', m))`. -/
@[simp]
theorem prodBaseProdAssoc_hom_map (p : (Y.base.ι × Y'.base.ι) × M.ι) :
    (prodBaseProdAssoc Y Y' M).hom.map p = (p.1.1, (p.1.2, p.2)) :=
  (rfl)

/-- The isomorphism of cells at `p` of the isomorphism of MF-sets of bases of the mixed
associator is `CircleCell.prodCellAssocBaseIso` of the circle cells of `p.1.1` and `p.1.2` and
the cell of `p.2`. -/
@[simp]
theorem prodBaseProdAssoc_hom_iso (p : (Y.base.ι × Y'.base.ι) × M.ι) :
    (prodBaseProdAssoc Y Y' M).hom.iso p =
      CircleCell.prodCellAssocBaseIso (Y.circleCell p.1.1) (Y'.circleCell p.1.2) (M.cell p.2) :=
  (rfl)

/-- The isomorphism of MF-sets of bases of the mixed associator sends the point
`((n, n', u), q)` of the cell at `p` to `((n, (n', q)), u)`. -/
-- Stated at the cell types of the MF-sets, and as a pre-lemma so that `simp` uses it before it
-- rewrites the isomorphism of cells by `prodBaseProdAssoc_hom_iso`, as
-- `prodBaseAssoc_hom_iso_apply`.
@[simp↓]
theorem prodBaseProdAssoc_hom_iso_apply (p : (Y.base.ι × Y'.base.ι) × M.ι)
    (x : ((Y.prodBase Y').prod M).cell p) :
    (prodBaseProdAssoc Y Y' M).hom.iso p x =
      (((x.1.1.1, (x.1.1.2, x.2)), x.1.2) :
        (Y.prodBase (Y'.prodMFSet M)).cell ((prodBaseProdAssoc Y Y' M).hom.map p)) :=
  CircleCell.prodCellAssocBaseIso_apply (Y.circleCell p.1.1) (Y'.circleCell p.1.2) (M.cell p.2) x

/-- The inverse of the isomorphism of MF-sets of bases of the mixed associator acts on indices
by `(i, (i', m)) ↦ ((i, i'), m)`. -/
@[simp]
theorem prodBaseProdAssoc_inv_map (q : Y.base.ι × (Y'.base.ι × M.ι)) :
    (prodBaseProdAssoc Y Y' M).inv.map q = ((q.1, q.2.1), q.2.2) :=
  (rfl)

/-- The isomorphism of cells at `q` of the inverse of the isomorphism of MF-sets of bases of the
mixed associator is the inverse of `CircleCell.prodCellAssocBaseIso` of the circle cells of
`q.1` and `q.2.1` and the cell of `q.2.2`. -/
@[simp]
theorem prodBaseProdAssoc_inv_iso (q : Y.base.ι × (Y'.base.ι × M.ι)) :
    (prodBaseProdAssoc Y Y' M).inv.iso q =
      inv (CircleCell.prodCellAssocBaseIso (Y.circleCell q.1) (Y'.circleCell q.2.1)
        (M.cell q.2.2)) :=
  -- `MFSet.isoOfEquiv_inv_iso`, whose `eqToHom` is along an equality of cells of the same index.
  Category.id_comp _

/-- The inverse of the isomorphism of MF-sets of bases of the mixed associator sends the point
`((n, (n', q)), u)` of the cell at `q` to `((n, n', u), q)`. -/
-- Stated at the cell types of the MF-sets, and as a pre-lemma, as
-- `prodBaseProdAssoc_hom_iso_apply`.
@[simp↓]
theorem prodBaseProdAssoc_inv_iso_apply (q : Y.base.ι × (Y'.base.ι × M.ι))
    (x : (Y.prodBase (Y'.prodMFSet M)).cell q) :
    (prodBaseProdAssoc Y Y' M).inv.iso q x =
      ((((x.1.1, x.1.2.1), x.2), x.1.2.2) :
        ((Y.prodBase Y').prod M).cell ((prodBaseProdAssoc Y Y' M).inv.map q)) := by
  rw [prodBaseProdAssoc_inv_iso]
  exact CircleCell.inv_prodCellAssocBaseIso_apply (Y.circleCell q.1) (Y'.circleCell q.2.1)
    (M.cell q.2.2) x

variable {Y Y' M} {Z : CircleMFSet.{v}} {Z' : CircleMFSet.{v'}} {M' : MFSet.{0}}

/-- **Naturality of the isomorphism of MF-sets of bases of the mixed associator**: for
`f : Y ⟶ Z`, `f' : Y' ⟶ Z'` and `g : M ⟶ M'`, both ways around the square send a point
`((n, n', u), q)` of a cell to `((f n, (f' n', g q)), h n - h' n' + u)`, where `h` and `h'` are
the shifts of `f` and `f'`. -/
@[reassoc]
theorem prodMap_prodBaseMap_comp_prodBaseProdAssoc_hom (f : Y ⟶ Z) (f' : Y' ⟶ Z')
    (g : M ⟶ M') :
    MFSet.prodMap (prodBaseMap f f') g ≫ (prodBaseProdAssoc Z Z' M').hom =
      (prodBaseProdAssoc Y Y' M).hom ≫ prodBaseMap f (prodMFSetMap f' g) := by
  -- The maps of indices agree by definition; the isomorphisms of cells are compared on points.
  refine MFSet.hom_hext (fun _ => rfl) fun p => heq_of_eq ?_
  refine ConcreteCategory.hom_ext (C := PLCell.{0}) _ _ fun x => ?_
  -- The isomorphisms of cells of the composites, and their points, are rewritten as terms: their
  -- target cells are those of the composites only up to definitional equality, so `rw` fails.
  refine (MFSet.comp_iso_apply (MFSet.prodMap (prodBaseMap f f') g)
    (prodBaseProdAssoc Z Z' M').hom p x).trans ?_
  refine Eq.trans ?_ (MFSet.comp_iso_apply (prodBaseProdAssoc Y Y' M).hom
    (prodBaseMap f (prodMFSetMap f' g)) p x).symm
  simp only [prodBaseProdAssoc_hom_iso_apply, MFSet.prodMap_iso,
    prodBaseMap_iso_apply, prodMFSetMap_shift_apply]
  -- The products of isomorphisms of cells, applied to points: their cells are those of the
  -- MF-sets only by definition, so they are stated as terms and used through projections.
  have h := PLCell.Iso.hom_prod_apply ((prodBaseMap f f').iso p.1) (g.iso p.2) x
  have h' := prodBaseMap_iso_apply f f' p.1 x.1
  have h'' := PLCell.Iso.hom_prod_apply ((Hom.base f').iso p.1.2) (g.iso p.2) (x.1.1.2, x.2)
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> dsimp only
  · exact (congrArg (fun y => y.1.1.1) h).trans (congrArg (fun y => y.1.1) h')
  · refine Eq.trans ?_ h''.symm
    exact congrArg₂ Prod.mk
      ((congrArg (fun y => y.1.1.2) h).trans (congrArg (fun y => y.1.2) h'))
      (congrArg Prod.snd h)
  · exact (congrArg (fun y => y.1.2) h).trans (congrArg Prod.snd h')

end CircleMFSet

end SymplecticGeometry

end
