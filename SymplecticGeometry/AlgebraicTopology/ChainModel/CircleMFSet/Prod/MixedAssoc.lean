/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Prod.Assoc
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Prod.CellAssoc

/-!
# The mixed associator `(Y × Y') × M ≅ Y × (Y' × M)` of circle MF-sets

For circle MF-sets `Y`, `Y'` and an MF-set `M`,
`SymplecticGeometry.CircleMFSet.prodMFSetProdAssoc Y Y' M` is the isomorphism
`(Y.prod Y').prodMFSet M ≅ Y.prod (Y'.prodMFSet M)` of circle MF-sets
(`SymplecticGeometry.CircleMFSet.prod`, `SymplecticGeometry.CircleMFSet.prodMFSet`). Its map of
spaces is the identity of `Y.space × Y'.space`, its shift is `0`, and at each index it is the
mixed associator `SymplecticGeometry.CircleCell.prodCellAssoc` of circle cells
(`SymplecticGeometry.CircleMFSet.prodMFSetProdAssoc_hom_cellHom`).

Its morphism of MF-sets of bases is the isomorphism
`SymplecticGeometry.CircleMFSet.prodBaseProdAssoc` from `(Y.prodBase Y').prod M` to
`Y.prodBase (Y'.prodMFSet M)`. It reassociates the indices, `((i, i'), m) ↦ (i, (i', m))`, and at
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
(`SymplecticGeometry.CircleMFSet.prodMFSetMap_prodMap_comp_prodMFSetProdAssoc_hom`): on spaces
both ways are `f × f'`, and on the MF-sets of bases this is the naturality of
`SymplecticGeometry.CircleMFSet.prodBaseProdAssoc`
(`SymplecticGeometry.CircleMFSet.prodMap_prodBaseMap_comp_prodBaseProdAssoc_hom`).

It satisfies two pentagon identities. With `CircleMFSet.prodAssoc`, the two ways from
`((Y × Y') × Y'') × M` to `Y × (Y' × (Y'' × M))` agree
(`SymplecticGeometry.CircleMFSet.prodAssoc_prodMFSetProdAssoc_pentagon`); with
`CircleMFSet.prodMFSetAssoc`, the two ways from `((Y × Y') × M) × M'` to `Y × (Y' × (M × M'))`
agree (`SymplecticGeometry.CircleMFSet.prodMFSetProdAssoc_prodMFSetAssoc_pentagon`). As for
`SymplecticGeometry.CircleMFSet.prodAssoc_pentagon`, the maps of spaces agree by definition, and
on the MF-sets of bases both ways are compared on points of cells, where all shifts are `0`; the
proofs follow that of `SymplecticGeometry.CircleMFSet.prodBaseAssoc_pentagon`.

The forgetful functor carries the isomorphism to the associator `MFSet.prodAssoc` of MF-sets,
through the comparisons `SymplecticGeometry.CircleMFSet.forgetProdIso` and
`SymplecticGeometry.CircleMFSet.forgetProdMFSetIso`
(`SymplecticGeometry.CircleMFSet.forgetProdMFSetIso_hom_comp_prodMFSetProdAssoc_hom`): at each
index this is `SymplecticGeometry.CircleCell.prodCellAssoc_totalIso_comp_prodTotalIso`. The
statement and its proof follow `SymplecticGeometry.CircleMFSet.forgetProdIso_hom_comp_prodAssoc_hom`
in `CircleMFSet/Prod/Assoc.lean`.

This is one of the associators that mix the product of two $S^1$-MF-sets with the product of an
$S^1$-MF-set and an MF-set, for the products of Pardon [Pardon2016, §8.7], for the trivial circle
cells of `CircleMFSet/Basic.lean`. The isomorphism of circle MF-sets is built as
`SymplecticGeometry.CircleMFSet.prodAssoc` is in `CircleMFSet/Prod/Assoc.lean`.

## Main definitions

* `SymplecticGeometry.CircleMFSet.prodBaseProdAssoc`: the isomorphism of MF-sets
  `(Y.prodBase Y').prod M ≅ Y.prodBase (Y'.prodMFSet M)`.
* `SymplecticGeometry.CircleMFSet.prodMFSetProdAssoc`: the isomorphism of circle MF-sets
  `(Y.prod Y').prodMFSet M ≅ Y.prod (Y'.prodMFSet M)`.

## Main results

* `SymplecticGeometry.CircleMFSet.prodBaseProdAssoc_hom_iso_apply`,
  `SymplecticGeometry.CircleMFSet.prodBaseProdAssoc_inv_iso_apply`: the isomorphism of bases and
  its inverse on points of cells.
* `SymplecticGeometry.CircleMFSet.prodMap_prodBaseMap_comp_prodBaseProdAssoc_hom`: its
  naturality.
* `SymplecticGeometry.CircleMFSet.prodMFSetProdAssoc_hom_cellHom`: at each index, the mixed
  associator of circle MF-sets is `SymplecticGeometry.CircleCell.prodCellAssoc`.
* `SymplecticGeometry.CircleMFSet.prodMFSetMap_prodMap_comp_prodMFSetProdAssoc_hom`: its
  naturality.
* `SymplecticGeometry.CircleMFSet.prodAssoc_prodMFSetProdAssoc_pentagon`,
  `SymplecticGeometry.CircleMFSet.prodMFSetProdAssoc_prodMFSetAssoc_pentagon`: its pentagon
  identities with `SymplecticGeometry.CircleMFSet.prodAssoc` and
  `SymplecticGeometry.CircleMFSet.prodMFSetAssoc`.
* `SymplecticGeometry.CircleMFSet.forgetProdMFSetIso_hom_comp_prodMFSetProdAssoc_hom`: the
  comparisons with the forgetful functor carry it to `MFSet.prodAssoc`.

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

/-! ### The isomorphism of MF-sets of bases -/

section Base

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

end Base

/-! ### The isomorphism of circle MF-sets -/

section Iso

variable (Y : CircleMFSet.{v}) (Y' : CircleMFSet.{v'}) (M : MFSet.{0})

/-- The **mixed associator** `(Y.prod Y').prodMFSet M ≅ Y.prod (Y'.prodMFSet M)` of circle
MF-sets: both morphisms are the identity of `Y.space × Y'.space` and have shift `0`; their
morphisms of MF-sets of bases are `(prodBaseProdAssoc Y Y' M).hom` and its inverse. -/
-- Exposed so that, at an index, its morphism of bases unfolds to that of
-- `CircleCell.prodCellAssoc`, as `prodMFSetProdAssoc_hom_cellHom` states.
@[expose]
def prodMFSetProdAssoc : (Y.prod Y').prodMFSet M ≅ Y.prod (Y'.prodMFSet M) where
  hom :=
    Hom.ofBase (ContinuousMap.id _) (fun _ _ => rfl) (prodBaseProdAssoc Y Y' M).hom fun p n => by
      -- At `p`, this is the compatibility of the mixed associator of circle cells with the maps
      -- to the spaces.
      have h := (CircleCell.prodCellAssoc (Y.circleCell p.1.1) (Y'.circleCell p.1.2)
        (M.cell p.2)).smul_map_baseIso n
      rw [CircleCell.prodCellAssoc_shift_apply, AddCircle.toCircle_zero, one_smul,
        CircleCell.prodCellAssoc_baseIso] at h
      exact h
  inv :=
    Hom.ofBase (ContinuousMap.id _) (fun _ _ => rfl) (prodBaseProdAssoc Y Y' M).inv fun q n => by
      -- At `q`, this is the compatibility of the inverse of the mixed associator.
      have h := (inv (CircleCell.prodCellAssoc (Y.circleCell q.1) (Y'.circleCell q.2.1)
        (M.cell q.2.2))).smul_map_baseIso n
      rw [CircleCell.inv_shift_apply, CircleCell.prodCellAssoc_shift_apply, neg_zero,
        AddCircle.toCircle_zero, one_smul, CircleCell.inv_baseIso,
        CircleCell.prodCellAssoc_baseIso] at h
      rw [prodBaseProdAssoc_inv_iso]
      exact h
  hom_inv_id := hom_ext (rfl) (prodBaseProdAssoc Y Y' M).hom_inv_id
  inv_hom_id := hom_ext (rfl) (prodBaseProdAssoc Y Y' M).inv_hom_id

@[simp]
theorem prodMFSetProdAssoc_hom_spaceMap :
    Hom.spaceMap (prodMFSetProdAssoc Y Y' M).hom = ContinuousMap.id _ :=
  (rfl)

@[simp]
theorem prodMFSetProdAssoc_hom_base :
    Hom.base (prodMFSetProdAssoc Y Y' M).hom = (prodBaseProdAssoc Y Y' M).hom :=
  (rfl)

@[simp]
theorem prodMFSetProdAssoc_hom_shift_apply (p : (Y.base.ι × Y'.base.ι) × M.ι)
    (n : ((Y.prodBase Y').prod M).cell p) :
    Hom.shift (prodMFSetProdAssoc Y Y' M).hom p n = 0 :=
  (rfl)

@[simp]
theorem prodMFSetProdAssoc_inv_spaceMap :
    Hom.spaceMap (prodMFSetProdAssoc Y Y' M).inv = ContinuousMap.id _ :=
  (rfl)

@[simp]
theorem prodMFSetProdAssoc_inv_base :
    Hom.base (prodMFSetProdAssoc Y Y' M).inv = (prodBaseProdAssoc Y Y' M).inv :=
  (rfl)

@[simp]
theorem prodMFSetProdAssoc_inv_shift_apply (q : Y.base.ι × (Y'.base.ι × M.ι))
    (n : (Y.prodBase (Y'.prodMFSet M)).cell q) :
    Hom.shift (prodMFSetProdAssoc Y Y' M).inv q n = 0 :=
  (rfl)

/-- At the index `p`, the mixed associator of circle MF-sets is the mixed associator
`CircleCell.prodCellAssoc` of the circle cells of `p.1.1` and `p.1.2` and the cell of `p.2`. -/
theorem prodMFSetProdAssoc_hom_cellHom (p : (Y.base.ι × Y'.base.ι) × M.ι) :
    Hom.cellHom (prodMFSetProdAssoc Y Y' M).hom p =
      CircleCell.prodCellAssoc (Y.circleCell p.1.1) (Y'.circleCell p.1.2) (M.cell p.2) :=
  CircleCell.hom_ext
    (by
      rw [Hom.cellHom_baseIso, CircleCell.prodCellAssoc_baseIso]
      exact prodBaseProdAssoc_hom_iso Y Y' M p)
    (funext fun n => by
      rw [Hom.cellHom_shift, CircleCell.prodCellAssoc_shift_apply,
        prodMFSetProdAssoc_hom_shift_apply])

variable {Y Y' M} {Z : CircleMFSet.{v}} {Z' : CircleMFSet.{v'}} {M' : MFSet.{0}}

/-- **Naturality of the mixed associator** of circle MF-sets: for `f : Y ⟶ Z`, `f' : Y' ⟶ Z'`
and `g : M ⟶ M'`, `((f × f') × g) ≫ α = α ≫ (f × (f' × g))`. -/
@[reassoc]
theorem prodMFSetMap_prodMap_comp_prodMFSetProdAssoc_hom (f : Y ⟶ Z) (f' : Y' ⟶ Z')
    (g : M ⟶ M') :
    prodMFSetMap (prodMap f f') g ≫ (prodMFSetProdAssoc Z Z' M').hom =
      (prodMFSetProdAssoc Y Y' M).hom ≫ prodMap f (prodMFSetMap f' g) :=
  hom_ext
    -- On spaces, both ways send `(y, y')` to `(f y, f' y')` by definition.
    (rfl)
    (by
      simp only [comp_base, prodMap_base, prodMFSetMap_base, prodMFSetProdAssoc_hom_base]
      exact prodMap_prodBaseMap_comp_prodBaseProdAssoc_hom f f' g)

variable (Y Y' M)

/-- The step of `forgetProdMFSetIso_hom_comp_prodMFSetProdAssoc_hom` at an index `p`: the
compatibility of the mixed associator of circle cells with the isomorphisms of total cells, with
the isomorphism of cells of the forgetful image of `prodMFSetProdAssoc` in place of that
associator. -/
private theorem prodCellTotalIso_comp_prod_comp_prodAssoc (p : (Y.base.ι × Y'.base.ι) × M.ι) :
    ((Y.prod Y').circleCell p.1).prodCellTotalIso (M.cell p.2) ≫
        ((Y.circleCell p.1.1).prodTotalIso (Y'.circleCell p.1.2)).prod (𝟙 (M.cell p.2)) ≫
          PLCell.prodAssoc (Y.circleCell p.1.1).total (Y'.circleCell p.1.2).total
            (M.cell p.2) =
      CircleCell.Hom.totalIso (Hom.cellHom (prodMFSetProdAssoc Y Y' M).hom p) ≫
        (Y.circleCell p.1.1).prodTotalIso ((Y'.prodMFSet M).circleCell (p.1.2, p.2)) ≫
          PLCell.Iso.prod (𝟙 (Y.circleCell p.1.1).total)
            ((Y'.circleCell p.1.2).prodCellTotalIso (M.cell p.2)) := by
  rw [prodMFSetProdAssoc_hom_cellHom]
  exact (CircleCell.prodCellAssoc_totalIso_comp_prodTotalIso (Y.circleCell p.1.1)
    (Y'.circleCell p.1.2) (M.cell p.2)).symm

/-- **The comparisons with the forgetful functor respect the mixed associator**
`(Y × Y') × M ≅ Y × (Y' × M)`: the comparison `forgetProdMFSetIso` for `(Y × Y') × M`, followed
by the comparison `forgetProdIso` for `Y × Y'` on the first factor and the associator
`MFSet.prodAssoc` of MF-sets, is the forgetful image of `prodMFSetProdAssoc Y Y' M`, followed by
the comparison for `Y × (Y' × M)` and the comparison for `Y' × M` on the second factor. -/
@[reassoc]
theorem forgetProdMFSetIso_hom_comp_prodMFSetProdAssoc_hom :
    (forgetProdMFSetIso (Y.prod Y') M).hom ≫ MFSet.prodMap (forgetProdIso Y Y').hom (𝟙 M) ≫
        (MFSet.prodAssoc (forget.obj Y) (forget.obj Y') M).hom =
      forget.map (prodMFSetProdAssoc Y Y' M).hom ≫ (forgetProdIso Y (Y'.prodMFSet M)).hom ≫
        MFSet.prodMap (𝟙 _) (forgetProdMFSetIso Y' M).hom :=
  -- The two sides agree with those of the step up to the definitions of the isomorphisms of
  -- cells of the morphisms involved.
  MFSet.hom_hext (fun _ => rfl) fun p =>
    heq_of_eq (prodCellTotalIso_comp_prod_comp_prodAssoc Y Y' M p)

end Iso

/-! ### The pentagons -/

section Pentagon

universe v''

/-- **The pentagon identity on the MF-sets of bases** for three circle MF-sets and an MF-set:
the two ways from the MF-set of bases of `((Y × Y') × Y'') × M` to that of
`Y × (Y' × (Y'' × M))` agree. Both send a point `(((n, n', u), n'', v), q)` of a cell to
`((n, ((n', (n'', q)), v)), v + u)`, since the shifts of the associators and of the identity are
`0`. -/
@[reassoc]
theorem prodBaseAssoc_prodBaseProdAssoc_pentagon (Y : CircleMFSet.{v}) (Y' : CircleMFSet.{v'})
    (Y'' : CircleMFSet.{v''}) (M : MFSet.{0}) :
    MFSet.prodMap (prodBaseAssoc Y Y' Y'').hom (𝟙 M) ≫
        (prodBaseProdAssoc Y (Y'.prod Y'') M).hom ≫
        prodBaseMap (𝟙 Y) (prodMFSetProdAssoc Y' Y'' M).hom =
      (prodBaseProdAssoc (Y.prod Y') Y'' M).hom ≫ (prodBaseAssoc Y Y' (Y''.prodMFSet M)).hom := by
  -- The maps of indices agree by definition; the isomorphisms of cells are compared on points.
  refine MFSet.hom_hext (fun _ => rfl) fun p => heq_of_eq ?_
  refine ConcreteCategory.hom_ext (C := PLCell.{0}) _ _ fun x => ?_
  -- The isomorphisms of cells of the composites, and their points, are rewritten as terms, as in
  -- `prodBaseAssoc_pentagon`: their target cells are those of the composites only up to
  -- definitional equality, so `rw` fails.
  refine (MFSet.comp_iso_apply (MFSet.prodMap (prodBaseAssoc Y Y' Y'').hom (𝟙 M))
    ((prodBaseProdAssoc Y (Y'.prod Y'') M).hom ≫
      prodBaseMap (𝟙 Y) (prodMFSetProdAssoc Y' Y'' M).hom) p x).trans ?_
  refine (MFSet.comp_iso_apply (prodBaseProdAssoc Y (Y'.prod Y'') M).hom
    (prodBaseMap (𝟙 Y) (prodMFSetProdAssoc Y' Y'' M).hom) _ _).trans ?_
  refine Eq.trans ?_ (MFSet.comp_iso_apply (prodBaseProdAssoc (Y.prod Y') Y'' M).hom
    (prodBaseAssoc Y Y' (Y''.prodMFSet M)).hom p x).symm
  simp only [prodBaseProdAssoc_hom_iso_apply, prodBaseAssoc_hom_iso_apply, MFSet.prodMap_iso,
    prodBaseMap_iso_apply]
  -- The first step, applied to `x`. Its cell is that of the MF-set only by definition, so it is
  -- stated as a term and used through projections.
  have h := PLCell.Iso.hom_prod_apply ((prodBaseAssoc Y Y' Y'').hom.iso p.1)
    (MFSet.Hom.iso (𝟙 M) p.2) x
  rw [prodBaseAssoc_hom_iso_apply, MFSet.id_iso_apply] at h
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> dsimp only
  · exact (MFSet.id_iso_apply Y.base _ _).trans (congrArg (fun y => y.1.1.1) h)
  · refine (prodBaseProdAssoc_hom_iso_apply Y' Y'' M _ _).trans ?_
    exact congrArg (fun y => ((y.1.1.2.1.1, (y.1.1.2.1.2, y.2)), y.1.1.2.2)) h
  · rw [id_shift_apply, prodMFSetProdAssoc_hom_shift_apply, sub_zero, zero_add]
    exact congrArg (fun y => y.1.2) h

/-- **The pentagon identity** for three circle MF-sets and an MF-set: the two ways of
reassociating `((Y × Y') × Y'') × M` to `Y × (Y' × (Y'' × M))`, with the associator `prodAssoc`
of circle MF-sets and the mixed associator `prodMFSetProdAssoc`, agree. On spaces both send
`((y, y'), y'')` to `(y, (y', y''))`, and on the MF-sets of bases this is
`prodBaseAssoc_prodBaseProdAssoc_pentagon`. -/
@[reassoc]
theorem prodAssoc_prodMFSetProdAssoc_pentagon (Y : CircleMFSet.{v}) (Y' : CircleMFSet.{v'})
    (Y'' : CircleMFSet.{v''}) (M : MFSet.{0}) :
    prodMFSetMap (prodAssoc Y Y' Y'').hom (𝟙 M) ≫ (prodMFSetProdAssoc Y (Y'.prod Y'') M).hom ≫
        prodMap (𝟙 Y) (prodMFSetProdAssoc Y' Y'' M).hom =
      (prodMFSetProdAssoc (Y.prod Y') Y'' M).hom ≫ (prodAssoc Y Y' (Y''.prodMFSet M)).hom :=
  hom_ext
    -- On spaces, both ways send `((y, y'), y'')` to `(y, (y', y''))` by definition.
    (rfl)
    (by
      simp only [comp_base, prodMFSetMap_base, prodMap_base, prodAssoc_hom_base,
        prodMFSetProdAssoc_hom_base]
      exact prodBaseAssoc_prodBaseProdAssoc_pentagon Y Y' Y'' M)

/-- **The pentagon identity on the MF-sets of bases** for two circle MF-sets and two MF-sets:
the two ways from the MF-set of bases of `((Y × Y') × M) × M'` to that of
`Y × (Y' × (M × M'))` agree. Both send a point `(((n, n', u), q), q')` of a cell to
`((n, (n', (q, q'))), u)`, since the shifts of the associators and of the identity are `0`. -/
@[reassoc]
theorem prodBaseProdAssoc_prodAssoc_pentagon (Y : CircleMFSet.{v}) (Y' : CircleMFSet.{v'})
    (M M' : MFSet.{0}) :
    MFSet.prodMap (prodBaseProdAssoc Y Y' M).hom (𝟙 M') ≫
        (prodBaseProdAssoc Y (Y'.prodMFSet M) M').hom ≫
        prodBaseMap (𝟙 Y) (prodMFSetAssoc Y' M M').hom =
      (MFSet.prodAssoc (Y.prodBase Y') M M').hom ≫ (prodBaseProdAssoc Y Y' (M.prod M')).hom := by
  -- The maps of indices agree by definition; the isomorphisms of cells are compared on points.
  refine MFSet.hom_hext (fun _ => rfl) fun p => heq_of_eq ?_
  refine ConcreteCategory.hom_ext (C := PLCell.{0}) _ _ fun x => ?_
  -- As in `prodBaseAssoc_prodBaseProdAssoc_pentagon`, the composites are rewritten as terms.
  refine (MFSet.comp_iso_apply (MFSet.prodMap (prodBaseProdAssoc Y Y' M).hom (𝟙 M'))
    ((prodBaseProdAssoc Y (Y'.prodMFSet M) M').hom ≫ prodBaseMap (𝟙 Y) _) p x).trans ?_
  refine (MFSet.comp_iso_apply (prodBaseProdAssoc Y (Y'.prodMFSet M) M').hom
    (prodBaseMap (𝟙 Y) _) _ _).trans ?_
  refine Eq.trans ?_ (MFSet.comp_iso_apply (MFSet.prodAssoc (Y.prodBase Y') M M').hom
    (prodBaseProdAssoc Y Y' (M.prod M')).hom p x).symm
  simp only [prodBaseProdAssoc_hom_iso_apply, MFSet.prodMap_iso, prodBaseMap_iso_apply,
    MFSet.prodAssoc_hom_iso, prodMFSetAssoc_hom_base_iso_apply, prodMFSetAssoc_hom_shift_apply]
  -- The first step, applied to `x`, stated as a term as in the pentagon above.
  have h := PLCell.Iso.hom_prod_apply ((prodBaseProdAssoc Y Y' M).hom.iso p.1)
    (MFSet.Hom.iso (𝟙 M') p.2) x
  rw [prodBaseProdAssoc_hom_iso_apply, MFSet.id_iso_apply] at h
  rw [congrFun (PLCell.coe_prodAssoc ((Y.prodBase Y').cell p.1.1) (M.cell p.1.2)
    (M'.cell p.2)) x]
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> dsimp only
  · exact (MFSet.id_iso_apply Y.base _ _).trans (congrArg (fun y => y.1.1.1) h)
  · -- After `prodMFSetAssoc_hom_base_iso_apply`, these are isomorphisms of cells of
    -- `MFSet.prodAssoc`, which are `PLCell.prodAssoc` by definition.
    refine (congrFun (PLCell.coe_prodAssoc (Y'.base.cell _) (M.cell _) (M'.cell _)) _).trans ?_
    exact congrArg (fun y => (y.1.1.2.1, (y.1.1.2.2, y.2))) h
  · rw [id_shift_apply, sub_zero, zero_add]
    exact congrArg (fun y => y.1.2) h

/-- **The pentagon identity** for two circle MF-sets and two MF-sets: the two ways of
reassociating `((Y × Y') × M) × M'` to `Y × (Y' × (M × M'))`, with the mixed associator
`prodMFSetProdAssoc` and the associator `prodMFSetAssoc` of the product of a circle MF-set with
MF-sets, agree. On spaces both ways are identities, and on the MF-sets of bases this is
`prodBaseProdAssoc_prodAssoc_pentagon`. -/
@[reassoc]
theorem prodMFSetProdAssoc_prodMFSetAssoc_pentagon (Y : CircleMFSet.{v})
    (Y' : CircleMFSet.{v'}) (M M' : MFSet.{0}) :
    prodMFSetMap (prodMFSetProdAssoc Y Y' M).hom (𝟙 M') ≫
        (prodMFSetProdAssoc Y (Y'.prodMFSet M) M').hom ≫
        prodMap (𝟙 Y) (prodMFSetAssoc Y' M M').hom =
      (prodMFSetAssoc (Y.prod Y') M M').hom ≫ (prodMFSetProdAssoc Y Y' (M.prod M')).hom :=
  hom_ext
    (by
      -- On spaces, both ways are identities; `rfl` sees `Prod.map id id` as `id` by eta for pairs.
      simp only [comp_spaceMap, prodMFSetMap_spaceMap, prodMap_spaceMap, id_spaceMap,
        prodMFSetAssoc_hom_spaceMap, prodMFSetProdAssoc_hom_spaceMap]
      rfl)
    (by
      simp only [comp_base, prodMFSetMap_base, prodMap_base, prodMFSetAssoc_hom_base,
        prodMFSetProdAssoc_hom_base]
      exact prodBaseProdAssoc_prodAssoc_pentagon Y Y' M M')

end Pentagon

end CircleMFSet

end SymplecticGeometry

end
